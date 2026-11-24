import SafeJIT.RV.Jit.GGuard
import SafeJIT.RV.Jit.GGen

/-! # Simple per-opcode generators: `gen_set_global`, `gen_dup`, `gen_get_local`, … -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std


/-- `gen_set_global(j, g, d)`. -/
def genSetGlobal (g : Nat) (d : Int) : JM Unit := do
  loadStack T0 (d - 1)
  SDX T0 S7 (g * 8)

/-- Copy stack slot `a` to slot `b` as a pending register (with its type facts). -/
def dupStep (a b : Int) : JM Unit := do
  loadStack (preg b.toNat) a
  setPending b P_REG 0
  modify fun s => { s with stype := s.stype.set b.toNat (s.stype.getD a.toNat 0),
                           ssrc := s.ssrc.set b.toNat (s.ssrc.getD a.toNat (-1)) }

/-- The state after `dupStep a b`. -/
def dupSt (i : JIn) (a b : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ lsW i.fc.nlocals s (preg b) a
    pkind := s.pkind.set b P_REG
    parg := s.parg.set b 0
    pb := if b < s.pb then b else s.pb
    stype := s.stype.set b (s.stype.getD a 0)
    ssrc := s.ssrc.set b (s.ssrc.getD a (-1)) }

theorem exec_dupStep {i : JIn} {s : JS} {a b : Nat} (ha : i.fc.nlocals + a < 2 ^ 20) :
    exec (dupStep a b) i s = ((), dupSt i a b s) := by
  simp only [dupStep, exec_bind, exec_loadStack (preg_lt _) i (show SmallS i (a : Int) by unfold SmallS; omega),
    setPending, exec_modify, Int.toNat_natCast, Int.ofNat_lt]
  rfl

/-- `gen_dup(j, d)`. -/
def genDup (d : Int) : JM Unit := dupStep (d - 1) d

/-- `gen_dup2(j, d)`. -/
def genDup2 (d : Int) : JM Unit := do
  dupStep (d - 2) d
  dupStep (d - 1) (d + 1)

theorem sext_ext_ofNat {b : Nat} (hb : b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 b := by
  rw [ex32, sext_ofNat hb]

theorem sext_addw {a b : Nat} (c : BitVec 64) (h : BitVec.ofNat 64 a + c = BitVec.ofNat 64 b)
    (hb : b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a + c)) = BitVec.ofNat 64 b := by
  rw [h, ex32, sext_ofNat hb]

theorem sdx_len' (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (sdxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold sdxCode; split <;> simp <;> omega

variable [G : EngineGS] [GDeps]

omit G in
theorem tyInv_copy {st : List Nat} {ss : List Int} {lt : List Nat} {a b : Nat} (h : tyInv st ss lt)
    (ha : a < st.length) : tyInv (st.set b (st.getD a 0)) (ss.set b (ss.getD a (-1))) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hq : a < ss.length := by omega
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · subst hx; exact h5 _ (by simp [List.getD_eq_getElem?_getD, ha])
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · subst hx; exact h7 _ (by simp [List.getD_eq_getElem?_getD, hq])

/-- Copy `stype[a]`/`ssrc[a]` to slot `b`, in the order the code accesses them. -/
theorem ty_copy (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (a b : Nat) (ha : a < st.length)
    (hb : b < st.length) :
    jTypes j st ss lt ⊢ ∃ ps pq : Addr, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      (ps + BitVec.ofNat 64 a) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ ∗
      ((ps + BitVec.ofNat 64 a) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ -∗
        ∃ b0 : Byte, (ps + BitVec.ofNat 64 b) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
        ((ps + BitVec.ofNat 64 b) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ -∗
          ptsN (pq + BitVec.ofNat 64 (4 * a)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) ∗
          (ptsN (pq + BitVec.ofNat 64 (4 * a)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) -∗
            ∃ w0 : W, ptsN (pq + BitVec.ofNat 64 (4 * b)) (.own 1) rwPerm 4 w0 ∗
            (ptsN (pq + BitVec.ofNat 64 (4 * b)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) -∗
              ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
              jTypes j (st.set b (st.getD a 0)) (ss.set b (ss.getD a (-1))) lt)))) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_copy (b := b) hinv ha
  have hka : a < ss.length := by rw [hinv.1]; exact ha
  have hkb : b < ss.length := by rw [hinv.1]; exact hb
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  iexists ps; iexists pq
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hpq
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ a ps (by simp; omega) $$ Hb
  rw [getD_map8]
  iframe Ha
  iintro Ha
  ihave Hb := Wa $$ Ha
  ihave ⟨Hb', Wb⟩ := bytesQ_write _ b ps (by simp; omega) $$ Hb
  iexists _; iframe Hb'
  iintro Hb'
  ihave Hb := Wb $$ %(BitVec.ofNat 8 (st.getD a 0)) Hb'
  ihave ⟨Hwa, Hqa⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq a (by simpa using hka) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  rw [getD_mapI ss a hka]
  iframe Hwa
  iintro Hwa
  ihave Hq := Hqa $$ %(BitVec.ofInt 32 (ss.getD a (-1))) Hwa
  rw [← getD_mapI ss a hka, List.set_getElem_self]
  ihave ⟨Hwb, Hqb⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq b (by simpa using hkb) $$ Hq
  iexists _; iframe Hwb
  iintro Hwb Hps Hpq
  rw [getD_mapI ss a hka]
  ihave Hq := Hqb $$ %(BitVec.ofInt 32 (ss.getD a (-1))) Hwb
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ml
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hb]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [map8_set]; iexact Hb
  isplitr; · ipureintro; simpa [codeBytes_length] using hmq
  simp only [List.length_set]; iframe Q1 Q2
  rw [List.append_nil, ← List.map_set]
  iexact Hq

set_option maxHeartbeats 16000000 in
theorem w_dup {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d)
    (hds : d < s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_dup#64 y f s (genDup (d : Int)) noRes := by
  unfold GSpec gP genDup
  rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 (d % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * (d % 8))) rfl $$ HPT
  rw [exec_dupStep (by omega)]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  have hpmr := e.hpm
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z hz
  rcarry hz
  have e1 : y 1 = z 1 := (hclT 1 (by decide)).symm
  have e9 : y 9 = z 9 := (hclT 9 (by decide)).symm
  rw [mod8_bv (by omega)] at r15
  sl_step Hc with Hpt
  all_goals try (rw [r15]; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  rw [← e1, ← e9]
  have hpr := preg_lt d
  rw [gPoolTbl_preg, sext_ofNat (by omega)] at h11
  ihave ⟨%hlx, HW⟩ := gW_lsW (rd := preg d) (k := d - 1) hpr (by omega) $$ HW
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s) (rd := preg d) (k := d - 1)
    (by omega) (by omega) hc h11 (by rw [r12]; have := sext_pred (L := d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this) hpr (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rw [exec_loadStack (preg_lt d) _ (by unfold SmallS; omega)]
  rcarry hcl
  have q8 : y1 8 = BitVec.ofNat 64 d := r8
  have q9 : y1 9 = e.j := r9
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hTL0 : TL e.i s := hTL
  have hkp : d < s.pkind.length := by have := hTL0.1; have := hTL0.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %b0, %w0', %⟨hppa, hpb⟩, Hppk, Hk, Hppa, Hw0, Hpb, HVcl⟩ :=
    jVirt_setp e.j d P_REG 0 hkp (by decide) (by decide) $$ HV
  have hj := e.hj
  rw [← r9] at hj ⊢
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rfacts; done)
  sl_step Hc with Hppa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with Hpb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with Hw0
  all_goals try (rfacts; rw [shl3']; done)
  all_goals try (rfacts; rw [shl3']; bv_omega)
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  rw [q8, slt_sext_ofNat (by omega) hpb]
  unfold P_REG
  sl_cases hb2
  · have hge : ¬ d < s.pb := by simp at hb2; omega
    ihave HV := HVcl $$ %s.pb %hpb Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (y1 9) (d - 1) d (by omega) (by omega) $$ HT
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Hw
    all_goals try (rw [r8, shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨%w4, Hw4, Hcl⟩ := Hcl $$ Hw
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Hw4
    all_goals try (rw [r8, shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
    sl_regs z3 hz3
    rcarry hz3
    iapply K $$ %z3 %⟨by rret, trivial⟩
    ihave HT := Hcl $$ Hw4 Hps Hpq
    rw [q9]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    iapply gW_close
    unfold gR jCore dupSt
    simp only [if_neg hge, P_REG]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0
  · have hlt : d < s.pb := by simp at hb2; omega
    sl_step Hc with Hpb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    rw [r8, ex32]
    ihave HV := HVcl $$ %d %(by omega) Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (y1 9) (d - 1) d (by omega) (by omega) $$ HT
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Hw
    all_goals try (rw [r8, shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    ihave ⟨%w4, Hw4, Hcl⟩ := Hcl $$ Hw
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    sl_step Hc with Hw4
    all_goals try (rw [r8, shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    all_goals try (rw [r8, shl2])
    rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
    sl_regs z3 hz3
    rcarry hz3
    iapply K $$ %z3 %⟨by rret, trivial⟩
    ihave HT := Hcl $$ Hw4 Hps Hpq
    rw [q9]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    iapply gW_close
    unfold gR jCore dupSt
    simp only [if_pos hlt, P_REG]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0

omit G in
/-- `mod8_bv` for a 64-bit (`srai`) sign computation. -/
theorem mod8_bv64 {k : Nat} (hk : k < 2 ^ 20) :
    BitVec.signExtend 64
          (BitVec.extractLsb' 0 32
              (BitVec.signExtend 64
                  (BitVec.extractLsb' 0 32
                      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 ((BitVec.ofNat 64 k).sshiftRight 63) >>> 29#5)) +
                    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)) &&&
                7#64) -
            BitVec.extractLsb' 0 32
              (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 ((BitVec.ofNat 64 k).sshiftRight 63) >>> 29#5))) <<<
        2#6 = BitVec.ofNat 64 (4 * (k % 8)) := by
  have e1 : BitVec.ofNat 64 (4 * (k % 8)) = (BitVec.ofNat 64 k &&& 7#64) <<< 2#6 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hx : BitVec.ofNat 64 k < 1048576#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e1]
  generalize BitVec.ofNat 64 k = x at hx ⊢
  bv_decide

/-- Registers `gen_dup2`'s loop body may change. -/
def dupL : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- One iteration of `gen_dup2`'s loop (`+0x40` to the `bne` at `+0xc4`): copy slot `b - 2` to slot `b`. -/
theorem dup2_it {e : GEnv} {Φ : Byte → IP} {m : Nat} {z f : Nat → BitVec 64} {st : JS} {sp : Addr} {b : Nat}
    (hm : 52 ≤ m) (hm' : m < 2 ^ 60) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = sp)
    (hsp : sp.toNat % 16 = 0) (r20 : z 20 = e.j) (r9 : z 9 = 0x4001a950#64) (r8 : z 8 = BitVec.ofNat 64 b)
    (r21 : z 21 = BitVec.ofNat 64 b) (r18 : z 18 = 1#64) (hb2 : 2 ≤ b) (hds : b < st.stype.length)
    (hd : e.i.fc.nlocals + b < 2 ^ 20) (hl : st.buf.length + 14 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e m sp st -∗
      (∀ z', ⌜Clobbers z z' dupL ∧ z' 8 = BitVec.ofNat 64 (b + 1) ∧ z' 21 = BitVec.ofNat 64 (b + 1) ∧
          (dupSt e.i (b - 2) b st).buf.length ≤ st.buf.length + 11⌝ -∗
        gW e m sp (dupSt e.i (b - 2) b st) -∗ WP (AExpr.run ⟨&gen_dup2+0xc4#64, z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_dup2+0x40#64, z, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 (b % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * (b % 8))) rfl $$ HPT
  rinit z
  have hpmr := e.hpm
  sl_steps Hc
  all_goals try bv_omega
  sl_regs zA hzA
  rcarry hzA
  rw [mod8_bv64 (by omega)] at r15
  sl_step Hc with Hpt
  all_goals try (rw [r15]; bv_omega)
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  have hpr := preg_lt b
  rw [gPoolTbl_preg, sext_ofNat (by omega)] at r11
  rw [sext_addw (b := b - 2) _ (by bv_omega) (by omega)] at r12
  ihave ⟨%hlx, HW⟩ := gW_lsW (rd := preg b) (k := b - 2) hpr (by omega) $$ HW
  have hc : GC e z1 := ⟨by assumption, by assumption, by rfacts; exact hsp, by assumption⟩
  have hp := w_ldstack (e := e) (Φ := Φ) (n := m) (y := z1) (f := f) (s := st) (rd := preg b) (k := b - 2)
    hm hm' hc r11 r12 hpr (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rw [exec_loadStack (preg_lt b) _ (by unfold SmallS; omega)]
  rcarry hcl
  have q20 : y1 20 = e.j := r20
  have q18 : y1 18 = 1#64 := r18
  have q21 : y1 21 = BitVec.ofNat 64 b := r21
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hTL0 : TL e.i st := hTL
  have hkp : b < st.pkind.length := by have := hTL0.1; have := hTL0.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %b0, %w0', %⟨hppa, hpb⟩, Hppk, Hk, Hppa, Hw0, Hpb, HVcl⟩ :=
    jVirt_setp e.j b P_REG 0 hkp (by decide) (by decide) $$ HV
  have hj := e.hj
  rw [← r20] at hj ⊢
  sl_step Hc with Hppk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rfacts; done)
  sl_step Hc with Hppa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with Hpb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hw0
  all_goals try (rfacts; rw [shl3']; done)
  all_goals try (rfacts; rw [shl3']; bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  rw [q18, show BitVec.extractLsb' 0 8 (1#64) = 1#8 from rfl]
  rw [ex32, sext_ofNat (by omega)] at r22
  rw [q21, ex32, sext_ofNat (by omega), slt_sext_ofNat (by omega) hpb]
  unfold P_REG
  sl_cases hb2
  · have hge : ¬ b < st.pb := by simp at hb2; omega
    ihave HV := HVcl $$ %st.pb %hpb Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (y1 20) (b - 2) b (by omega) (by omega) $$ HT
    sl_step Hc with Hps
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
    sl_step Hc with Hpq
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc with Hw
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    ihave ⟨%w4, Hw4, Hcl⟩ := Hcl $$ Hw
    sl_step Hc with Hw4
    all_goals try (rw [r13, shl2])
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
    ihave HT := Hcl $$ Hw4 Hps Hpq
    sl_regs z3 hz3
    rcarry hz3
    rw [sext_addw (b := b + 1) _ (by bv_omega) (by omega)] at r21
    rw [show BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) by bv_omega] at r8
    have hcz : Clobbers z z3 dupL := by
      apply clob_close hclT
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, _root_.and_true]
      and_intros
      all_goals first
        | exact fun hn => absurd (by decide) hn
        | (intro _; rfacts; done)
        | (intro _; rfacts; bv_omega)
    iapply K $$ %z3 %⟨hcz, r8, r21, by unfold dupSt; simp only [List.length_append]; omega⟩
    rw [q20]
    iapply gW_close
    unfold gR jCore dupSt
    simp only [if_neg hge, P_REG]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0
  · have hlt : b < st.pb := by simp at hb2; omega
    sl_step Hc with Hpb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    rw [r22, ex32]
    ihave HV := HVcl $$ %b %(by omega) Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (y1 20) (b - 2) b (by omega) (by omega) $$ HT
    sl_step Hc with Hps
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
    sl_step Hc with Hpq
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc with Hw
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    ihave ⟨%w4, Hw4, Hcl⟩ := Hcl $$ Hw
    sl_step Hc with Hw4
    all_goals try (rw [r13, shl2])
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
    ihave HT := Hcl $$ Hw4 Hps Hpq
    sl_regs z3 hz3
    rcarry hz3
    rw [sext_addw (b := b + 1) _ (by bv_omega) (by omega)] at r21
    rw [show BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) by bv_omega] at r8
    have hcz : Clobbers z z3 dupL := by
      apply clob_close hclT
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, _root_.and_true]
      and_intros
      all_goals first
        | exact fun hn => absurd (by decide) hn
        | (intro _; rfacts; done)
        | (intro _; rfacts; bv_omega)
    iapply K $$ %z3 %⟨hcz, r8, r21, by unfold dupSt; simp only [List.length_append]; omega⟩
    rw [q20]
    iapply gW_close
    unfold gR jCore dupSt
    simp only [if_pos hlt, P_REG]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0

set_option maxHeartbeats 16000000 in
theorem w_dup2 {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 60 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 2 ≤ d)
    (hds : d + 1 < s.stype.length) (hd : e.i.fc.nlocals + d + 1 < 2 ^ 20) (hl : s.buf.length + 25 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_dup2#64 y f s (genDup2 (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  unfold genDup2
  rw [exec_bind, show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega,
    show (d : Int) - 1 = ((d + 1 - 2 : Nat) : Int) by omega, show (d : Int) + 1 = ((d + 1 : Nat) : Int) by omega,
    exec_dupStep (by omega), exec_dupStep (by omega)]
  have hs2 : (dupSt e.i (d - 2) d s).stype.length = s.stype.length := by unfold dupSt; simp
  ihave ⟨Hf, HW⟩ := (gW_push 8 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  have hpmr := e.hpm
  have h10 := hc.r10
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_regs zA hzA
  rcarry hzA
  rw [sext_ext_ofNat (by omega)] at r21
  rw [sext_addw (b := d + 2) _ (by bv_omega) (by omega)] at r19
  have hp := dup2_it (e := e) (Φ := Φ) (m := n - 8) (z := zA) (f := f) (st := s)
    (sp := y 2 + 18446744073709551552#64) (b := d) (by omega) (by omega) (by assumption) (by assumption) r2
    (by bv_omega) r20 r9 r8 r21 r18 (by omega) (by omega) (by omega) (by omega)
  unfold gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %zB %⟨hcl, a8, a21, hlb⟩ HW
  rcarry hcl
  sl_step Hc
  rw [if_pos (by rw [a21, r19]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  have hp := dup2_it (e := e) (Φ := Φ) (m := n - 8) (z := zB) (f := f) (st := dupSt e.i (d - 2) d s)
    (sp := y 2 + 18446744073709551552#64) (b := d + 1) (by omega) (by omega) (by assumption) (by assumption)
    (by first | assumption | (rfacts; bv_omega)) (by bv_omega) (by assumption) (by assumption) a8 a21
    (by assumption) (by omega) (by rw [hs2]; omega) (by omega) (by omega)
  unfold gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %zC %⟨hcl, b8, b21, -⟩ HW
  rcarry hcl
  sl_step Hc
  rw [if_neg (by rw [b21, r19]; simp)]
  sl_steps Hc
  all_goals try bv_omega
  sl_regs zD hzD
  rcarry hzD
  sl_step Hc
  rw [r1]
  iapply K $$ %zD %⟨by rret, trivial⟩
  iapply (gW_push 8 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
  · iapply slots8_close (a := y 2 - 64#64); iframe F0 F1 F2 F3 F4 F5 F6 F7
  iapply gW_congr (by bv_omega) rfl $$ HW

set_option maxHeartbeats 8000000 in
theorem w_setGlobal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {g d : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 g)
    (h12 : y 12 = BitVec.ofNat 64 d) (hg : g < 65536) (hd1 : 1 ≤ d) (hds : d ≤ s.stype.length)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 18 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_global#64 y f s (genSetGlobal g (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  unfold genSetGlobal
  rw [exec_bind, show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  ihave ⟨%hlx, HW⟩ := gW_lsW (rd := T0) (k := d - 1) (by decide) (by omega) $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h12' : z 12 = BitVec.ofNat 64 (d - 1) := by
    rw [h12, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := T0) (k := d - 1)
    (by omega) (by omega) hc h11 h12' (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z2 hz2
  rcarry hz2
  have h13 : z2 13 = BitVec.ofInt 64 ((g : Int) * 8) := by
    rw [r13, ls_e2 (by omega), show ((g : Int) * 8) = ((8 * g : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z2 callerSaved := by rret
  have hl1 : (exec (loadStack T0 ((d - 1 : Nat) : Int)) e.i s).2.buf.length + 7 < 2 ^ 28 := by
    rw [exec_loadStack (by decide) _ (by unfold SmallS; omega)]
    simp only [List.length_append]; omega
  ihave HW := gW_congr (sp' := y 2 - 32#64) (by bv_omega) rfl $$ HW
  sl_step Hc
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_sdx (e := e) (Φ := Φ) (n := n) (f := f) (rd := T0) (base := S7) (by omega) hn' hc2 r11 r12 h13 (by decide) (by decide)
      (by omega) (by omega) hl1) $$ [] [HW F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) rfl $$ HW

end SafeJIT.Jit
