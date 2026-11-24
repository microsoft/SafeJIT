import SafeJIT.X86.Jit.XG.StubC
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.BridgeVsArithSx32a
import SafeJIT.X86.BridgeVsArithSx32b

/-! `gen_stub` (`src/x86_64/jit.c`), part 4: the `materialize` loop over the snapshot slots
(`0x40d0ac`–`0x40d0d7`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The snapshot fields `spb`, `spk`, `spa` of `xgW`. -/
theorem vsarith_xst_vopen {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XVInv e.i s⌝ ∗ ptsN (e.j + 400#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) ∗
      bytesAt (e.j + 404#64) rwPerm (s.spk.map (BitVec.ofNat 8)) ∗
      bytesAt (e.j + 408#64) rwPerm (wordsBytes s.spa) ∗
      (ptsN (e.j + 400#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) -∗
        bytesAt (e.j + 404#64) rwPerm (s.spk.map (BitVec.ofNat 8)) -∗
        bytesAt (e.j + 408#64) rwPerm (wordsBytes s.spa) -∗ xgW e n sp s) := by
  iintro HW
  ihave ⟨%ht, HV, Kv⟩ := xgW_virt $$ HW
  unfold xjVirt
  icases HV with ⟨%pk, %pa, %hv, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩
  isplitr; · ipureintro; exact hv
  iframe H7 H8 H9
  iintro H7 H8 H9
  iapply Kv $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa
  iexists pk, pa
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9
  ipureintro; exact hv

omit G in
theorem vsarith_xst_map_split (ks : List Nat) (i : Nat) (h : i < ks.length) :
    ks.map (BitVec.ofNat 8) = (ks.take i).map (BitVec.ofNat 8) ++ bytesOf 1 (BitVec.ofNat 8 ks[i]) ++
      (ks.drop (i + 1)).map (BitVec.ofNat 8) := by
  calc ks.map (BitVec.ofNat 8) = (ks.take i ++ ks[i] :: ks.drop (i + 1)).map (BitVec.ofNat 8) := by
        rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    _ = _ := by
        simp only [List.map_append, List.map_cons, bytesOf, List.append_assoc, List.cons_append,
          List.nil_append, List.singleton_append]
        congr 1; congr 1
        apply BitVec.eq_of_toNat_eq; simp

/-- Entry `i` of the `spk` bytes. -/
theorem vsarith_xst_spk_get {p : Addr} {ks : List Nat} (i : Nat) (h : i < ks.length) :
    bytesAt p rwPerm (ks.map (BitVec.ofNat 8)) ⊢
      bytesQ (p + BitVec.ofNat 64 i) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 ks[i])) ∗
      (bytesQ (p + BitVec.ofNat 64 i) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 ks[i])) -∗
        bytesAt p rwPerm (ks.map (BitVec.ofNat 8))) := by
  have hA : ((ks.take i).map (BitVec.ofNat 8)).length = i := by simp; omega
  rw [vsarith_xst_map_split ks i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA]
  iframe HB
  iintro HB
  iapply (bytesQ_append _ _ p).2
  iframe HC
  iapply (bytesQ_append _ _ p).2
  rw [hA]
  iframe

/-- Entry `i` of the `spa` words. -/
theorem vsarith_xst_spa_get {p : Addr} {ws : List (BitVec 64)} (i : Nat) (h : i < ws.length) :
    bytesAt p rwPerm (wordsBytes ws) ⊢ ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ws[i] ∗
      (ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ws[i] -∗ bytesAt p rwPerm (wordsBytes ws)) := by
  have hA : (wordsBytes (ws.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split ws i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA, ptsN_eq_bytes]
  iframe HB
  iintro HB
  iapply (bytesQ_append _ _ p).2
  iframe HC
  iapply (bytesQ_append _ _ p).2
  rw [hA]
  iframe

section
variable [SafeJIT.Holds materialize_spec.Stmt]

/-- The state after `i` materialized slots. -/
abbrev vsarith_xstS (i : Jit.JIn) (s0 : Jit.JS) (c : Nat) : Jit.JS :=
  { s0 with buf := s0.buf ++ vsarith_stubB i s0.spb s0.spk s0.spa s0.spb c }

set_option maxHeartbeats 16000000 in
/-- One iteration of the materialize loop, from `0x40d0ac`. -/
theorem vsarith_xst_miter {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s0 : Jit.JS}
    {sp : Addr} {i c : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d0ac#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s0.spb)
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 c)
    (hic : i < c) (hc4 : c ≤ Jit.NPOOL) (hsc : s0.spb + c < 2 ^ 27) (hl : s0.buf.length + 224 < 2 ^ 29) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) (vsarith_xstS e.i s0 i) -∗
      (∀ g, ⌜Cfg g ∧ (g .GPR)[4]! = sp - 40 ∧ (g .GPR)[12]! = BitVec.ofNat 64 (i + 1) ∧
          (∀ r ∈ calleeSaved, r ≠ 12 → (g .GPR)[r]! = (f .GPR)[r]!) ∧
          (if i + 1 = c then g .RIP = 0x40d0e0#64
           else g .RIP = 0x40d0ac#64 ∧ (g .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s0.spb)⌝ -∗
        xgW e (n - 5) (sp - 40) (vsarith_xstS e.i s0 (i + 1)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG0 : f .GPR = G0 at *
  ihave ⟨%hv, Hspb, Hspk, Hspa, Kv⟩ := vsarith_xst_vopen $$ HW
  obtain ⟨-, hspb, -, -, hkl, hal', -, hk4, -, hloc⟩ := hv
  dsimp only at hspb hkl hal' hk4 hloc
  have hal0 : s0.spa.length = Jit.NPOOL := hal'
  have hkl0 : s0.spk.length = Jit.NPOOL := hkl
  have hi4 : i < s0.spa.length := by rw [hal0]; omega
  have hi4' : i < s0.spk.length := by rw [hkl0]; omega
  have espb : (vsarith_xstS e.i s0 i).spb = s0.spb := rfl
  have espk : (vsarith_xstS e.i s0 i).spk = s0.spk := rfl
  have espa : (vsarith_xstS e.i s0 i).spa = s0.spa := rfl
  rw [espb, espk, espa]
  ihave ⟨Ha, Ka⟩ := vsarith_xst_spa_get (p := e.j + 408#64) i hi4 $$ Hspa
  rw [ptsN_eq_bytes 8 _ s0.spa[i]]
  have hi4n : i < 4 := by unfold Jit.NPOOL at hc4; omega
  have hs3 : BitVec.ofNat 64 i <<< 3#2 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hadr1 : G0[3]! + G0[12]! <<< 3#2 + 408#64 = e.j + 408#64 + BitVec.ofNat 64 (8 * i) := by
    rw [h3, h12, hs3, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * i)), ← BitVec.add_assoc]
  -- mov 0x198(%rbx,%r12,8),%rcx
  xstep Hc with Ha (v := s0.spa[i])
  all_goals try rw [hadr1]
  all_goals try pside
  ihave Hspa := Ka $$ Ha
  have g6 : gpr32 f 6 = BitVec.ofNat 32 s0.spb := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have g12 : gpr32 f 12 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  -- add %r12d,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  simp only [g6, g12] at hgpr
  clear g6 g12
  have hadr2 : G0[3]! + G0[12]! + 404#64 = e.j + 404#64 + BitVec.ofNat 64 i := by
    rw [h3, h12, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]
  ihave ⟨Hk, Kk⟩ := vsarith_xst_spk_get (p := e.j + 404#64) i hi4' $$ Hspk
  -- movzbl 0x194(%rbx,%r12,1),%edx
  xstep Hc with Hk (v := BitVec.ofNat 8 s0.spk[i])
  all_goals try rw [hadr2]
  all_goals try pside
  ihave Hspk := Kk $$ Hk
  -- add $1,%r12
  xstep Hc
  have c1 : (f .GPR)[1]! = s0.spa[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 s0.spk[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := hk4 _ (List.getElem_mem hi4'); simp; try omega
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 ((s0.spb + i : Nat) : Int) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have c3 : (f .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have c7 : (f .GPR)[7]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have c4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have ck : ∀ r ∈ calleeSaved, r ≠ 12 → (f .GPR)[r]! = G0[r]! := by
    intro r hi hr
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hr | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave HW := Kv $$ Hspb Hspk Hspa
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d0cc#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [c4])
  all_goals try (rw [c4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [c4]
  have hce : XGC e f &materialize#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact c7⟩
  have hsl := vsarith_stubB_len e.i s0.spb s0.spk s0.spa i s0.spb
  ihave HS := materialize_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f)
    (s := vsarith_xstS e.i s0 i) (k := ((s0.spb + i : Nat) : Int)) (kind := s0.spk[i]) (a := s0.spa[i])
    hce (by omega) (by xreg; exact c6) (by xreg; exact c2) (by xreg; exact c1) (by omega) (by omega)
    (hk4 _ (List.getElem_mem hi4'))
    (fun h => by
      have := hloc i (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi4']; exact h)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi4, e.hfc] at this; simpa using this)
    (by simp only [vsarith_xstS, List.length_append]; omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have hS : vsarith_xstS e.i s0 (i + 1) = { vsarith_xstS e.i s0 i with
      buf := (vsarith_xstS e.i s0 i).buf ++ vsarith_matB e.i ((s0.spb + i : Nat) : Int) s0.spk[i] s0.spa[i] } := by
    simp only [vsarith_xstS, vsarith_stubB_snoc, List.append_assoc, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi4, List.getElem?_eq_getElem hi4', Option.getD_some]
  rw [vsarith_jexec_mat, ← hS, show n - 6 + 1 = n - 5 by omega]
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have d3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact c3
  have d12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (i + 1) := by rw [hk2 12 (by decide)]; xreg; exact c12
  have d14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 c := by
    rw [hk2 14 (by decide)]; xreg; rw [ck 14 (by decide) (by decide)]; exact h14
  have dk : ∀ r ∈ calleeSaved, r ≠ 12 → (f2 .GPR)[r]! = G0[r]! := by
    intro r hr h; rw [hk2 r hr, ← ck r hr h, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have e14 : gpr32 f2 14 = BitVec.ofNat 32 c := by simp only [gpr32]; exact d14
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 (i + 1) := by
    simp only [gpr32, d12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hgpr hk2 hce h4d hrip hcfg
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  -- cmp %r12d,%r14d; jle 0x40d0e0
  xstep Hc
  xstep Hc
  simp only [e14, e12] at hrip
  have hr' : f .RIP = if i + 1 = c then 0x40d0e0#64 else 0x40d0d1#64 := by
    rw [hrip]; by_cases hR : i + 1 = c
    · rw [if_pos ((xaf_le (by omega) (by omega)).2 (by omega)), if_pos hR]
    · rw [if_neg (mt (xaf_le (by omega) (by omega)).1 (by omega)), if_neg hR]
  by_cases hR : i + 1 = c
  · rw [if_pos hR] at hr'
    iapply K $$ %f %⟨hcfg, by rw [hgpr]; exact h42, by rw [hgpr]; exact d12,
      fun r hr h => by rw [hgpr]; exact dk r hr h, by rw [if_pos hR]; exact hr'⟩ HW
  rw [if_neg hR] at hr'
  clear hrip
  have espb' : (vsarith_xstS e.i s0 (i + 1)).spb = s0.spb := rfl
  ihave ⟨-, Hspb, Hspk, Hspa, Kv⟩ := vsarith_xst_vopen $$ HW
  rw [espb', ptsN_eq_bytes 4 (e.j + 400#64)]
  -- mov 0x190(%rbx),%esi; jmp 0x40d0ac
  xstep Hc with Hspb (v := BitVec.ofNat 32 s0.spb)
  all_goals try rw [d3]
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 400#64), ← espb']
  ihave HW := Kv $$ Hspb Hspk Hspa
  have u4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have u12 : (f .GPR)[12]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact d12
  have u6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s0.spb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp
  have uk : ∀ r ∈ calleeSaved, r ≠ 12 → (f .GPR)[r]! = G0[r]! := by
    intro r hr h; rw [← dk r hr h, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  iapply K $$ %f %⟨hcfg, by rw [hgpr]; exact u4, by rw [hgpr]; exact u12,
    fun r hr h => by rw [hgpr]; exact uk r hr h, by rw [if_neg hR]; exact ⟨hrip, by rw [hgpr]; exact u6⟩⟩ HW


/-- The materialize loop from slot `i` to its exit `0x40d0e0`. -/
theorem vsarith_xst_mloop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {s0 : Jit.JS} {sp : Addr} {c : Nat}
    (hn : 50 ≤ n) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (hc4 : c ≤ Jit.NPOOL)
    (hsc : s0.spb + c < 2 ^ 27) (hl : s0.buf.length + 224 < 2 ^ 29) :
    ∀ (m i : Nat) (f : Regs), i + m + 1 = c → Cfg f → f .RIP = 0x40d0ac#64 → (f .GPR)[4]! = sp - 40 →
    (f .GPR)[3]! = e.j → (f .GPR)[12]! = BitVec.ofNat 64 i →
    (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s0.spb → (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 c →
    ⊢ codeAt 0x40d010#64 xstCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) (vsarith_xstS e.i s0 i) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = 0x40d0e0#64 ∧ (g .GPR)[4]! = sp - 40 ∧
          (∀ r ∈ calleeSaved, r ≠ 12 → (g .GPR)[r]! = (f .GPR)[r]!)⌝ -∗
        xgW e (n - 5) (sp - 40) (vsarith_xstS e.i s0 c) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro i f hi hcfg hrip h4 h3 h12 h6 h14
    iintro #Hc #HP HW K
    iapply (vsarith_xst_miter (i := i) (c := c) hn hcfg hrip h4 hal hs8 h3 h12 h6 h14 (by omega) hc4 hsc hl) $$
      Hc HP HW
    iintro %g %⟨c1, q4, -, e1, p1⟩ HW
    rw [if_pos (by omega)] at p1
    rw [show i + 1 = c by omega]
    iapply K $$ %g %⟨c1, p1, q4, e1⟩ HW
  | succ m ih =>
    intro i f hi hcfg hrip h4 h3 h12 h6 h14
    iintro #Hc #HP HW K
    iapply (vsarith_xst_miter (i := i) (c := c) hn hcfg hrip h4 hal hs8 h3 h12 h6 h14 (by omega) hc4 hsc hl) $$
      Hc HP HW
    iintro %g %⟨c1, q4, q12, e1, p1⟩ HW
    rw [if_neg (by omega)] at p1
    obtain ⟨p1, q6⟩ := p1
    have q3 : (g .GPR)[3]! = e.j := by rw [e1 3 (by decide) (by decide)]; exact h3
    have q14 : (g .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 c := by rw [e1 14 (by decide) (by decide)]; exact h14
    iapply (ih (i + 1) g (by omega) c1 p1 q4 q3 q12 q6 q14) $$ Hc HP HW
    iintro %g2 %⟨c2, p2, r4, e2⟩ HW
    iapply K $$ %g2 %⟨c2, p2, r4, fun r hr h => by rw [e2 r hr h, e1 r hr h]⟩ HW

end

end SafeJIT.X86.Sep
