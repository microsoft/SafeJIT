import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase
import SafeJIT.X86.Jit.XG.VsBase
import SafeJIT.X86.Jit.XG.GenConst
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `store_stack` (`src/x86_64/jit.c`): proof of `store_stack_spec`. With `virt`, `emit` of
`mov preg(k), rs` and slot `k` pending in its register (`setPending k P_REG 0`); else `emit` of
the frame store. Both paths join at `0x40d705` (`vsb_ss_join`): `stype[k] = t; ssrc[k] = -1`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `store_stack`, `0x40d680`–`0x40d756`. -/
def vsbSsCode : List Byte :=
  [0x41, 0x55, 0x41, 0x89, 0xf0, 0x41, 0x89, 0xcd, 0x41, 0x54, 0x4c, 0x63, 0xe2, 0x55, 0x4c, 0x89,
   0xe5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x80, 0xbf, 0x79, 0x01, 0x00, 0x00, 0x00,
   0x0f, 0x84, 0x8a, 0x00, 0x00, 0x00, 0x44, 0x89, 0xe2, 0x6a, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00,
   0x31, 0xf6, 0xc1, 0xfa, 0x1f, 0x45, 0x31, 0xc9, 0xc1, 0xea, 0x1e, 0x41, 0x8d, 0x04, 0x14, 0x83,
   0xe0, 0x03, 0x29, 0xd0, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x98, 0x8b, 0x04, 0x85, 0xd0, 0x9d,
   0x41, 0x00, 0x50, 0xe8, 0x48, 0xec, 0xff, 0xff, 0x48, 0x8b, 0x83, 0x80, 0x01, 0x00, 0x00, 0x42,
   0xc6, 0x04, 0x20, 0x01, 0x48, 0x8b, 0x83, 0x88, 0x01, 0x00, 0x00, 0x4a, 0xc7, 0x04, 0xe0, 0x00,
   0x00, 0x00, 0x00, 0x59, 0x5e, 0x44, 0x3b, 0xa3, 0x7c, 0x01, 0x00, 0x00, 0x7d, 0x07, 0x44, 0x89,
   0xa3, 0x7c, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x46, 0x88, 0x2c, 0x20,
   0x48, 0x8b, 0x83, 0x48, 0x01, 0x00, 0x00, 0x42, 0xc7, 0x04, 0xa0, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8b, 0x07, 0xba, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0xb9, 0x89, 0x00, 0x00, 0x00, 0x03, 0x68, 0x14, 0xc1, 0xe5, 0x03, 0x55, 0x6a, 0x03, 0xe8, 0xcd,
   0xeb, 0xff, 0xff, 0x58, 0x5a, 0xeb, 0xae]

theorem vsb_ss_jexec_v (rs k t : Nat) (i : Jit.JIn) (s : Jit.JS) (hv : s.virt = true) :
    Jit.jexec (Jit.storeStack rs k t) i s =
      ((), { (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2 with
        pkind := (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.pkind.set k Jit.P_REG,
        parg := (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.parg.set k 0,
        pb := if k < (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.pb then k
          else (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.pb,
        stype := (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.stype.set k t,
        ssrc := (Jit.jexec (Jit.emit 0 1 0x89 rs false (Jit.preg k) 0) i s).2.ssrc.set k (-1) }) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  unfold Jit.storeStack
  rw [Jit.jexec_bind, Jit.jexec_get]
  simp only [hv, ↓reduceIte, Jit.setPending, Jit.MOV, Jit.jexec_bind, hm, Int.toNat_natCast, Int.ofNat_lt]
  all_goals rfl

theorem vsb_ss_jexec_f (rs k t : Nat) (i : Jit.JIn) (s : Jit.JS) (hv : s.virt = false) :
    Jit.jexec (Jit.storeStack rs k t) i s =
      ((), { (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2 with
        stype := (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2.stype.set k t,
        ssrc := (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2.ssrc.set k (-1) }) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  unfold Jit.storeStack
  rw [Jit.jexec_bind, Jit.jexec_get]
  simp only [hv, Bool.false_eq_true, ↓reduceIte, Jit.STORE, Jit.stackOff, Jit.jexec_bind, hm,
    Int.toNat_natCast, Jit.jexec_read, Jit.jexec_pure]
  all_goals rfl

variable [G : EngineGS]

theorem vsbSsCode_code : textCode ⊢ codeAt 0x40d680#64 vsbSsCode := textCode_code (by decide +kernel)

theorem vsb_ss_inv {st lt : List Nat} {ss : List Int} {k t : Nat} (h : xjTyInv st ss lt) (ht : t < 256) :
    xjTyInv (st.set k t) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h5 x hx
    · exact ht
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · omega

set_option maxHeartbeats 16000000 in
/-- The join point `0x40d705` (`rbx = j`, `r12 = k`, `r13b = t`, the frame of 5 slots below `sp`):
`stype[k] = t; ssrc[k] = -1`, then the epilogue. -/
theorem vsb_ss_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k t : Nat} {w1 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d705#64) (g3 : (f .GPR)[3]! = e.j)
    (g12 : (f .GPR)[12]! = BitVec.ofNat 64 k) (g13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t)
    (g4 : (f .GPR)[4]! = sp - 40)
    (gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!)
    (hpm : pm.r = true) (hk : k < e.fi.fc.maxStack) (ht : t < 256) (hn : 5 ≤ n)
    (hsp : 8 * n ≤ sp.toNat) :
    ⊢ codeAt 0x40d680#64 vsbSsCode -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp { s with stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW P1 P2 P3 P4 P5 Hr Hk
  have hfc := e.hfc
  ihave ⟨%htl, HT, KT⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  try dsimp only at hinv htl ⊢
  have hinv' := vsb_ss_inv (k := k) hinv ht
  obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv
  have hks : k < s.stype.length := by rw [htl.1, hfc]; omega
  have hkq : k < s.ssrc.length := by rw [htl.2.1, hfc]; omega
  generalize hG : f .GPR = G at *
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [g3])
  all_goals try pside
  have a0 : (f .GPR)[0]! = ps := by xreg
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact g3
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact g12
  have a13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact g13
  have a4 : (f .GPR)[4]! = sp - 40 := by xreg; exact g4
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13
    have h0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), gk i hi h3 h5 h12 h13]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov %r13b,(%rax,%r12,1)
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a0, a12])
  all_goals try (rw [a13])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have b3 : (f .GPR)[3]! = e.j := by rw [hgpr, a3]
  have b12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr, a12]
  have b4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr, a4]
  have bk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13; rw [hgpr, ak i hi h3 h5 h12 h13]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x148(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [b3])
  all_goals try pside
  have c0 : (f .GPR)[0]! = pq := by xreg
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact b12
  have c4 : (f .GPR)[4]! = sp - 40 := by xreg; exact b4
  have ck : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13
    have h0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), bk i hi h3 h5 h12 h13]
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- movl $-1,(%rax,%r12,4)
  ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s.ssrc.map (BitVec.ofInt 32)) (k := k) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * k)) _]
  have hadr4 : pq + BitVec.ofNat 64 k <<< 2#2 = pq + BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  -- `xstep` is very slow here (it tries other bridge candidates): pick the lemma.
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Pq
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0_rex (x := 0x42#8) (b := 0x04#8) (s := 0xa0#8) (i := 4294967295#32))
    all_goals try (rw [c0, c12, hadr4])
    all_goals try xgside4
  iintro !> Pq %f %hpost
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Pq := ptsN_of_bytes $$ Pq
  rw [show (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (-1) by decide]
  ihave Mq := Mq $$ Pq
  have d4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr]; exact c4
  have dk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13; rw [hgpr]; exact ck i hi h3 h5 h12 h13
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- add $8,%rsp
  xstep Hc
  have e4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [d4]; bv_omega
  have ek : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact dk i hi h3 h5 h12 h13
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- pop %rbx
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P2 (v := Gr[3]!)
  all_goals try (rw [e4])
  all_goals try mside
  have f4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [e4]; bv_omega
  have fk : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h5 h12 h13
    by_cases h3 : i = 3
    · subst h3; xreg
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ek i hi h3 h5 h12 h13
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- pop %rbp
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P3 (v := Gr[5]!)
  all_goals try (rw [f4])
  all_goals try mside
  have g4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [f4]; bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h12 h13
    by_cases h5 : i = 5
    · subst h5; xreg
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact fk i hi h5 h12 h13
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  -- pop %r12
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [g4])
  all_goals try mside
  have h4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [g4]; bv_omega
  have hk' : ∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h13
    by_cases h12 : i = 12
    · subst h12; xreg
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h12 h13
  clear hgpr
  generalize hG8 : f .GPR = G8 at *
  -- pop %r13
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P5 (v := Gr[13]!)
  all_goals try (rw [h4])
  all_goals try mside
  have i4 : (f .GPR)[4]! = sp := by xreg; rw [h4]; bv_omega
  have ik : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h13 : i = 13
    · subst h13; xreg
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk' i hi h13
  clear hgpr
  generalize hG9 : f .GPR = G9 at *
  -- ret
  xstep Hc with Hr (v := ra)
  all_goals try (rw [i4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, i4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ik i hi]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s.stype.length ((s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t)) =
      mblock ps (s.stype.set k t).length ((s.stype.set k t).map (BitVec.ofNat 8)) := by
    simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s.ssrc.length) (xjI32 ((s.ssrc.map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 (-1)))) =
      mblock pq (4 * (s.ssrc.set k (-1)).length) (xjI32 ((s.ssrc.set k (-1)).map (BitVec.ofInt 32))) := by
    simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  ihave HW := KT $$ %(s.stype.set k t) %(s.ssrc.set k (-1)) %s.ltype [] [Pps Ppq Ppl Ms Mq Ml]
  · ipureintro; simp
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe
  iapply Hk $$ %f %hret [HW P1 P2 P3 P4 P5] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  isplitl [P1 P2 P3 P4 P5]
  · ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  iexact HW

end SafeJIT.X86.Sep
