import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjB

/-! # `xji_case` for the object instructions: the shared dispatch (`0x40ee1d`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

def xjoObjDCode : List Byte :=
  [0x48, 0x8b, 0x4c, 0x24, 0x60, 0x48, 0x8b, 0x51, 0x20, 0x42, 0x0f, 0xb6, 0x14, 0x2a, 0x83, 0xfa,
   0x2a, 0x0f, 0x84, 0x64, 0x1c, 0x00, 0x00, 0x44, 0x8d, 0x7d, 0xff, 0x8b, 0x41, 0x14, 0x49, 0x63,
   0xcf, 0x48, 0x89, 0x4c, 0x24, 0x10, 0x83, 0xfa, 0x2b, 0x0f, 0x84, 0x6b, 0x19, 0x00, 0x00]

theorem xjo10_d_code : textCode ⊢ codeAt 0x40ee1d#64 xjoObjDCode := textCode_code (by decide +kernel)

/-- The registers the dispatch keeps. -/
def xjo10Kept : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

omit G HG in
theorem xjo10_cmp_eq (a k : Nat) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 k == 0) = decide (a = k) := by
  by_cases h : a = k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
    have : BitVec.ofNat 32 a = BitVec.ofNat 32 k := by bv_omega
    have := congrArg BitVec.toNat this; simp at this; omega

omit G HG in
theorem xjo10_dec (d : Nat) (hd : 1 ≤ d) (hd2 : d < 2 ^ 20) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d + 18446744073709551615#64)) =
      BitVec.ofNat 64 (d - 1) := by
  have : (18446744073709551615#64) = - 1#64 := by decide
  rw [this, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 8000000 in
/-- The dispatch of `NEW_OBJECT` / `GET_PROP` / `SET_PROP` (`0x40ee1d`–`0x40ee4c`). -/
theorem xjo10_disp {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {S p : Addr} {fi : FnInfo}
    {pc op d : Nat} {w0 : BitVec 64}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ee1d#64) (h4 : (g .GPR)[4]! = S) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d) (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op)
    (ho1 : 42 ≤ op) (ho2 : op ≤ 44) (hd1 : op ≠ 42 → 1 ≤ d) (hd2 : d < 2 ^ 20) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 0x10#64) rwPerm (bytesOf 8 w0) -∗
      (∀ g' w, ⌜Cfg g' ∧ g' .RIP = (if op = 42 then 0x410a98#64 else if op = 43 then 0x4107b7#64 else 0x40ee4c#64) ∧
          (∀ i ∈ xjo10Kept, (g' .GPR)[i]! = (g .GPR)[i]!) ∧
          (op = 42 → (g' .GPR)[0]! = (g .GPR)[0]! ∧ w = w0) ∧
          (op ≠ 42 → (g' .GPR)[0]! = BitVec.ofNat 64 fi.fc.nlocals ∧
            (g' .GPR)[15]! = BitVec.ofNat 64 (d - 1) ∧ w = BitVec.ofNat 64 (d - 1))⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 0x10#64) rwPerm (bytesOf 8 w) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #Hfn Hp Hw K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  have hnl := hwf.2.2.1
  ihave #Hc := (rtCtx_text.trans xjo10_d_code) $$ HR
  ihave #Hcp := xjo10_codeP $$ Hfn
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave #Hb := xjo5_code_c (i := pc) hn $$ Hfn
  ihave #Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hb (v := fi.fc.code.getD pc 0)
  all_goals try rw [h13]
  all_goals try pside
  have hb : (fi.fc.code.getD pc 0).toNat = op := hop
  have hx : gpr32 f 2 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← hb]; apply BitVec.eq_of_toNat_eq; simp
  have e3 := hgpr
  xstep Hc
  xstep Hc
  rw [hx, xjo10_cmp_eq _ _ (by omega) (by decide)] at hrip
  have hk : ∀ i ∈ xjo10Kept, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [xjo10Kept, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  by_cases h42 : op = 42
  · subst h42
    simp only [decide_true, BitVec.ofBool_true, ↓reduceIte] at hrip
    iapply K $$ %f %w0 %⟨hcfg, by simpa using hrip, hk, fun _ => ⟨by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne], rfl⟩, fun h => absurd rfl h⟩ Hp Hw
  have hd1 := hd1 h42
  replace hrip : f .RIP = 0x40ee34#64 := by rw [hrip]; simp [h42]
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by rw [hk 5 (by decide), h5]
  have q1 : (f .GPR)[1]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q4 : (f .GPR)[4]! = S := by rw [hk 4 (by decide), h4]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← hb]; apply BitVec.eq_of_toNat_eq; simp
  generalize hF : f .GPR = F1 at *
  xstep Hc
  have r15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q5]
    exact xjo10_dec d hd1 hd2
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [q1]
  all_goals try pside
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.nlocals := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q5]
    rw [xjo10_dec d hd1 hd2]; apply BitVec.eq_of_toNat_eq; simp
  have e5 := hgpr
  xstep Hc
  rw [g15, cs_sext_ofNat (by omega)] at hgpr
  xstep Hc with Hw writes (bytesOf 8 (BitVec.ofNat 64 (d - 1)))
  all_goals try (rw [q4])
  all_goals try mside
  have h2 : gpr32 f 2 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q2]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [h2, xjo10_cmp_eq _ _ (by omega) (by decide)] at hrip
  have hk2 : ∀ i ∈ xjo10Kept, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk i hi
    simp only [xjo10Kept, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hr0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.nlocals := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hr15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q5]
    exact xjo10_dec d hd1 hd2
  iapply K $$ %f %(BitVec.ofNat 64 (d - 1)) %⟨hcfg, ?_, hk2, fun h => absurd h h42, fun _ => ⟨hr0, hr15, rfl⟩⟩ Hp Hw
  rw [hrip]
  by_cases h43 : op = 43
  · subst h43; simp
  · have : op = 44 := by omega
    subst this; simp
