/-
`gen_binop`, `S_DOUBLE` compare branch: register invariants, the `call emit` wrapper and the
`MOVZX8` set-up.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopDS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers kept across the compare branch: `rbx`, `r12`–`r15`. -/
def xgbd7V (V : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = V[i]!

/-- The register arguments of `emit(j, pfx, w, opc, reg, mem, …)`. -/
def xgbd7E (f : Regs) (j : Addr) (pfx w opc reg : Nat) (mem : Bool) : Prop :=
  (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx ∧
  (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w ∧ (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc ∧
  (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg ∧ (f .GPR)[9]!.setWidth 8 = (if mem then 1#8 else 0#8)

set_option hygiene false in
/-- Re-establish `hV : xgbd7V V f` after a step not writing `rbx`, `r12`–`r15`. -/
macro "xgv" : tactic => `(tactic| (intro i hi; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; apply hV; simp)))

set_option hygiene false in
/-- Side goals of a push at `rsp - 8`, `rsp` given by `h4` on the base registers. -/
macro "xgp" : tactic => `(tactic| first | rw [h4] | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))

set_option hygiene false in
/-- A register fact from the last step. -/
macro "xgr" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
  vector_set!_getElem!_self, BitVec.xor_self]; (try rfl); (try bv_omega)))

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

section ec
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

/-- `call emit` keeping `xgbd7V`. -/
theorem xgbd7_ec {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {a : BitVec 64}
    {V : Vector (BitVec 64) 16} {va vd : BitVec 64} {l : List (BitVec 64)} {pfx w opc reg rm : Nat} {mem : Bool}
    (ha : a ∈ xgboES) (hR : xgboR sp j (l.length + 2) f) (hrip : f .RIP = a) (hn : l.length = 0 ∨ l.length = 2)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hV : xgbd7V V f) (hE : xgbd7E f j pfx w opc reg mem)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = 0#32)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os (va :: vd :: l) s -∗
      (∀ f', ⌜xgboR sp j (l.length + 2) f' ∧ f' .RIP = a + 5#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os (va :: vd :: l) { s with buf := s.buf ++ Jit.emitB pfx w opc reg mem rm 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h7, h6, h2, h1, h8, h9⟩ := hE
  iintro #Hc #HR #HΦ HF K
  iapply xgbo_ec (disp := 0) ha hR hrip hn hal hsl h7 h6 h2 h1 h8 h9 hva (by rw [hvd]; rfl) hpfx hw hopc hreg hrm
    (by omega) (by omega) hl $$ Hc HR HΦ HF
  iintro %f' %⟨hR', hrip', hk⟩ HF
  iapply K $$ %f' %⟨hR', hrip', fun i hi => by
    rw [hk i (by simp [calleeSaved] at hi ⊢; omega)]; exact hV i hi⟩ HF

end ec

set_option maxHeartbeats 8000000 in
/-- `0x40af33`: `push 0; xor edx; xor r9d; xor r8d; push 0; mov ecx, 0xfb6; xor esi; mov rdi, rbx`
up to `call emit` (`MOVZX8 RAX RAX`). -/
theorem xgbd7_mz {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40af33#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40af49#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0 0 0xfb6 0 false⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

/-- The class entries of the compare dispatch. -/
def xgbd7D (op : Nat) : BitVec 64 :=
  if op = 21 then 0x40aef0#64 else if op = 19 then 0x40b150#64 else if op = 20 then 0x40afa4#64
  else if op = 22 then 0x40b139#64 else 0x40aff0#64

set_option hygiene false in
/-- `gpr32 f 5 = x` for the current state. -/
macro "xg5" : tactic => `(tactic| (have hx5 : gpr32 f 5 = x := by simp only [gpr32]; rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h5))

set_option hygiene false in
/-- Resolve a conditional jump on `x` (the 32-bit `op`). -/
macro "xgif" : tactic => `(tactic| (split at hrip <;> (try (exfalso; bv_decide))))

set_option hygiene false in
/-- Close the dispatch at a class entry. -/
macro "xgdk" : tactic => `(tactic| (iapply K $$ %f %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3⟩, by rw [hrip]; (repeat' split) <;> (first | rfl | (exfalso; bv_decide)), fun i hi => by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)], by rw [hgpr, ← hx]; simp (disch := decide) only [vector_set!_getElem!_self]⟩))

set_option maxHeartbeats 8000000 in
/-- The dispatch `0x40a53d` to the class entries; `r15d = op & ~2`. -/
theorem xgbd7_dp {f : Regs} {sp j : Addr} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a53d#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (ho1 : 12 ≤ op) (ho2 : op ≤ 26) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = xgbd7D op ∧ (∀ i, i ≠ 15 → (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[15]! = (BitVec.ofNat 32 op &&& 0xfffffffd#32).setWidth 64⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  generalize hx : BitVec.ofNat 32 op = x at h5
  have e : ∀ c, c < 2 ^ 32 → (op = c) = (x = BitVec.ofNat 32 c) := by
    intro c hc; subst hx; apply propext; constructor
    · rintro rfl; rfl
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hD : xgbd7D op = (if x = 21#32 then 0x40aef0#64 else if x = 19#32 then 0x40b150#64
      else if x = 20#32 then 0x40afa4#64 else if x = 22#32 then 0x40b139#64 else 0x40aff0#64) := by
    simp only [xgbd7D, e 21 (by omega), e 19 (by omega), e 20 (by omega), e 22 (by omega)]
  rw [hD]
  clear hD e
  have hx1 : 12#32 ≤ x := by subst hx; simp [BitVec.le_def]; omega
  have hx2 : x ≤ 26#32 := by subst hx; simp [BitVec.le_def]; omega
  iintro #Hc K
  have hx5 : gpr32 f 5 = x := by simp only [gpr32]; rw [hG]; exact h5
  xstep Hc
  rw [hx5] at hzf hsf hof hcf
  xstep Hc
  xgif
  xstep Hc
  xgif
  xg5
  xstep Hc
  rw [hx5] at hzf hsf hof hcf
  xstep Hc
  xgif
  xg5
  xstep Hc
  rw [hx5] at hgpr
  have hx15 : gpr32 f 15 = x := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  xstep Hc
  rw [hx15] at hgpr
  xg5
  xstep Hc
  rw [hx5] at hzf hsf hof hcf
  xstep Hc
  split at hrip
  · xstep Hc
    split at hrip
    · xg5
      xstep Hc
      rw [hx5] at hzf hsf hof hcf
      xstep Hc
      split at hrip
      · xgdk
      · xgdk
    · xg5
      xstep Hc
      rw [hx5] at hzf hsf hof hcf
      xstep Hc
      split at hrip
      · xgdk
      · xg5
        xstep Hc
        rw [hx5] at hzf hsf hof hcf
        xstep Hc
        split at hrip
        · xgdk
        · xgdk
  · xgdk

end SafeJIT.X86.Sep
