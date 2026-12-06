/-
`emit_op.isra.0(c, op)` (at `0x401b00`, `src/compiler.c`) in the separation logic: a dispatch
on `op` computing its stack effect, tail-jumping to `emit_op_effect.isra.0`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_op.isra.0`, `0x401b00`–`0x401bda`. -/
def opCode : List Byte :=
  [0x83, 0xfe, 0x25, 0x77, 0x6b, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0xf1, 0x48, 0xba, 0xa2, 0x00,
   0x00, 0x00, 0x2e, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x85, 0xd0, 0x75, 0x32, 0x83, 0xfe,
   0x03, 0x74, 0x1d, 0xb9, 0x02, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x83, 0xfe, 0x02,
   0x75, 0x43, 0xe9, 0x49, 0xff, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xb9, 0x04, 0x00, 0x00, 0x00, 0xba, 0x02, 0x00, 0x00, 0x00, 0xe9, 0x31, 0xff, 0xff, 0xff, 0x90,
   0x48, 0xba, 0x51, 0x00, 0x00, 0x00, 0x02, 0x04, 0x00, 0x00, 0x31, 0xc9, 0x48, 0x85, 0xd0, 0x75,
   0x54, 0x8d, 0x46, 0xf8, 0x83, 0xf8, 0x12, 0x76, 0x67, 0xba, 0x01, 0x00, 0x00, 0x00, 0xeb, 0xc2,
   0x83, 0xfe, 0x2c, 0x77, 0x4b, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0xf1, 0x48, 0xba, 0x51, 0x00,
   0x00, 0x00, 0x02, 0x04, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x85, 0xd0, 0x75, 0x22, 0x48, 0xba,
   0x00, 0x00, 0x00, 0x00, 0x80, 0x10, 0x00, 0x00, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xd0,
   0x75, 0x2e, 0xba, 0x03, 0x00, 0x00, 0x00, 0x83, 0xfe, 0x28, 0x74, 0x86, 0xeb, 0xb3, 0x66, 0x90,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xd2, 0xe9, 0xc4, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0xeb, 0xa2, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xba, 0x02, 0x00, 0x00, 0x00, 0xe9, 0x58, 0xff, 0xff, 0xff]

variable [G : EngineGS]

theorem xop_ja {x k : Nat} (hx : x < 256) (hk : k < 256) :
    (BitVec.ofBool ((BitVec.ofNat 32 x).usubOverflow (BitVec.ofNat 32 k)) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 0#1) ↔ k < x := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  have : a < 256#32 := by rw [BitVec.lt_def]; simpa using hx
  have : b < 256#32 := by rw [BitVec.lt_def]; simpa using hk
  rw [show (b.toNat < a.toNat) ↔ b < a by rw [BitVec.lt_def]]
  bv_decide

theorem xop_je {x k : Nat} (hx : x < 256) (hk : k < 256) :
    BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

/-- The register invariant along `emit_op`: callee-saved registers and `esi = op`. -/
def XS (V : Vector (BitVec 64) 16) (Gr : Vector (BitVec 64) 16) (op : Nat) : Prop :=
  (∀ i ∈ [3, 4, 5, 7, 12, 13, 14, 15], V[i]! = Gr[i]!) ∧ V[6]!.setWidth 32 = BitVec.ofNat 32 op

theorem XS.set {V Gr : Vector (BitVec 64) 16} {op j : Nat} {v : BitVec 64} (h : XS V Gr op)
    (hj : j < 3) : XS (V.set! j v) Gr op := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [vector_set!_getElem!_ne _ _ _ _ (by simp at hi; omega)]; exact h.1 i hi
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]; exact h.2

set_option hygiene false in
/-- Re-establish `XS` after some steps that only write `rax`/`rcx`/`rdx`. -/
macro "xs_tac" : tactic =>
  `(tactic| (rw [hgpr]; (repeat (with_reducible apply XS.set)); all_goals first | decide | with_reducible exact hx))

set_option hygiene false in
/-- Compute a 32-bit register after some steps. -/
macro "g32_tac" : tactic =>
  `(tactic| (simp only [gpr32, hgpr]
             try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

theorem xop_bt1 : ∀ op, op < 38 →
    ((1#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 op)) &&& 63#8) &&& 0x2e000000a2#64)
      == 0) = !decide (cPushes op = 0) := by
  unfold cPushes; decide +kernel

theorem xop_bt2 : ∀ op, op < 45 →
    ((1#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 op)) &&& 63#8) &&& 0x40200000051#64)
      == 0) = !decide (cPops op = 0) := by
  unfold cPops; decide +kernel

theorem xop_bt3 : ∀ op, op < 45 →
    ((1#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 op)) &&& 63#8) &&& 0x108000000000#64)
      == 0) = !decide (op = 39 ∨ op = 44) := by
  decide +kernel

theorem xop_p61a : ∀ op, op < 38 → cPushes op = 0 → cPops op ≠ 0 →
    cPops op = if 8 ≤ op ∧ op ≤ 26 then 2 else 1 := by
  unfold cPops cPushes; decide +kernel

theorem xop_lea {op : Nat} (g : BitVec 64) (h : g.setWidth 32 = BitVec.ofNat 32 op) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g + 18446744073709551608#64))) =
      BitVec.ofNat 32 op - 8#32 := by
  generalize BitVec.ofNat 32 op = y at h ⊢
  subst h; bv_decide

theorem xop_jbe {op : Nat} (hop : op < 256) :
    (BitVec.ofBool ((BitVec.ofNat 32 op - 8#32).usubOverflow 18#32) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 op - 8#32 - 18#32 == 0) = 1#1) ↔ 8 ≤ op ∧ op ≤ 26 := by
  have h1 : (BitVec.ofNat 32 op).toNat = op := by simp; omega
  generalize BitVec.ofNat 32 op = a at h1 ⊢
  subst h1
  have : a < 256#32 := by rw [BitVec.lt_def]; simpa using hop
  rw [show 8 ≤ a.toNat ∧ a.toNat ≤ 26 ↔ 8#32 ≤ a ∧ a ≤ 26#32 by simp [BitVec.le_def]]
  bv_decide

theorem xop_p61b : ∀ op, op < 45 → cPops op ≠ 0 → ¬(op = 39 ∨ op = 44) → op ≠ 40 → cPushes op = 1 →
    cPops op = if 8 ≤ op ∧ op ≤ 26 then 2 else 1 := by
  unfold cPops cPushes; decide +kernel

theorem xop_ne0 (b : Bool) : BitVec.ofBool b = 0#1 ↔ ¬BitVec.ofBool b = 1#1 := by
  cases b <;> decide

theorem xop_p75 : ∀ op, op < 38 → cPushes op ≠ 0 → op ≠ 3 → op ≠ 2 → cPushes op = 1 := by
  unfold cPushes; decide +kernel

theorem op_code : textCode ⊢ codeAt 0x401b00#64 opCode := textCode_code (by decide +kernel)

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- The resources of `emit_op` (all but the code). -/
def xopR (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16)
    (pm : Perm) (fa : Addr) (fn : List Byte) (s : Addr) (e : Em) (op : Nat) : IP :=
  iprop(□ cCtx pm fa fn ∗ □ Φ 1 ∗ cpVarsF fa ∗ slots (Gr[4]! - 1864) 233 ∗ rtWorld ∗
    ptsN (Gr[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗ bytesQ Gr[4]! dq' pm' (qword ra) ∗
    retK E Φ Gr[4]! ra dq' pm' Gr (fun _ => iprop(
      ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ ∗ slots (Gr[4]! - 1864) 233 ∗ rtWorld ∗ cpVarsF fa ∗
      ptsN (Gr[7]! + 128#64) (.own 1) rwPerm 8 s ∗
      emAt s (e.emitOpEffect op (cPops op) (cPushes op)))))

/-- The tail jump target: `emit_op_effect(c, op, cPops op, cPushes op)`. -/
theorem xop_go {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401a80#64) (hpr' : pm'.r = true)
    (hk : ∀ i ∈ [3, 4, 5, 7, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (cPops op))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (cPushes op)) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hpu : cPushes op ≤ 4 := by unfold cPushes; split <;> (try split) <;> (try split) <;> omega
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (s := s) (e := e) (op := op) (pops := cPops op) (pushes := cPushes op) hcfg hrip hpr'
    (by rw [hk 4 (by decide)]; exact hal) (by rw [hk 4 (by decide)]; omega) h6 h2 h1 hop hpo hpu
  rw [hk 4 (by decide), hk 7 (by decide)] at M
  unfold xopR
  iintro ⟨#HC, #HΦ, HV, Hs, HW, Hfs, HE, Hra, K⟩
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := Gr[4]! - 1856) 1 232 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
  iintro %f' %hret ⟨%hle, Hs, HW, HV, Hfs, HE⟩ Hra
  ihave Hs := slots_cat 1 232 (by bv_omega) $$ Hs1 Hs
  have hret' := hret.mono (Gr := Gr) (fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    exact hk i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega))
  iapply K $$ %f' %hret' [Hs HW HV Hfs HE] Hra
  isplitr; · ipureintro; exact hle
  iframe

theorem xop_j32 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b32#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : gpr32 f 2 = BitVec.ofNat 32 (cPops op)) (h1 : gpr32 f 1 = BitVec.ofNat 32 (cPushes op)) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  have hx' : XS (f .GPR) Gr op := by xs_tac
  iapply xop_go hcfg hrip hpr' hx'.1 hal hsl hx'.2 (by g32_tac; exact h2) (by g32_tac; exact h1)
    hop hpo $$ H

theorem xop_jd0 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401bd0#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : cPops op = 2) (h1 : gpr32 f 1 = BitVec.ofNat 32 (cPushes op)) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  xstep Hc
  iapply xop_j32 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [h2]; rfl) (by g32_tac; exact h1)
    hop hpo $$ Hc H

theorem xop_j69 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b69#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : cPops op = 1) (h1 : gpr32 f 1 = BitVec.ofNat 32 (cPushes op)) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  xstep Hc
  iapply xop_j32 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [h2]; rfl) (by g32_tac; exact h1)
    hop hpo $$ Hc H

theorem xop_jb5 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401bb5#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : cPops op = 0) (h1 : gpr32 f 1 = BitVec.ofNat 32 (cPushes op)) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  xstep Hc
  have hx' : XS (f .GPR) Gr op := by xs_tac
  iapply xop_go hcfg hrip hpr' hx'.1 hal hsl hx'.2 (by g32_tac; rw [h2]; rfl) (by g32_tac; exact h1)
    hop hpo $$ H

theorem xop_jb0 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401bb0#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : cPops op = 0) (h1 : cPushes op = 1) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  iapply xop_jb5 hcfg hrip hpr' (by xs_tac) hal hsl h2 (by g32_tac; rw [h1]; rfl) hop hpo $$ Hc H

theorem xop_j40 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b40#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h2 : cPops op = 2) (h1 : cPushes op = 4) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  xstep Hc
  xstep Hc
  have hx' : XS (f .GPR) Gr op := by xs_tac
  iapply xop_go hcfg hrip hpr' hx'.1 hal hsl hx'.2 (by g32_tac; rw [h2]; rfl) (by g32_tac; rw [h1]; rfl)
    hop hpo $$ H

set_option maxHeartbeats 8000000 in
set_option maxHeartbeats 8000000 in
theorem xop_m61 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b61#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (h1 : gpr32 f 1 = BitVec.ofNat 32 (cPushes op)) (_hle : op ≤ 44)
    (hp : cPops op = if 8 ≤ op ∧ op ≤ 26 then 2 else 1) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  have h6 := hx.2
  xstep Hc
  have hx1 : XS (f .GPR) Gr op := by xs_tac
  have h0 : gpr32 f 0 = BitVec.ofNat 32 op - 8#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xop_lea _ h6
  xstep Hc
  simp only [h0] at hcf hzf
  xstep Hc
  by_cases hr : 8 ≤ op ∧ op ≤ 26
  · rw [if_pos ((xop_jbe hop).2 hr)] at hrip
    iapply xop_jd0 hcfg hrip hpr' (by xs_tac) hal hsl (by rw [hp, if_pos hr])
      (by g32_tac; exact h1) hop hpo $$ Hc H
  · rw [if_neg (fun h => hr ((xop_jbe hop).1 h))] at hrip
    iapply xop_j69 hcfg hrip hpr' (by xs_tac) hal hsl (by rw [hp, if_neg hr])
      (by g32_tac; exact h1) hop hpo $$ Hc H

set_option maxHeartbeats 8000000 in
theorem xop_m75 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b75#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
    (hle : op ≤ 44) (hpu : cPushes op = 1) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  xstep Hc
  have h6 : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
  xstep Hc
  simp only [h6] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  simp only [xop_bt2 op (by omega)] at hzf
  xstep Hc
  by_cases hc : cPops op = 0
  · rw [if_pos (by simp [hc])] at hrip
    iapply xop_jb0 hcfg hrip hpr' (by xs_tac) hal hsl hc hpu hop hpo $$ Hc H
  rw [if_neg (by simp [hc])] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  simp only [xop_bt3 op (by omega)] at hzf
  xstep Hc
  by_cases h39 : op = 39 ∨ op = 44
  · rw [if_pos (by simp [h39])] at hrip
    iapply xop_jd0 hcfg hrip hpr' (by xs_tac) hal hsl (by rcases h39 with h | h <;> rw [h] <;> decide)
      (by g32_tac; rw [hpu]; rfl) hop hpo $$ Hc H
  rw [if_neg (by simp [h39])] at hrip
  xstep Hc
  have h6' : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
  xstep Hc
  xstep Hc
  simp only [h6'] at hrip
  by_cases h40 : op = 40
  · rw [if_pos ((xop_je hop (by decide)).2 h40)] at hrip
    iapply xop_j32 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [h40]; decide)
      (by g32_tac; rw [hpu]; rfl) hop hpo $$ Hc H
  · rw [if_neg (fun h => h40 ((xop_je hop (by decide)).1 h))] at hrip
    xstep Hc
    iapply xop_m61 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [hpu]; rfl) hle
      (xop_p61b op (by omega) hc h39 h40 hpu) hop hpo $$ Hc H

set_option maxHeartbeats 400000 in
theorem xop_main {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401b00#64) (hpr' : pm'.r = true) (hx : XS (f .GPR) Gr op)
    (hal : Gr[4]!.toNat % 16 = 8) (hsl : 1872 ≤ Gr[4]!.toNat)
     (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ codeAt 0x401b00#64 opCode -∗ xopR E Φ ra dq' pm' Gr pm fa fn s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  have h6 : gpr32 f 6 = BitVec.ofNat 32 op := hx.2
  xstep Hc
  simp only [h6] at hrip hzf hcf
  xstep Hc
  by_cases h37 : 37 < op
  · rw [if_pos ((xop_ja hop (by decide)).2 h37)] at hrip
    have h6 : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
    xstep Hc
    simp only [h6] at hrip hzf hcf
    xstep Hc
    by_cases h44 : 44 < op
    · rw [if_pos ((xop_ja hop (by decide)).2 h44)] at hrip
      xstep Hc
      xstep Hc
      iapply xop_j69 hcfg hrip hpr' (by xs_tac) hal hsl (by unfold cPops; rw [if_pos h44])
        (by g32_tac; unfold cPushes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl)
        hop hpo $$ Hc H
    · rw [if_neg (fun h => h44 ((xop_ja hop (by decide)).1 h))] at hrip
      iapply xop_m75 hcfg hrip hpr' (by xs_tac) hal hsl (by omega)
        (by unfold cPushes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) hop hpo $$ Hc H
  · rw [if_neg (fun h => h37 ((xop_ja hop (by decide)).1 h))] at hrip
    xstep Hc
    have h6 : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
    xstep Hc
    simp only [h6] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    simp only [xop_bt1 op (by omega)] at hzf
    xstep Hc
    by_cases hc : cPushes op = 0
    · rw [if_pos (by simp [hc])] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      simp only [xop_bt2 op (by omega)] at hzf
      xstep Hc
      by_cases hc2 : cPops op = 0
      · rw [if_pos (by simp [hc2])] at hrip
        iapply xop_jb5 hcfg hrip hpr' (by xs_tac) hal hsl hc2 (by g32_tac; rw [hc]; rfl) hop hpo $$ Hc H
      · rw [if_neg (by simp [hc2])] at hrip
        iapply xop_m61 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [hc]; rfl) (by omega)
          (xop_p61a op (by omega) hc hc2) hop hpo $$ Hc H
    · rw [if_neg (by simp [hc])] at hrip
      have h6 : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
      xstep Hc
      xstep Hc
      simp only [h6] at hrip
      by_cases h3 : op = 3
      · rw [if_pos ((xop_je hop (by decide)).2 h3)] at hrip
        iapply xop_j40 hcfg hrip hpr' (by xs_tac) hal hsl (by rw [h3]; decide) (by rw [h3]; decide)
          hop hpo $$ Hc H
      · rw [if_neg (fun h => h3 ((xop_je hop (by decide)).1 h))] at hrip
        xstep Hc
        xstep Hc
        have h6 : gpr32 f 6 = BitVec.ofNat 32 op := (by xs_tac : XS (f .GPR) Gr op).2
        xstep Hc
        xstep Hc
        simp only [h6, xop_ne0, xop_je hop (by decide : 2 < 256)] at hrip
        by_cases h2 : op = 2
        · rw [if_neg (by simp [h2])] at hrip
          iapply xop_j32 hcfg hrip hpr' (by xs_tac) hal hsl (by g32_tac; rw [h2]; decide)
            (by g32_tac; rw [h2]; decide) hop hpo $$ Hc H
        · rw [if_pos h2] at hrip
          iapply xop_m75 hcfg hrip hpr' (by xs_tac) hal hsl (by omega) (xop_p75 op (by omega) hc h3 h2)
            hop hpo $$ Hc H

set_option maxHeartbeats 8000000 in
spec_holds emit_op_spec := by
  replace hrip : f .RIP = 0x401b00#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401b00#64 opCode := cCtx_rt.trans (rtCtx_text.trans op_code)
  iintro #HC #HΦ HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  iapply xop_main (Gr := f .GPR) (pm := pm) (fn := fn) hcfg hrip hpr' ⟨fun _ _ => rfl, h6⟩ hal hsl hop hpo $$ Hc
  unfold xopR; iframe
  isplit <;> imodintro <;> iassumption

end main

end SafeJIT.X86.Sep
