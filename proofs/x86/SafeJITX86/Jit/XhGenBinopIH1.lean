/-
`gen_binop`, integer path, MUL/DIV/MOD: stack-pool steps (`push imm8`, `pop r`, `add rsp, 0x20`)
of the arithmetic cases.
-/
import SafeJITX86.Jit.XhGenBinopI0
import SafeJITX86.Jit.XhGenBinopIH

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `push imm8` sites of MUL, DIV, MOD and the shared `mov rax, rdx` with the pushed value. -/
def xgbi11PS : List (BitVec 64 × BitVec 64) :=
  [(0x40dd73, 0), (0x40dd81, 1), (0x40ddc8, 0), (0x40ddd4, 0xb), (0x40de36, 0), (0x40de38, 1),
   (0x40de3f, 0), (0x40de4a, 2), (0x40de71, 0), (0x40de7b, 0xb), (0x40deef, 0), (0x40deff, 0),
   (0x40df18, 0), (0x40df28, 1), (0x40df6e, 0), (0x40df7b, 0), (0x40df99, 0), (0x40dfa4, 1),
   (0x40e086, 0), (0x40e088, 1), (0x40e08f, 0), (0x40e09a, 2), (0x40e0e5, 0), (0x40e0f5, 0),
   (0x40e106, 0), (0x40e10e, 0xb), (0x40e224, 0), (0x40e231, 2), (0x40e242, 0), (0x40e24d, 1),
   (0x40e292, 0), (0x40e2a2, 2), (0x40e2bd, 0), (0x40e2c5, 0xb), (0x40e2e6, 0), (0x40e2f5, 0xb)]

/-- The `pop r` sites (address, register, instruction length). -/
def xgbi11PP : List (BitVec 64 × Nat × Nat) :=
  [(0x40dd9b, 7, 1), (0x40dd9c, 8, 2), (0x40dde6, 1, 1), (0x40ddeb, 6, 1), (0x40de9b, 0, 1),
   (0x40de9c, 2, 1), (0x40df10, 11, 2), (0x40df12, 5, 1), (0x40df40, 9, 2), (0x40df42, 10, 2),
   (0x40e306, 14, 2), (0x40e308, 15, 2)]

/-- The `add rsp, 0x20` sites. -/
def xgbi11PA : List (BitVec 64) :=
  [0x40de60, 0x40dfc3, 0x40e0b7, 0x40e12b, 0x40e19e, 0x40e267, 0x40e2dd]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- `push imm8`. -/
theorem xgbi11_push {f : Regs} {sp j : Addr} {l : List (BitVec 64)} {a v : BitVec 64}
    (ha : (a, v) ∈ xgbi11PS) (hR : xgboR sp j l.length f) (hrip : f .RIP = a) (hl : l.length < 47) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp l -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 2#64 ∧
          f' .GPR = (f .GPR).set! 4 (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)))⌝ -∗
        xgboPool sp (v :: l) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push hl $$ Hp
  have e : sp - (56 : Addr) - BitVec.ofNat 64 (8 * (l.length + 1)) = G0[4]! - 8 := by
    rw [h4]; apply BitVec.eq_of_toNat_eq; simp; bv_omega
  rw [e]
  simp only [xgbi11PS, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> (
  xstep Hc with Hw writes (bytesOf 8 v)
  all_goals (try subst hv)
  all_goals try mside
  ihave Hp := Kp $$ Hw
  iapply K $$ %f %⟨hcfg, by rw [hrip]; rfl, by rw [hgpr]⟩ Hp)

/-- The `push 0; …; push rm; …; call emit` blocks (start, call site, `rm`, `w`, `opc`, `reg`,
whether the block ends with `mov ebp, eax`). -/
def xgbi11EB : List (BitVec 64 × BitVec 64 × Nat × Nat × Nat × Nat × Bool) :=
  [(0x40e224, 0x40e23d, 2, 1, 0x89, 0, false), (0x40e242, 0x40e25b, 1, 0, 0xfaf, 2, false),
   (0x40e292, 0x40e2ab, 2, 0, 0x85, 2, false), (0x40e2bd, 0x40e2d8, 0xb, 1, 0x89, 0, true),
   (0x40e2e1, 0x40e2fa, 0xb, 0, 9, 1, false),
   (0x40dd73, 0x40dd8f, 1, 1, 0x85, 1, false), (0x40ddc8, 0x40dde1, 0xb, 1, 0x89, 0, false),
   (0x40de3f, 0x40de5b, 2, 1, 0x85, 2, false), (0x40de71, 0x40de8f, 0xb, 1, 0x85, 0xb, true),
   (0x40deef, 0x40df0b, 0, 1, 0x89, 2, false)]

set_option hygiene false in
/-- A register fact from `hG`. -/
macro "xgbi11_rg" : tactic => `(tactic| (rw [hG]; (try simp (disch := decide) only [vector_set!_getElem!_ne,
  vector_set!_getElem!_self, BitVec.xor_self, h3, h4]); (try simp); (try decide)))

set_option hygiene false in
/-- A `push imm8` of an emit block. -/
macro "xgbi11_ps" : tactic => `(tactic| (
  iapply (xgbi11_push ?ha ?hR ?hrip ?hl) $$ Hc Hp
  case hrip => exact hrip
  case ha => (simp only [xgbi11PS]; repeat (first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_))
  case hR => exact ⟨hcfg, by xgbi11_rg; (try (apply BitVec.eq_of_toNat_eq; simp; bv_omega)), by xgbi11_rg⟩
  case hl => ((try simp); omega)
  iintro %f %⟨hcfg, hrip, hgpr⟩ Hp
  simp only [BitVec.reduceAdd] at hrip
  (try rw [hG] at hgpr); clear hG; have hG := hgpr; clear hgpr))

set_option hygiene false in
/-- A data-free instruction. -/
macro "xgbi11_xs" : tactic => `(tactic| (
  xstep Hc
  (try clear hzf hsf hpf hcf hof)
  (try simp only [gpr32] at hgpr)
  (try rw [hG] at hgpr); clear hG; have hG := hgpr; clear hgpr))

set_option hygiene false in
/-- One instruction of an emit block. -/
macro "xgbi11_st" : tactic => `(tactic| first | xgbi11_ps | xgbi11_xs)

section q
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xgbi11_fp {sp j p pmp : Addr} {dq : DFrac} {os : OS} {l : List (BitVec 64)} {s : Jit.JS} :
    xgboF sp j p pmp dq os l s ⊢ xgboPool sp l ∗ (∀ l', xgboPool sp l' -∗ xgboF sp j p pmp dq os l' s) := by
  unfold xgboF
  iintro ⟨Hp, Pj, Hos, HS⟩
  iframe Hp
  iintro %l' Hp
  iframe

end q

section q
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- An emit block: two pushes, the argument registers and `call emit`. -/
theorem xgbi11_eb {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {l : List (BitVec 64)} {a c : BitVec 64} {rm w opc reg : Nat} {mb : Bool}
    (ha : (a, c, rm, w, opc, reg, mb) ∈ xgbi11EB) (hR : xgboR sp j l.length f) (hrip : f .RIP = a)
    (hn : l.length = 0 ∨ l.length = 2) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os l s -∗
      (∀ f', ⌜xgboR sp j (l.length + 2) f' ∧ f' .RIP = c + 5#64 ∧
          (∀ k ∈ calleeSaved, k ≠ 5 → (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (if mb then (f' .GPR)[5]!.setWidth 32 = (f .GPR)[0]!.setWidth 32 else (f' .GPR)[5]! = (f .GPR)[5]!)⌝ -∗
        xgboF sp j p pmp dq os (BitVec.ofNat 64 rm :: 0#64 :: l)
          { s with buf := s.buf ++ Jit.emitB 0 w opc reg false rm 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG0 : f .GPR = G0 at *
  have hG := hG0
  iintro #Hc #HR #HΦ HF K
  ihave ⟨Hp, Kf⟩ := xgbi11_fp $$ HF
  simp only [xgbi11EB, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ | ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ |
    ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ | ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ |
    ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ | ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ |
    ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ | ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ |
    ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩ | ⟨rfl, rfl, hrm, hw, hopc, hreg, hmb⟩
  all_goals (
  repeat xgbi11_st
  ihave HF := Kf $$ Hp
  have hGc := hG
  subst hrm
  iapply (xgbo_ec (pfx := 0) (w := w) (opc := opc) (reg := reg) (rm := _) (mem := false) (disp := 0)
     (va := BitVec.ofNat 64 _) (vd := 0#64) (l := l) (s := s) (by simp [xgboES])
     ⟨hcfg, by xgbi11_rg; (try (apply BitVec.eq_of_toNat_eq; simp; bv_omega)), by xgbi11_rg⟩ hrip hn hal hsl
     (by xgbi11_rg) (by xgbi11_rg) (by subst hw; xgbi11_rg) (by subst hopc; xgbi11_rg) (by subst hreg; xgbi11_rg)
     (by xgbi11_rg) rfl rfl (by decide) (by subst hw; decide) (by subst hopc; decide)
     (by subst hreg; decide) (by decide) (by decide) (by decide) hl) $$ Hc HR HΦ HF
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ HF
  simp only [BitVec.reduceToNat]
  iapply K $$ %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, ?_, ?_⟩ HF
  · intro k hk h5
    rw [hk2 k hk, hGc]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> simp at h5
  · subst hmb
    simp only [Bool.false_eq_true, ↓reduceIte, if_true]
    rw [hk2 5 (by decide), hGc]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    (try simp))

end q

end SafeJIT.X86.Sep
