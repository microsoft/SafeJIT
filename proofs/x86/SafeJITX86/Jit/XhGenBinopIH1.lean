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
  [(0x40a873, 0), (0x40a881, 1), (0x40a8c8, 0), (0x40a8d4, 0xb), (0x40a936, 0), (0x40a938, 1),
   (0x40a93f, 0), (0x40a94a, 2), (0x40a971, 0), (0x40a97b, 0xb), (0x40a9ef, 0), (0x40a9ff, 0),
   (0x40aa18, 0), (0x40aa28, 1), (0x40aa6e, 0), (0x40aa7b, 0), (0x40aa99, 0), (0x40aaa4, 1),
   (0x40ab86, 0), (0x40ab88, 1), (0x40ab8f, 0), (0x40ab9a, 2), (0x40abe5, 0), (0x40abf5, 0),
   (0x40ac06, 0), (0x40ac0e, 0xb), (0x40ad24, 0), (0x40ad31, 2), (0x40ad42, 0), (0x40ad4d, 1),
   (0x40ad92, 0), (0x40ada2, 2), (0x40adbd, 0), (0x40adc5, 0xb), (0x40ade6, 0), (0x40adf5, 0xb)]

/-- The `pop r` sites (address, register, instruction length). -/
def xgbi11PP : List (BitVec 64 × Nat × Nat) :=
  [(0x40a89b, 7, 1), (0x40a89c, 8, 2), (0x40a8e6, 1, 1), (0x40a8eb, 6, 1), (0x40a99b, 0, 1),
   (0x40a99c, 2, 1), (0x40aa10, 11, 2), (0x40aa12, 5, 1), (0x40aa40, 9, 2), (0x40aa42, 10, 2),
   (0x40ae06, 14, 2), (0x40ae08, 15, 2)]

/-- The `add rsp, 0x20` sites. -/
def xgbi11PA : List (BitVec 64) :=
  [0x40a960, 0x40aac3, 0x40abb7, 0x40ac2b, 0x40ac9e, 0x40ad67, 0x40addd]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- `push imm8`. -/
theorem xgbi11_push {f : Regs} {sp j : Addr} {l : List (BitVec 64)} {a v : BitVec 64}
    (ha : (a, v) ∈ xgbi11PS) (hR : xgboR sp j l.length f) (hrip : f .RIP = a) (hl : l.length < 47) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp l -∗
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
  [(0x40ad24, 0x40ad3d, 2, 1, 0x89, 0, false), (0x40ad42, 0x40ad5b, 1, 0, 0xfaf, 2, false),
   (0x40ad92, 0x40adab, 2, 0, 0x85, 2, false), (0x40adbd, 0x40add8, 0xb, 1, 0x89, 0, true),
   (0x40ade1, 0x40adfa, 0xb, 0, 9, 1, false),
   (0x40a873, 0x40a88f, 1, 1, 0x85, 1, false), (0x40a8c8, 0x40a8e1, 0xb, 1, 0x89, 0, false),
   (0x40a93f, 0x40a95b, 2, 1, 0x85, 2, false), (0x40a971, 0x40a98f, 0xb, 1, 0x85, 0xb, true),
   (0x40a9ef, 0x40aa0b, 0, 1, 0x89, 2, false)]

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
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os l s -∗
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
