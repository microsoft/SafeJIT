import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcUnop

/-! The interface of `SafeJIT.Jit.JcUnopI`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem gb_facts (k : Nat) (i : JIn) (s : JS) (hnl : i.fc.nlocals ≤ 65535) :
    (exec (guardBool A0 (k : Int)) i s).2.stype.length = s.stype.length ∧
    (exec (guardBool A0 (k : Int)) i s).2.fix = s.fix ∧
    (exec (guardBool A0 (k : Int)) i s).2.buf.length ≤ s.buf.length + 3 ∧
    (exec (guardBool A0 (k : Int)) i s).2.pcMap = s.pcMap ∧
    (exec (guardBool A0 (k : Int)) i s).2.deoptExit = s.deoptExit ∧
    (exec (guardBool A0 (k : Int)) i s).2.epilogue = s.epilogue := by
  refine ⟨?_, ?_, (guardBool_grows A0 k).le i s hnl, ?_⟩
  · by_cases h : s.stype.getD k 0 = AT_BOOL
    · rw [exec_guardBool_triv (by simpa using h)]
    · rw [(guardBool_types h).1, List.length_set]
  all_goals by_cases h : s.stype.getD k 0 = AT_BOOL
  all_goals try (rw [exec_guardBool_triv (by simpa using h)]; try simp; done)
  all_goals rw [exec_guardBool' k i s h]; unfold refineRes deoptRes; split <;> simp
section
variable [G : EngineGS]

/-- A call of `guard_bool(j, A0, k)` (`guard_bool.constprop.0`) from the body. -/
spec_theorem w_gbool {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 k) (hk : k < s.stype.length)
    (hnl : i.fc.nlocals ≤ 65535)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardBool A0 (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_bool#64, y, f⟩) {{ Φ }}

omit G in
theorem ls_eq (k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20) :
    (exec (loadStack 10 (k : Int)) i s).2 = { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  rw [loadStack_exec, exec_LDX (by decide : 10 < 32) (by decide : S1 < 32) _ (by omega) (by omega)]; rfl
theorem fnRo_ptrs {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 32#64) .discard rwPerm 8 fi.codeP ∗ ptsN (fp + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold fnRo
  iintro ⟨-, -, -, -, H1, -, -, -, -, -, H2, -⟩
  iframe H1 H2
omit G in
theorem bv8 {a b : Nat} (ha : a < 8) (hb : b < 8) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl
/-- The unop case (`40006e68`): the strategy dispatch. -/
spec_theorem jc_unop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcA x y S fp fi.codeP pc op (k + 1)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h27o : 27 ≤ op) (h32 : op ≤ 32) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1440#64, y, f⟩) {{ Φ }}

end
