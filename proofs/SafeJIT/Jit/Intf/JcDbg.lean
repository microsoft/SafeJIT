import SafeJIT.Holds
import SafeJIT.Sep.Intf.Disasm
import SafeJIT.Sep.Intf.Natives
import SafeJIT.Sep.Intf.CompErr
import SafeJIT.Sep.Intf.Perror
import SafeJIT.Jit.Intf.StrategyBin
import SafeJIT.Jit.Intf.JcExit
import SafeJIT.Jit.Intf.JcEntry

/-! The interface of `SafeJIT.Jit.JcDbg`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`'s debugging output: `opt.trace_jit` and `opt.dump_jit` (`src/jit.c`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

theorem objAt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

theorem objAt_name {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ nameAt p := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, H, -, -⟩
  iexact H

/-- The world, opened at a live function: its `os` streams, allocator and body. -/
theorem rtWorld_fnOs {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ fnBody p fi ∗
      (osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iexists os
  iframe Hos HS He HA Hb
  iintro Hos HS He HA Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iapply rtWorld_open.2
  iexists os; iframe

/-- The feedback bytes of a live function, out of the world. -/
theorem rtWorld_fb {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ fb, ⌜fb.length = fi.fc.len⌝ ∗ bytesQ fi.fbP (.own 1) rwPerm fb ∗
      (bytesQ fi.fbP (.own 1) rwPerm fb -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hjp, Hjo, Hn, #Hcs⟩
  iexists fb
  isplitr; · ipureintro; exact hfb
  iframe Hfb
  iintro Hfb
  iapply Hcl $$ Hos HS He HA
  iexists fb, calls, loops, deopts, j, nb
  iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs

end

/-! The model facts the dump relies on. -/

theorem genFixups_len (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups fs) i s).2.buf.length = s.buf.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [genFixups_cons]
    split
    · rw [ih]
    · rw [ih, patchTo_len]

theorem strategy_le (i : JIn) (pc : Nat) : strategy i pc ≤ 5 := by
  unfold strategy
  simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE]
  repeat (first | omega | split)

/-- A `pc_map` entry that is set is the start of the code of a reachable instruction. -/
theorem compile_pcMap_le (i : JIn) {t : Nat} (ht : t < i.fc.len) {v : Int}
    (hv : (compile i).pcMap[t]? = some v) (h0 : 0 ≤ v) :
    v ≤ (compile i).buf.length ∧ 0 ≤ i.fc.depthAt t := by
  obtain ⟨bb, fl, hge⟩ := genFixups_eq (loopEnd i).fix i (loopEnd i)
  have hPM : (compile i).pcMap = (loopEnd i).pcMap := by rw [compile_eq, hge]
  have hB : (compile i).buf.length = (loopEnd i).buf.length := by rw [compile_eq, genFixups_len]
  rw [hPM] at hv
  obtain ⟨v', hv', -, hm⟩ := loopEnd_pcMap i ht
  rw [hv] at hv'; cases hv'
  obtain ⟨m, -, hd, hvm⟩ := hm h0
  refine ⟨?_, hd⟩
  rw [hB, hvm]
  exact_mod_cast (loopEnd_fixC i m).2.1.length_le

section
variable [G : EngineGS] [HG : HeapGS]

/-- The words `C` of the mapped code at `mem`, readable. -/
def codeRd (mem : Addr) (C : List W) : IP :=
  iprop(□ ∀ k, ⌜k < C.length⌝ → ptsN (mem + BitVec.ofNat 64 (4 * k)) .discard (Perm.ofProt 5#64) 4 (C.getD k 0))
instance {mem C} : Persistent (codeRd mem C) := by unfold codeRd; infer_instance

/-- `40007af0` (`+0x500`) to `+0x800`: the compiled function's `opt.trace_jit` line and
`opt.dump_jit` listing (`dump`), on the native stack `slots (S - 8 K) K` below the frame. -/
spec_theorem jc_dbg {x y f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo}
    {S fp jc mem pmA : Addr} {C : List W} {P : List Int} {nj K : Nat} {b12 b13 : BitVec 8} {g : BitVec 32}
    (hE : JcE x y S fp) (h22 : y 22 = jc) (hjc : jc.toNat % 8 = 0) (hS : S.toNat % 16 = 0)
    (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true) (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0)
    (hpm : pmA.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ objAt fp (.fn fi) -∗
      □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗ □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      □ ptsN jc .discard rwPerm 8 mem -∗ codeRd mem C -∗
      (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ ptsN (S + 32) (.own 1) rwPerm 8 fp -∗
      ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 32 + 316#64) (.own 1) rwPerm 4 g -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ y' f' fp', ⌜JcE x y' S fp' ∧ y' 22 = jc ∧ FAgS f f'⌝ -∗
        (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ ptsN (S + 32) (.own 1) rwPerm 8 fp -∗
        ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 32 + 316#64) (.own 1) rwPerm 4 g -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&jit_compile+0x800#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x500#64, y, f⟩) {{ Φ }}

/-- `40007de0` (`+0x7f0`) to `+0x800`: a failed compilation's `opt.trace_jit` line; `s6` is `NULL`. -/
spec_theorem jc_fail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S fp : Addr}
    {K : Nat} {b12 : BitVec 8} (hE : JcE x y S fp) (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat)
    (hK1 : 166 ≤ K) (hpr : pr.r = true) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ objAt fp (.fn fi) -∗ □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ y' f', ⌜JcE x y' S fp ∧ y' 22 = 0 ∧ FAgS f f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&jit_compile+0x800#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x7f0#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
