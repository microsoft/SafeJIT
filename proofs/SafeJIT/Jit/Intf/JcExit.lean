import SafeJIT.Holds
import SafeJIT.Jit.FixLoop
import SafeJIT.Jit.Intf.JcPro

/-! The interface of `SafeJIT.Jit.JcExit`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: from the main loop to the return (fixups, `mmap`, the `struct JitCode`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem genFixups_cons (a t : Nat) (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups ((a, t) :: fs)) i s).2 =
      (exec (genFixups fs) i (if s.pcMap.getD t (-1) < 0 then { s with failed := true }
        else (exec (patchTo a (s.pcMap.getD t (-1)).toNat) i s).2)).2 := by
  simp only [genFixups, exec_bind, exec_get]
  by_cases h : s.pcMap.getD t (-1) < 0
  · simp only [h, if_true, fail, exec_bind, exec_modify]
  · simp only [h, if_false, exec_bind]
theorem slt_ofInt0 {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 64 v).slt 0#64 = true ↔ v < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  simp
/-- What the fixups loop needs to know about the state after the main loop. -/
theorem loopEnd_exit {i : JIn} (hw : i.fc.CodeWF) :
    (∀ v ∈ (loopEnd i).pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) ∧ (loopEnd i).pcMap.length < 2 ^ 28 ∧
      (loopEnd i).buf.length < 2 ^ 28 ∧
      ∀ e ∈ (loopEnd i).fix, e.2 < (loopEnd i).pcMap.length ∧ e.1 < (loopEnd i).buf.length := by
  have hl : (loopEnd i).pcMap.length = i.fc.len := by rw [loopEnd_eq]; exact (traj_pcMapOK i _).1
  have h65 := hw.2.1
  refine ⟨fun v hv => ?_, by omega, ?_, fun e he => ⟨hl ▸ loopEnd_fixLt hw e he, ?_⟩⟩
  · obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hv
    obtain ⟨v', hv', hm1, hm2⟩ := loopEnd_pcMap i (t := t) (by omega)
    rw [List.getElem?_eq_getElem ht, hvt] at hv'
    cases hv'
    by_cases h0 : 0 ≤ v
    · obtain ⟨m, -, -, rfl⟩ := hm2 h0
      have := (traj_bounds hw m).1; omega
    · omega
  · rw [loopEnd_eq]; have := (traj_bounds hw i.fc.len).1; omega
  · exact (loopEnd_fixC i 0).2.2.1 e he
macro "jce" h:ident : tactic => `(tactic| (repeat (first | exact $h | refine JcE.upd ?_ _ (by decide))))
section
variable [G : EngineGS]

theorem code_rd (ws : List W) (rest : List Byte) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws ++ rest)) := by
  have hl : i < ws.length := by
    rcases Nat.lt_or_ge i ws.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hi
  have e : ws[i] = w := by simpa [List.getElem?_eq_getElem hl] using hi
  iintro H
  ihave ⟨Hw, K⟩ := code_upd ws rest b i hl $$ H
  rw [e]; iframe Hw
  iintro Hw
  ihave H := K $$ %w Hw
  rw [← e, List.set_getElem_self]; iexact H
theorem code_rd0 (ws : List W) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws)) := by
  have := code_rd ws [] b i w hi
  simp only [List.append_nil] at this
  exact this
theorem code_instrs {p : Perm} (hx : p.x = true) : ∀ (C : List W) (B : Addr),
    bytesQ B .discard p (codeBytes C) ∗ cleanN B (codeBytes C).length ⊢
      □ ∀ n w, ⌜C[n]? = some w⌝ → instrAt (ipc B n) w
  | [], _ => by
    iintro _; imodintro; iintro %n %w %h; simp at h
  | w :: C, B => by
    rw [show codeBytes (w :: C) = bytesOf 4 w ++ codeBytes C by simp [codeBytes]]
    iintro ⟨H, #Hk⟩
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ B).1 $$ H
    rw [List.length_append, bytesOf_length]
    ihave ⟨#K1, #K2⟩ := cleanN_add 4 B _ $$ Hk
    ihave #IH := code_instrs hx C _ $$ [H2 K2]
    · iframe H2 K2
    imodintro; iintro %n %w' %h
    cases n with
    | zero =>
      simp at h; subst h
      unfold instrAt; iexists p
      isplitr; · ipureintro; exact hx
      rw [show ipc B 0 = B by simp]
      isplitr
      · rw [ptsN_eq_bytes]; iexact H1
      · iexact K1
    | succ n =>
      rw [show ipc B (n + 1) = ipc (B + BitVec.ofNat 64 4) n by
        simp only [ipc]; apply BitVec.eq_of_toNat_eq; simp; omega]
      iapply IH; ipureintro; simpa using h
/-- Executable bytes (in user memory away from the CLINT) holding `C`, coherent with the
instruction cache, are JIT code. -/
theorem codeAt_intro {p : Perm} {B : Addr} (hx : p.x = true) (C : List W) (rest : List Byte)
    (hB : B.toNat % 4 = 0) (hr : B.toNat + 4 * C.length ≤ 2 ^ 47)
    (hcl : B.toNat + 4 * C.length ≤ 0x2000000 ∨ 0x20C0000 ≤ B.toNat) :
    bytesQ B .discard p (codeBytes C ++ rest) ∗ cleanN B (codeBytes C ++ rest).length ⊢ codeAt B C := by
  iintro ⟨H, #Hk⟩
  ihave ⟨#H, -⟩ := (bytesQ_append _ _ B).1 $$ H
  rw [List.length_append]
  ihave ⟨#Hk, -⟩ := cleanN_add _ B _ $$ Hk
  ihave #Hi := code_instrs hx C B $$ [H Hk]
  · iframe H Hk
  unfold codeAt
  isplit
  · ipureintro; intro n hn
    simp only [ipc, TextPC, DataAddr]
    have h4 : (B + BitVec.ofNat 64 (4 * n)).toNat = B.toNat + 4 * n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, h4]; simp; omega, ?_⟩
    rcases hcl with h | h
    · left; constructor <;> bv_omega
    · right; constructor <;> bv_omega
  · iexact Hi
omit G in
theorem genFixups_eq (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    ∃ b fl, (exec (genFixups fs) i s).2 = { s with buf := b, failed := fl } := by
  induction fs generalizing s with
  | nil => exact ⟨s.buf, s.failed, rfl⟩
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [genFixups_cons]
    split
    · obtain ⟨b, fl, h⟩ := ih { s with failed := true }; exact ⟨b, fl, h⟩
    · rw [exec_patchTo]; obtain ⟨b, fl, h⟩ := ih _; exact ⟨b, fl, h⟩
theorem jcW_open {os : OS} {S fp fbP : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbP fb s ⊢ slots (S - 368) 46 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
      jBuf (S + 32) s.buf ∗ jFailed (S + 32) s.failed ∗ jGuards (S + 32) s.guards s.nguardsTotal ∗
      jTypes (S + 32) s.stype s.ssrc s.ltype ∗ jFix (S + 32) s.fix ∗ ptsN (S + 32) (.own 1) rwPerm 8 fp ∗
      slots (S - 464) 12 ∗ (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) ∗ jPcMap (S + 32) s.pcMap ∗
      jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbP (.own 1) rwPerm fb := by
  unfold jcW jcX
  iintro ⟨HG, Hx1, Hx2, Hx3, Hx4, Hx5⟩
  ihave ⟨-, Hos, HS, He, HA, HJ, HF, HGd, HT, Hfix, Hfn, Hsl⟩ := gbW_open 0 (by omega) $$ HG
  simp only [Nat.sub_zero]
  iframe Hos HS He HA HJ HF HGd HT Hfix Hfn Hsl Hx1 Hx2 Hx3 Hx4 Hx5
/-- `40006a78`: the fixups. -/
spec_theorem jc_fix {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {S fp fbP : Addr}
    {fb : List Byte} (hw : i.fc.CodeWF) (hS : S.toNat % 16 = 0) (hE : JcE x y S fp) :
    ⊢ textCode -∗ jcW os S fp fbP fb (loopEnd i) -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ jcW os S fp fbP fb (compile i) -∗
        WP (AExpr.run ⟨&jit_compile+0x40c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x3b0#64, y, f⟩) {{ Φ }}

end
end SafeJIT.Jit
