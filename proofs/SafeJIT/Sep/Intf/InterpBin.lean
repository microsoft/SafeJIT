import SafeJIT.Holds
import SafeJIT.Sep.Intf.InterpRun

/-! The interface of `SafeJIT.Sep.InterpBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- The facts about `vm_call`'s entry registers the loop relies on. -/
structure XF (x : Nat → BitVec 64) (nj d : Nat) : Prop where
  sp : (x 2).toNat % 16 = 0
  sl : 8 * vcW nj d ≤ (x 2).toNat
  nj : nj ≤ 1000
  d : d < 20000
omit G HG in
theorem RS.clob {y y' : Nat → BitVec 64} {pc sl : Nat} (h : RS x y fi p a pc sl)
    (hc : Clobbers y y' (1 :: callerSaved)) : RS x y' fi p a pc sl := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  refine ⟨?_, ?_, h4.trans (hc.mono fun _ => lr_of_cs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hc _ (by decide)]; assumption)
/-- `rt_binop`'s stack and world inside the loop's frame, and the scratch word `0(sp)`. -/
theorem rsFrV_call {vs : List (BitVec 64)} {k : Nat} (hk : k ≤ vcW nj d - vcF) (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFrV x f nj d m Φ p a vs ⊢ (∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗
      (∀ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗
        rtWorld -∗ joinSt nj -∗ rsFrV x f nj d m Φ p a vs) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  have := hx
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * k) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - k)) := by rw [hF] at hk ⊢; bv_omega
  unfold rsFrV
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave ⟨⟨%w, H0⟩, H1⟩ := slots_succ.1 $$ H1
  ihave ⟨H7, H8⟩ := (slots_split_top k hk hb).1 $$ H7
  isplitl [H0]; · iexists w; iexact H0
  iframe H8 HW HJ
  iintro %w' H0 H8 HW HJ
  iframe H2 H3 H4 H5 H6 HK
  isplitl [H0 H1]
  · iapply slots_succ.2; iframe H1; iexists w'; iexact H0
  isplitl [H7 H8]
  · iapply (slots_split_top k hk hb).2; iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe
theorem rsFr_call {pc : Nat} {ls st : List (BitVec 64)} {k : Nat} (hk : k ≤ vcW nj d - vcF) (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ (∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗
      (∀ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗
        rtWorld -∗ joinSt nj -∗ rsFr x f nj d m Φ p fi a pc ls st) :=
  rsFr_liftK (fun R => iprop((∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗ (∀ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗ rtWorld -∗ joinSt nj -∗ R)))
    (fun hPQ => by iintro ⟨H1, H2, H3, H4, H⟩; iframe H1 H2 H3 H4; iintro %w H0 H8 HW HJ; iapply hPQ; iapply H $$ H0 H8 HW HJ)
    (fun _ => rsFrV_call hk hx)
/-- The operands on top of the VM stack are valid. -/
theorem vstk_ops {a : Addr} {vs : List (BitVec 64)} {va vb : BitVec 64} :
    vstk a (vs ++ [va, vb]) ⊢ vstk a (vs ++ [va, vb]) ∗ □ valOk va ∗ □ valOk vb := by
  rw [show vs ++ [va, vb] = vs ++ [va] ++ [vb] by simp]
  iintro H
  ihave ⟨H, Hb, #Hvb⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 1))) (by simp) $$ H
  ihave ⟨H, Ha, #Hva⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * vs.length)) rfl $$ H
  isplitl [H Ha Hb]
  · iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 1))) (by simp)
    iframe Hb Hvb
    iapply vstk_push (a := a) rfl
    iframe; iexact Hva
  isplitr
  · imodintro; iexact Hva
  · imodintro; iexact Hvb
omit G HG in
theorem pop2 {st : List (BitVec 64)} (h : 2 ≤ st.length) : ∃ s va vb, st = s ++ [va, vb] := by
  obtain ⟨s1, vb, rfl⟩ := pop1 (by omega : 1 ≤ st.length)
  obtain ⟨s, va, rfl⟩ := pop1 (by simp at h; omega : 1 ≤ s1.length)
  exact ⟨s, va, vb, by simp⟩
set_option hygiene false in
/-- Continue with the handler part `L`, which takes a `BH` for the current registers. -/
macro "bin_go " L:ident : tactic => `(tactic| (
  sl_regs w hw
  iapply $L:ident hfx hxf (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)) hg $$ HR IH Hs))
set_option hygiene false in
/-- Split on a branch, discarding the side the opcode in `a5` rules out. -/
macro "bin_cs" : tactic => `(tactic|
  (sl_cases hc <;> try (exfalso; simp only [h15] at hc; revert hc; first | decide | bv_decide)))
/-- The binary operators `ADD` … `SNE` (`40004854`). -/
spec_theorem op_bin {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : 8 ≤ fi.fc.byte pc ∧ fi.fc.byte pc ≤ 26)
    (h15 : y 15 = BitVec.ofNat 64 (fi.fc.byte pc)) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x200#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
