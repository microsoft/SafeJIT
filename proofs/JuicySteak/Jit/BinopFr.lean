import JuicySteak.Jit.GuardIntBin
import JuicySteak.Jit.JtpBin
import JuicySteak.Jit.LoadDblBin

/-! `gen_binop`: the frame shared by its blocks, and wrappers for the emitters it calls. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers `gen_binop` saves. -/
def gbSaved : List Nat := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]

/-- The registers the blocks may write. -/
def gbFree : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25, 28, 29, 30, 31]

/-- The register facts that hold throughout `gen_binop`'s body: `s0 = j`, `s2 = kb`, `s4 = branch_op`,
`s5 = s6 = ka`, `s7 = branch_target`, `s8 = branch_op - 35`. -/
structure GbR (x y : Nat → BitVec 64) (k : Nat) (bop : Int) (tgt : Nat) : Prop where
  r0 : y 0 = 0
  r3 : y 3 = gpAddr
  r2 : y 2 = x 2 - 96
  r8 : y 8 = x 10
  r18 : y 18 = BitVec.ofNat 64 (k + 1)
  r20 : y 20 = BitVec.ofInt 64 bop
  r21 : y 21 = BitVec.ofNat 64 k
  r22 : y 22 = BitVec.ofNat 64 k
  r23 : y 23 = BitVec.ofNat 64 tgt
  r24 : y 24 = BitVec.ofInt 64 (bop - 35)
  ro : ∀ j, j ∉ callerSaved → j ∉ gbSaved → y j = x j

theorem gbFree_ne : ∀ r ∈ gbFree, ∀ j ∈ [0, 2, 3, 8, 18, 20, 21, 22, 23, 24], j ≠ r := by decide
theorem gbFree_ro : ∀ r ∈ gbFree, r ∈ callerSaved ∨ r ∈ gbSaved := by decide

theorem GbR.upd {x y : Nat → BitVec 64} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) {r : Nat}
    (v : BitVec 64) (hr : r ∈ gbFree) : GbR x (updX y r v) k bop tgt := by
  have hn := gbFree_ne r hr
  have e : ∀ j ∈ [0, 2, 3, 8, 18, 20, 21, 22, 23, 24], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 18 (by decide)]; exact h.r18
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 23 (by decide)]; exact h.r23
  · rw [e 24 (by decide)]; exact h.r24
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl; rcases gbFree_ro j hr with h | h <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2

theorem GbR.clob {x y y' : Nat → BitVec 64} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hc : Clobbers y y' callerSaved) : GbR x y' k bop tgt :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 3 (by decide)]; exact h.r3,
   by rw [hc 2 (by decide)]; exact h.r2, by rw [hc 8 (by decide)]; exact h.r8,
   by rw [hc 18 (by decide)]; exact h.r18, by rw [hc 20 (by decide)]; exact h.r20,
   by rw [hc 21 (by decide)]; exact h.r21, by rw [hc 22 (by decide)]; exact h.r22,
   by rw [hc 23 (by decide)]; exact h.r23, by rw [hc 24 (by decide)]; exact h.r24,
   fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

/-- Peel register updates off a `GbR` goal. -/
macro "gbr" : tactic => `(tactic| (repeat (apply GbR.upd <;> try decide)))

variable [G : JuicyGS]

/-- The return continuation of `gen_binop`, which may also add fixups. -/
abbrev jKf (x f : Nat → BitVec 64) (os : OS) (n : Nat) (s : JS) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * n)) n -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗ jFix (x 10) s.fix -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- What the body of `gen_binop` works on: 46 free stack slots below `sp`, the world, the `struct J`
at `j` and its `fn` field. -/
def gbW (os : OS) (j fp : Addr) (dq : DFrac) (sp : Addr) (s : JS) : IP :=
  iprop(slots (sp - 368) 46 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ jCore j s ∗ jFix j s.fix ∗
    ptsN j dq rwPerm 8 fp)

set_option maxHeartbeats 8000000 in
/-- A call of `put(j, w)` from the body. -/
theorem w_put {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {w : W} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (put w) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  unfold gbW jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := y 2 - 368) (b := y 2 - 192) 22 24 (by bv_omega)).1 $$ Hs
  iapply put_bin (x := y) (ws := s.buf) hy0 hy3 hsp hpm (by rw [h10]; exact hj) hl
    $$ Hc HR HΦ Hs2 Hos HS He HA [HJ]
  · rw [h10]; iexact HJ
  iintro %y' %hc Hs2 Hos HS He HA HJ
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [exec_put, h11, h10]
  iframe Hos HS He HA HF HG HT HX Hfn HJ
  iapply (slots_split (a := y 2 - 368) (b := y 2 - 192) 22 24 (by bv_omega)).2
  iframe Hs1 Hs2

theorem gbW_open {os : OS} {j fp : Addr} {dq : DFrac} {sp : Addr} {s : JS} (n : Nat) (hn : n ≤ 46) :
    gbW os j fp dq sp s ⊢ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
      jBuf j s.buf ∗ jFailed j s.failed ∗ jGuards j s.guards s.nguardsTotal ∗ jTypes j s.stype s.ssrc s.ltype ∗
      jFix j s.fix ∗ ptsN j dq rwPerm 8 fp ∗ slots (sp - 368) (46 - n) := by
  unfold gbW jCore
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨Hs1, Hs2⟩ := (slots_split_top (a := sp - 368) (b := sp - BitVec.ofNat 64 (8 * n)) n hn (by
    apply BitVec.eq_of_toNat_eq; simp; omega)).1 $$ Hs
  iframe Hs2 Hos HS He HA HJ HF HG HT HX Hfn Hs1

theorem gbW_close {os : OS} {j fp : Addr} {dq : DFrac} {sp : Addr} {s : JS} (n : Nat) (hn : n ≤ 46) :
    slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
      jBuf j s.buf ∗ jFailed j s.failed ∗ jGuards j s.guards s.nguardsTotal ∗ jTypes j s.stype s.ssrc s.ltype ∗
      jFix j s.fix ∗ ptsN j dq rwPerm 8 fp ∗ slots (sp - 368) (46 - n) ⊢ gbW os j fp dq sp s := by
  unfold gbW jCore
  iintro ⟨Hs2, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩
  iframe Hos HS He HA HJ HF HG HT HX Hfn
  iapply (slots_split_top (a := sp - 368) (b := sp - BitVec.ofNat 64 (8 * n)) n hn (by
    apply BitVec.eq_of_toNat_eq; simp; omega)).2
  iframe Hs1 Hs2

set_option maxHeartbeats 8000000 in
/-- A call of `deopt_if(j, f3, rs1, rs2)` from the body. -/
theorem w_deopt {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {f3 rs1 rs2 : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 f3) (h12 : y 12 = BitVec.ofNat 64 rs1)
    (h13 : y 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (deoptIf f3 rs1 rs2) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&deopt_if#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 24 (by omega) $$ HW
  iapply deopt_bin (x := y) (ws := s.buf) (fb := s.failed) (gs := s.guards) (tot := s.nguardsTotal)
    hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 h12 h13 hf3 hr1 hr2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ] [HF] [HG]
  · iexact Hs
  · rw [h10]; iexact HJ
  · rw [h10]; iexact HF
  · rw [h10]; iexact HG
  iintro %y' %hc Hs Hos HS He HA HR3
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 24 (by omega)
  rw [exec_deoptIf', h10]
  unfold deoptRes
  by_cases hg : s.guards.length = 64
  · rw [if_pos hg, if_pos hg]
    icases HR3 with ⟨HJ, HF, HG⟩
    iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1
  · rw [if_neg hg, if_neg hg]
    icases HR3 with ⟨HJ, HF, HG⟩
    iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- A call of `patch_to(j, at, t)` from the body. -/
theorem w_patch {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {at_ t : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 at_)
    (h12 : y 12 = BitVec.ofNat 64 t) (hat : at_ < s.buf.length) (ht : t < 2 ^ 28) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) :
    ⊢ textCode -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (patchTo at_ t) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_to#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 0 (by omega) $$ HW
  iapply patch_bin (x := y) (ws := s.buf) (fb := s.failed) hy0 hat ht (by rw [h10]; exact hj) h11 h12
    $$ Hc [HJ] [HF]
  · rw [h10]; iexact HJ
  · rw [h10]; iexact HF
  iintro %y' %hc HJ HF
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 0 (by omega)
  rw [exec_patchTo, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- A call of `SDX(j, rd, base, off)` from the body. -/
theorem w_sdx {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd base : Nat} {off : Int} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 base)
    (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (SDX rd base off) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&SDX#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply sdx_bin y f os Φ pm s.buf rd base off hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd hb h11 h12 h13
    ho1 ho2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- A call of `load_stack(j, rd, k)` from the body. -/
theorem w_ldstack {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 k) (hrd : rd < 32) (hn : i.fc.nlocals + k < 2 ^ 20)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (loadStack rd (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_stack#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply load_stack_bin y f os Φ pm s.buf rd k i.fc.nlocals fp dq hy0 hy3 hsp hpm (by rw [h10]; exact hj) hfp
    hrd h11 h12 hn hl $$ Hc HR HΦ Hnl [Hfn] [Hs] Hos HS He HA [HJ]
  · rw [h10]; iexact Hfn
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro Hfn %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [loadStack_exec, show (((i.fc.nlocals : Int) + (k : Int)) * 8) = (((i.fc.nlocals + k : Nat) : Int) * 8) by
    push_cast; rfl, hE i s, h10]
  rw [h10] at *
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- A call of `LI(j, rd, v)` from the body, for a small `v`. -/
theorem w_li {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd v : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 v)
    (hrd : rd < 32) (hv : v < 2 ^ 30)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (LI rd (v : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 30 (by omega) $$ HW
  have hti : (y 12).toInt = (v : Int) := by
    rw [h12, BitVec.toInt_eq_toNat_of_msb (by
      rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    simp; omega
  iapply li_bin 0 (by omega) y f os Φ pm s.buf rd hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd h11
    (by rw [hti]; simp; omega) (by omega) $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 30 (by omega)
  rw [← hti, hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

omit G in
theorem guardInt_fix (r k : Nat) (i : JIn) (s : JS) : (exec (guardInt r k) i s).2.fix = s.fix := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [exec_guardInt_triv' r k i s h]
  · rw [exec_guardInt' r k i s h]; simp only [giRes, refineRes, deoptRes]; split <;> rfl

omit G in
theorem loadDouble_fix (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    (exec (loadDouble fr (k : Int)) i s).2.fix = s.fix := by
  rw [exec_loadDouble fr k i s hn]
  generalize s.stype.getD k 0 = t
  by_cases hA : t = AT_INT
  · subst hA; rw [exec_ldRest_int]
  by_cases hB : t = AT_DOUBLE
  · subst hB; rw [exec_ldRest_dbl]
  rw [exec_ldRest_gen fr t i _ hA hB, ldG_eq]
  simp only [patchRes, deoptRes]; split <;> rfl

set_option maxHeartbeats 8000000 in
/-- A call of `guard_int(j, r, k)` from the body. -/
theorem w_gint {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {r k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 r) (h12 : y 12 = BitVec.ofNat 64 k)
    (hr : r < 32) (hk : k < s.stype.length)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardInt r k) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_int#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply guard_int_bin y f os Φ pm i s r k hy0 hy3 hsp hpm (by rw [h10]; exact hj) hr h11 h12 hk hl
    $$ Hc HR HΦ [Hs] Hos HS He HA [HJ HF HG HT]
  · iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  iintro %y' %hc Hs Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  rw [guardInt_fix, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- A call of `load_double(j, fr, k)` from the body. -/
theorem w_ldbl {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {fr k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 fr)
    (h12 : y 12 = BitVec.ofNat 64 k) (hr : fr < 32) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 16 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (loadDouble fr (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_double#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 46 (by omega) $$ HW
  iapply load_double_bin y f os Φ pm i s fr k fp dq hy0 hy3 hsp hpm (by rw [h10]; exact hj) hfp hr h11 h12 hk
    hn hl $$ Hc HR HΦ Hnl [Hfn] [Hs] Hos HS He HA [HJ HF HG HT]
  · rw [h10]; iexact Hfn
  · iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  iintro Hfn %y' %hc Hs Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 46 (by omega)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  rw [loadDouble_fix fr k i s (by omega), h10]
  rw [h10] at *
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

/-- `gen_binop`'s own frame: the saved registers and one unused slot. -/
def gbFr (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) ∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗ ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) ∗
    ptsN (x 2 - 72) (.own 1) rwPerm 8 (x 23) ∗ ptsN (x 2 - 80) (.own 1) rwPerm 8 (x 24) ∗
    ptsN (x 2 - 88) (.own 1) rwPerm 8 (x 25) ∗ ∃ w : BitVec 64, ptsN (x 2 - 96) (.own 1) rwPerm 8 w)

theorem gbFr_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64} : slots (a - 464) 46 ∗
    ptsN (a - 96) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 88) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 80) (.own 1) rwPerm 8 w2 ∗
    ptsN (a - 72) (.own 1) rwPerm 8 w3 ∗ ptsN (a - 64) (.own 1) rwPerm 8 w4 ∗ ptsN (a - 56) (.own 1) rwPerm 8 w5 ∗
    ptsN (a - 48) (.own 1) rwPerm 8 w6 ∗ ptsN (a - 40) (.own 1) rwPerm 8 w7 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w8 ∗
    ptsN (a - 24) (.own 1) rwPerm 8 w9 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w10 ∗ ptsN (a - 8) (.own 1) rwPerm 8 w11 ⊢
    slots (a - BitVec.ofNat 64 (8 * 58)) 58 := by
  iintro ⟨H46, F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11⟩
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * 58)) (b := a - 96) 46 12 (by bv_omega)).2
  isplitl [H46]; · iapply slots_mv (by bv_omega) $$ H46
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F7
  iapply slots_succ.2; isplitl [F8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F8
  iapply slots_succ.2; isplitl [F9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F9
  iapply slots_succ.2; isplitl [F10]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F10
  iapply slots_succ.2; isplitl [F11]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F11
  simp only [slots]; iempintro

/-- The continuation every block of `gen_binop`'s body ends in. -/
abbrev gbK (x f : Nat → BitVec 64) (os : OS) (fp : Addr) (dq : DFrac) (s : JS) (Φ : Byte → IP) : IP :=
  iprop(ptsN (x 10) dq rwPerm 8 fp -∗ jKf x f os 58 s Φ)

set_option maxHeartbeats 8000000 in
/-- `40005fb0`: the epilogue. -/
theorem gb_epi {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {s : JS} {fp : Addr} {dq : DFrac}
    {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq s Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x128#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW Fr K
  unfold gbW gbFr
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  icases Fr with ⟨F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, ⟨%w, F0⟩⟩
  have y2 := h.r2
  sl_step Hc with F1
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F8
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F9
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F18
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F19
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F20
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F21
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F22
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F23
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F24
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F25
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ey : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [y2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a18 : j = 18; · subst a18; simp [updX]
    by_cases a19 : j = 19; · subst a19; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    by_cases a21 : j = 21; · subst a21; simp [updX]
    by_cases a22 : j = 22; · subst a22; simp [updX]
    by_cases a23 : j = 23; · subst a23; simp [updX]
    by_cases a24 : j = 24; · subst a24; simp [updX]
    by_cases a25 : j = 25; · subst a25; simp [updX]
    simp [updX, a1, a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25]
    exact h.ro j hj (by simp [gbSaved]; omega)
  have z1 : z 1 = x 1 := ey 1 (by decide)
  unfold gbK
  iapply K $$ Hfn %z %ey [Hs F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1] Hos HS He HA HC HX
  · iapply gbFr_close
    rw [y2]
    iframe F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1
    iapply slots_mv (by bv_omega) $$ Hs


omit G in
theorem tyInv_store {st : List Nat} {ss : List Int} {lt : List Nat} {k t : Nat} (h : tyInv st ss lt)
    (ht : t < 256) : tyInv (st.set k t) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · omega

/-- Store the static type `t` for slot `k` and forget its source. -/
theorem ty_store (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k t : Nat) (hk : k < st.length)
    (ht : t < 256) :
    jTypes j st ss lt ⊢ ∃ ps pq : Addr, ∃ b0 : Byte, ∃ w0 : BitVec 32, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 w0 ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (-1)) -∗
        jTypes j (st.set k t) (ss.set k (-1)) lt) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_store (k := k) hinv ht
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ k ps (by simp; omega) $$ Hb
  ihave ⟨Hw4, Hqk⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq k (by simpa using hkq) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  iexists ps; iexists pq; iexists _; iexists _
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hk Hpq Hw4
  iintro Hps Hk Hpq Hw4
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ml
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hk Hw]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [← map8_set]; iapply Hw $$ Hk
  isplitr; · ipureintro; simp only [List.length_set, codeBytes_length, List.length_map] at hmq ⊢; omega
  simp only [List.length_set]
  iframe Q1 Q2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 (-1)) Hw4
  rw [← List.map_set, List.append_nil]
  iexact Hq

omit G in
theorem off_bv {n k : Nat} (h : n + k < 2 ^ 20) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 k) + BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)))) <<< 3#5) =
    BitVec.ofInt 64 (((n : Int) + (k : Int)) * 8) := by
  have ha : BitVec.ofNat 64 k < 1048576#64 := by apply BitVec.lt_def.2; simp; omega
  have hb : BitVec.ofNat 32 n < 1048576#32 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 k) + BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)))) <<< 3#5) =
      (BitVec.ofNat 64 k + (BitVec.ofNat 32 n).setWidth 64) * 8#64 := by
    generalize BitVec.ofNat 64 k = a at ha ⊢; generalize BitVec.ofNat 32 n = b at hb ⊢; bv_decide
  rw [e, show (((n : Int) + (k : Int)) * 8) = (((n + k) * 8 : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem byte_lit {v : BitVec 64} {t : Nat} (h0 : v = 0) (ht : t < 256) :
    BitVec.extractLsb' 0 8 (v + BitVec.ofNat 64 t) = BitVec.ofNat 8 t := by
  subst h0; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 8000000 in
/-- The stores of a boxed result in `a3` with static type `t` into slot `ka`, then the epilogue. -/
theorem gb_st {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {t : Nat} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x200#64 ∧ t = 2) ∨ (pc = &gen_binop+0x3d4#64 ∧ t = 1) ∨ (pc = &gen_binop+0x468#64 ∧ t = 3))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq (exec (storeStack 13 (k : Int) t) i s).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  have y2 := h.r2; have y8 := h.r8
  rcases hpc with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  all_goals
    sl_step Hc with Hfn
    all_goals try (rw [y8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    have y13 : y1 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
      subst hy1; sl_simp; rw [h.r22, off_bv hn]
    have e2 : y1 2 = y 2 := by subst hy1; simp [updX]
    iapply w_sdx (i := i) (s := s) (j := x 10) (fp := fp) (dq := dq) (rd := 13) (base := 9)
      g.r0 g.r3 (by rw [e2, y2]; bv_omega) hpm hj (by subst hy1; simp [updX, y8]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) y13 (by decide) (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
      $$ Hc HR HΦ [Hs Hos HS He HA HC HX Hfn]
    · rw [e2]; unfold gbW; iframe Hs Hos HS He HA HC HX Hfn
    iintro %y3 %hc3 HW
    rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
    have g3 := g.clob hc3
    unfold gbW jCore
    icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
    ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k t (by simpa using hk)
      (by omega) $$ HT
    have z2 : y3 2 = x 2 - 96 := g3.r2
    have z8 : y3 8 = x 10 := g3.r8
    sl_step Hc with Hps
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    try sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [g3.r21]; done)
    sl_step Hc with Hpq
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    have hsh : y3 21 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
      rw [g3.r21]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    sl_step Hc with Hw4
    all_goals try (rw [hsh])
    sl_step Hc
    sl_regs z hz
    have gz : GbR x z k bop tgt := by subst hz; gbr; exact g3
    have hb := byte_lit (t := t) g3.r0 (by omega)
    have hw : BitVec.extractLsb' 0 32 (y3 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
      rw [g3.r0]; decide
    subst ht
    rw [hb, hw]
    ihave HT := Hcl $$ Hps Hk Hpq Hw4
    have ez : z 2 = y 2 := by rw [gz.r2, y2]
    rw [exec_storeStack (show 13 < 32 by decide) (k : Int) _ (by omega) (by omega)]
    iapply gb_epi gz hsp $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn] Fr K
    rw [ez, e2]; unfold gbW jCore; simp only [Int.toNat_natCast]
    iframe Hs Hos HS He HA HF HG HT HX Hfn
    rw [show S1 = 9 from rfl]; iexact HJ

set_option maxHeartbeats 8000000 in
/-- `40005f70`: the store of the helper's result `a0` with static type `t` (held in `s1`) into slot `ka`. -/
theorem gb_st0 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {t : Nat} (h : GbR x y k bop tgt)
    (h9 : y 9 = BitVec.ofNat 64 t) (ht : t < 256)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq (exec (storeStack 10 (k : Int) t) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0xe8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  have y2 := h.r2; have y8 := h.r8
  focus
    sl_step Hc with Hfn
    all_goals try (rw [y8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    have y13 : y1 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
      subst hy1; sl_simp; rw [h.r22, off_bv hn]
    have e2 : y1 2 = y 2 := by subst hy1; simp [updX]
    iapply w_sdx (i := i) (s := s) (j := x 10) (fp := fp) (dq := dq) (rd := 10) (base := 9)
      g.r0 g.r3 (by rw [e2, y2]; bv_omega) hpm hj (by subst hy1; simp [updX, y8]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) y13 (by decide) (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
      $$ Hc HR HΦ [Hs Hos HS He HA HC HX Hfn]
    · rw [e2]; unfold gbW; iframe Hs Hos HS He HA HC HX Hfn
    iintro %y3 %hc3 HW
    rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
    have g3 := g.clob hc3
    unfold gbW jCore
    icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
    ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k t (by simpa using hk)
      (by omega) $$ HT
    have z2 : y3 2 = x 2 - 96 := g3.r2
    have z8 : y3 8 = x 10 := g3.r8
    sl_step Hc with Hps
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [g3.r21]; done)
    sl_step Hc with Hpq
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    have hsh : y3 21 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
      rw [g3.r21]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    sl_step Hc with Hw4
    all_goals try (rw [hsh])
    sl_regs z hz
    have gz : GbR x z k bop tgt := by subst hz; gbr; exact g3
    have hb : BitVec.extractLsb' 0 8 (y3 9) = BitVec.ofNat 8 t := by
      rw [hc3 9 (by decide)]; subst hy1; simp only [updX]; simp; rw [h9]; apply BitVec.eq_of_toNat_eq; simp
    have hw : BitVec.extractLsb' 0 32 (y3 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
      rw [g3.r0]; decide
    rw [hb, hw]
    ihave HT := Hcl $$ Hps Hk Hpq Hw4
    have ez : z 2 = y 2 := by rw [gz.r2, y2]
    rw [exec_storeStack (show 10 < 32 by decide) (k : Int) _ (by omega) (by omega)]
    iapply gb_epi gz hsp $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn] Fr K
    rw [ez, e2]; unfold gbW jCore; simp only [Int.toNat_natCast]
    iframe Hs Hos HS He HA HF HG HT HX Hfn
    rw [show S1 = 9 from rfl]; iexact HJ

end JuicySteak.Jit
