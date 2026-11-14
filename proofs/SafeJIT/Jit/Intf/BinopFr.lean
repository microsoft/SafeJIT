import SafeJIT.Holds
import SafeJIT.Jit.Intf.GuardIntBin
import SafeJIT.Jit.Intf.JtpBin
import SafeJIT.Jit.Intf.LoadDblBin

/-! The interface of `SafeJIT.Jit.BinopFr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_binop`: the frame shared by its blocks, and wrappers for the emitters it calls. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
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
variable [G : EngineGS]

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
/-- A call of `put(j, w)` from the body. -/
spec_theorem w_put {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {w : W} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (put w) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }}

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
/-- A call of `deopt_if(j, f3, rs1, rs2)` from the body. -/
spec_theorem w_deopt {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {f3 rs1 rs2 : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 f3) (h12 : y 12 = BitVec.ofNat 64 rs1)
    (h13 : y 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (deoptIf f3 rs1 rs2) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&deopt_if#64, y, f⟩) {{ Φ }}

/-- A call of `patch_to(j, at, t)` from the body. -/
spec_theorem w_patch {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {at_ t : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 at_)
    (h12 : y 12 = BitVec.ofNat 64 t) (hat : at_ < s.buf.length) (ht : t < 2 ^ 28) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) :
    ⊢ textCode -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (patchTo at_ t) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_to#64, y, f⟩) {{ Φ }}

/-- A call of `SDX(j, rd, base, off)` from the body. -/
spec_theorem w_sdx {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd base : Nat} {off : Int} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 base)
    (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (SDX rd base off) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&SDX#64, y, f⟩) {{ Φ }}

/-- A call of `load_stack(j, rd, k)` from the body. -/
spec_theorem w_ldstack {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 k) (hrd : rd < 32) (hn : i.fc.nlocals + k < 2 ^ 20)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (loadStack rd (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_stack#64, y, f⟩) {{ Φ }}

/-- A call of `LI(j, rd, v)` from the body, for a small `v`. -/
spec_theorem w_li {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd v : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 v)
    (hrd : rd < 32) (hv : v < 2 ^ 30)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (LI rd (v : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }}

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
/-- A call of `guard_int(j, r, k)` from the body. -/
spec_theorem w_gint {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {r k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 r) (h12 : y 12 = BitVec.ofNat 64 k)
    (hr : r < 32) (hk : k < s.stype.length)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardInt r k) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_int#64, y, f⟩) {{ Φ }}

/-- A call of `load_double(j, fr, k)` from the body. -/
spec_theorem w_ldbl {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {fr k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 fr)
    (h12 : y 12 = BitVec.ofNat 64 k) (hr : fr < 32) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 16 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (loadDouble fr (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_double#64, y, f⟩) {{ Φ }}

/-- `gen_binop`'s own frame: the saved registers and one unused slot. -/
def gbFr (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) ∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗ ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) ∗
    ptsN (x 2 - 72) (.own 1) rwPerm 8 (x 23) ∗ ptsN (x 2 - 80) (.own 1) rwPerm 8 (x 24) ∗
    ptsN (x 2 - 88) (.own 1) rwPerm 8 (x 25) ∗ ∃ w : BitVec 64, ptsN (x 2 - 96) (.own 1) rwPerm 8 w)
/-- The continuation every block of `gen_binop`'s body ends in. -/
abbrev gbK (x f : Nat → BitVec 64) (os : OS) (fp : Addr) (dq : DFrac) (s : JS) (Φ : Byte → IP) : IP :=
  iprop(ptsN (x 10) dq rwPerm 8 fp -∗ jKf x f os 58 s Φ)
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
/-- The stores of a boxed result in `a3` with static type `t` into slot `ka`, then the epilogue. -/
spec_theorem gb_st {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {t : Nat} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x200#64 ∧ t = 2) ∨ (pc = &gen_binop+0x3d4#64 ∧ t = 1) ∨ (pc = &gen_binop+0x468#64 ∧ t = 3))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq (exec (storeStack 13 (k : Int) t) i s).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}

/-- `40005f70`: the store of the helper's result `a0` with static type `t` (held in `s1`) into slot `ka`. -/
spec_theorem gb_st0 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {t : Nat} (h : GbR x y k bop tgt)
    (h9 : y 9 = BitVec.ofNat 64 t) (ht : t < 256)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq (exec (storeStack 10 (k : Int) t) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0xe8#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
