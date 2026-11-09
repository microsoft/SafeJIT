import JuicySteak.Jit.TyLen
import JuicySteak.Jit.ForgetAllBin
import JuicySteak.Jit.JcBinop

/-! `jit_compile`: the deopt stub and the main loop. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_patchAll_cons (g : Nat) (gs : List Nat) (i : JIn) (t : JS) :
    exec (patchAll (g :: gs)) i t = exec (patchAll gs) i (exec (patchTo g t.buf.length) i t).2 := by
  simp only [patchAll, exec_bind, exec_patchHere]

theorem patchTo_same (a b : Nat) (i : JIn) (t : JS) :
    let t' := (exec (patchTo a b) i t).2
    t'.buf.length = t.buf.length ∧ t'.guards = t.guards ∧ t'.pcMap = t.pcMap ∧
      t'.deoptExit = t.deoptExit ∧ t'.epilogue = t.epilogue := by
  simp [exec_patchTo]

theorem halfsBytes_split (hs : List (BitVec 16)) (k : Nat) (h : k < hs.length) :
    halfsBytes hs = halfsBytes (hs.take k) ++ bytesOf 2 hs[k] ++ halfsBytes (hs.drop (k + 1)) := by
  have e := List.take_append_drop k hs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem halfsBytes_length (hs : List (BitVec 16)) : (halfsBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h t ih =>
    simp only [halfsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [ih]; simp; omega

theorem sext16_nonneg (v : BitVec 16) (h : 0 ≤ v.toInt) :
    BitVec.signExtend 64 v = BitVec.ofNat 64 v.toInt.toNat := by
  have hm : v.msb = false := by
    rcases hb : v.msb with _ | _
    · rfl
    · rw [BitVec.toInt_eq_msb_cond, hb] at h; simp at h; have := v.isLt; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toInt_eq_msb_cond, hm]; simp

/-- The registers at the join `40006a28` (after the stub, `s3` is gone). -/
structure JcQ (x y : Nat → BitVec 64) (S fp : Addr) (pc nx : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r9 : y 9 = BitVec.ofNat 64 (4 * pc)
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  r18 : y 18 = BitVec.ofNat 64 nx
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j

theorem JcP.toQ {x y : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (h : JcP x y S fp pc nx) :
    JcQ x y S fp pc nx :=
  ⟨h.r0, h.r2, h.r3, h.r8, h.r9, h.r20, h.r21, h.r22, h.r25, h.r26, h.r18, h.ro⟩

theorem JcQ.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (h : JcQ x y S fp pc nx) {r : Nat}
    (v : BitVec 64) (hr : r ∈ [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 27, 28, 29, 30, 31]) :
    JcQ x (updX y r v) S fp pc nx := by
  have hn : ∀ j ∈ [0, 2, 3, 8, 9, 18, 20, 21, 22, 25, 26], j ≠ r := by
    simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : ∀ j ∈ [0, 2, 3, 8, 9, 18, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 9 (by decide)]; exact h.r9
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · rw [e 18 (by decide)]; exact h.r18
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [callerSaved, jcSaved]
    simp [updX, this]; exact h.ro j h1 h2

theorem JcQ.clob {x y y' : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (h : JcQ x y S fp pc nx)
    (hc : Clobbers y y' callerSaved) : JcQ x y' S fp pc nx :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   by rw [hc 9 (by decide)]; exact h.r9, by rw [hc 20 (by decide)]; exact h.r20,
   by rw [hc 21 (by decide)]; exact h.r21, by rw [hc 22 (by decide)]; exact h.r22,
   by rw [hc 25 (by decide)]; exact h.r25, by rw [hc 26 (by decide)]; exact h.r26,
   by rw [hc 18 (by decide)]; exact h.r18, fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

macro "jcq" : tactic => `(tactic| (repeat (apply JcQ.upd <;> try decide)))

/-- The tail of the deopt stub, after the guards are patched (`over` is the jump over it). -/
def stubTail (pc over : Nat) : JM Unit := do
  LI T0 pc
  LI T1 ((← read).fc.depthAt pc)
  jumpBack (← get).deoptExit
  patchHere over

theorem patchAll_same (gs : List Nat) (i : JIn) : ∀ t : JS,
    let t' := (exec (patchAll gs) i t).2
    t'.buf.length = t.buf.length ∧ t'.guards = t.guards ∧ t'.pcMap = t.pcMap ∧
      t'.deoptExit = t.deoptExit ∧ t'.epilogue = t.epilogue := by
  induction gs with
  | nil => intro t; simp [patchAll]
  | cons g gs ih =>
    intro t
    rw [exec_patchAll_cons]
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (exec (patchTo g t.buf.length) i t).2
    obtain ⟨b1, b2, b3, b4, b5⟩ := patchTo_same g t.buf.length i t
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩

theorem genStub_exec' (pc : Nat) (i : JIn) (t : JS) (hg : t.guards ≠ []) :
    (exec (genStub pc) i t).2 = (exec (stubTail pc t.buf.length) i
      (exec (patchAll t.guards) i { t with buf := t.buf ++ [encJ 0 ZERO] }).2).2 := by
  have : t.guards.length ≠ 0 := by simpa using hg
  simp only [genStub, stubTail, exec_bind, exec_get, exec_read, exec_jumpFwd, ne_eq, this, not_false_eq_true,
    if_true]

/-- `pc_map` after `clearPcMap a n`. -/
def clrL : Nat → Nat → List Int → List Int
  | _, 0, P => P
  | a, n + 1, P => clrL (a + 1) n (P.set a (-1))

theorem exec_clearPcMap (a n : Nat) (i : JIn) (s : JS) :
    exec (clearPcMap a n) i s = ((), { s with pcMap := clrL a n s.pcMap }) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => simp only [clearPcMap, exec_bind, exec_setPcMap, ih]; rfl

theorem clrL_length (a n : Nat) (P : List Int) : (clrL a n P).length = P.length := by
  induction n generalizing a P with
  | zero => rfl
  | succ n ih => simp [clrL, ih]

/-- The registers at the loop head `4000694c` (about to compile the instruction at `pc`). -/
structure JcH (x y : Nat → BitVec 64) (S fp : Addr) (pc : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j

def jhFree : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27, 28, 29, 30, 31]

theorem JcH.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jhFree) : JcH x (updX y r v) S fp pc := by
  have hn : ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], j ≠ r :=
    (show ∀ r ∈ jhFree, ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], j ≠ r by decide) r hr
  have e : ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl
      rcases (show ∀ r ∈ jhFree, r ∈ callerSaved ∨ r ∈ jcSaved by decide) j hr with h | h <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2

theorem JcH.setpc {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) (n : Nat) :
    JcH x (updX y 25 (BitVec.ofNat 64 n)) S fp n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [updX]
  all_goals first
    | exact h.r0 | exact h.r2 | exact h.r3 | exact h.r8 | exact h.r20 | exact h.r21 | exact h.r22
    | exact h.r26 | skip
  intro j h1 h2
  have : j ≠ 25 := by rintro rfl; exact h2 (by decide)
  simp [this]; exact h.ro j h1 h2

theorem JcH.agree {x y y' : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) {r : Nat}
    (hr : r ∈ jhFree) (e : ∀ j, j ≠ r → y' j = y j) : JcH x y' S fp pc := by
  have : y' = updX y r (y' r) := funext fun j => by
    by_cases hj : j = r
    · subst hj; have : j ≠ 0 := by rintro rfl; exact absurd hr (by decide)
      simp [updX, this]
    · simp [updX, hj, e j hj]
  rw [this]; exact h.upd _ hr

theorem JcH.clob {x y y' : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc)
    (hc : Clobbers y y' callerSaved) : JcH x y' S fp pc :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   by rw [hc 20 (by decide)]; exact h.r20, by rw [hc 21 (by decide)]; exact h.r21,
   by rw [hc 22 (by decide)]; exact h.r22, by rw [hc 25 (by decide)]; exact h.r25,
   by rw [hc 26 (by decide)]; exact h.r26, fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

theorem JcQ.toH {x y : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (h : JcQ x y S fp pc nx) :
    JcH x (updX y 25 (BitVec.ofNat 64 nx)) S fp nx :=
  ⟨by simp [updX, h.r0], by simp [updX, h.r2], by simp [updX, h.r3], by simp [updX, h.r8],
   by simp [updX, h.r20], by simp [updX, h.r21], by simp [updX, h.r22], by simp [updX],
   by simp [updX, h.r26], fun j h1 h2 => by
     have : j ≠ 25 := by rintro rfl; simp [jcSaved] at h2
     simp [updX, this]; exact h.ro j h1 h2⟩

macro "jch" : tactic => `(tactic| (repeat (apply JcH.upd <;> try decide)))

variable [G : JuicyGS]

theorem gbW_ng {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} :
    gbW os j fp dq sp s ⊢ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) -∗ gbW os j fp dq sp s) := by
  unfold gbW jCore jGuards
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩
  isplitl [Hn]
  · iexact Hn
  iintro Hn
  iframe Hs Hos HS He HA HJ HF HT HX Hfn
  iexists vs
  iframe Hg Hn Ht
  ipureintro; exact hg

theorem gbW_guard {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} (k : Nat) (hk : k < s.guards.length) :
    gbW os j fp dq sp s ⊢ ptsN (j + 56#64 + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4
        (BitVec.ofNat 32 s.guards[k]) ∗
      (ptsN (j + 56#64 + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards[k]) -∗
        gbW os j fp dq sp s) := by
  unfold gbW jCore jGuards
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩
  obtain ⟨h64, hvl, htk⟩ := hg
  have hkv : k < vs.length := by omega
  have ev : vs[k] = BitVec.ofNat 32 s.guards[k] := by
    have := congrArg (fun l => l[k]?) htk
    simp only [List.getElem?_take, List.getElem?_map] at this
    rw [if_pos hk, List.getElem?_eq_getElem hkv, List.getElem?_eq_getElem hk] at this
    simpa using this
  rw [show codeBytes vs = codeBytes vs ++ [] by simp]
  ihave ⟨Hk, Hb⟩ := code_upd vs [] (j + 56#64) k hkv $$ Hg
  rw [ev]
  isplitl [Hk]
  · iexact Hk
  iintro Hk
  ihave Hg := Hb $$ Hk
  rw [← ev, List.set_getElem_self, List.append_nil]
  iframe Hs Hos HS He HA HJ HF HT HX Hfn
  iexists vs
  iframe Hg Hn Ht
  ipureintro; exact ⟨h64, hvl, htk⟩

theorem jcW_guards {os : OS} {S fp fbp : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbp fb s ⊢ ⌜s.guards.length ≤ 64 ∧ s.buf.length < 2 ^ 28⌝ ∗ jcW os S fp fbp fb s := by
  unfold jcW gbW jCore jGuards jBuf
  iintro ⟨⟨Hs, Hos, HS, He, HA, ⟨⟨%b, %cap, %rest, %hinv, H1, H2, H3, H4⟩, HF, ⟨%vs, %hg, H5, H6, H7⟩, HT⟩, HX, Hfn⟩, HXX⟩
  isplitr
  · ipureintro; exact ⟨hg.1, hinv.2.2.1⟩
  iframe Hs Hos HS He HA HF HT HX Hfn HXX
  isplitl [H1 H2 H3 H4]
  · iexists b; iexists cap; iexists rest; iframe H1 H2 H3 H4; ipureintro; exact hinv
  iexists vs; iframe H5 H6 H7; ipureintro; exact hg

theorem halfs_elem {dq : DFrac} {p : Perm} (hs : List (BitVec 16)) (k : Nat) (a : Addr) (h : k < hs.length) :
    bytesQ a dq p (halfsBytes hs) ⊢ ptsN (a + BitVec.ofNat 64 (2 * k)) dq p 2 hs[k] := by
  have hl : (halfsBytes (hs.take k)).length = 2 * k := by rw [halfsBytes_length]; simp; omega
  rw [halfsBytes_split hs k h, List.append_assoc]
  iintro H
  ihave ⟨-, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H2, -⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iexact H2

set_option maxHeartbeats 8000000 in
/-- One iteration of the stub's guard-patching loop (`40006fd8`). -/
theorem stub_iter {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn}
    {S fp fbp : Addr} {fb : List Byte} {pc nx : Nat} {t : JS} {L ov k : Nat}
    (hk : k < t.guards.length) (hgk : t.guards[k] < L) (hL : L < 2 ^ 28) (htl : t.buf.length = L)
    (h : JcP x y S fp pc nx) (h23 : y 23 = BitVec.ofNat 64 k) (h24 : y 24 = S + 88#64 + BitVec.ofNat 64 (4 * k))
    (h12 : y 12 = BitVec.ofNat 64 L) (h27 : y 27 = BitVec.ofNat 64 ov) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb t -∗
      (⌜k + 1 < t.guards.length⌝ -∗ ∀ y', ⌜JcP x y' S fp pc nx ∧ y' 23 = BitVec.ofNat 64 (k + 1) ∧
          y' 24 = S + 88#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧ y' 12 = BitVec.ofNat 64 L ∧ y' 27 = BitVec.ofNat 64 ov⌝ -∗
        jcW os S fp fbp fb (exec (patchTo t.guards[k] L) i t).2 -∗
        WP (AExpr.run ⟨&jit_compile+0x914#64, y', f⟩) {{ Φ }}) -∗
      (⌜k + 1 = t.guards.length⌝ -∗ ∀ y', ⌜JcP x y' S fp pc nx ∧ y' 27 = BitVec.ofNat 64 ov⌝ -∗
        jcW os S fp fbp fb (exec (patchTo t.guards[k] L) i t).2 -∗
        WP (AExpr.run ⟨&jit_compile+0x930#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x914#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K1 K2
  ihave ⟨%hg64, HW⟩ := jcW_guards $$ HW
  unfold jcW
  icases HW with ⟨HG, HX⟩
  ihave ⟨Hg, HG⟩ := gbW_guard k hk $$ HG
  sl_step Hc with Hg
  all_goals try (rw [h24]; bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  ispecialize HG $$ Hg
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have hgl : t.guards[k] < 2 ^ 28 := by omega
  iapply w_patch (i := i) (s := t) (j := S + 32#64) (at_ := t.guards[k]) (t := L) g1.r0 (by bv_omega)
    (by subst hy1; simp [updX, h.r2]) (by subst hy1; simp [updX]; rw [sext_ofNat (by omega)])
    (by subst hy1; simp [updX, h12]) (by omega) hL (by subst hy1; simp [updX]; rfl) rfl $$ Hc [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  obtain ⟨l2, gs2, -, -, -⟩ := patchTo_same t.guards[k] L i t
  ihave ⟨Hn, HG⟩ := gbW_ng $$ HG
  sl_step Hc with Hn
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have e23 : y2 23 = BitVec.ofNat 64 (k + 1) := by
    rw [hc2 23 (by decide)]; subst hy1; simp [updX, h23]; exact addiw_p1 (by omega)
  have e24 : y2 24 = y 24 := by rw [hc2 24 (by decide)]; subst hy1; simp [updX]
  have e27 : y2 27 = y 27 := by rw [hc2 27 (by decide)]; subst hy1; simp [updX]
  have e18 : y2 18 = y 18 := by rw [hc2 18 (by decide)]; subst hy1; simp [updX]
  ispecialize HG $$ Hn
  ihave HX := jcX_of (s' := (exec (patchTo t.guards[k] L) i t).2) (by simp [exec_patchTo]) (by simp [exec_patchTo])
    (by simp [exec_patchTo]) $$ HX
  rw [gs2, e23, sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have hlt : k + 1 < t.guards.length := by simpa using c
    ihave ⟨HL, HG⟩ := gbW_len $$ HG
    sl_step Hc with HL
    all_goals try (rw [g2.r2]; bv_omega)
    sl_regs y3 hy3
    ispecialize HG $$ HL
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have q18 : y3 18 = BitVec.ofNat 64 nx := by subst hy3; simp [updX, e18, h.r18]
    have q23 : y3 23 = BitVec.ofNat 64 (k + 1) := by subst hy3; simp [updX, e23]
    have q24 : y3 24 = S + 88#64 + BitVec.ofNat 64 (4 * (k + 1)) := by
      subst hy3; simp [updX, e24, h24]; bv_omega
    have q12 : y3 12 = BitVec.ofNat 64 L := by
      subst hy3; simp [updX, l2, htl, sext_ofNat (show L < 2 ^ 31 by omega)]
    have q27 : y3 27 = BitVec.ofNat 64 ov := by subst hy3; simp [updX, e27, h27]
    iapply K1 $$ %hlt %y3 %⟨⟨g3, q18⟩, q23, q24, q12, q27⟩
    iframe HX; rw [g2.r2] at *; iexact HG
  · have hlt : k + 1 = t.guards.length := by simp at c; omega
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have q18 : y3 18 = BitVec.ofNat 64 nx := by subst hy3; simp [updX, e18, h.r18]
    have q27 : y3 27 = BitVec.ofNat 64 ov := by subst hy3; simp [updX, e27, h27]
    iapply K2 $$ %hlt %y3 %⟨⟨g3, q18⟩, q27⟩
    iframe HX; iexact HG

/-- The guard-patching loop of the stub (`40006fd8`), from guard `k`. -/
theorem stub_loop {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn}
    {S fp fbp : Addr} {fb : List Byte} {pc nx : Nat} {gs : List Nat} {L ov : Nat}
    (hgs : ∀ g ∈ gs, g < L) (hL : L < 2 ^ 28) (hS : S.toNat % 16 = 0) :
    ∀ (m k : Nat) (y : Nat → BitVec 64) (t : JS), k + m + 1 = gs.length → JcP x y S fp pc nx →
      y 23 = BitVec.ofNat 64 k → y 24 = S + 88#64 + BitVec.ofNat 64 (4 * k) → y 12 = BitVec.ofNat 64 L →
      y 27 = BitVec.ofNat 64 ov → t.guards = gs → t.buf.length = L →
      ⊢ textCode -∗ jcW os S fp fbp fb t -∗
        (∀ y', ⌜JcP x y' S fp pc nx ∧ y' 27 = BitVec.ofNat 64 ov⌝ -∗
          jcW os S fp fbp fb (exec (patchAll (gs.drop k)) i t).2 -∗
          WP (AExpr.run ⟨&jit_compile+0x930#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x914#64, y, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k y t hk h h23 h24 h12 h27 hg hl
    subst hg
    have hk' : k < t.guards.length := by omega
    rw [List.drop_eq_getElem_cons hk', exec_patchAll_cons, hl,
      show k + 1 = t.guards.length by omega, List.drop_length]
    iintro #Hc HW K
    iapply stub_iter (i := i) hk' (hgs _ (List.getElem_mem hk')) hL hl h h23 h24 h12 h27 hS $$ Hc HW
    · iintro %c; omega
    iintro - %y' %h' HW
    iapply K $$ %y' %h'
    simp only [patchAll, exec_pure]; iexact HW
  | succ m ih =>
    intro k y t hk h h23 h24 h12 h27 hg hl
    subst hg
    have hk' : k < t.guards.length := by omega
    rw [List.drop_eq_getElem_cons hk', exec_patchAll_cons, hl]
    iintro #Hc HW K
    iapply stub_iter (i := i) hk' (hgs _ (List.getElem_mem hk')) hL hl h h23 h24 h12 h27 hS $$ Hc HW [K]
    · iintro - %y' %⟨h', q23, q24, q12, q27⟩ HW
      obtain ⟨l2, gs2, -, -, -⟩ := patchTo_same t.guards[k] L i t
      have := ih (k + 1) y' _ (by omega) h' q23 q24 q12 q27 gs2 (by rw [l2, hl])
      iapply this $$ Hc HW K
    iintro %c; omega

set_option maxHeartbeats 8000000 in
/-- The tail of the stub (`40006ff4`): set `t0`/`t1`, jump back to the deopt exit, patch `over`. -/
theorem stub_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc nx ov : Nat} {t : JS}
    (h : JcP x y S fp pc nx) (h27 : y 27 = BitVec.ofNat 64 ov) (hfc : i.fc = fi.fc)
    (hpc : pc < fi.fc.len) (hd : 0 ≤ fi.fc.depthAt pc) (hov : ov < t.buf.length)
    (hl : t.buf.length + 6 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcQ x y' S fp pc nx⌝ -∗ jcW os S fp fi.fbP fb (exec (stubTail pc ov) i t).2 -∗
        WP (AExpr.run ⟨&jit_compile+0x364#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x930#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, -, -, -, #Hdp, -, -, -, -, #Hdep, -⟩
  have hlen := hwf.1.2.1
  have hdl : pc < fi.fc.depth.length := by rw [hwf.1.2.2.2.2.1]; exact hpc
  have hal := hwf.2.2.2.2.2.1
  ihave #Hd := halfs_elem _ pc fi.depthP hdl $$ Hdep
  unfold jcW; icases HW with ⟨HG, HX⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  iapply w_li (i := i) (s := t) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (v := pc)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]; try rfl) (by subst hy1; simp [updX, h.r25]) (by decide) (by omega)
    (by subst hy1; simp [updX]; try rfl) rfl (by omega) $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  sl_step Hc with Hdp
  all_goals try (rw [g2.r8]; done)
  all_goals try (rw [g2.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hd
  all_goals try (rw [g2.r19]; done)
  all_goals try (rw [g2.r19]; bv_omega)
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have hdep : fi.fc.depthAt pc = (fi.fc.depth[pc]).toInt := by
    unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have e12 : y3 12 = BitVec.ofNat 64 (fi.fc.depthAt pc).toNat := by
    subst hy3; simp [updX]; rw [hdep]; exact sext16_nonneg _ (by rw [← hdep]; exact hd)
  have hd15 : (fi.fc.depthAt pc).toNat < 2 ^ 15 := by
    rw [hdep]; have := BitVec.toInt_lt (x := fi.fc.depth[pc]); omega
  iapply w_li (os := os) (i := i) (s := (exec (LI 5 pc) i t).2) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 6)
    (v := (fi.fc.depthAt pc).toNat)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]; try rfl) e12 (by decide) (by omega)
    (by subst hy3; simp [updX]; try rfl) rfl (by rw [exec_LI (by decide) _ (by omega) (by omega)]; have := liCode_short 5 pc (by omega) (by omega); simp; omega) $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2]
  have hL5 := liCode_short 5 pc (by omega) (by omega)
  have hL6 := liCode_short 6 (fi.fc.depthAt pc).toNat (by omega) (by omega)
  have e4 : (exec (LI 6 ((fi.fc.depthAt pc).toNat : Int)) i (exec (LI 5 pc) i t).2).2 =
      { t with buf := t.buf ++ liCode 5 pc ++ liCode 6 (fi.fc.depthAt pc).toNat } := by
    rw [exec_LI (by decide) _ (by omega) (by omega), exec_LI (by decide) _ (by omega) (by omega)]
  rw [e4]
  unfold jcX jDE
  icases HX with ⟨Hsl, Hsp, HPM, ⟨Hde, Hep⟩, Hfb⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hde
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_regs y5 hy5
  have k18 : y4 18 = y 18 := by
    rw [hc4 18 (by decide), ← hy3]; simp [updX]; rw [hc2 18 (by decide), ← hy1]; simp [updX]
  have k27 : y4 27 = y 27 := by
    rw [hc4 27 (by decide), ← hy3]; simp [updX]; rw [hc2 27 (by decide), ← hy1]; simp [updX]
  have g5 : JcQ x y5 S fp pc nx := by
    subst hy5; jcq; exact (JcP.mk15 g4 (by rw [k18, h.r18]) (fun _ _ => rfl)).toQ
  have e19 : y5 19 = BitVec.ofNat 64 t.deoptExit := by subst hy5; simp [updX]; rw [sext_ofNat (by omega)]
  have e27 : y5 27 = BitVec.ofNat 64 ov := by
    subst hy5; simp [updX, k27, h27]
  iapply w_put (os := os) (i := i) (s := { t with buf := t.buf ++ liCode 5 pc ++ liCode 6 (fi.fc.depthAt pc).toNat })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (w := encJ 0 ZERO)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX, g4.r0]; rfl) (by subst hy5; simp [updX]; try rfl) rfl (by simp only [List.length_append]; omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  rw [g5.r2]
  generalize ht5 : (exec (put (encJ 0 ZERO)) i { t with buf := t.buf ++ liCode 5 pc ++ liCode 6 (fi.fc.depthAt pc).toNat }).2 = t5
  have l5 : t5.buf.length = (t.buf.length + (liCode 5 pc).length + (liCode 6 (fi.fc.depthAt pc).toNat).length) + 1 := by
    rw [← ht5]; simp only [exec_put, List.length_append, List.length_cons, List.length_nil]
  have d5 : t5.deoptExit = t.deoptExit := by rw [← ht5]; simp only [exec_put]
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g6.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  ispecialize HG $$ HL
  have g7 : JcQ x y7 S fp pc nx := by subst hy7; jcq; exact g6
  have e19' : y6 19 = BitVec.ofNat 64 t.deoptExit := by rw [hc6 19 (by decide), e19]
  have e27' : y6 27 = BitVec.ofNat 64 ov := by rw [hc6 27 (by decide), e27]
  iapply w_patch (os := os) (i := i) (s := t5) (j := S + 32#64) (at_ := t5.buf.length - 1) (t := t.deoptExit)
    g7.r0 (by bv_omega) (by subst hy7; simp [updX, g6.r2])
    (by subst hy7; simp [updX]; rw [l5, sext_ofNat (by omega), addiw_m1 (by omega)]; congr 1)
    (by subst hy7; simp [updX, e19']) (by omega) hde (by subst hy7; simp [updX]; rfl) rfl $$ Hc [HG]
  · rw [g7.r2]; iexact HG
  iintro %y8 %hc8 HG
  have g8 := g7.clob hc8
  rw [g7.r2]
  generalize ht6 : (exec (patchTo (t5.buf.length - 1) t.deoptExit) i t5).2 = t6
  obtain ⟨l6, -, p6, d6, e6⟩ := patchTo_same (t5.buf.length - 1) t.deoptExit i t5
  rw [ht6] at l6 p6 d6 e6
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g8.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  ispecialize HG $$ HL
  have g9 : JcQ x y9 S fp pc nx := by subst hy9; jcq; exact g8
  have e27'' : y8 27 = BitVec.ofNat 64 ov := by rw [hc8 27 (by decide), hy7.symm]; simp [updX, e27']
  iapply w_patch (os := os) (i := i) (s := t6) (j := S + 32#64) (at_ := ov) (t := t6.buf.length)
    g9.r0 (by bv_omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX, e27''])
    (by subst hy9; simp [updX]; rw [sext_ofNat (by omega)]) (by omega) (by omega)
    (by subst hy9; simp [updX]; rfl) rfl $$ Hc [HG]
  · rw [g9.r2]; iexact HG
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  rw [g9.r2]
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcQ x y11 S fp pc nx := by subst hy11; exact g10
  have efin : (exec (stubTail pc ov) i t).2 = (exec (patchTo ov t6.buf.length) i t6).2 := by
    rw [← ht6, ← ht5]
    simp only [stubTail, exec_bind, exec_read, exec_get, exec_jumpBack, exec_patchHere, hfc]
    obtain ⟨dn, hdn⟩ : ∃ dn : Nat, fi.fc.depthAt pc = dn := ⟨_, (Int.toNat_of_nonneg hd).symm⟩
    rw [hdn, Int.toNat_natCast, exec_LI (by decide) _ (by omega) (by omega),
      exec_LI (by decide) _ (by omega) (by omega)]
    simp only [exec_put, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    rfl
  iapply K $$ %y11 %g11
  rw [efin]
  obtain ⟨-, -, p7, d7, e7⟩ := patchTo_same ov t6.buf.length i t6
  have p5 : t5.pcMap = t.pcMap := by rw [← ht5]; simp only [exec_put]
  have e5 : t5.epilogue = t.epilogue := by rw [← ht5]; simp only [exec_put]
  rw [p7, d7, e7, p6, d6, e6, p5, d5, e5]
  iframe HG Hsl Hsp HPM Hde Hep Hfb

set_option maxHeartbeats 8000000 in
/-- The deopt stub (`40006fac`) of the instruction at `pc`, which has guards. -/
theorem jc_stub {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc nx : Nat} {t : JS}
    (h : JcP x y S fp pc nx) (hfc : i.fc = fi.fc) (hg : t.guards ≠ [])
    (hgs : ∀ g ∈ t.guards, g < t.buf.length)
    (hpc : pc < fi.fc.len) (hd : 0 ≤ fi.fc.depthAt pc)
    (hl : t.buf.length + 7 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcQ x y' S fp pc nx⌝ -∗ jcW os S fp fi.fbP fb (exec (genStub pc) i t).2 -∗
        WP (AExpr.run ⟨&jit_compile+0x364#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x8e8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  rw [genStub_exec' pc i t hg]
  ihave ⟨%hg64, HW⟩ := jcW_guards $$ HW
  have hgl : 0 < t.guards.length := List.length_pos_iff.2 hg
  unfold jcW; icases HW with ⟨HG, HX⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  iapply w_put (os := os) (i := i) (s := t) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := encJ 0 ZERO)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]; rfl) (by subst hy1; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  simp only [exec_put]
  generalize ht1 : { t with buf := t.buf ++ [encJ 0 ZERO] } = t1
  have l1 : t1.buf.length = t.buf.length + 1 := by rw [← ht1]; simp
  have gs1 : t1.guards = t.guards := by rw [← ht1]
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g2.r2]; bv_omega)
  ispecialize HG $$ HL
  ihave ⟨Hn, HG⟩ := gbW_ng $$ HG
  sl_step Hc with Hn
  all_goals try (rw [g2.r2]; bv_omega)
  ispecialize HG $$ Hn
  sl_step Hc
  sl_step Hc
  rw [gs1, sext_ofNat (by omega)]
  sl_cases c
  · exfalso
    have e := slt_ofNat64 (a := 0) (b := t.guards.length) (by omega) (by omega)
    rw [g2.r0, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, e] at c; simp at c; first | omega | exact hg c | simp_all
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have k18 : y2 18 = y 18 := by rw [hc2 18 (by decide), ← hy1]; simp [updX]
  have g3 : JcP x y3 S fp pc nx := by
    subst hy3; exact JcP.mk15 (by jcb; exact g2) (by simp [updX, k18, h.r18]) (fun _ _ => rfl)
  iapply stub_loop (os := os) (i := i) (gs := t.guards) (L := t.buf.length + 1) (ov := t.buf.length)
    (fun g hg => by have := hgs g hg; omega) (by omega) hS (t.guards.length - 1) 0 y3 t1 (by omega) g3
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; rw [l1, sext_ofNat (by omega)])
    (by subst hy3; simp [updX]; rw [l1, sext_ofNat (by omega), addiw_m1 (by omega)]) gs1 l1 $$ Hc [HG HX]
  · unfold jcW
    isplitl [HG]
    · iexact HG
    iapply jcX_of (s := t) (by rw [← ht1]) (by rw [← ht1]) (by rw [← ht1]) $$ HX
  iintro %y4 %⟨h4, h427⟩ HW
  rw [List.drop_zero]
  obtain ⟨a1, -, a3, a4, a5⟩ := patchAll_same t.guards i t1
  iapply stub_tail (os := os) (i := i) (t := (exec (patchAll t.guards) i t1).2) h4 h427 hfc hpc hd
    (by rw [a1, l1]; omega) (by rw [a1, l1]; omega) (by rw [a4, ← ht1]; exact hde) hS hpm hfp
    $$ Hc HR HΦ Hfn HW
  unfold jcW; iexact K

theorem code_upd0 (ws : List W) (b : Addr) (i : Nat) (hi : i < ws.length) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws.set i w))) := by
  have := code_upd ws [] b i hi
  simp only [List.append_nil] at this
  exact this

set_option maxHeartbeats 8000000 in
/-- The loop at `40006a60` storing `-1` into `pc_map[j..e-1]`. -/
theorem pcm_loop {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (e : Nat)
    (hp : p.toNat + 4 * e < 2 ^ 64) (hpa : p.toNat % 16 = 0) :
    ∀ (m j : Nat) (y : Nat → BitVec 64) (P : List Int), j + m + 1 = e → e ≤ P.length →
      y 15 = p + BitVec.ofNat 64 (4 * j) → y 14 = p + BitVec.ofNat 64 (4 * e) →
      y 26 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ y', ⌜∀ r, r ≠ 15 → y' r = y r⌝ -∗
          bytesAt p rwPerm (codeBytes ((clrL j (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨&jit_compile+0x3a8#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x39c#64, y, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j y P hj hP h15 h14 h26
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := code_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · exfalso; apply c; rw [h14]; simp [updX, h15]; rw [← hj]; bv_omega
    iapply K $$ %_ %(fun r hr => by simp [updX, hr])
    ispecialize HB $$ Hw
    rw [h26, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
      ← List.map_set, show clrL j (0 + 1) P = P.set j (-1) from rfl]
    iexact HB
  | succ m ih =>
    intro j y P hj hP h15 h14 h26
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := code_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · ispecialize HB $$ Hw
      rw [h26, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
        ← List.map_set, show clrL j (m + 1 + 1) P = clrL (j + 1) (m + 1) (P.set j (-1)) from rfl]
      iapply ih (j + 1) _ (P.set j (-1)) (by omega) (by simp; omega)
        (by simp [updX, h15]; bv_omega) (by simp [updX, h14]) (by simp [updX, h26]) $$ Hc HB
      iintro %y' %hy' HB
      iapply K $$ %y' %(fun r hr => by rw [hy' r hr]; simp [updX, hr])
      iexact HB
    · exfalso; apply c; rw [h14]; simp [updX, h15]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `40006a70`: the loop test, `pc < fn->len`. -/
theorem jc_test {x y f : Nat → BitVec 64} {Φ : Byte → IP} {S fp : Addr} {fi : FnInfo} {pc : Nat}
    (h : JcH x y S fp pc) (hpc : pc < 2 ^ 31) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ fnRo fp fi -∗
      (∀ y', ⌜JcH x y' S fp pc⌝ -∗
        WP (AExpr.run ⟨if pc < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x3ac#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hfn K
  ihave %hpure := fnRo_pure $$ Hfn
  have hlen := hpure.1.2.1
  ihave #Hl := fnRo_len $$ Hfn
  sl_step Hc with Hl
  all_goals try (rw [h.r8]; done)
  all_goals try (rw [h.r8]; bv_omega)
  sl_step Hc
  have g1 : JcH x (updX y 15 (BitVec.ofNat 64 fi.fc.len)) S fp pc := by jch; exact h
  rw [h.r25, sext_ofNat (show fi.fc.len < 2 ^ 31 by omega), slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have c' : pc < fi.fc.len := by simpa using c
    rw [if_pos c'] at *
    iapply K $$ %_ %g1
  · have c' : ¬ pc < fi.fc.len := by simpa using c
    rw [if_neg c'] at *
    iapply K $$ %_ %g1

theorem gbW_pm {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} {P : List Int} :
    gbW os j fp dq sp s ⊢ gbW os j fp dq sp { s with pcMap := P } := .rfl

set_option maxHeartbeats 16000000 in
/-- `40006a28`: the end of an iteration, `pc_map[pc+1..nx-1] = -1`, then the loop test at `nx`. -/
theorem jc_end {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {S fp fbp : Addr}
    {fb : List Byte} {fi : FnInfo} {pc nx : Nat} {t : JS}
    (h : JcQ x y S fp pc nx) (hpn : pc < nx) (hnl : nx ≤ t.pcMap.length) (hnx : nx < 2 ^ 16)
    (hS : S.toNat % 16 = 0) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb t -∗
      (∀ y', ⌜JcH x y' S fp nx⌝ -∗ jcW os S fp fbp fb (exec (clearPcMap (pc + 1) (nx - pc - 1)) i t).2 -∗
        WP (AExpr.run ⟨if nx < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x364#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hfn HW K
  rw [exec_clearPcMap]
  unfold jcW jcX jPcMap mblock
  icases HW with ⟨HG, Hsl, Hsp, ⟨%p, Hpp, %hm, Hm1, Hm2, HB⟩, HDE, Hfb⟩
  sl_step Hc
  sl_step Hc
  rw [h.r25, addiw_p1 (by omega), h.r18, slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have c' : nx = pc + 1 := by simp at c; omega
    sl_step Hc
    have g0 : JcH x (updX (updX y 15 (BitVec.ofNat 64 (pc + 1))) 25 (y 18)) S fp nx := by
      rw [h.r18]; exact (h.upd _ (by decide)).toH
    iapply jc_test (fi := fi) (pc := nx) g0 (by omega) hfp $$ Hc Hfn
    iintro %y' %h' 
    iapply K $$ %y' %h'
    rw [show nx - pc - 1 = 0 by omega, show clrL (pc + 1) 0 t.pcMap = t.pcMap from rfl]
    isplitl [HG]
    · iapply gbW_pm; iexact HG
    iframe Hsl Hsp HDE Hfb
    iexists p; iframe Hpp Hm1 Hm2 HB
    ipureintro; exact hm
  · have c' : pc + 1 < nx := by simp at c; omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hpp
    all_goals try (rw [h.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : JcH x y1 S fp pc := by
      subst hy1; jch; exact ⟨h.r0, h.r2, h.r3, h.r8, h.r20, h.r21, h.r22, h.r25, h.r26, h.ro⟩
    have hl4 := codeBytes_length (t.pcMap.map (BitVec.ofInt 32))
    simp only [List.length_map] at hl4
    iapply pcm_loop (f := f) (Φ := Φ) p nx (by omega) hm.1 (nx - pc - 2) (pc + 1) y1 t.pcMap (by omega) hnl
      (by subst hy1; simp [updX, h.r9]; bv_omega)
      (by
        subst hy1; simp [updX, h.r25, h.r18, h.r0]
        have e4 : BitVec.ofNat 64 (4 * nx) = BitVec.ofNat 64 nx <<< 2 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have ha : (BitVec.ofNat 64 pc).toNat = pc := by simp; omega
        have hb : (BitVec.ofNat 64 nx).toNat = nx := by simp; omega
        rw [e4]
        generalize BitVec.ofNat 64 pc = a at ha ⊢
        generalize BitVec.ofNat 64 nx = b at hb ⊢
        have : a + 1#64 < b := by bv_omega
        have : b < 65536#64 := by bv_omega
        bv_decide)
      (by subst hy1; simp [updX, h.r26]) $$ Hc HB
    iintro %y2 %hy2 HB
    sl_step Hc
    have g2 : JcH x (updX y2 25 (y2 18)) S fp nx := by
      have e18 : y2 18 = BitVec.ofNat 64 nx := by
        rw [hy2 18 (by decide), ← h.r18]; subst hy1; simp [updX]
      rw [e18]; exact (g1.agree (by decide) hy2).setpc nx
    iapply jc_test (fi := fi) (pc := nx) g2 (by omega) hfp $$ Hc Hfn
    iintro %y' %h'
    iapply K $$ %y' %h'
    rw [show nx - pc - 2 + 1 = nx - pc - 1 by omega] at *
    ihave HG := gbW_pm (P := clrL (pc + 1) (nx - pc - 1) t.pcMap) $$ HG
    iframe HG Hsl Hsp HDE Hfb
    iexists p; simp only [clrL_length]; iframe Hpp Hm1 Hm2
    isplitr
    · ipureintro; refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
      rw [codeBytes_length]; simp [clrL_length]
    iexact HB

omit G in
theorem TL.genStep_exec (pc : Nat) (i : JIn) (s : JS) (h : TL i s) : TL i (exec (genStep pc) i s).2 := by
  have := TL.genStep_spec pc i s h
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this

omit G in
theorem genStub_keep (pc : Nat) (i : JIn) (t : JS) (hw : StW t) :
    (exec (genStub pc) i t).2.pcMap = t.pcMap ∧ (exec (genStub pc) i t).2.deoptExit = t.deoptExit ∧
      (exec (genStub pc) i t).2.epilogue = t.epilogue ∧ StW (exec (genStub pc) i t).2 := by
  have := triple_exec (genStub_spec pc (snap0 t) rfl) i t (pre_snap0 t hw)
  simpa using this

set_option maxHeartbeats 8000000 in
/-- After the code of an instruction (`jcK`'s target): the stub (if any guards), `pc_map` clearing and the
loop test. -/
theorem jc_post {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc nx : Nat} {t : JS}
    (h : JcP x y S fp pc nx) (hfc : i.fc = fi.fc) (hpn : pc < nx) (hnl : nx ≤ fi.fc.len)
    (hpl : t.pcMap.length = fi.fc.len) (hw : StW t) (hd : 0 ≤ fi.fc.depthAt pc)
    (hl : t.buf.length + 7 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcH x y' S fp nx⌝ -∗
        jcW os S fp fi.fbP fb (exec (clearPcMap (pc + 1) (nx - pc - 1)) i (exec (genStub pc) i t).2).2 -∗
        WP (AExpr.run ⟨if nx < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨if t.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x8e8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  ihave %hpure := fnRo_pure $$ Hfn
  have hlen := hpure.1.2.1
  obtain ⟨k1, -, -, k4⟩ := genStub_keep pc i t hw
  by_cases hg : t.guards = []
  · rw [show (if t.guards.length = 0 then (&jit_compile+0x364#64 : BitVec 64) else &jit_compile+0x8e8#64) = &jit_compile+0x364#64
      from if_pos (by simp [hg]), genStub_nil pc i t hg]
    iapply jc_end (fi := fi) h.toQ hpn (by omega) (by omega) hS hfp $$ Hc Hfn HW K
  · rw [show (if t.guards.length = 0 then (&jit_compile+0x364#64 : BitVec 64) else &jit_compile+0x8e8#64) = &jit_compile+0x8e8#64
      from if_neg (by simpa using hg)]
    have hpc : pc < fi.fc.len := by omega
    iapply jc_stub (i := i) h hfc hg hw.2 hpc hd hl hde hS hpm hfp $$ Hc HR HΦ Hfn HW
    iintro %y' %hq HW
    iapply jc_end (fi := fi) hq hpn (by rw [k1]; omega) (by omega) hS hfp $$ Hc Hfn HW K

end JuicySteak.Jit
