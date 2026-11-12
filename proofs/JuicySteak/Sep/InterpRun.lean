/-
The interpreter loop (`run`, inlined into `vm_call`): its state at the dispatch
(`40004834`), and the step back to it after an instruction (`4000496c`).
-/
import JuicySteak.Sep.Interp

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ### The VM stack -/

theorem vstk_add : ∀ (vs ws : List (BitVec 64)) (a : Addr),
    vstk a (vs ++ ws) ⊣⊢ vstk a vs ∗ vstk (a + BitVec.ofNat 64 (8 * vs.length)) ws
  | [], ws, a => by simp only [List.nil_append, vstk, List.length_nil, Nat.mul_zero, BitVec.add_zero]; exact emp_sep.symm
  | v :: vs, ws, a => by
    simp only [List.cons_append, vstk, List.length_cons]
    rw [show a + BitVec.ofNat 64 (8 * (vs.length + 1)) = a + 8 + BitVec.ofNat 64 (8 * vs.length) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (sep_congr .rfl (vstk_add vs ws (a + 8)))).trans
      ((sep_congr .rfl sep_assoc.symm).trans sep_assoc.symm)

theorem vstk_split {a b : Addr} (vs ws : List (BitVec 64)) (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a (vs ++ ws) ⊣⊢ vstk a vs ∗ vstk b ws := hb ▸ vstk_add vs ws a

/-- Values at `a` extend the lower roots `rs` at `B` right below `a`. -/
theorem vstk_roots {B a : Addr} (rs vs : List (BitVec 64)) (h : B.toNat + 8 * rs.length = a.toNat) :
    vstk B rs ∗ vstk a vs ⊣⊢ vstk B (rs ++ vs) :=
  (vstk_split rs vs (by
    have := a.isLt
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)).symm

theorem vstk_one {a : Addr} {v : BitVec 64} : vstk a [v] ⊣⊢ ptsN a (.own 1) rwPerm 8 v ∗ □ valOk v := by
  simp only [vstk]; exact sep_congr .rfl sep_emp

theorem vstk_slots : ∀ (vs : List (BitVec 64)) (a : Addr), vstk a vs ⊢ slots a vs.length
  | [], _ => .rfl
  | v :: vs, a => by
    simp only [vstk, slots, List.length_cons]
    iintro ⟨H, -, Hs⟩
    isplitl [H]; · iexists v; iexact H
    iapply vstk_slots vs (a + 8) $$ Hs

theorem vstk_valOk : ∀ (vs : List (BitVec 64)) (a : Addr),
    vstk a vs ⊢ vstk a vs ∗ □ [∗list] v ∈ vs, valOk v
  | [], _ => by simp only [vstk, BigSepL.bigSepL_nil]; iintro H; iframe H; imodintro; iempintro
  | v :: vs, a => by
    simp only [vstk, BigSepL.bigSepL_cons]
    iintro ⟨H, #Hv, Hs⟩
    ihave ⟨Hs, #Hvs⟩ := vstk_valOk vs (a + 8) $$ Hs
    iframe H Hs
    isplitr; · iexact Hv
    isplitr; · iexact Hv
    iexact Hvs

/-- Access to entry `i` of the VM stack. -/
theorem vstk_get : ∀ (vs : List (BitVec 64)) (i : Nat) (a : Addr) (h : i < vs.length),
    vstk a vs ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗ □ valOk vs[i] ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ vstk a (vs.set i w))
  | v :: vs, 0, a, _ => by
    simp only [vstk, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨H, #Hv, Hs⟩
    iframe H; isplitr; · iexact Hv
    iintro %w H #Hw
    iframe H Hs; iexact Hw
  | v :: vs, i + 1, a, h => by
    simp only [vstk, List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨H, #Hv, Hs⟩
    rw [show a + BitVec.ofNat 64 (8 * (i + 1)) = a + 8 + BitVec.ofNat 64 (8 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    ihave ⟨Hi, #Hvi, Hcl⟩ := vstk_get vs i (a + 8) (by simp at h; omega) $$ Hs
    iframe Hi; isplitr; · iexact Hvi
    iintro %w Hw #Hww
    iframe H; isplitr; · iexact Hv
    iapply Hcl $$ Hw Hww

/-! ### Function objects in the heap -/

/-- The mutable part of a live function. -/
theorem rtWorld_fn {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnBody p fi ∗ (fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hb
  iintro Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iapply rtWorld_open.2
  iexists os; iframe

/-- The constants of a live function are valid. -/
theorem rtWorld_consts {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ rtWorld ∗ □ [∗list] v ∈ fi.consts, valOk v := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, #Hjo, Hn, #Hcs⟩
  isplitl [Hcl Hfb Hc Hl Hd Hj Hn]
  · iapply Hcl
    iexists fb, calls, loops, deopts, j, nj
    iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs
  iexact Hcs

/-- Access to the feedback byte at `pc` of a live function. -/
theorem rtWorld_fb {p : Addr} {fi : FnInfo} {pc : Nat} (hpc : pc < fi.fc.len) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ b : Byte, (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b⟩ ∗
      (∀ b', (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b'⟩ -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, #Hjo, Hn, #Hcs⟩
  ihave ⟨Hx, Hw⟩ := bytesQ_write fb pc fi.fbP (by omega) $$ Hfb
  iexists fb.getD pc 0
  iframe Hx
  iintro %b' Hx
  ihave Hfb := Hw $$ %b' Hx
  iapply Hcl
  iexists fb.set pc b', calls, loops, deopts, j, nj
  iframe; isplitr; · ipureintro; simp [hfb]
  isplitr; · iexact Hjo
  iexact Hcs

/-! ### The loop state -/

/-- The spills of `vm_call_body`'s shrink-wrapped prologue (up to `+0xa4`). -/
def vcSvL : List (Nat × Nat) := spillsIn &vm_call_body &vm_call_body+0xa4

/-- The spills `vm_call` adds on the way into the loop (`vm_call+0x188`–`0x1a0`). -/
def vcDeoptL : List (Nat × Nat) := spillsIn &vm_call_body+0x188 &vm_call_body+0x1a0

/-- `vm_call`'s spill slots, holding the caller's callee-saved registers and `ra`
(as read off the code). -/
def vcSaved (s : Addr) (x : Nat → BitVec 64) : IP := savedAt s x (vcSvL ++ vcDeoptL)

/-- The registers the interpreter loop may change: all but `tp` (and the indices past `x31`). -/
def loopRegs : List Nat :=
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31]

omit G HG in
theorem mem_lr {j : Nat} (h1 : j < 32) (h2 : j ≠ 4) : j ∈ loopRegs := by
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega

omit G HG in
theorem lr_of_cs {j : Nat} (h : j ∈ 1 :: callerSaved) : j ∈ loopRegs := by
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  exact mem_lr (by omega) (by omega)

/-- `Clobbers x (updX … y …) loopRegs` from `Clobbers x y loopRegs`. -/
macro "lclob " h:term : tactic =>
  `(tactic| repeat' (first | refine clob_upd ?_ (mem_lr (by decide) (by decide)) | exact $h))

/-- The registers of the interpreter loop at `pc`, with `sl` values on the VM stack. -/
structure RS (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc sl : Nat) : Prop where
  h0 : y 0 = 0
  h3 : y 3 = gpAddr
  h4 : Clobbers x y loopRegs
  h2 : y 2 = x 2 - 160
  h9 : y 9 = a
  h19 : y 19 = optA
  h20 : y 20 = fi.fbP
  h21 : y 21 = a + BitVec.ofNat 64 (8 * sl)
  h22 : y 22 = BitVec.ofNat 64 pc
  h23 : y 23 = p
  h24 : y 24 = &op_operand_bytes+0xb4#64
  h25 : y 25 = 41#64
  h26 : y 26 = fi.codeP
  h27 : y 27 = &op_operand_bytes#64

/-- The interpreter loop's resources besides the VM stack. -/
def rsFr (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p a : Addr) : IP := iprop(
  slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
  word8 (x 2 - 128) ∗ slots (x 2 - 120) 2 ∗ vcSaved (x 2 - 160) x ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ vmWorld nj (d + 1) ∗
  vcKR x f nj d m Φ)

/-- The resources of the interpreter loop at `pc` with locals `ls`, operand stack `st` and `n`
free VM stack words, in the activation `vm_call(callee, a, …)` called with `x`. -/
def rsRes (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr)
    (pc : Nat) (ls st : List (BitVec 64)) (n : Nat) : IP := iprop(
  ⌜ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
    ls.length + st.length + n = m⌝ ∗
  vstk a (ls ++ st) ∗ slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n ∗
  rsFr x f nj d m Φ p a)

/-- The interpreter's persistent context. -/
def rcx (pm : Perm) (Φ : Byte → IP) (E : Addr) (ob : List Byte) (p : Addr) (fi : FnInfo) : IP := iprop(
  □ rtCtx pm ∗ □ Φ 1 ∗ □ vmRo E ob ∗ □ objAt p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk v) ∗
  □ JH ∗ □ ▷ VC)

instance {pm Φ E ob p fi} : Persistent (rcx pm Φ E ob p fi) := by unfold rcx; infer_instance

theorem rcx_open {pm Φ E ob p fi} : rcx pm Φ E ob p fi ⊢
    □ rtCtx pm ∗ □ Φ 1 ∗ □ vmRo E ob ∗ □ objAt p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk v) ∗
      □ JH ∗ □ ▷ VC := .rfl

/-- The interpreter loop at its dispatch `40004834`, in the current heap epoch. -/
def runLoopAt (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr) :
    IP :=
  iprop(∀ (y g : Nat → BitVec 64) (pc : Nat) (ls st : List (BitVec 64)) (n : Nat),
    ⌜RS x y fi p a pc (ls.length + st.length) ∧ FKeep f g⌝ -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
    WP (AExpr.run ⟨&vm_call_body+0x1e0#64, y, g⟩) {{ Φ }})

/-- The interpreter loop at its dispatch, in any later heap epoch (calls may end the epoch). -/
def runLoop (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr) :
    IP :=
  iprop(∀ HG' : HeapGS, epT HG HG' [] -∗ runLoopAt (HG := HG') x f nj d m Φ p fi a)

theorem runLoop_intro {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} : (∀ HG' : HeapGS, epT HG HG' [] -∗ runLoopAt (HG := HG') x f nj d m Φ p fi a) ⊢
      runLoop x f nj d m Φ p fi a := by
  unfold runLoop; exact .rfl

theorem runLoop_here {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} : runLoop x f nj d m Φ p fi a ⊢ runLoopAt x f nj d m Φ p fi a := by
  unfold runLoop
  iintro H
  iapply H $$ %HG
  iapply epT_refl

theorem runLoop_hereL {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} : ▷ runLoop x f nj d m Φ p fi a ⊢ ▷ runLoopAt x f nj d m Φ p fi a := by
  iintro H !>
  iapply runLoop_here $$ H

theorem runLoop_epoch {HG1 : HeapGS} {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr}
    {fi : FnInfo} {a : Addr} {R : List (BitVec 64)} :
    epT HG HG1 R ⊢ runLoop (HG := HG) x f nj d m Φ p fi a -∗ runLoop (HG := HG1) x f nj d m Φ p fi a := by
  unfold runLoop
  iintro #T H %HG' #T'
  iapply H $$ %HG'
  iapply epT_trans (HG := HG) (HG' := HG1) (HG'' := HG') $$ [] T'
  iapply epT_mono (HG := HG) (HG' := HG1) (fun _ h => by cases h) $$ T

theorem runLoop_epochL {HG1 : HeapGS} {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr}
    {fi : FnInfo} {a : Addr} {R : List (BitVec 64)} :
    epT HG HG1 R ⊢ ▷ runLoop (HG := HG) x f nj d m Φ p fi a -∗ ▷ runLoop (HG := HG1) x f nj d m Φ p fi a := by
  iintro #T H !>
  iapply runLoop_epoch (HG := HG) (HG1 := HG1) $$ T H

theorem rcx_epoch {HG1 : HeapGS} {pm : Perm} {Φ : Byte → IP} {E : Addr} {ob : List Byte} {p : Addr}
    {fi : FnInfo} {R : List (BitVec 64)} :
    epT HG HG1 R ⊢ rcx (HG := HG) pm Φ E ob p fi -∗ rcx (HG := HG1) pm Φ E ob p fi := by
  unfold rcx
  iintro #T #⟨HC, HΦ, HR, Ho, Hcs, HJ, HV⟩
  ihave #Ho' := epT_fn (HG := HG) (HG' := HG1) $$ T Ho
  ihave #Hcs' := epT_consts (HG := HG) (HG' := HG1) $$ T Ho Hcs
  iframe HC HΦ HR Ho' Hcs' HJ HV

/-- `op_operand_bytes` at `4000fa20`. -/
def opArgTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)

omit G HG in
theorem opArgTbl_img : (postText.drop 6868).take (tblB opArgTbl 45).length = tblB opArgTbl 45 := by
  decide +kernel

omit G HG in
theorem opSize_lt {op : Nat} : opSize op ≤ 3 := by unfold opSize opArgBytes; split <;> (try split) <;> omega

omit G HG in
theorem shl2_ofNat (k : Nat) : BitVec.ofNat 64 k <<< (2#6) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

/-- Facts about the activation fixed by `vm_call`'s entry: the function is well-formed and
its frame (`nlocals + maxStack` words at `a`) fits below `vm_stack_end`. -/
structure Fix (fi : FnInfo) (a E : Addr) (m : Nat) : Prop where
  wf : fi.fc.CodeWF
  ncs : fi.consts.length = fi.fc.nconsts
  al : a.toNat % 8 = 0
  top : a.toNat + 8 * m = E.toNat
  E38 : E.toNat ≤ 2 ^ 38
  fits : fi.fc.nlocals + fi.fc.maxStack ≤ m
  tg : fi.fc.TgtWF fi.tgts

theorem objAt_fn {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.fc.CodeWF ∧ fi.nparams ≤ fi.fc.nlocals ∧ fi.consts.length = fi.fc.nconsts ∧
      fi.tgts.length = fi.fc.len ∧ fi.constsP.toNat % 8 = 0 ∧ fi.depthP.toNat % 2 = 0 ∧
      fi.fc.WalkWF ∧ fi.fc.TgtWF fi.tgts⌝ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨%h, -⟩, -⟩
  ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- A byte of a live function's code. -/
theorem code_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    objAt p (.fn fi) ⊢ (fi.codeP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.fc.code.getD i 0⟩ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  iexact Hb

theorem objAt_al {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ ⌜p.toNat % 16 = 0 ∧ p.toNat < 2 ^ 38⌝ := by
  unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.2⟩

/-- A constant of a live function. -/
theorem const_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    objAt p (.fn fi) ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 fi.consts[i] := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, Hp, -, -, -, -, -, Hc, -⟩, -⟩
  iframe Hp
  have e := arr_elem (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hc
  iexact Hb

omit G HG in
/-- The decoded `u16` operand, scaled by 8. -/
theorem u16_bv (b1 b2 : Byte) :
    (BitVec.setWidth 64 b2 <<< (8#6) ||| BitVec.setWidth 64 b1) <<< (3#6) =
      BitVec.ofNat 64 (8 * (b1.toNat + 256 * b2.toNat)) := by
  have h1 := b1.isLt; have h2 := b2.isLt
  have e : BitVec.ofNat 64 (8 * (b1.toNat + 256 * b2.toNat)) =
      8#64 * (BitVec.setWidth 64 b1 + 256#64 * BitVec.setWidth 64 b2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
  rw [e]; bv_decide

theorem vstk_push {a b : Addr} {vs : List (BitVec 64)} {v : BitVec 64}
    (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a vs ∗ ptsN b (.own 1) rwPerm 8 v ∗ □ valOk v ⊢ vstk a (vs ++ [v]) := by
  refine .trans ?_ (vstk_split vs [v] hb).2
  exact sep_mono .rfl vstk_one.2

theorem vstk_pop {a b : Addr} {vs : List (BitVec 64)} {v : BitVec 64}
    (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a (vs ++ [v]) ⊢ vstk a vs ∗ ptsN b (.own 1) rwPerm 8 v ∗ □ valOk v :=
  (vstk_split vs [v] hb).1.trans (sep_mono .rfl vstk_one.1)

/-- Read entry `i` of the VM stack. -/
theorem vstk_read {a : Addr} (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    vstk a vs ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗ □ valOk vs[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] -∗ vstk a vs) := by
  iintro H
  ihave ⟨Hp, #Hv, Hcl⟩ := vstk_get vs i a h $$ H
  iframe Hp; isplitr; · iexact Hv
  iintro Hp
  ihave H := Hcl $$ %vs[i] Hp Hv
  rw [List.set_getElem_self]
  iexact H

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

set_option maxHeartbeats 8000000 in
/-- `4000496c`: advance `pc` past the instruction `op = s0` and loop. -/
theorem run_adv {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : RS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)) (hop : fi.fc.byte pc < 45)
    (hpc : pc + opSize (fi.fc.byte pc) < 65536) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a (pc + opSize (fi.fc.byte pc)) ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x318#64, y, g⟩) {{ Φ }} := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hrs
  unfold rcx
  iintro #⟨HC, HΦ, HR, Ho, Hcs, HJ, HV⟩ IH Hs
  ihave IH := runLoop_hereL $$ IH
  unfold runLoopAt
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 6868 _ opArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 45 _ hop (&_etext#64 + BitVec.ofNat 64 6868)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * fi.fc.byte pc)) (by bv_omega) $$ HT
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [h27, h8, shl2_ofNat]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply IH $$ %w %g %(pc + opSize (fi.fc.byte pc)) %ls %st %n [] Hs
  ipureintro
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg⟩
  all_goals subst hw
  all_goals first | (guard_target =~ Clobbers _ _ _; lclob h4; done) | sl_simp
  all_goals try assumption
  rw [h22]
  have hk : opArgTbl (fi.fc.byte pc) = BitVec.ofNat 32 (opArgBytes (fi.fc.byte pc)) := rfl
  rw [hk]
  have := @opSize_lt (fi.fc.byte pc)
  unfold opSize at hpc this ⊢
  generalize opArgBytes (fi.fc.byte pc) = k at hpc this ⊢
  have hP : (BitVec.ofNat 64 pc) < 65536#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [show pc + (1 + k) = pc + (1 + k) from rfl, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 pc = P at hP ⊢
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;> bv_decide

omit G HG in
theorem pop1 {st : List (BitVec 64)} (h : 1 ≤ st.length) : ∃ s v, st = s ++ [v] := by
  rcases List.eq_nil_or_concat st with rfl | ⟨s, v, rfl⟩
  · simp at h
  · exact ⟨s, v, by simp⟩

theorem slots_take1 {b c : Addr} {n : Nat} (hc : c = b + 8) :
    slots b (n + 1) ⊢ (∃ w : BitVec 64, ptsN b (.own 1) rwPerm 8 w) ∗ slots c n := hc ▸ slots_succ.1

theorem slots_give1 {b c : Addr} {n : Nat} {w : BitVec 64} (hc : c = b + 8) :
    ptsN b (.own 1) rwPerm 8 w ∗ slots c n ⊢ slots b (n + 1) := by
  subst hc; iintro ⟨H, Hs⟩; iapply slots_succ.2; iframe Hs; iexists w; iexact H

theorem rsFr_globals {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p a : Addr} :
    rsFr x f nj d m Φ p a ⊢ globalsInv ∗ (globalsInv -∗ rsFr x f nj d m Φ p a) := by
  unfold rsFr
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG; iintro HG; iframe H1 H2 H3 H4 H5 H6 H7 HK
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe

theorem rsFr_world {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p a : Addr} :
    rsFr x f nj d m Φ p a ⊢ rtWorld ∗ (rtWorld -∗ rsFr x f nj d m Φ p a) := by
  unfold rsFr
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HW; iintro HW; iframe H1 H2 H3 H4 H5 H6 H7 HK
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe

/-- Read the type word of a live object while running. -/
theorem rsRes_ty {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo} {a : Addr}
    {pc : Nat} {ls st : List (BitVec 64)} {n : Nat} {q : Addr} {k : Kind} :
    ⊢ rsRes x f nj d m Φ p fi a pc ls st n -∗ objAt q k -∗
      ∃ dq, ptsN q dq rwPerm 4 k.code ∗ (ptsN q dq rwPerm 4 k.code -∗ rsRes x f nj d m Φ p fi a pc ls st n) := by
  iintro Hs #Ho
  unfold rsRes
  icases Hs with ⟨%hs, Hst, Hsl, Hfr⟩
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  icases rtWorld_ty $$ HW Ho with ⟨%dq, Ht, Hret⟩
  iexists dq; iframe Ht
  iintro Ht
  ihave HW := Hret $$ Ht
  ihave Hfr := Hfc $$ HW
  iframe; ipureintro; exact hs

/-- Read global `i`. -/
theorem globals_get {i : Nat} (h : i < 4096) :
    globalsInv ⊢ ∃ v, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v ∗ □ valOk v ∗
      (ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have hi : i < vals.length := by omega
  ihave ⟨Hp, Hcl⟩ := args_elem vals i gVals hi $$ Hv
  ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  iexists vals[i]
  iframe Hp; isplitr; · iexact Hvi
  iintro Hp
  ihave Hv := Hcl $$ Hp
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact hl
  isplit <;> iassumption

/-- Write global `i`. -/
theorem globals_put {i : Nat} (h : i < 4096) :
    globalsInv ⊢ ∃ v, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v ∗
      ∀ w, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ globalsInv := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have hi : i < vals.length := by omega
  ihave Hv := (show bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ⊢
    bytesQ gVals (.own 1) rwPerm (wordsBytes vals ++ []) by rw [List.append_nil]) $$ Hv
  ihave ⟨Hp, Hcl⟩ := arr_set vals [] i gVals hi $$ Hv
  iexists vals[i]
  iframe Hp
  iintro %w Hp #Hw
  ihave Hv := Hcl $$ %w Hp
  rw [List.append_nil]
  ihave #Hvs' := valOks_set vals i w hi $$ [Hvs]
  · iframe Hvs; iexact Hw
  iexists ns, rest, vals.set i w
  iframe; isplitr; · ipureintro; simp [hl]
  isplit <;> iassumption

/-- At an opcode's handler: `a3 = code + pc`, `s0 = op`. -/
structure DS (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc sl : Nat) : Prop
    extends RS x y fi p a pc sl where
  h13 : y 13 = fi.codeP + BitVec.ofNat 64 pc
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)

/-- Close an `RS` goal after a handler's steps. -/
macro "rs_close " hw:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← $hw:ident] <;>
  first | (guard_target =~ Clobbers _ _ _; lclob (by assumption); done) | sl_simp <;>
  first | with_reducible assumption |
    ((try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set]); bv_omega)))

omit G HG in
theorem depth_pc {fc : FnCode} {pc k : Nat} (h : fc.depthAt pc = k) : pc < fc.len := by
  unfold FnCode.depthAt at h; split at h <;> omega

omit G HG in
theorem wf_at {fc : FnCode} {pc k : Nat} (hw : fc.CodeWF) (h : fc.depthAt pc = k) : fc.InstWF pc k := by
  have := hw.2.2.2.2.2 pc (by omega)
  rwa [h] at this

set_option maxHeartbeats 8000000 in
/-- `GET_LOCAL i` (`40004b38`). -/
theorem op_get_local {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.GET_LOCAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x4e4#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  unfold FnCode.InstWF FnCode.effect at hw
  simp only [hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw
  simp at hw
  obtain ⟨hlen, -, hd1, -, hidx, hnext, -⟩ := hw
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  ihave ⟨Hl, #Hlv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hl
  case haa => rw [h9, u16_bv]; rfl
  case hal => have := hfx.al; bv_omega
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := Hvc $$ Hl
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hlv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[fi.fc.u16 (pc + 1)]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.GET_LOCAL] using hnext, hd1, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `POP` (`&vm_call_body+0x43c`). -/
theorem op_pop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.POP) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x43c#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, -⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc
  sl_step Hc
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.POP = 1 from rfl]
  isplitr
  · ipureintro; simp at hm hnext hsm ⊢
    exact ⟨hls, by simpa using hnext, by omega, by omega⟩
  iframe Hv Hfr Hsl

set_option maxHeartbeats 8000000 in
/-- `DUP` (`&vm_call_body+0x444`). -/
theorem op_dup {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.DUP) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x444#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hu : ls.length + st.length - 1 < (ls ++ st).length := by simp; omega
  ihave ⟨Ht, #Htv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := Hvc $$ Ht
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Htv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[ls.length + st.length - 1]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.DUP = 1 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `DUP2` (`&vm_call_body+0x50c`). -/
theorem op_dup2 {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.DUP2) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x50c#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by have := hfx.fits; omega⟩
  have hu1 : ls.length + st.length - 1 < (ls ++ st).length := by simp; omega
  have hu2 : ls.length + st.length - 2 < (ls ++ st).length := by simp; omega
  ihave ⟨Ht, #Htv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu1 $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := Hvc $$ Ht
  ihave ⟨Ht, #Huv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu2 $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := Hvc $$ Ht
  ihave ⟨⟨%w1, Hw1⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  ihave ⟨⟨%w2, Hw2⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw1]
  · iframe Hv Hw1; iexact Huv
  ihave Hv := vstk_push (a := a) (vs := ls ++ st ++ [(ls ++ st)[ls.length + st.length - 2]])
    (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ [Hv Hw2]
  · iframe Hv Hw2; iexact Htv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[ls.length + st.length - 2], (ls ++ st)[ls.length + st.length - 1]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.DUP2 = 1 from rfl]
  rw [show ∀ u v : BitVec 64, ls ++ (st ++ [u, v]) = ls ++ st ++ [u] ++ [v] by simp]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `SET_LOCAL` (`&vm_call_body+0x41c`). -/
theorem op_set_local {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.SET_LOCAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x41c#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  have hidx : fi.fc.u16 (pc + 1) < fi.fc.nlocals := hw.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_LOCAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  ihave ⟨Hl, -, Hvc⟩ := vstk_get (ls ++ st) _ a hu $$ Hv
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hl
  case haa => rw [h9, u16_bv]; rfl
  case hal => have := hfx.al; bv_omega
  sl_step Hc
  sl_step Hc
  ihave Hv := Hvc $$ %v Hl Htv
  rw [List.set_append_left _ _ (by omega)]
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls.set (fi.fc.u16 (pc + 1)) v) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.SET_LOCAL = 3 from rfl]
  isplitr
  · ipureintro; simp only [List.length_set]
    exact ⟨hls, by omega, by omega, by omega⟩
  rw [List.length_set]
  iframe Hv Hfr Hsl

set_option maxHeartbeats 8000000 in
/-- `CONST` (`&vm_call_body+0x454`). -/
theorem op_const {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.CONST) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x454#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < fi.consts.length := by
    rw [hfx.ncs]; exact hw.2.2.2.2.2.2.1 (by rw [hop])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave ⟨#Hcp, #Hk⟩ := const_cell hidx $$ Ho
  ihave #Hkv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hidx)) $$ Hcs
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  ihave %hfn := objAt_fn $$ Ho
  ihave %hpa := objAt_al $$ Ho
  sl_step Hc with Hcp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hkv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [fi.consts[fi.fc.u16 (pc + 1)]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.CONST = 3 from rfl]
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `GET_GLOBAL` (`&vm_call_body+0x4b4`). -/
theorem op_get_global {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.GET_GLOBAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x4b4#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.GET_GLOBAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave ⟨HG, Hfr⟩ := rsFr_globals $$ Hfr
  ihave ⟨%v, Hg, #Hgv, Hgc⟩ := globals_get hidx $$ HG
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave HG := Hgc $$ Hg
  ihave Hfr := Hfr $$ HG
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hgv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [v]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.GET_GLOBAL = 3 from rfl]
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `SET_GLOBAL` (`&vm_call_body+0x524`). -/
theorem op_set_global {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.SET_GLOBAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x524#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_GLOBAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  ihave ⟨HG, Hfr⟩ := rsFr_globals $$ Hfr
  ihave ⟨%u, Hg, Hgc⟩ := globals_put hidx $$ HG
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  sl_step Hc
  ihave HG := Hgc $$ %v Hg Htv
  ihave Hfr := Hfr $$ HG
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.SET_GLOBAL = 3 from rfl]
  isplitr
  · ipureintro
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr Hsl

end run
end JuicySteak.Sep
