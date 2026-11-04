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
  iframe Hb
  iintro Hb
  ihave HH := Hcl $$ Hb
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

/-- `vm_call`'s spill slots (`sp + 56 .. sp + 160`), holding the caller's callee-saved
registers and `ra`. -/
def vcSaved (s : Addr) (x : Nat → BitVec 64) : IP := iprop(
  ptsN (s + 56) (.own 1) rwPerm 8 (x 27) ∗ ptsN (s + 64) (.own 1) rwPerm 8 (x 26) ∗
  ptsN (s + 72) (.own 1) rwPerm 8 (x 25) ∗ ptsN (s + 80) (.own 1) rwPerm 8 (x 24) ∗
  ptsN (s + 88) (.own 1) rwPerm 8 (x 23) ∗ ptsN (s + 96) (.own 1) rwPerm 8 (x 22) ∗
  ptsN (s + 104) (.own 1) rwPerm 8 (x 21) ∗ ptsN (s + 112) (.own 1) rwPerm 8 (x 20) ∗
  ptsN (s + 120) (.own 1) rwPerm 8 (x 19) ∗ ptsN (s + 128) (.own 1) rwPerm 8 (x 18) ∗
  ptsN (s + 136) (.own 1) rwPerm 8 (x 9) ∗ ptsN (s + 144) (.own 1) rwPerm 8 (x 8) ∗
  ptsN (s + 152) (.own 1) rwPerm 8 (x 1))

/-- The registers of the interpreter loop at `pc`, with `sl` values on the VM stack. -/
structure RS (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc sl : Nat) : Prop where
  h0 : y 0 = 0
  h3 : y 3 = gpAddr
  h4 : y 4 = x 4
  h2 : y 2 = x 2 - 160
  h9 : y 9 = a
  h19 : y 19 = optA
  h20 : y 20 = fi.fbP
  h21 : y 21 = a + BitVec.ofNat 64 (8 * sl)
  h22 : y 22 = BitVec.ofNat 64 pc
  h23 : y 23 = p
  h24 : y 24 = 0x4000fac8#64
  h25 : y 25 = 41#64
  h26 : y 26 = fi.codeP
  h27 : y 27 = 0x4000fa20#64

/-- The interpreter loop's resources besides the VM stack. -/
def rsFr (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p a : Addr) : IP := iprop(
  slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
  word8 (x 2 - 128) ∗ word8 (x 2 - 120) ∗ vcSaved (x 2 - 160) x ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ vmWorld nj (d + 1) ∗
  vcK x f nj d m Φ)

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

/-- The interpreter loop at its dispatch `40004834`. -/
def runLoop (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr) : IP :=
  iprop(∀ (y g : Nat → BitVec 64) (pc : Nat) (ls st : List (BitVec 64)) (n : Nat),
    ⌜RS x y fi p a pc (ls.length + st.length) ∧ FKeep f g⌝ -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
    WP (AExpr.run ⟨0x40004834#64, y, g⟩) {{ Φ }})

/-- `op_operand_bytes` at `4000fa20`. -/
def opArgTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)

omit G HG in
theorem opArgTbl_img : (postText.drop 6572).take (tblB opArgTbl 42).length = tblB opArgTbl 42 := by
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
  E38 : E.toNat < 2 ^ 38
  fits : fi.fc.nlocals + fi.fc.maxStack ≤ m

theorem objAt_fn {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.fc.CodeWF ∧ fi.nparams ≤ fi.fc.nlocals ∧ fi.consts.length = fi.fc.nconsts ∧
      fi.tgts.length = fi.fc.len⌝ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, %h, -⟩
  ipureintro; exact h

/-- A byte of a live function's code. -/
theorem code_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    objAt p (.fn fi) ⊢ (fi.codeP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.fc.code.getD i 0⟩ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  iexact Hb

/-- A constant of a live function. -/
theorem const_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    objAt p (.fn fi) ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 fi.consts[i] := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, Hp, -, -, -, -, -, Hc, -⟩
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
    (h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)) (hop : fi.fc.byte pc < 42)
    (hpc : pc + opSize (fi.fc.byte pc) < 65536) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a (pc + opSize (fi.fc.byte pc)) ls st n -∗
      WP (AExpr.run ⟨0x4000496c#64, y, g⟩) {{ Φ }} := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hrs
  unfold rcx runLoop
  iintro #⟨HC, HΦ, HR, Ho, Hcs, HJ, HV⟩ IH Hs
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 6572 _ opArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 42 _ hop (0x4000e074#64 + BitVec.ofNat 64 6572)
    (0x4000fa20#64 + BitVec.ofNat 64 (4 * fi.fc.byte pc)) (by bv_omega) $$ HT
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
  all_goals subst hw; sl_simp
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

/-- At an opcode's handler: `a3 = code + pc`, `s0 = op`. -/
structure DS (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc sl : Nat) : Prop
    extends RS x y fi p a pc sl where
  h13 : y 13 = fi.codeP + BitVec.ofNat 64 pc
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)

/-- Close an `RS` goal after a handler's steps. -/
macro "rs_close " hw:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← $hw:ident] <;> sl_simp <;>
  first | assumption | (simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega)))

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
      WP (AExpr.run ⟨0x40004b38#64, y, g⟩) {{ Φ }} := by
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
  sl_step Hc with Hw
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

end run
end JuicySteak.Sep
