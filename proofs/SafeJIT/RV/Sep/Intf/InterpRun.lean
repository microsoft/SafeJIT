import SafeJIT.Holds
import SafeJIT.RV.Sep.Interp
import SafeJIT.Sep.Model.InterpRun

/-! The interface of `SafeJIT.Sep.InterpRun`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ### The VM stack -/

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
/-- The interpreter loop's resources besides the VM stack, in the call of `p` with the
arguments `vs`. -/
def rsFrV (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p a : Addr) (vs : List (BitVec 64)) :
    IP := iprop(
  slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
  word8 (x 2 - 128) ∗ slots (x 2 - 120) 2 ∗ vcSaved (x 2 - 160) x ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ vmWorld nj (d + 1) ∗
  vcKR x f nj d p vs m Φ)
/-- The interpreter loop's resources besides the VM stack, at the frame `⟨pc, ls, st⟩`, which the
bytecode reaches from the entry frame of the call. -/
def rsFr (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr)
    (pc : Nat) (ls st : List (BitVec 64)) : IP := iprop(
  ∃ vs : List (BitVec 64), ⌜Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨pc, ls, st⟩⌝ ∗
    rsFrV x f nj d m Φ p a vs)
/-- Advance the frame of the loop's resources along the bytecode. -/
theorem rsFr_steps {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc pc' : Nat} {ls st ls' st' : List (BitVec 64)}
    (h : Bc.Steps fi.fc fi.consts ⟨pc, ls, st⟩ ⟨pc', ls', st'⟩) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rsFr x f nj d m Φ p fi a pc' ls' st' := by
  unfold rsFr
  iintro ⟨%vs, %hs, H⟩
  iexists vs; iframe H; ipureintro; exact hs.trans h
theorem rsFr_step {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc pc' : Nat} {ls st ls' st' : List (BitVec 64)}
    (h : Bc.Step fi.fc fi.consts ⟨pc, ls, st⟩ ⟨pc', ls', st'⟩) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rsFr x f nj d m Φ p fi a pc' ls' st' :=
  rsFr_steps (.single h)
theorem rsFr_stepE {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc pc' : Nat} {ls st ls' st' : List (BitVec 64)} {t : Bc.St}
    (h : Bc.Step fi.fc fi.consts ⟨pc, ls, st⟩ t) (e : t = ⟨pc', ls', st'⟩) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rsFr x f nj d m Φ p fi a pc' ls' st' :=
  rsFr_step (e ▸ h)
theorem rsFr_stepE2 {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc pc' : Nat} {ls st ls' st' : List (BitVec 64)} {s t : Bc.St}
    (h : Bc.Step fi.fc fi.consts s t) (e0 : s = ⟨pc, ls, st⟩) (e : t = ⟨pc', ls', st'⟩) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rsFr x f nj d m Φ p fi a pc' ls' st' :=
  rsFr_step (e0 ▸ e ▸ h)
theorem rsFr_intro {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st vs : List (BitVec 64)}
    (h : Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨pc, ls, st⟩) :
    rsFrV x f nj d m Φ p a vs ⊢ rsFr x f nj d m Φ p fi a pc ls st := by
  unfold rsFr; iintro H; iexists vs; iframe H; ipureintro; exact h
theorem rsFr_eq {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st st' : List (BitVec 64)} (h : st = st') :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rsFr x f nj d m Φ p fi a pc ls st' := h ▸ .rfl
/-- Lift a lemma about `rsFrV` to `rsFr`. -/
theorem rsFr_lift {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} {A B : IP}
    (h : ∀ vs, rsFrV x f nj d m Φ p a vs ⊢ A ∗ (B -∗ rsFrV x f nj d m Φ p a vs)) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ A ∗ (B -∗ rsFr x f nj d m Φ p fi a pc ls st) := by
  unfold rsFr
  iintro ⟨%vs, %hs, H⟩
  ihave ⟨HA, Hc⟩ := h vs $$ H
  iframe HA; iintro HB; iexists vs; isplitr; · ipureintro; exact hs
  iapply Hc $$ HB
/-- Lift a lemma about `rsFrV` in a monotone context `K` to `rsFr`. -/
theorem rsFr_liftK {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} (K : IP → IP)
    (hK : ∀ {P Q : IP}, (P ⊢ Q) → K P ⊢ K Q)
    (h : ∀ vs, rsFrV x f nj d m Φ p a vs ⊢ K (rsFrV x f nj d m Φ p a vs)) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ K (rsFr x f nj d m Φ p fi a pc ls st) := by
  unfold rsFr
  iintro ⟨%vs, %hs, H⟩
  ihave H := h vs $$ H
  iapply hK ?_ $$ H
  iintro H; iexists vs; isplitr; · ipureintro; exact hs
  iexact H
/-- The resources of the interpreter loop at `pc` with locals `ls`, operand stack `st` and `n`
free VM stack words, in the activation `vm_call(callee, a, …)` called with `x`. -/
def rsRes (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (a : Addr)
    (pc : Nat) (ls st : List (BitVec 64)) (n : Nat) : IP := iprop(
  ⌜ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
    ls.length + st.length + n = m⌝ ∗
  vstk a (ls ++ st) ∗ slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n ∗
  rsFr x f nj d m Φ p fi a pc ls st)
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
section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- `4000496c`: advance `pc` past the instruction `op = s0` and loop. -/
spec_theorem run_adv {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : RS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)) (hop : fi.fc.byte pc < 45)
    (hpc : pc + opSize (fi.fc.byte pc) < 65536) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a (pc + opSize (fi.fc.byte pc)) ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x318#64, y, g⟩) {{ Φ }}

theorem rsFr_globals {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ globalsInv ∗ (globalsInv -∗ rsFr x f nj d m Φ p fi a pc ls st) := by
  refine rsFr_lift fun vs => ?_
  unfold rsFrV
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG; iintro HG; iframe H1 H2 H3 H4 H5 H6 H7 HK
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe
theorem rsFr_world {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ rtWorld ∗ (rtWorld -∗ rsFr x f nj d m Φ p fi a pc ls st) := by
  refine rsFr_lift fun vs => ?_
  unfold rsFrV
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
/-- `GET_LOCAL i` (`40004b38`). -/
spec_theorem op_get_local {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.GET_LOCAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x4e4#64, y, g⟩) {{ Φ }}

/-- `POP` (`&vm_call_body+0x43c`). -/
spec_theorem op_pop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.POP) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x43c#64, y, g⟩) {{ Φ }}

/-- `DUP` (`&vm_call_body+0x444`). -/
spec_theorem op_dup {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.DUP) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x444#64, y, g⟩) {{ Φ }}

/-- `DUP2` (`&vm_call_body+0x50c`). -/
spec_theorem op_dup2 {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.DUP2) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x50c#64, y, g⟩) {{ Φ }}

/-- `SET_LOCAL` (`&vm_call_body+0x41c`). -/
spec_theorem op_set_local {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.SET_LOCAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x41c#64, y, g⟩) {{ Φ }}

/-- `CONST` (`&vm_call_body+0x454`). -/
spec_theorem op_const {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.CONST) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x454#64, y, g⟩) {{ Φ }}

/-- `GET_GLOBAL` (`&vm_call_body+0x4b4`). -/
spec_theorem op_get_global {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.GET_GLOBAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x4b4#64, y, g⟩) {{ Φ }}

/-- `SET_GLOBAL` (`&vm_call_body+0x524`). -/
spec_theorem op_set_global {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hds : DS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (hop : fi.fc.byte pc = Op.SET_GLOBAL) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x524#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
