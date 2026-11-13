import JuicySteak.Jit.Prologue
import JuicySteak.Sep.InterpRun

/-!
# The invariant of JIT code

While the JIT code of a call runs, the registers hold the pinned values set up by the prologue,
and the VM frame in memory is always a consistent interpreter state: the code keeps no values in
registers across bytecode instructions. On top of that, the compiler's type facts hold of the
values (`tyOk`); the code relies on `AT_ARRAY` and `AT_BOOL` facts to omit guards.

`SS ε m` is the specification of the code of the `m`-th step of the main loop.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Facts about the trajectory -/

/-- Compilation failure is sticky: if `compile` succeeds, every state on the way did. -/
theorem traj_failed {i : JIn} (hok : (compile i).failed = false) (n : Nat) :
    (traj i n).2.failed = false := by
  cases hf : (traj i n).2.failed
  · rfl
  have hp : Pfx ⟨[], [], (traj i n).2.pcMap.length, (traj i n).2.deoptExit, (traj i n).2.epilogue, [], true, []⟩
      (traj i n).2 :=
    ⟨List.nil_prefix, List.nil_prefix, rfl, rfl, rfl, List.nil_prefix, traj_fixW i n, fun _ => hf⟩
  have h1 := triple_exec (genFrom_spec i.fc.len (traj i n).1 _ (Nat.zero_le _)) i _ hp
  rw [traj_loopEnd] at h1
  have h2 := (genFixups_exec (loopEnd i).fix i (loopEnd i) (loopEnd_nodup i)).2.2.2
  rw [← compile_eq] at h2
  have := (h2 hok).1
  rw [h1.2.2.2.2.2.2.2 rfl] at this
  exact absurd this (by decide)

/-- The exits stay where the prologue put them. -/
theorem traj_exits (i : JIn) (n : Nat) :
    (traj i n).2.deoptExit = (startState i).deoptExit ∧ (traj i n).2.epilogue = (startState i).epilogue := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [traj]; split
    · have hp : Pfx ⟨[], [], (traj i n).2.pcMap.length, (traj i n).2.deoptExit, (traj i n).2.epilogue, [],
          false, []⟩ (traj i n).2 :=
        ⟨List.nil_prefix, List.nil_prefix, rfl, rfl, rfl, List.nil_prefix, traj_fixW i n,
          fun h => absurd h Bool.false_ne_true⟩
      have h1 := triple_exec (genStep_spec (traj i n).1 _ (Nat.zero_le _)) i _ hp
      exact ⟨h1.2.2.2.1.trans ih.1, h1.2.2.2.2.1.trans ih.2⟩
    · exact ih

/-- The parameters of an activation of JIT code. -/
structure JEnv where
  i : JIn
  /-- the code -/
  B : Addr
  /-- the frame, its function and its VM stack (of `N` words) -/
  fr : Addr
  p : Addr
  fi : FnInfo
  a : Addr
  N : Nat
  /-- the registers at entry -/
  x0 : Nat → BitVec 64
  f0 : Nat → BitVec 64
  nj : Nat
  d : Nat
  pm : Perm
  E : Addr
  ob : List Byte
  /-- the roots below the frame: the VM stack from `Bl` up to `a` -/
  Bl : Addr
  rs : List (BitVec 64)

/-- The registers while JIT code runs. -/
def RegsOk (ε : JEnv) (x : Nat → BitVec 64) : Prop :=
  x 0 = 0 ∧ x SP = ε.x0 SP - 64 ∧ x S1 = ε.a ∧ x S2 = INT_BOX ∧ x S3 = V_FALSE ∧
  x S4 = BitVec.ofInt 64 TAG_INT ∧ x S5 = ε.fr ∧ x S6 = ε.i.helpers ∧ x S7 = ε.i.globals ∧
  ∀ j, j ∉ callerSaved → j ∉ savedRegs → j ≠ SP → x j = ε.x0 j

section
variable [G : JuicyGS] [HG : HeapGS]

/-- An array value. -/
def arrV (v : BitVec 64) : IP := iprop(⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) .arr)

instance {v} : Persistent (arrV (G := G) (HG := HG) v) := by unfold arrV; infer_instance

/-- What the compiler's type `t` says about the value `v`. -/
def tyV (t : Nat) (v : BitVec 64) : IP :=
  iprop((if t = AT_ARRAY then arrV v else emp) ∗ ⌜t = AT_BOOL → v = V_TRUE ∨ v = V_FALSE⌝)

instance {t v} : Persistent (tyV (G := G) (HG := HG) t v) := by
  unfold tyV; split <;> infer_instance

/-- The type facts of the compiler state `s` about the locals `ls` and the stack `st`. -/
def tyOk (s : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜∀ k < st.length, 0 ≤ s.ssrc.getD k (-1) → st[k]? = ls[(s.ssrc.getD k (-1)).toNat]?⌝ ∗
  □ (∀ k v, ⌜st[k]? = some v⌝ → tyV (s.stype.getD k 0) v) ∗
  □ (∀ j v, ⌜ls[j]? = some v⌝ → tyV (s.ltype.getD j 0) v))

instance {s ls st} : Persistent (tyOk (G := G) (HG := HG) s ls st) := by
  unfold tyOk; infer_instance

theorem tyV_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {t : Nat} {v : BitVec 64} (hv : v ∈ R) :
    epT HG HG1 R ⊢ tyV (HG := HG) t v -∗ tyV (HG := HG1) t v := by
  unfold tyV
  split
  · unfold arrV
    iintro #T ⟨⟨%h1, Ho⟩, %h2⟩
    isplitl [Ho]
    · isplitr; · ipureintro; exact h1
      iapply epT_objAt (HG := HG) (HG' := HG1) ⟨v, hv, h1, rfl⟩ $$ T Ho
    · ipureintro; exact h2
  · iintro #T ⟨-, %h2⟩
    isplitl []; · iempintro
    ipureintro; exact h2

/-- The type facts survive an epoch change that kept the values. -/
theorem tyOk_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {s : JS} {ls st : List (BitVec 64)}
    (h : ∀ v ∈ ls ++ st, v ∈ R) :
    epT HG HG1 R ⊢ tyOk (HG := HG) s ls st -∗ tyOk (HG := HG1) s ls st := by
  unfold tyOk
  iintro #T ⟨%h0, #Hs, #Hl⟩
  isplitl []; · ipureintro; exact h0
  isplitl []
  · iintro !> %k %v %hk
    ihave H := Hs $$ %k %v %hk
    iapply tyV_epoch (HG := HG) (HG1 := HG1) (h v (List.mem_append_right _ (List.mem_of_getElem? hk)))
      $$ T H
  · iintro !> %j %v %hj
    ihave H := Hl $$ %j %v %hj
    iapply tyV_epoch (HG := HG) (HG1 := HG1) (h v (List.mem_append_left _ (List.mem_of_getElem? hj)))
      $$ T H

/-- The native stack below the saved registers: what `jit_enter`'s caller provided, minus
the prologue's 8 words. -/
def jStk (ε : JEnv) : IP :=
  slots (ε.x0 SP - 64 - BitVec.ofNat 64 (8 * (jeW - 8 + vcW ε.nj (ε.d + 1))))
    (jeW - 8 + vcW ε.nj (ε.d + 1))

/-- The continuation of the JIT code: like `jit_enter`'s, with the registers at entry, in any
later heap epoch that kept the roots `ε.rs`. -/
def jKont (ε : JEnv) (Φ : Byte → IP) : IP := iprop(
  ∀ (HG' : HeapGS) x' f', ⌜Clobbers ε.x0 x' callerSaved ∧ FKeep ε.f0 f'⌝ -∗ epT HG HG' ε.rs -∗
    vstk (HG := HG') ε.Bl ε.rs -∗
    slots (ε.x0 SP - BitVec.ofNat 64 (8 * (jeW + vcW ε.nj (ε.d + 1)))) (jeW + vcW ε.nj (ε.d + 1)) -∗
    vmWorld (HG := HG') ε.nj (ε.d + 1) -∗
    ((⌜x' 10 = 0⌝ ∗ ptsN ε.fr (.own 1) rwPerm 8 ε.p ∗
        ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ anyBytes (ε.fr + 16) 8 ∗
        (∃ r : BitVec 64, ptsN (ε.fr + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r) ∗ slots ε.a ε.N) ∨
      (⌜x' 10 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < ε.fi.fc.len ∧ ls'.length + st'.length + n' = ε.N⌝ ∗
        frameAt (HG := HG') ε.fr ε.p ε.fi ε.a pc' ls' st' n')) -∗
    WP (AExpr.run ⟨ε.x0 RA &&& ~~~1#64, x', f'⟩) {{ Φ }})

/-- The continuation with the roots below the frame. -/
def jKontR (ε : JEnv) (Φ : Byte → IP) : IP := iprop(
  ⌜ε.Bl.toNat % 8 = 0 ∧ ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧ ε.Bl.toNat + 0x800000 = ε.E.toNat⌝ ∗ vstk ε.Bl ε.rs ∗ jKont ε Φ)

/-- The continuation survives an epoch change that kept its roots. -/
theorem jKont_epoch {HG1 : HeapGS} {ε : JEnv} {Φ : Byte → IP} {R : List (BitVec 64)}
    (h : ∀ v ∈ ε.rs, v ∈ R) :
    epT HG HG1 R ⊢ jKont (HG := HG) ε Φ -∗ jKont (HG := HG1) ε Φ := by
  unfold jKont
  iintro #T HK %HG' %x' %f' %hc #T' Hl Hs HW Hr
  iapply HK $$ %HG' %x' %f' %hc [] Hl Hs HW Hr
  iapply epT_trans (HG := HG) (HG' := HG1) (HG'' := HG') $$ [] T'
  iapply epT_mono (HG := HG) (HG' := HG1) h $$ T

/-- The persistent context. -/
def jCtx (ε : JEnv) (Φ : Byte → IP) : IP := iprop(
  ⌜(compile ε.i).failed = false ∧ ε.i.fc = ε.fi.fc ∧ ε.i.consts = ε.fi.consts ∧ ε.i.tgts = ε.fi.tgts ∧
    ε.i.helpers = helpersAddr ∧ ε.i.globals = globalsAddr ∧
    ε.fi.fc.nlocals + ε.fi.fc.maxStack ≤ ε.N ∧ ε.a.toNat % 8 = 0 ∧ ε.a.toNat + 8 * ε.N = ε.E.toNat ∧
    ε.fr.toNat % 8 = 0 ∧ (ε.x0 SP).toNat % 16 = 0 ∧
    8 * (jeW + vcW ε.nj (ε.d + 1)) ≤ (ε.x0 SP).toNat ∧ ε.nj ≤ 1000 ∧ ε.d < 20000 ∧
    ε.x0 3 = gpAddr ∧ ε.i.ics = ε.fi.icsP⌝ ∗
  codeAt ε.B (compile ε.i).buf ∗ objAt ε.p (.fn ε.fi) ∗ rtCtx ε.pm ∗ □ Φ 1 ∗ vmRo ε.E ε.ob)

instance {ε Φ} : Persistent (jCtx (G := G) (HG := HG) ε Φ) := by unfold jCtx; infer_instance

theorem jCtx_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {ε : JEnv} {Φ : Byte → IP} :
    epT HG HG1 R ⊢ jCtx (HG := HG) ε Φ -∗ jCtx (HG := HG1) ε Φ := by
  unfold jCtx
  iintro #T ⟨%h, #Hc, #Ho, #HC, #HΦ, #HR⟩
  isplitl []; · ipureintro; exact h
  iframe Hc HC HΦ HR
  iapply epT_fn (HG := HG) (HG' := HG1) $$ T Ho

/-- The resources of running JIT code with the locals `ls` and the stack `st`. -/
def jRes (ε : JEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜ls.length + st.length ≤ ε.N⌝ ∗
  wds (ε.x0 SP - 64) (savedRegs.map ε.x0) ∗ jStk ε ∗
  ptsN ε.fr (.own 1) rwPerm 8 ε.p ∗ ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ anyBytes (ε.fr + 16) 8 ∗
  anyBytes (ε.fr + 24) 8 ∗ vstk ε.a (ls ++ st) ∗
  slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
  vmWorld ε.nj (ε.d + 1) ∗ jKontR ε Φ)

/-- Borrow the runtime world out of `jRes`. -/
theorem jRes_world {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} : jRes ε Φ ls st ⊢ rtWorld ∗ (rtWorld -∗ jRes ε Φ ls st) := by
  unfold jRes
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  isplitl [HW]; · iexact HW
  iintro HW
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

/-- The specification of the code of step `m` of the main loop (at a reachable instruction). -/
def SS (ε : JEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜(traj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (traj ε.i m).1 = st.length ∧ RegsOk ε x ∧
      FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals⌝ -∗
    tyOk (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2) ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B (traj ε.i m).2.buf.length, x, f⟩) {{ Φ }})

instance {ε Φ m} : Persistent (SS (G := G) (HG := HG) ε Φ m) := by unfold SS; infer_instance

/-! ## Leaving JIT code -/

/-- The JIT code's native stack and saved registers, as `jit_enter`'s caller gave them. -/
theorem jStk_close {ε : JEnv} (hk : 8 * (jeW + vcW ε.nj (ε.d + 1)) ≤ (ε.x0 SP).toNat) :
    jStk ε ∗ wds (ε.x0 SP - 64) (savedRegs.map ε.x0) ⊢
      slots (ε.x0 SP - BitVec.ofNat 64 (8 * (jeW + vcW ε.nj (ε.d + 1)))) (jeW + vcW ε.nj (ε.d + 1)) := by
  have hw8 : wds (ε.x0 SP - 64) (savedRegs.map ε.x0) ⊢ slots (ε.x0 SP - 64) 8 := wds_slots _ _
  iintro ⟨Hs, Hw⟩
  ihave Hw := hw8 $$ Hw
  have hj : jeW = 64 := rfl
  rw [show jeW + vcW ε.nj (ε.d + 1) = (jeW - 8 + vcW ε.nj (ε.d + 1)) + 8 by rw [hj]; omega]
  unfold jStk
  iapply (slots_split (b := ε.x0 SP - 64) _ _ (by rw [hj] at hk ⊢; bv_omega)).2
  isplitl [Hs]
  · iapply slots_mv (by rw [hj] at hk ⊢; bv_omega) $$ Hs
  · iexact Hw

/-- **Deoptimization**: the deopt exit, with `t0`/`t1` holding a pc and the depth of the
operand stack in memory, returns to `jit_enter`'s caller with the corresponding frame. -/
theorem wp_exit {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc : Nat} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hpc : pc < ε.fi.fc.len)
    (hd : ε.fi.fc.depthAt pc = st.length) (hls : ls.length = ε.fi.fc.nlocals)
    (h0 : (x T0).extractLsb' 0 32 = BitVec.ofNat 32 pc)
    (h1 : (x T1).extractLsb' 0 32 = BitVec.ofNat 32 st.length) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B (proCode ε.i).length, x, f⟩) {{ Φ }} := by
  unfold jCtx jRes
  iintro ⟨%hc, #Hc, #Hp, -, -, -⟩ ⟨%hN, Hw, Hstk, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hc
  obtain ⟨hx0, hsp, -, -, -, -, hS5, -, -, hxo⟩ := hr
  ihave %hfn := objAt_fn $$ Hp
  have hms : st.length ≤ ε.fi.fc.maxStack := by
    have := (hfn.1.2.2.2.2.2 pc (by omega)).2.2.2.1
    rw [hd] at this; simpa using this
  ihave ⟨F16, -⟩ := anyBytes_succ8 0 $$ F16
  ihave ⟨F16, F20⟩ := (word8_split _).1 $$ F16
  icases F16 with ⟨%w1, F16⟩
  icases F20 with ⟨%w2, F20⟩
  have e20 : ε.fr + 16 + 4 = ε.fr + 20 := by bv_omega
  rw [e20]
  have hd' := wp_deopt (E := ⊤) (B := ε.B) hok (x := x) (f := f) (w1 := w1) (w2 := w2) (Φ := Φ) hx0
    (by rw [hS5]; exact hfr)
  rw [hS5, h0, h1] at hd'
  iapply hd' $$ Hc F16 F20
  iintro !> F16 F20
  have he := wp_epi (E := ⊤) (B := ε.B) hok (x := updX x A0 1) (x0 := ε.x0) (f := f) (Φ := Φ)
    (by rw [updX_ne _ _ _ _ (by decide), hsp]; bv_omega)
    (by rw [updX_ne _ _ _ _ (by decide), hsp]; bv_omega)
    (fun j h1 h2 h3 => by
      rw [updX_ne _ _ _ _ (by intro e; subst e; exact h1 (by decide))]; exact hxo j h1 h2 h3)
  rw [updX_ne _ _ _ _ (by decide), hsp] at he
  iapply he $$ Hc Hw
  iintro %x' %⟨hcl, ha0⟩ Hw
  ihave Hs := jStk_close hk $$ [Hstk Hw]
  · isplitl [Hstk]; · iexact Hstk
    iexact Hw
  unfold jKontR jKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %x' %f %⟨hcl, hf⟩ [] HL Hs HW
  · iapply epT_refl
  iright
  isplitr
  · ipureintro; exact ha0.trans (updX_same _ _ _ (by decide))
  iexists pc, ls, st, ε.N - (ls.length + st.length)
  isplitr
  · ipureintro; omega
  unfold frameAt
  iframe
  ipureintro; exact ⟨hls, hd, hms⟩

end

end JuicySteak.Jit
