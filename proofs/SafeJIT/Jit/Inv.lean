import SafeJIT.Jit.Prologue
import SafeJIT.Sep.InterpRun

/-!
# The invariant of JIT code

While the JIT code of a call runs, the registers hold the pinned values set up by the prologue,
and the first `NLREG` locals live in the registers `locRegs` (`LocOk`). Apart from the register
locals, whose slots may be stale, the VM frame in memory is a consistent interpreter state
(`jRes`); spilling the register locals makes it fully consistent (`jResM`), which is what the
runtime functions and the deopt exit see. On top of that, the compiler's type facts hold of the
values (`tyOk`); the code relies on `AT_ARRAY` and `AT_BOOL` facts to omit guards.

`SS ε m` is the specification of the code of the `m`-th step of the main loop.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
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

/-- The register locals hold the first `NLREG` locals `ls`. -/
def LocOk (x : Nat → BitVec 64) (ls : List (BitVec 64)) : Prop :=
  ∀ j v, j < NLREG → ls[j]? = some v → x (locReg j) = v

/-- The registers while JIT code runs with the locals `ls`. -/
def RegsOk (ε : JEnv) (x : Nat → BitVec 64) (ls : List (BitVec 64)) : Prop :=
  x 0 = 0 ∧ x SP = ε.x0 SP - 112 ∧ x S1 = ε.a ∧ x S2 = INT_BOX ∧ x S3 = V_FALSE ∧
  x S4 = BitVec.ofInt 64 TAG_INT ∧ x S5 = ε.fr ∧ x S6 = ε.i.helpers ∧ x S7 = ε.i.globals ∧
  (∀ j, j ∉ callerSaved → j ∉ savedRegs → j ≠ SP → x j = ε.x0 j) ∧ LocOk x ls

theorem locReg_cases {j : Nat} (h : j < NLREG) :
    locReg j = S0 ∨ locReg j = S8 ∨ locReg j = S9 ∨ locReg j = S10 ∨ locReg j = S11 := by
  unfold NLREG at h
  rcases j with _ | _ | _ | _ | _ | j
  all_goals first | (simp [locReg, locRegs]; done) | omega

theorem locReg_nc {j : Nat} (h : j < NLREG) : locReg j ∉ callerSaved := by
  rcases locReg_cases h with e | e | e | e | e <;> rw [e] <;> decide

theorem LocOk.agree' {x y : Nat → BitVec 64} {ls : List (BitVec 64)} (h : LocOk x ls)
    (hy : ∀ j, j < NLREG → y (locReg j) = x (locReg j)) : LocOk y ls :=
  fun j v hj hv => (hy j hj).trans (h j v hj hv)

theorem LocOk.agree {x y : Nat → BitVec 64} {ls : List (BitVec 64)} (h : LocOk x ls)
    (hy : ∀ j, j ∉ callerSaved → y j = x j) : LocOk y ls :=
  h.agree' fun j hj => hy _ (locReg_nc hj)

section
variable [G : EngineGS] [HG : HeapGS]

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
the prologue's 14 words. -/
def jStk (ε : JEnv) : IP :=
  slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * (jeW - 14 + vcW ε.nj (ε.d + 1))))
    (jeW - 14 + vcW ε.nj (ε.d + 1))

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

/-- The prologue's frame: the saved registers and a padding word. -/
def savedW (ε : JEnv) : IP := iprop(wds (ε.x0 SP - 112) (savedRegs.map ε.x0) ∗ slots (ε.x0 SP - 8) 1)

/-- The resources of running JIT code with the frame `ls ++ st` in memory. -/
def jResM (ε : JEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜ls.length + st.length ≤ ε.N⌝ ∗ savedW ε ∗ jStk ε ∗
  ptsN ε.fr (.own 1) rwPerm 8 ε.p ∗ ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ anyBytes (ε.fr + 16) 8 ∗
  anyBytes (ε.fr + 24) 8 ∗ vstk ε.a (ls ++ st) ∗
  slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
  vmWorld ε.nj (ε.d + 1) ∗ jKontR ε Φ)

/-- The resources of running JIT code with the locals `ls` and the stack `st`: the frame in
memory agrees with them except for the (stale) slots of the register locals. -/
def jRes (ε : JEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP := iprop(
  ∃ lm : List (BitVec 64), ⌜lm.length = ls.length ∧ ∀ j, NLREG ≤ j → lm[j]? = ls[j]?⌝ ∗
    jResM ε Φ lm st ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v))

/-- Borrow the runtime world out of `jResM`. -/
theorem jResM_world {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} : jResM ε Φ ls st ⊢ rtWorld ∗ (rtWorld -∗ jResM ε Φ ls st) := by
  unfold jResM
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  isplitl [HW]; · iexact HW
  iintro HW
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

/-- Borrow the runtime world out of `jRes`. -/
theorem jRes_world {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} : jRes ε Φ ls st ⊢ rtWorld ∗ (rtWorld -∗ jRes ε Φ ls st) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave ⟨HW, R⟩ := jResM_world $$ R
  iframe HW
  iintro HW
  ihave R := R $$ HW
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

theorem vstk_valOk' (vs : List (BitVec 64)) (a : Addr) :
    vstk a vs ⊢ vstk a vs ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜vs[j]? = some v⌝ → valOk v) := by
  iintro H
  ihave ⟨H, #Hv⟩ := vstk_valOk vs a $$ H
  iframe H; imodintro
  iintro %j %v %hj
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) hj) $$ Hv

theorem jResM_valOk {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ jResM ε Φ ls st ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v) := by
  unfold jResM
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  ihave ⟨Hv, #Hok⟩ := vstk_valOk' (ls ++ st) ε.a $$ Hv
  isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HK]
  · isplitl []; · ipureintro; exact hN
    iframe
  imodintro; iintro %j %v %hj
  iapply Hok $$ %j %v %(by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj)

/-- A consistent frame is one with stale register locals. -/
theorem jRes_ofM {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} : jResM ε Φ ls st ⊢ jRes ε Φ ls st := by
  unfold jRes
  iintro R
  ihave ⟨R, #Hok⟩ := jResM_valOk $$ R
  iexists ls
  isplitr; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitl [R]; · iexact R
  iexact Hok

/-- The specification of the code of step `m` of the main loop (at a reachable instruction). -/
def SS (ε : JEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜(traj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (traj ε.i m).1 = st.length ∧ RegsOk ε x ls ∧
      FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals⌝ -∗
    tyOk (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2) ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B (traj ε.i m).2.buf.length, x, f⟩) {{ Φ }})

instance {ε Φ m} : Persistent (SS (G := G) (HG := HG) ε Φ m) := by unfold SS; infer_instance

/-! ## Leaving JIT code -/

/-- The JIT code's native stack and saved registers, as `jit_enter`'s caller gave them. -/
theorem jStk_close {ε : JEnv} (hk : 8 * (jeW + vcW ε.nj (ε.d + 1)) ≤ (ε.x0 SP).toNat) :
    jStk ε ∗ savedW ε ⊢
      slots (ε.x0 SP - BitVec.ofNat 64 (8 * (jeW + vcW ε.nj (ε.d + 1)))) (jeW + vcW ε.nj (ε.d + 1)) := by
  have hw : wds (ε.x0 SP - 112) (savedRegs.map ε.x0) ⊢ slots (ε.x0 SP - 112) 13 := wds_slots _ _
  unfold savedW jStk
  iintro ⟨Hs, Hw, Hp⟩
  ihave Hw := hw $$ Hw
  have hj : jeW = 64 := rfl
  rw [show jeW + vcW ε.nj (ε.d + 1) = (jeW - 14 + vcW ε.nj (ε.d + 1)) + (13 + 1) by rw [hj]; omega]
  iapply (slots_split (b := ε.x0 SP - 112) _ _ (by rw [hj] at hk ⊢; bv_omega)).2
  isplitl [Hs]
  · iapply slots_mv (by rw [hj] at hk ⊢; bv_omega) $$ Hs
  iapply (slots_split (b := ε.x0 SP - 8) _ _ (by bv_omega)).2
  iframe

/-! ## Spilling the register locals -/

/-- `vs` with the entries `l ≤ j < l + n` replaced by the register locals of `x`. -/
def spillL (x : Nat → BitVec 64) : Nat → Nat → List (BitVec 64) → List (BitVec 64)
  | _, 0, vs => vs
  | l, n + 1, vs => spillL x (l + 1) n (vs.set l (x (locReg l)))

omit G HG in
theorem spillL_get (x : Nat → BitVec 64) : ∀ (l n : Nat) (vs : List (BitVec 64)) (j : Nat),
    (spillL x l n vs)[j]? = if l ≤ j ∧ j < l + n ∧ j < vs.length then some (x (locReg j)) else vs[j]?
  | l, 0, vs, j => by simp only [spillL]; split <;> first | rfl | omega
  | l, n + 1, vs, j => by
    rw [spillL, spillL_get x (l + 1) n _ j, List.length_set, List.getElem?_set]
    by_cases h1 : l = j
    · subst h1; rw [if_neg (by omega)]; by_cases hl : l < vs.length <;> simp [hl]
    · by_cases h2 : l + 1 ≤ j ∧ j < l + 1 + n ∧ j < vs.length
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg h1]
        split
        · omega
        · rfl

theorem wp_spillV {E : CoPset} {B : Addr} {C : List W} {x f : Nat → BitVec 64} {a : Addr} {Φ : Byte → IP}
    (hS1 : x S1 = a) (hal : a.toNat % 8 = 0) :
    ∀ (n l k : Nat) (vs : List (BitVec 64)), Seg C k (spillCode l n) → l + n ≤ vs.length → l + n ≤ NLREG →
    ⊢ codeAt B C -∗ vstk a vs -∗ □ (∀ j, ⌜l ≤ j ∧ j < l + n⌝ → valOk (x (locReg j))) -∗
      (vstk a (spillL x l n vs) -∗ WP (AExpr.run ⟨ipc B (k + n), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B k, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, l, k, vs, _, _, _ => by
    iintro _ Hv _ H; simp only [spillL, Nat.add_zero]; iapply H $$ Hv
  | n + 1, l, k, vs, hs, hl, hn => by
    simp only [spillCode, Seg.cons] at hs
    rw [spillL]
    iintro #Hc Hv #Hok H
    ihave ⟨Hp, -, Hcl⟩ := vstk_get vs l a (by omega) $$ Hv
    iapply (wp_jit_sd hs.1 (locReg_lt l) (by decide)
      (by rw [hS1, slot_off l (by unfold NLREG at hn; omega)]) (by bv_omega) rfl rfl) $$ Hc Hp
    iintro !> Hp
    ihave #Hl := Hok $$ %l %⟨Nat.le_refl _, by omega⟩
    ihave Hv := Hcl $$ %(x (locReg l)) Hp Hl
    iapply (wp_spillV hS1 hal n (l + 1) (k + 1) _ hs.2 (by simp; omega) (by omega)) $$ Hc Hv
    · imodintro; iintro %j %hj; iapply Hok $$ %j %⟨by omega, by omega⟩
    iintro Hv
    rw [show k + 1 + n = k + (n + 1) by omega]
    iapply H $$ Hv

/-- Spilling the register locals makes the frame in memory consistent. -/
theorem wp_spill {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {k : Nat}
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals)
    (hC : Seg (compile ε.i).buf k (spillCode 0 (nlr ε.i))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      (jResM ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B (k + nlr ε.i), x, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B k, x, f⟩) {{ Φ }} := by
  unfold jCtx jRes jResM
  iintro ⟨%hc, #Hc, -⟩ ⟨%lm, %⟨hl1, hl2⟩, ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩, #Hl⟩ K
  obtain ⟨-, -, -, -, -, -, -, ha8, -⟩ := hc
  have hn : nlr ε.i ≤ ls.length := by rw [hls]; exact Nat.min_le_left _ _
  have hn5 : nlr ε.i ≤ NLREG := nlr_le _
  iapply (wp_spillV (f := f) hr.2.2.1 ha8 (nlr ε.i) 0 k (lm ++ st) hC (by simp; omega) (by omega)) $$ Hc Hv
  · imodintro; iintro %j %hj
    have hj' : j < ls.length := by omega
    rw [hr.2.2.2.2.2.2.2.2.2.2 j ls[j] (by omega) (List.getElem?_eq_getElem hj')]
    iapply Hl $$ %j %ls[j] %(List.getElem?_eq_getElem hj')
  iintro Hv
  have e : spillL x 0 (nlr ε.i) (lm ++ st) = ls ++ st := by
    apply List.ext_getElem?; intro j
    rw [spillL_get]
    simp only [List.length_append, Nat.zero_le, true_and, Nat.zero_add]
    split
    · rename_i h
      have hj : j < ls.length := by omega
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj,
        hr.2.2.2.2.2.2.2.2.2.2 j ls[j] (by unfold nlr at h; omega) (List.getElem?_eq_getElem hj)]
    · rename_i h
      by_cases hj : j < ls.length
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hj]
        apply hl2; unfold nlr at h; omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl1]
  rw [e]
  iapply K
  rw [hl1] at hN ⊢
  isplitl []; · ipureintro; exact hN
  iframe

/-- **Deoptimization**: the deopt exit, with `t0`/`t1` holding a pc and the depth of the
operand stack in memory, returns to `jit_enter`'s caller with the corresponding frame. -/
theorem wp_exit {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hpc : pc < ε.fi.fc.len)
    (hd : ε.fi.fc.depthAt pc = st.length) (hls : ls.length = ε.fi.fc.nlocals)
    (h0 : (x T0).extractLsb' 0 32 = BitVec.ofNat 32 pc)
    (h1 : (x T1).extractLsb' 0 32 = BitVec.ofNat 32 st.length) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B (proCode ε.i).length, x, f⟩) {{ Φ }} := by
  iintro #Hj R
  ihave %hc : ⌜(compile ε.i).failed = false ∧ ε.i.fc = ε.fi.fc⌝ $$ [Hj]
  · unfold jCtx; icases Hj with ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.1⟩
  ihave H := (wp_spill (f := f) hr (hc.2 ▸ hls) (seg_spill hc.1)) $$ Hj R
  iapply H
  iintro R
  unfold jCtx jResM savedW
  icases Hj with ⟨%hc, #Hc, #Hp, -, -, -⟩
  icases R with ⟨%hN, ⟨Hw, Hpad⟩, Hstk, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hc
  obtain ⟨hx0, hsp, -, -, -, -, hS5, -, -, hxo, -⟩ := hr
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
  ihave Hs := jStk_close hk $$ [Hstk Hw Hpad]
  · unfold savedW; iframe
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

end SafeJIT.Jit
