/-
Separation-logic resources for the instruction-level language.

* `a ↦ₘ{dq} c` owns the memory cell at `a` (its protection and byte).  The
  state interpretation keeps an authoritative ghost map `h` of owned cells
  that agrees with memory (`MemOK`); memory not in `h` (e.g. pages the
  kernel mapped that no proof cares about) is unconstrained.
* `osIs os` owns the kernel state (half of a ghost variable).

`sep_adequacy` turns an Iris WP for a configuration into `SafeFrom`.
-/
import JuicySteak.Sep.Lang
import JuicySteak.Sep.Kind
import Iris.ProgramLogic.Adequacy
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.GhostVar

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

abbrev MemF := fun V => ExtTreeMap Addr V compare

/-- An address a process may own: below Linux's user limit and outside the
model's CLINT. -/
def UserAddr (a : Addr) : Prop := a.toNat < Sys.userTop ∧ ¬ Mem.inClint a

/-- The owned cells `h` agree with memory and lie at user addresses. -/
structure MemOK (h : MemF Cell) (μ : Mem) : Prop where
  sub : ∀ a c, get? h a = some c → μ a = some c
  user : ∀ a c, get? h a = some c → UserAddr a

/-- The resources of a juicy proof. -/
abbrev JuicyS : BundledGFunctors
  | 0 => ⟨InvMapF, by infer_instance⟩
  | 1 => ⟨constOF CoPsetDisjL, by infer_instance⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet), by infer_instance⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit), by infer_instance⟩
  | 4 => ⟨constOF (HeapView Addr (Agree (DiscreteO Cell)) MemF), by infer_instance⟩
  | 5 => ⟨GhostVarF OS, by infer_instance⟩
  | 6 => ⟨constOF (HeapView Addr (Agree (DiscreteO Kind)) MemF), by infer_instance⟩
  | 7 => ⟨constOF (HeapView Addr (Agree (DiscreteO (List Nat))) MemF), by infer_instance⟩
  | _ => ⟨constOF Unit, by infer_instance⟩

instance : InvGpreS JuicyS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3

instance : GhostMapG JuicyS Addr Cell MemF := by
  constructor
  exists 4

instance : GhostVarG JuicyS OS where
  elemG := by exists 5

instance : GhostMapG JuicyS Addr Kind MemF := by
  constructor
  exists 6

instance : GhostMapG JuicyS Addr (List Nat) MemF := by
  constructor
  exists 7

/-- The ghost names of a proof. -/
class JuicyGS where
  [invGS : InvGS_gen .hasLC JuicyS]
  γm : GName
  γo : GName
  /-- the hidden classes (shapes): their property names, newest first -/
  γs : GName
  /-- the inline caches lent out of their functions' bodies -/
  γl : GName

attribute [reducible, instance] JuicyGS.invGS

variable [G : JuicyGS]

abbrev IP := IProp JuicyS

/-- Ownership of the memory cell at `a`. -/
def ptsC (a : Addr) (dq : DFrac) (c : Cell) : IP := G.γm ↪◯MAP[a]{dq} c

notation:50 a " ↦ₘ{" dq "} " c:50 => ptsC a dq c
notation:50 a " ↦ₘ " c:50 => ptsC a (DFrac.own 1) c

/-- Ownership of the kernel state. -/
def osIs (os : OS) : IP := G.γo ↪VAR{.own (1 : Qp).half} os

/-- The state interpretation. -/
def memInterp (m : AMem) : IP :=
  iprop(∃ h, (G.γm ↪●MAP h) ∗ ⌜MemOK h m.mem⌝ ∗ G.γo ↪VAR{.own (1 : Qp).half} m.os)

instance juicyIrisGS : IrisGS_gen .hasLC AExpr JuicyS where
  stateInterp m _ _ _ := memInterp m
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := fupd_intro


/-- The proof obligation for a configuration: from ownership of the cells in
`h0`, of the kernel state and of the (empty) map of shapes, the process runs safely. -/
abbrev SepSafe (r : ARegs) (h0 : MemF Cell) (os : OS) : Prop :=
  ∀ [G : JuicyGS], ⊢ ([∗map] a ↦ c ∈ h0, a ↦ₘ c) -∗ osIs os -∗ (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗
    (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗ WP (AExpr.run r) {{ _v, iprop(True) }}

omit G in
/-- **Adequacy of the separation logic.** -/
theorem sep_adequacy (r : ARegs) (m : AMem) (h0 : MemF Cell) (hok : MemOK h0 m.mem)
    (Hwp : SepSafe r h0 m.os) : SafeFrom (.run r, m) := by
  intro t σ hr e he
  refine (wp_adequacy (GF := JuicyS) .NotStuck (AExpr.run r) m (fun _ => True) ?_).adequate_not_stuck
    t σ e rfl hr he
  intro inv κs
  imod (ghost_map_alloc (GF := JuicyS) (H := MemF) h0) with ⟨%γm, Hauth, Hpts⟩
  imod (ghost_var_alloc (GF := JuicyS) m.os) with ⟨%γo, Hos⟩
  ihave ⟨Hos1, Hos2⟩ := (ghost_var_split (GF := JuicyS) γo m.os (1 : Qp).half (1 : Qp).half) $$ [Hos]
  · rw [Qp.half_add_half]; iexact Hos
  imod (ghost_map_alloc_empty (GF := JuicyS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γs, Hs⟩
  imod (ghost_map_alloc_empty (GF := JuicyS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γl, Hl⟩
  letI G : JuicyGS := ⟨γm, γo, γs, γl⟩
  have H := @Hwp G
  simp only [ptsC, osIs] at H
  imodintro
  iexists (fun m _ => memInterp m)
  iexists (fun _ => iprop(True))
  dsimp only [memInterp]
  isplitl [Hauth Hos1]
  · iexists h0
    iframe Hauth Hos1
    ipureintro
    exact hok
  · iapply H $$ Hpts Hos2 Hs Hl

end JuicySteak.Sep
