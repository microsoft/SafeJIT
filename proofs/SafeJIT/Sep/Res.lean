/-
Separation-logic resources for the instruction-level language.

* `a ↦ₘ{dq} c` owns the memory cell at `a` (its protection and byte).  The
  state interpretation keeps an authoritative ghost map `h` of owned cells
  that agrees with memory (`MemOK`); memory not in `h` (e.g. pages the
  kernel mapped that no proof cares about) is unconstrained.
* `osIs os` owns the kernel state (half of a ghost variable).

`sep_adequacy` turns an Iris WP for a configuration into `SafeFrom`.
-/
import SafeJIT.Sep.Lang
import SafeJIT.Holds
import SafeJIT.Sep.Kind
import Iris.ProgramLogic.Adequacy
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.GhostVar

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

abbrev MemF := fun V => ExtTreeMap Addr V compare

/-- An address a process may own: below Linux's user limit and outside the
model's CLINT. -/
def UserAddr (a : Addr) : Prop := a.toNat < Sys.userTop ∧ ¬ Mem.inClint a

/-- The owned cells `h` agree with memory and lie at user addresses. -/
structure MemOK (h : MemF Cell) (μ : Mem) : Prop where
  sub : ∀ a c, get? h a = some c → μ a = some c
  user : ∀ a c, get? h a = some c → UserAddr a

/-- The resources of the proof. -/
abbrev EngineS : BundledGFunctors
  | 0 => ⟨InvMapF, by infer_instance⟩
  | 1 => ⟨constOF CoPsetDisjL, by infer_instance⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet), by infer_instance⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit), by infer_instance⟩
  | 4 => ⟨constOF (HeapView Addr (Agree (DiscreteO Cell)) MemF), by infer_instance⟩
  | 5 => ⟨GhostVarF OS, by infer_instance⟩
  | 6 => ⟨constOF (HeapView Addr (Agree (DiscreteO Kind)) MemF), by infer_instance⟩
  | 7 => ⟨constOF (HeapView Addr (Agree (DiscreteO (List Nat))) MemF), by infer_instance⟩
  | 8 => ⟨constOF (HeapView Addr (Agree (DiscreteO Unit)) MemF), by infer_instance⟩
  | _ => ⟨constOF Unit, by infer_instance⟩

instance : InvGpreS EngineS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3

instance : GhostMapG EngineS Addr Cell MemF := by
  constructor
  exists 4

instance : GhostVarG EngineS OS where
  elemG := by exists 5

instance : GhostMapG EngineS Addr Kind MemF := by
  constructor
  exists 6

instance : GhostMapG EngineS Addr (List Nat) MemF := by
  constructor
  exists 7

instance : GhostMapG EngineS Addr Unit MemF := by
  constructor
  exists 8

/-- The ghost names of a proof. -/
class EngineGS where
  [invGS : InvGS_gen .hasLC EngineS]
  γm : GName
  γo : GName
  /-- the hidden classes (shapes): their property names, newest first -/
  γs : GName
  /-- the inline caches lent out of their functions' bodies -/
  γl : GName
  /-- the addresses whose bytes are coherent with the instruction cache -/
  γk : GName

attribute [reducible, instance] EngineGS.invGS

variable [G : EngineGS]

abbrev IP := IProp EngineS

/-- Ownership of the memory cell at `a`. -/
def ptsC (a : Addr) (dq : DFrac) (c : Cell) : IP := G.γm ↪◯MAP[a]{dq} c

notation:50 a " ↦ₘ{" dq "} " c:50 => ptsC a dq c
notation:50 a " ↦ₘ " c:50 => ptsC a (DFrac.own 1) c

/-- Ownership of the kernel state. -/
def osIs (os : OS) : IP := G.γo ↪VAR{.own (1 : Qp).half} os

/-- The byte at `a` is coherent with the instruction cache (persistent). -/
def cleanAt (a : Addr) : IP := G.γk ↪◯MAP[a]{.discard} ()

/-- The clean addresses `K`: each holds a read-only, non-writable cell of `h`
that has not been written since the last instruction-cache flush. -/
def cleanK (K : MemF Unit) (h : MemF Cell) (μ : Mem) : IP :=
  iprop((G.γk ↪●MAP K) ∗ ([∗map] a ↦ _u ∈ K, (∃ c, a ↦ₘ{.discard} c) ∗ cleanAt a) ∗
    ⌜∀ a, get? K a = some () → ∃ c, get? h a = some c ∧ c.perm.w = false ∧ μ.dirty a = false⌝)

def cleanI (h : MemF Cell) (μ : Mem) : IP := iprop(∃ K, cleanK K h μ)

/-- The state interpretation. -/
def memInterp (m : AMem) : IP :=
  iprop(∃ h, (G.γm ↪●MAP h) ∗ ⌜MemOK h m.mem⌝ ∗ (G.γo ↪VAR{.own (1 : Qp).half} m.os) ∗
    cleanI h m.mem)

instance engineIrisGS : IrisGS_gen .hasLC AExpr EngineS where
  stateInterp m _ _ _ := memInterp m
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := fupd_intro

/-! ## Clean addresses -/

instance {a : Addr} : Persistent (cleanAt a) := by unfold cleanAt; infer_instance

instance {a : Addr} {c : Cell} : Persistent (a ↦ₘ{.discard} c) := by unfold ptsC; infer_instance

theorem cleanI_empty {h : MemF Cell} {μ : Mem} :
    ⊢ (G.γk ↪●MAP (∅ : MemF Unit)) -∗ cleanI h μ := by
  unfold cleanI cleanK
  iintro HK
  iexists ∅
  iframe HK
  isplitl []
  · iapply BigSepM.bigSepM_empty.2; iempintro
  · ipureintro; intro a ha; simp [get?_empty] at ha

/-- Make the clean address set grow by a read-only cell that is clean in memory. -/
theorem cleanI_add {h : MemF Cell} {μ : Mem} {a : Addr} {c : Cell} (hc : get? h a = some c)
    (hw : c.perm.w = false) (hd : μ.dirty a = false) :
    ⊢ cleanI h μ -∗ (a ↦ₘ{.discard} c) ==∗ cleanI h μ ∗ cleanAt a := by
  unfold cleanI cleanK cleanAt
  iintro ⟨%K, HK, Hm, %hK⟩ #Hc
  cases hk : get? K a with
  | some u =>
    ihave ⟨#Hx, Hclose⟩ := (BigSepM.bigSepM_lookup_acc hk).1 $$ Hm
    ihave Hm := Hclose $$ Hx
    icases Hx with ⟨-, #Ht⟩
    imodintro
    isplitl [HK Hm]
    · iexists K
      iframe HK Hm
      ipureintro; exact hK
    · iexact Ht
  | none =>
    imod (ghost_map_insert_persist (H := MemF) a () hk) $$ HK with ⟨HK, #Ht⟩
    imodintro
    isplitl [HK Hm]
    · iexists (insert K a ())
      iframe HK
      isplitl [Hm]
      · iapply (BigSepM.bigSepM_insert hk).2
        isplitl []
        · isplitl []
          · iexists c; iexact Hc
          · iexact Ht
        · iexact Hm
      · ipureintro
        intro x hx
        rw [LawfulPartialMap.get?_insert] at hx
        split at hx
        · next he => subst he; exact ⟨c, hc, hw, hd⟩
        · exact hK x hx
    · iexact Ht

/-- The initial resource for a cell: writable cells are owned; the others are
read-only and coherent with the instruction cache. -/
def bootCell (a : Addr) (c : Cell) : IP :=
  if c.perm.w then iprop(a ↦ₘ c) else iprop((a ↦ₘ{.discard} c) ∗ cleanAt a)

theorem ptsC_persist {a : Addr} {dq : DFrac} {c : Cell} :
    ⊢ (a ↦ₘ{dq} c) ==∗ a ↦ₘ{.discard} c := by
  unfold ptsC; exact ghost_map_elem_persist _ _ _ _

theorem bootCell_intro {h : MemF Cell} {μ : Mem} {a : Addr} {c : Cell}
    (hc : get? h a = some c) (hd : c.perm.w = false → μ.dirty a = false) :
    ⊢ cleanI h μ -∗ (a ↦ₘ c) ==∗ cleanI h μ ∗ bootCell a c := by
  unfold bootCell
  cases hw : c.perm.w with
  | true =>
    rw [if_pos rfl]
    iintro Hc H0
    imodintro
    iframe Hc H0
  | false =>
    rw [if_neg Bool.false_ne_true]
    iintro Hc H0
    imod ptsC_persist $$ H0 with #H0
    imod cleanI_add hc hw (hd hw) $$ Hc H0 with ⟨Hc, #Ht⟩
    imodintro
    iframe Hc
    isplitl []
    · iexact H0
    · iexact Ht

theorem boot_clean {h : MemF Cell} {μ : Mem} :
    ∀ (l : List (Addr × Cell)), (∀ kv ∈ l, get? h kv.1 = some kv.2) →
    (∀ kv ∈ l, kv.2.perm.w = false → μ.dirty kv.1 = false) →
    ⊢ cleanI h μ -∗ ([∗list] kv ∈ l, kv.1 ↦ₘ kv.2) ==∗
      cleanI h μ ∗ [∗list] kv ∈ l, bootCell kv.1 kv.2
  | [], _, _ => by
    iintro Hc _
    imodintro
    iframe Hc
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | kv :: l, hl, hd => by
    iintro Hc Hl0
    ihave ⟨H0, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl0
    imod boot_clean l (fun x hx => hl x (.tail _ hx)) (fun x hx => hd x (.tail _ hx)) $$ Hc Hl
      with ⟨Hc, Hl⟩
    imod bootCell_intro (hl kv (.head _)) (hd kv (.head _)) $$ Hc H0 with ⟨Hc, H0⟩
    imodintro
    iframe Hc
    iapply BigSepL.bigSepL_cons.2
    iframe H0 Hl

/-- The proof obligation for a configuration: from the cells in `l` (see
`bootCell`), ownership of the kernel state and of the (empty) map of shapes,
the process runs safely. -/
abbrev SepSafe (r : ARegs) (l : List (Addr × Cell)) (os : OS) : Prop :=
  ∀ [G : EngineGS], ⊢ ([∗list] kv ∈ l, bootCell kv.1 kv.2) -∗ osIs os -∗
    (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗
    (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗ WP (AExpr.run r) {{ _v, iprop(True) }}

omit G in
/-- **Adequacy of the separation logic.** -/
theorem sep_adequacy (r : ARegs) (m : AMem) (l : List (Addr × Cell)) (hnd : NoDupKeys l)
    (hok : MemOK (PartialMap.ofList l) m.mem)
    (hcl : ∀ kv ∈ l, kv.2.perm.w = false → m.mem.dirty kv.1 = false)
    (Hwp : SepSafe r l m.os) : SafeFrom (.run r, m) := by
  intro t σ hr e he
  refine (wp_adequacy (GF := EngineS) .NotStuck (AExpr.run r) m (fun _ => True) ?_).adequate_not_stuck
    t σ e rfl hr he
  intro inv κs
  imod (ghost_map_alloc (GF := EngineS) (H := MemF) (PartialMap.ofList l : MemF Cell))
    with ⟨%γm, Hauth, Hpts⟩
  imod (ghost_var_alloc (GF := EngineS) m.os) with ⟨%γo, Hos⟩
  ihave ⟨Hos1, Hos2⟩ := (ghost_var_split (GF := EngineS) γo m.os (1 : Qp).half (1 : Qp).half) $$ [Hos]
  · rw [Qp.half_add_half]; iexact Hos
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γs, Hs⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γl, Hl⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Unit) (H := MemF)) with ⟨%γk, Hk⟩
  letI G : EngineGS := ⟨γm, γo, γs, γl, γk⟩
  have H := @Hwp G
  have hl : ([∗map] k ↦ v ∈ (PartialMap.ofList l : MemF Cell), γm ↪◯MAP[k] v) ⊢
      [∗list] kv ∈ l, kv.1 ↦ₘ kv.2 :=
    (BigSepM.bigSepM_ofList (Φ := fun a c => iprop(γm ↪◯MAP[a] c)) hnd).1
  ihave Hpts := hl $$ Hpts
  ihave Hc := cleanI_empty (h := PartialMap.ofList l) (μ := m.mem) $$ Hk
  imod boot_clean l (fun kv hkv => LawfulPartialMap.get?_ofList_some hkv hnd) hcl $$ Hc Hpts
    with ⟨Hc, Hpts⟩
  simp only [osIs] at H
  imodintro
  iexists (fun m _ => memInterp m)
  iexists (fun _ => iprop(True))
  dsimp only [memInterp]
  isplitl [Hauth Hos1 Hc]
  · iexists PartialMap.ofList l
    iframe Hauth Hos1 Hc
    ipureintro
    exact hok
  · iapply H $$ Hpts Hos2 Hs Hl

end SafeJIT.Sep

attribute [spec_param] SafeJIT.Sep.EngineGS

/-- Makes `bv_decide` declare `Iris.Stuckness.enumToBitVec` here, once, rather than in each
proof module that needs it (they are all imported together by `SafeJIT.Sep.Safe`). -/
theorem SafeJIT.Sep.stuckness_bv (s : Iris.Stuckness) (h : s = .NotStuck) : s = .NotStuck := by
  bv_decide
