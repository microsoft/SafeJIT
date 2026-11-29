/-
The architecture-neutral ghost state of the separation logic, shared by the
RISC-V proofs (`Sep/Res`) and the x86 proofs (`SafeJIT/X86/Sep/Res`).

* `a ↦ₘ{dq} c` owns the memory cell at `a` (its protection and byte);
* `osIs os` owns the kernel state (half of a ghost variable), and `osB os P`
  also bounds the standard output it may still write by `P`;
* `cleanAt a`: the byte at `a` is coherent with the instruction cache.

The state interpretation, which relates these to a machine's memory, and
adequacy are per architecture.
-/
import SafeJIT.Holds
import SafeJIT.Sep.Kind
import SafeJIT.Proc.Syscall
import Iris.ProgramLogic.Adequacy
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.GhostVar

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

abbrev MemF := fun V => ExtTreeMap Addr V compare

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
  | 9 => ⟨GhostVarF (List Byte → Prop), by infer_instance⟩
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

instance : GhostVarG EngineS (List Byte → Prop) where
  elemG := by exists 9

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
  /-- the allowed continuations of the standard output -/
  γb : GName

attribute [reducible, instance] EngineGS.invGS

variable [G : EngineGS]

abbrev IP := IProp EngineS

/-- Ownership of the memory cell at `a`. -/
def ptsC (a : Addr) (dq : DFrac) (c : Cell) : IP := G.γm ↪◯MAP[a]{dq} c

notation:50 a " ↦ₘ{" dq "} " c:50 => ptsC a dq c
notation:50 a " ↦ₘ " c:50 => ptsC a (DFrac.own 1) c

/-- Ownership of the kernel state, with the permission to extend the standard
output by any `t` with `P t`. -/
def osB (os : OS) (P : List Byte → Prop) : IP :=
  iprop((G.γo ↪VAR{.own (1 : Qp).half} os) ∗ (G.γb ↪VAR{.own (1 : Qp).half} P))

/-- Ownership of the kernel state, with any standard output allowed. -/
def osIs (os : OS) : IP := osB os fun _ => True

/-- The kernel-state part of the state interpretation: the authoritative halves of
the kernel state and of the output budget `P`, which, after the output so far,
stays in `ok`. -/
def osI (os : OS) (ok : List Byte → Prop) : IP :=
  iprop((G.γo ↪VAR{.own (1 : Qp).half} os) ∗ ∃ P : List Byte → Prop,
    (G.γb ↪VAR{.own (1 : Qp).half} P) ∗
    ⌜ok (stdoutOf os.out) ∧ ∀ t, P t → ok (stdoutOf os.out ++ t)⌝)

/-- The byte at `a` is coherent with the instruction cache (persistent). -/
def cleanAt (a : Addr) : IP := G.γk ↪◯MAP[a]{.discard} ()

/-- The clean addresses `K`: each holds a read-only, non-writable cell of `h`
that has not been written since the last instruction-cache flush. -/
def cleanK (K : MemF Unit) (h : MemF Cell) (μ : Mem) : IP :=
  iprop((G.γk ↪●MAP K) ∗ ([∗map] a ↦ _u ∈ K, (∃ c, a ↦ₘ{.discard} c) ∗ cleanAt a) ∗
    ⌜∀ a, get? K a = some () → ∃ c, get? h a = some c ∧ c.perm.w = false ∧ μ.dirty a = false⌝)

def cleanI (h : MemF Cell) (μ : Mem) : IP := iprop(∃ K, cleanK K h μ)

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

theorem ptsC_persist {a : Addr} {dq : DFrac} {c : Cell} :
    ⊢ (a ↦ₘ{dq} c) ==∗ a ↦ₘ{.discard} c := by
  unfold ptsC; exact ghost_map_elem_persist _ _ _ _

end SafeJIT.Sep

attribute [spec_param] SafeJIT.Sep.EngineGS
