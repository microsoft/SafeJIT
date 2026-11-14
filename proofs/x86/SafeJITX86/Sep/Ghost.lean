/-
Ghost state for the x86 separation logic: `a ↦ₘ{dq} c` owns the memory
cell at `a`, `bytesQ a dq p bs` a byte range, `osIs os` the kernel state.

These are the RV64 definitions (`SafeJIT.Sep.Res`/`Bytes`) without the
engine-specific ghost state; they are restated here so that the x86 tree does
not import the RV64 Sail model.
-/
import SafeJIT.Proc.Syscall
import Iris.ProgramLogic.Adequacy
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.GhostVar

namespace SafeJIT.X86.Sep
open SafeJIT.Proc (Addr Byte Cell Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

abbrev MemF := fun V => ExtTreeMap Addr V compare

/-- The resources of the proof. -/
abbrev X86S : BundledGFunctors
  | 0 => ⟨InvMapF, by infer_instance⟩
  | 1 => ⟨constOF CoPsetDisjL, by infer_instance⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet), by infer_instance⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit), by infer_instance⟩
  | 4 => ⟨constOF (HeapView Addr (Agree (DiscreteO Cell)) MemF), by infer_instance⟩
  | 5 => ⟨GhostVarF OS, by infer_instance⟩
  | _ => ⟨constOF Unit, by infer_instance⟩

instance : InvGpreS X86S where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3

instance : GhostMapG X86S Addr Cell MemF := by
  constructor
  exists 4

instance : GhostVarG X86S OS where
  elemG := by exists 5

/-- The ghost names of a proof. -/
class X86GS where
  [invGS : InvGS_gen .hasLC X86S]
  γm : GName
  γo : GName

attribute [reducible, instance] X86GS.invGS

variable [G : X86GS]

abbrev IP := IProp X86S

/-- Ownership of the memory cell at `a`. -/
def ptsC (a : Addr) (dq : DFrac) (c : Cell) : IP := G.γm ↪◯MAP[a]{dq} c

notation:50 a " ↦ₘ{" dq "} " c:50 => ptsC a dq c
notation:50 a " ↦ₘ " c:50 => ptsC a (DFrac.own 1) c

/-- Ownership of the kernel state. -/
def osIs (os : OS) : IP := G.γo ↪VAR{.own (1 : Qp).half} os

instance {a : Addr} {c : Cell} : Persistent (a ↦ₘ{.discard} c) := by unfold ptsC; infer_instance

theorem ptsC_persist {a : Addr} {dq : DFrac} {c : Cell} :
    ⊢ (a ↦ₘ{dq} c) ==∗ a ↦ₘ{.discard} c := by
  unfold ptsC; exact ghost_map_elem_persist _ _ _ _

/-- Ownership (with fraction `dq`) of the bytes `bs` at `a`. -/
def bytesQ (a : Addr) (dq : DFrac) (p : Perm) : List Byte → IP
  | [] => iprop(emp)
  | b :: bs => iprop(a ↦ₘ{dq} ⟨p, b⟩ ∗ bytesQ (a + 1) dq p bs)

/-- Full ownership of the bytes `bs` at `a`. -/
abbrev bytesAt (a : Addr) (p : Perm) (bs : List Byte) : IP := bytesQ a (.own 1) p bs

instance bytesQ_persistent {p : Perm} : ∀ {a bs}, Persistent (bytesQ a .discard p bs)
  | _, [] => by simp only [bytesQ]; infer_instance
  | _, _ :: _ => by
    simp only [bytesQ, ptsC]
    haveI := @bytesQ_persistent p; infer_instance

end SafeJIT.X86.Sep
