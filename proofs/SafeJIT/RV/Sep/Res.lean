/-
Separation-logic resources for the instruction-level language.

* `a ↦ₘ{dq} c` owns the memory cell at `a` (its protection and byte).  The
  state interpretation keeps an authoritative ghost map `h` of owned cells
  that agrees with memory (`MemOK`); memory not in `h` (e.g. pages the
  kernel mapped that no proof cares about) is unconstrained.
* `osIs os` owns the kernel state (half of a ghost variable); `osB os P` also
  lets the process extend the standard output only by `t` with `P t`.  The
  state interpretation (`osI`) ties `P` to the allowed outputs `m.ok`.

`sep_adequacy` turns an Iris WP for a configuration into `SafeFrom`.
-/
import SafeJIT.RV.Sep.Lang
import SafeJIT.Sep.Ghost
import Iris.ProgramLogic.Adequacy
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.GhostVar

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std


/-- An address a process may own: below Linux's user limit and outside the
model's CLINT. -/
def UserAddr (a : Addr) : Prop := a.toNat < Sys.userTop ∧ ¬ Mem.inClint a

/-- The owned cells `h` agree with memory and lie at user addresses. -/
structure MemOK (h : MemF Cell) (μ : Mem) : Prop where
  sub : ∀ a c, get? h a = some c → μ a = some c
  user : ∀ a c, get? h a = some c → UserAddr a


variable [G : EngineGS]

/-- The state interpretation. -/
def memInterp (m : AMem) : IP :=
  iprop(∃ h, (G.γm ↪●MAP h) ∗ ⌜MemOK h m.mem⌝ ∗ osI m.os m.ok ∗ cleanI h m.mem)

theorem memInterp_ok (m : AMem) : ⊢ memInterp m -∗ ⌜m.ok (stdoutOf m.os.out)⌝ := by
  simp only [memInterp, osI]
  iintro ⟨%h, -, -, ⟨-, %P, -, %hok⟩, -⟩
  ipureintro; exact hok.1

instance engineIrisGS : IrisGS_gen .hasLC AExpr EngineS where
  stateInterp m _ _ _ := memInterp m
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := fupd_intro

/-- The initial resource for a cell: writable cells are owned; the others are
read-only and coherent with the instruction cache. -/
def bootCell (a : Addr) (c : Cell) : IP :=
  if c.perm.w then iprop(a ↦ₘ c) else iprop((a ↦ₘ{.discard} c) ∗ cleanAt a)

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
`bootCell`), ownership of the kernel state with output budget `P` and of the
(empty) maps of shapes, the process runs safely. -/
abbrev SepSafeB (r : ARegs) (l : List (Addr × Cell)) (os : OS) (P : List Byte → Prop) : Prop :=
  ∀ [G : EngineGS], ⊢ ([∗list] kv ∈ l, bootCell kv.1 kv.2) -∗ osB os P -∗
    (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗
    (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗ WP (AExpr.run r) {{ _v, iprop(True) }}

/-- `SepSafeB` with any output allowed. -/
abbrev SepSafe (r : ARegs) (l : List (Addr × Cell)) (os : OS) : Prop :=
  ∀ [G : EngineGS], ⊢ ([∗list] kv ∈ l, bootCell kv.1 kv.2) -∗ osIs os -∗
    (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗
    (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗ WP (AExpr.run r) {{ _v, iprop(True) }}

omit G in
/-- **Adequacy of the separation logic**: if the output so far is allowed, and
stays allowed when extended by anything in the budget `P`, the process runs
safely (and, by `SafeFrom.ok`, only produces allowed output). -/
theorem sep_adequacyB (r : ARegs) (m : AMem) (l : List (Addr × Cell)) (hnd : NoDupKeys l)
    (hok : MemOK (PartialMap.ofList l) m.mem)
    (hcl : ∀ kv ∈ l, kv.2.perm.w = false → m.mem.dirty kv.1 = false) (P : List Byte → Prop)
    (hP : m.ok (stdoutOf m.os.out) ∧ ∀ t, P t → m.ok (stdoutOf m.os.out ++ t))
    (Hwp : SepSafeB r l m.os P) : SafeFrom (.run r, m) := by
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
  imod (ghost_var_alloc (GF := EngineS) P) with ⟨%γb, Hb⟩
  ihave ⟨Hb1, Hb2⟩ := (ghost_var_split (GF := EngineS) γb P (1 : Qp).half (1 : Qp).half) $$ [Hb]
  · rw [Qp.half_add_half]; iexact Hb
  letI G : EngineGS := ⟨γm, γo, γs, γl, γk, γb⟩
  have H := @Hwp G
  have hl : ([∗map] k ↦ v ∈ (PartialMap.ofList l : MemF Cell), γm ↪◯MAP[k] v) ⊢
      [∗list] kv ∈ l, kv.1 ↦ₘ kv.2 :=
    (BigSepM.bigSepM_ofList (Φ := fun a c => iprop(γm ↪◯MAP[a] c)) hnd).1
  ihave Hpts := hl $$ Hpts
  ihave Hc := cleanI_empty (h := PartialMap.ofList l) (μ := m.mem) $$ Hk
  imod boot_clean l (fun kv hkv => LawfulPartialMap.get?_ofList_some hkv hnd) hcl $$ Hc Hpts
    with ⟨Hc, Hpts⟩
  simp only [osB] at H
  imodintro
  iexists (fun m _ => memInterp m)
  iexists (fun _ => iprop(True))
  dsimp only [memInterp, osI]
  isplitl [Hauth Hos1 Hb1 Hc]
  · iexists PartialMap.ofList l
    iframe Hauth Hc
    isplitr
    · ipureintro
      exact hok
    · iframe Hos1
      iexists P
      iframe Hb1
      ipureintro
      exact hP
  · iapply H $$ Hpts [Hos2 Hb2] Hs Hl
    iframe Hos2 Hb2

omit G in
/-- **Adequacy of the separation logic** (any output allowed). -/
theorem sep_adequacy (r : ARegs) (m : AMem) (l : List (Addr × Cell)) (hnd : NoDupKeys l)
    (hok : MemOK (PartialMap.ofList l) m.mem)
    (hcl : ∀ kv ∈ l, kv.2.perm.w = false → m.mem.dirty kv.1 = false)
    (hm : ∀ t, m.ok t) (Hwp : SepSafe r l m.os) : SafeFrom (.run r, m) :=
  sep_adequacyB r m l hnd hok hcl (fun _ => True) ⟨hm _, fun _ _ => hm _⟩ Hwp

end SafeJIT.Sep

/-- Makes `bv_decide` declare `Iris.Stuckness.enumToBitVec` here, once, rather than in each
proof module that needs it (they are all imported together by `SafeJIT.Sep.Safe`). -/
theorem SafeJIT.Sep.stuckness_bv (s : Iris.Stuckness) (h : s = .NotStuck) : s = .NotStuck := by
  bv_decide
