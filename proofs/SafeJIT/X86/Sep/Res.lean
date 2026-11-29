/-
Separation-logic resources for the x86 instruction-level language.

The ghost state (`EngineGS`) and byte ranges are shared with RV64
(`SafeJIT.Sep.Ghost`/`Bytes`).  The state interpretation differs from RV64's:
x86 has no CLINT to avoid, and its instruction fetches are coherent with
stores, so there is no clean-address bookkeeping (the engine's ghost maps
start empty).

`sep_adequacy` turns an Iris WP for a configuration into `SafeFrom`.
-/
import SafeJIT.X86.Sep.Lang
import SafeJIT.Sep.Bytes

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Byte Mem OS Cell Perm)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- An address a process may own: below Linux's user limit. -/
def UserAddr (a : Addr) : Prop := a.toNat < SafeJIT.Proc.Sys.userTop

/-- The owned cells `h` agree with memory and lie at user addresses. -/
structure MemOK (h : MemF Cell) (μ : Mem) : Prop where
  sub : ∀ a c, get? h a = some c → μ a = some c
  user : ∀ a c, get? h a = some c → UserAddr a

variable [G : EngineGS]

/-- The state interpretation. -/
def memInterp (m : AMem) : IP :=
  iprop(∃ h, (G.γm ↪●MAP h) ∗ ⌜MemOK h m.mem⌝ ∗ (G.γo ↪VAR{.own (1 : Qp).half} m.os))

instance x86IrisGS : IrisGS_gen .hasLC AExpr EngineS where
  stateInterp m _ _ _ := memInterp m
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := fupd_intro

/-- The initial resource for a cell: writable cells are owned; the others are
read-only (persistent). -/
def bootCell (a : Addr) (c : Cell) : IP :=
  if c.perm.w then iprop(a ↦ₘ c) else iprop(a ↦ₘ{.discard} c)

theorem bootCell_intro {a : Addr} {c : Cell} : ⊢ (a ↦ₘ c) ==∗ bootCell a c := by
  unfold bootCell
  cases c.perm.w with
  | true =>
    rw [if_pos rfl]
    iintro H0
    imodintro
    iexact H0
  | false =>
    rw [if_neg Bool.false_ne_true]
    exact ptsC_persist

theorem boot_cells : ∀ (l : List (Addr × Cell)),
    ⊢ ([∗list] kv ∈ l, kv.1 ↦ₘ kv.2) ==∗ [∗list] kv ∈ l, bootCell kv.1 kv.2
  | [] => by
    iintro _
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | kv :: l => by
    iintro Hl0
    ihave ⟨H0, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl0
    imod boot_cells l $$ Hl with Hl
    imod bootCell_intro $$ H0 with H0
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H0 Hl

/-- The proof obligation for a configuration: from the cells in `l` (see
`bootCell`) and ownership of the kernel state, the process runs safely. -/
abbrev SepSafe (f : Regs) (l : List (Addr × Cell)) (os : OS) : Prop :=
  ∀ [G : EngineGS], ⊢ ([∗list] kv ∈ l, bootCell kv.1 kv.2) -∗ osIs os -∗
    WP (AExpr.run f) {{ _v, iprop(True) }}

omit G in
/-- **Adequacy of the separation logic.** -/
theorem sep_adequacy (f : Regs) (m : AMem) (l : List (Addr × Cell)) (hnd : NoDupKeys l)
    (hok : MemOK (PartialMap.ofList l) m.mem) (Hwp : SepSafe f l m.os) :
    SafeFrom (.run f, m) := by
  intro t σ hr e he
  refine (wp_adequacy (GF := EngineS) .NotStuck (AExpr.run f) m (fun _ => True) ?_).adequate_not_stuck
    t σ e rfl hr he
  intro inv κs
  imod (ghost_map_alloc (GF := EngineS) (H := MemF) (PartialMap.ofList l : MemF Cell))
    with ⟨%γm, Hauth, Hpts⟩
  imod (ghost_var_alloc (GF := EngineS) m.os) with ⟨%γo, Hos⟩
  ihave ⟨Hos1, Hos2⟩ := (ghost_var_split (GF := EngineS) γo m.os (1 : Qp).half (1 : Qp).half) $$ [Hos]
  · rw [Qp.half_add_half]; iexact Hos
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γs, -⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γl, -⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Unit) (H := MemF)) with ⟨%γk, -⟩
  imod (ghost_var_alloc (GF := EngineS) (fun _ : List Byte => True)) with ⟨%γb, Hb⟩
  ihave ⟨Hb1, Hb2⟩ := (ghost_var_split (GF := EngineS) γb (fun _ : List Byte => True)
    (1 : Qp).half (1 : Qp).half) $$ [Hb]
  · rw [Qp.half_add_half]; iexact Hb
  letI G : EngineGS := ⟨γm, γo, γs, γl, γk, γb⟩
  have H := @Hwp G
  have hl : ([∗map] k ↦ v ∈ (PartialMap.ofList l : MemF Cell), γm ↪◯MAP[k] v) ⊢
      [∗list] kv ∈ l, kv.1 ↦ₘ kv.2 :=
    (BigSepM.bigSepM_ofList (Φ := fun a c => iprop(γm ↪◯MAP[a] c)) hnd).1
  ihave Hpts := hl $$ Hpts
  imod boot_cells l $$ Hpts with Hpts
  simp only [osIs, osB] at H
  imodintro
  iexists (fun m _ => memInterp m)
  iexists (fun _ => iprop(True))
  dsimp only [memInterp]
  isplitl [Hauth Hos1]
  · iexists PartialMap.ofList l
    iframe Hauth Hos1
    ipureintro
    exact hok
  · iapply H $$ Hpts [Hos2 Hb2]
    iframe Hos2 Hb2

end SafeJIT.X86.Sep
