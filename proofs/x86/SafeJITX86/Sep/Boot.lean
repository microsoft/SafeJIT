/-
Start-up in the separation logic: the top-level safety theorem.

`safe_of_mainSep` reduces the safety of the binary to `MainSepSpec`, an Iris
weakest precondition for `main` from the state in which `__libc_start_main`
calls it (`MainEntry`), given the resources the image provides:

* the ELF headers and read-only data (`seg0`, `seg2`) and the text (`seg1`,
  as `codeAt`), all persistent;
* the data segment (`seg3`: `.data`, `.bss` and the static stack), owned, with
  `_start`'s and `__libc_start_main`'s three stack words at its top
  (`seg3Main`); `main`'s return address is the lowest of them;
* the `argv` array and its strings (`argvAt`), persistent, from the kernel's
  stack;
* the kernel state (`osIs`).

The start-up code itself is run by `safe_of_main` (`Start.lean`); the
initial owned cells are the segments and the kernel's stack (`bootCells`).
-/
import SafeJITX86.Sep.Res
import SafeJITX86.Sep.Rules
import SafeJITX86.Start

namespace SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Cell)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Cells of byte ranges -/

/-- The cells of the bytes `bs` at `a`, with protection `p`. -/
def cellsOf (a : Addr) (p : Perm) : List Byte → List (Addr × Cell)
  | [] => []
  | b :: bs => (a, ⟨p, b⟩) :: cellsOf (a + 1) p bs

theorem toNat_add_ofNat {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem mem_cellsOf : ∀ {a : Addr} {p : Perm} {bs : List Byte} {x : Addr} {c : Cell},
    (x, c) ∈ cellsOf a p bs → ∃ i < bs.length, x = a + BitVec.ofNat 64 i ∧ c = ⟨p, bs.getD i 0⟩
  | _, _, [], _, _, h => by simp [cellsOf] at h
  | a, p, b :: bs, x, c, h => by
    simp only [cellsOf, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, by simp⟩
    · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf h
      refine ⟨i + 1, by simp; omega, ?_, by simp⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem cellsOf_key {a : Addr} {p : Perm} {bs : List Byte} {x : Addr} {c : Cell}
    (h : (x, c) ∈ cellsOf a p bs) (hw : a.toNat + bs.length ≤ 2 ^ 64) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + bs.length := by
  obtain ⟨i, hi, rfl, -⟩ := mem_cellsOf h
  have : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

theorem mem_keys {L : List (Addr × Cell)} {x : Addr} (h : x ∈ L.map (·.1)) : ∃ c, (x, c) ∈ L := by
  obtain ⟨⟨y, c⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨c, hm⟩

theorem toNat_add_one {a : Addr} (h : a.toNat + 1 < 2 ^ 64) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : (1 : Addr).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]; omega

theorem cellsOf_nodup : ∀ (a : Addr) (p : Perm) (bs : List Byte), a.toNat + bs.length ≤ 2 ^ 64 →
    ((cellsOf a p bs).map (·.1)).Nodup
  | _, _, [], _ => by simp [cellsOf]
  | a, p, [b], hw => by simp [cellsOf]
  | a, p, b :: b' :: bs', hw => by
    generalize hbs : b' :: bs' = bs at hw ⊢
    have hb : bs.length ≥ 1 := by subst hbs; simp
    simp only [cellsOf, List.map_cons, List.nodup_cons]
    have hw' : (a + 1).toNat + bs.length ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hw
      rw [toNat_add_one (by omega)]; omega
    refine ⟨fun hm => ?_, cellsOf_nodup (a + 1) p bs hw'⟩
    obtain ⟨c, hc⟩ := mem_keys hm
    have := cellsOf_key hc hw'
    simp only [List.length_cons] at hw
    rw [toNat_add_one (by omega)] at this
    omega

/-- Cells of disjoint ranges have distinct keys. -/
theorem cellsOf_nodup_append {L : List (Addr × Cell)} {a : Addr} {p : Perm} {bs : List Byte}
    (hL : (L.map (·.1)).Nodup) (hw : a.toNat + bs.length ≤ 2 ^ 64)
    (hd : ∀ x c, (x, c) ∈ L → x.toNat < a.toNat ∨ a.toNat + bs.length ≤ x.toNat) :
    ((L ++ cellsOf a p bs).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hL, cellsOf_nodup a p bs hw, fun x hx y hy hxy => ?_⟩
  subst hxy
  obtain ⟨c, hc⟩ := mem_keys hx
  obtain ⟨c', hc'⟩ := mem_keys hy
  have := cellsOf_key hc' hw
  rcases hd x c hc with h | h <;> omega

theorem get?_ofList_mem {L : List (Addr × Cell)} {x : Addr} {c : Cell}
    (h : get? (PartialMap.ofList (M := MemF) L) x = some c) : (x, c) ∈ L := by
  induction L with
  | nil => simp [PartialMap.ofList, get?_empty] at h
  | cons kv L ih =>
    obtain ⟨k, v⟩ := kv
    rw [LawfulPartialMap.ofList_cons, LawfulPartialMap.get?_insert_some_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem memOK_ofList {L : List (Addr × Cell)} {μ : Mem}
    (h : ∀ x c, (x, c) ∈ L → μ x = some c ∧ UserAddr x) : MemOK (PartialMap.ofList L) μ :=
  ⟨fun _ _ hg => (h _ _ (get?_ofList_mem hg)).1, fun _ _ hg => (h _ _ (get?_ofList_mem hg)).2⟩

/-! ## Loads read the bytes of memory -/

theorem loadList_get {μ : Mem} : ∀ {n : Nat} {a : Addr} {s : List Byte}, μ.loadList a n = some s →
    s.length = n ∧ ∀ j < n, ∃ c : Cell, μ (a + BitVec.ofNat 64 j) = some c ∧ c.val = s.getD j 0
  | 0, a, s, h => by simp [Mem.loadList] at h; subst h; simp
  | n + 1, a, s, h => by
    simp only [Mem.loadList, Option.bind_eq_bind, Option.pure_def] at h
    cases h0 : μ a with
    | none => simp [h0] at h
    | some c =>
      cases h1 : μ.loadList (a + 1) n with
      | none => simp only [h0, h1, Option.bind_some, Option.bind_none] at h; cases h
      | some r =>
        simp only [h0, h1, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hr⟩ := loadList_get h1
        refine ⟨by simp [hl], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨c, by simpa using h0, rfl⟩
        | succ j =>
          obtain ⟨c', hc', hv⟩ := hr j (by omega)
          refine ⟨c', ?_, by simpa using hv⟩
          rw [← hc']; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- A load reads the bytes of its value. -/
theorem load_get {μ : Mem} : ∀ {n : Nat} {a : Addr} {w : BitVec (8 * n)}, μ.load a n = some w →
    ∀ i < n, ∃ c : Cell, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = w.extractLsb' (8 * i) 8
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, w, h, i, hi => by
    simp only [Mem.load, Option.bind_eq_bind] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      generalize hr : μ.load (a + 1) n = o at h
      cases o with
      | none => simp at h
      | some r =>
        simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          refine ⟨c, by simpa using hc, ?_⟩
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj]
        | succ i =>
          obtain ⟨c', h1, h2⟩ := load_get hr i (by omega)
          refine ⟨c', ?_, ?_⟩
          · rw [← h1]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          · rw [h2]; apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj,
              show 8 * i + j < 8 * n by omega, show ¬ 8 * (i + 1) + j < 8 by omega,
              show 8 * (i + 1) + j - 8 = 8 * i + j by omega]

theorem qword_getD (w : BitVec 64) {j : Nat} (hj : j < 8) :
    (qword w).getD j 0 = w.extractLsb' (8 * j) 8 := by
  simp [qword, List.getD_eq_getElem?_getD, hj]

/-- An 8-byte load reads the `qword` of its value. -/
theorem load8_get {μ : Mem} {a : Addr} {w : BitVec 64} (h : μ.load a 8 = some w) :
    ∀ j < 8, ∃ c : Cell, μ (a + BitVec.ofNat 64 j) = some c ∧ c.val = (qword w).getD j 0 := by
  intro j hj
  rw [qword_getD _ hj]; exact load_get h j hj

/-- The bytes `[lo, lo + n)` of memory (`0` where unmapped). -/
def memBytes (μ : Mem) (lo : Addr) (n : Nat) : List Byte :=
  (List.range n).map fun i => ((μ (lo + BitVec.ofNat 64 i)).map Cell.val).getD 0

@[simp] theorem memBytes_length (μ : Mem) (lo : Addr) (n : Nat) : (memBytes μ lo n).length = n := by
  simp [memBytes]

theorem memBytes_getD {μ : Mem} {lo : Addr} {n i : Nat} (hi : i < n) :
    (memBytes μ lo n).getD i 0 = ((μ (lo + BitVec.ofNat 64 i)).map Cell.val).getD 0 := by
  simp [memBytes, List.getD_eq_getElem?_getD, hi]

/-- Bytes read from inside `[lo, lo + n)` are a slice of `memBytes`. -/
theorem memBytes_slice {μ : Mem} {lo a : Addr} {n k : Nat} {s : List Byte}
    (hl : s.length = k)
    (hg : ∀ j < k, ∃ c : Cell, μ (a + BitVec.ofNat 64 j) = some c ∧ c.val = s.getD j 0)
    (hlo : lo.toNat ≤ a.toNat) (hhi : a.toNat + k ≤ lo.toNat + n) :
    s = ((memBytes μ lo n).drop (a.toNat - lo.toNat)).take k := by
  apply List.ext_getElem
  · simp [memBytes_length]; omega
  intro j h1 h2
  obtain ⟨c, hc, hv⟩ := hg j (by omega)
  have e : lo + BitVec.ofNat 64 (a.toNat - lo.toNat + j) = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have := memBytes_getD (μ := μ) (lo := lo) (n := n) (i := a.toNat - lo.toNat + j) (by omega)
  rw [e, hc] at this
  have h3 : a.toNat - lo.toNat + j < (memBytes μ lo n).length := by simp [memBytes_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hv
  simp only [Option.getD_some, Option.map_some] at this hv
  simp only [List.getElem_take, List.getElem_drop]
  exact hv.symm.trans this.symm

/-! ## The image -/

/-- The bytes of a loaded segment (its data, zero-filled to `memsz`). -/
def segBytes (s : Segment) : List Byte := (List.range s.memsz).map fun i => s.data.getD i 0

@[simp] theorem segBytes_length (s : Segment) : (segBytes s).length = s.memsz := by simp [segBytes]

theorem segBytes_getD {s : Segment} {i : Nat} (h : i < s.memsz) :
    (segBytes s).getD i 0 = s.data.getD i 0 := by
  simp [segBytes, List.getD_eq_getElem?_getD, h]

/-- The memory in which `main` starts: the kernel's, with `_start`'s return
address, `__libc_start_main`'s saved RAX and `main`'s return address pushed on
the static stack. -/
abbrev mainMem (μ₀ : Mem) : Mem :=
  ((μ₀.store (stackTop - 8) 8 0x4112d1#64).store (stackTop - 16) 8 0#64).store
    (stackTop - 24) 8 0x41121b#64

/-- The data segment when `main` starts. -/
def seg3Main : List Byte :=
  (segBytes Image.seg3).take (Image.seg3.memsz - 24) ++
    (qword 0x41121b#64 ++ qword 0#64 ++ qword 0x4112d1#64)

theorem getD_append_left' {l l' : List Byte} {i : Nat} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {l l' : List Byte} {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take' {l : List Byte} {i n : Nat} (h : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem mainMem_seg3 {μ₀ : Mem} (h : Image.seg3.loaded μ₀) {i : Nat} (hi : i < Image.seg3.memsz) :
    mainMem μ₀ (Image.seg3.vaddr + BitVec.ofNat 64 i) =
      some ⟨Image.seg3.perm, seg3Main.getD i 0⟩ := by
  have h0 := h i hi
  have hm : Image.seg3.memsz = 0x4026290 := rfl
  have hv : (Image.seg3.vaddr + BitVec.ofNat 64 i).toNat = 0x417000 + i :=
    toNat_add_ofNat (by show 0x417000 + i < 2 ^ 64; omega)
  generalize Image.seg3.vaddr + BitVec.ofNat 64 i = x at *
  have hs : stackTop = 0x443d290#64 := rfl
  simp only [mainMem, Mem.store_apply, Mem.inRange, hs]
  by_cases hlo : i < Image.seg3.memsz - 24
  · have e1 : ¬ (x - (0x443d290#64 - 24)).toNat < 8 := by bv_omega
    have e2 : ¬ (x - (0x443d290#64 - 16)).toNat < 8 := by bv_omega
    have e3 : ¬ (x - (0x443d290#64 - 8)).toNat < 8 := by bv_omega
    simp only [e1, e2, e3, decide_false, Bool.false_eq_true, if_false, h0, seg3Main]
    rw [getD_append_left' (by simp [qword]; omega), getD_take' (by omega), segBytes_getD hi]
  · obtain ⟨j, rfl⟩ : ∃ j, i = Image.seg3.memsz - 24 + j := ⟨i - (Image.seg3.memsz - 24), by omega⟩
    have hlen : ((segBytes Image.seg3).take (Image.seg3.memsz - 24)).length = Image.seg3.memsz - 24 := by
      rw [List.length_take, segBytes_length]; omega
    have hgd : seg3Main.getD (Image.seg3.memsz - 24 + j) 0 =
        (qword 0x41121b#64 ++ qword 0#64 ++ qword 0x4112d1#64).getD j 0 := by
      rw [seg3Main, getD_append_right' (by omega), hlen, Nat.add_sub_cancel_left]
    have hq : ∀ k < 8,
        (qword 0x41121b#64 ++ qword 0#64 ++ qword 0x4112d1#64).getD k 0 = (0x41121b#64).extractLsb' (8 * k) 8 ∧
        (qword 0x41121b#64 ++ qword 0#64 ++ qword 0x4112d1#64).getD (k + 8) 0 = (0#64).extractLsb' (8 * k) 8 ∧
        (qword 0x41121b#64 ++ qword 0#64 ++ qword 0x4112d1#64).getD (k + 16) 0 =
          (0x4112d1#64).extractLsb' (8 * k) 8 := by decide
    rw [hgd]
    rcases (show j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) by omega) with hj | hj | hj
    · have hx : x.toNat = 0x443d278 + j := by omega
      have e1 : (x - (0x443d290#64 - 24)).toNat = j := by bv_omega
      have e2 : ¬ (x - (0x443d290#64 - 16)).toNat < 8 := by bv_omega
      have e3 : ¬ (x - (0x443d290#64 - 8)).toNat < 8 := by bv_omega
      simp only [e1, e2, e3, hj, _root_.decide_true, decide_false, Bool.false_eq_true, if_false,
        if_true, h0, Option.map_some, (hq j hj).1]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 8 := ⟨j - 8, by omega⟩
      have hk : k < 8 := by omega
      have e1 : ¬ (x - (0x443d290#64 - 24)).toNat < 8 := by bv_omega
      have e2 : (x - (0x443d290#64 - 16)).toNat = k := by bv_omega
      have e3 : ¬ (x - (0x443d290#64 - 8)).toNat < 8 := by bv_omega
      simp only [e1, e2, e3, hk, _root_.decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, h0, Option.map_some, (hq k hk).2.1]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 16 := ⟨j - 16, by omega⟩
      have hk : k < 8 := by omega
      have e1 : ¬ (x - (0x443d290#64 - 24)).toNat < 8 := by bv_omega
      have e2 : ¬ (x - (0x443d290#64 - 16)).toNat < 8 := by bv_omega
      have e3 : (x - (0x443d290#64 - 8)).toNat = k := by bv_omega
      simp only [e1, e2, e3, hk, _root_.decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, h0, Option.map_some, (hq k hk).2.2]

/-- The protection of the kernel's stack. -/
abbrev stackPerm : Perm := ⟨true, true, false⟩

/-- The cells the proof starts out owning: the four segments (with the start-up
code's stack words) and the kernel's stack `[lo, hi)`. -/
def bootCells (μ₀ : Mem) (lo hi : Addr) : List (Addr × Cell) :=
  cellsOf Image.seg0.vaddr Image.seg0.perm (segBytes Image.seg0) ++
    cellsOf Image.seg1.vaddr Image.seg1.perm (segBytes Image.seg1) ++
    cellsOf Image.seg2.vaddr Image.seg2.perm (segBytes Image.seg2) ++
    cellsOf Image.seg3.vaddr Image.seg3.perm seg3Main ++
    cellsOf lo stackPerm (memBytes μ₀ lo (hi.toNat - lo.toNat))

theorem seg3Main_length : seg3Main.length = Image.seg3.memsz := by
  simp [seg3Main, qword]; decide

/-- Below the static stack's top words, `mainMem` is the kernel's memory. -/
theorem mainMem_skip {μ : Mem} {x : Addr}
    (h : x.toNat < stackTop.toNat - 24 ∨ stackTop.toNat ≤ x.toNat) : mainMem μ x = μ x := by
  have hs : stackTop = 0x443d290#64 := rfl
  have h1 : ¬ (x - (0x443d290#64 - 8)).toNat < 8 := by bv_omega
  have h2 : ¬ (x - (0x443d290#64 - 16)).toNat < 8 := by bv_omega
  have h3 : ¬ (x - (0x443d290#64 - 24)).toNat < 8 := by bv_omega
  simp only [mainMem, hs, Mem.store_apply, Mem.inRange, decide_eq_true_eq, h1, h2, h3, if_false]

theorem seg_ok {μ : Mem} {s : Segment} (h : s.loaded μ) (hv : s.vaddr.toNat + s.memsz ≤ stackTop.toNat - 24)
    {x : Addr} {c : Cell} (hm : (x, c) ∈ cellsOf s.vaddr s.perm (segBytes s)) :
    mainMem μ x = some c ∧ UserAddr x := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
  rw [segBytes_length] at hi
  have hx := toNat_add_ofNat (a := s.vaddr) (i := i) (by
    have : stackTop.toNat < 2 ^ 64 := stackTop.isLt; omega)
  have hst : stackTop.toNat = 0x443d290 := rfl
  rw [mainMem_skip (by omega), h i hi, segBytes_getD hi]
  exact ⟨rfl, by unfold UserAddr SafeJIT.Proc.Sys.userTop; omega⟩

theorem boot_ok {μ₀ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    (hs : ∀ seg ∈ Image.segments, seg.loaded μ₀) (hf : StackFrame μ₀ sp lo hi argv) :
    MemOK (PartialMap.ofList (bootCells μ₀ lo hi)) (mainMem μ₀) := by
  obtain ⟨h46, hhi, -, -, -, hcells, -⟩ := hf
  have hut : Sys.userTop = 2 ^ 47 - 4096 := rfl
  refine memOK_ofList fun x c hm => ?_
  simp only [bootCells, List.mem_append] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · exact seg_ok (hs _ (by simp [Image.segments])) (by decide) hm
  · exact seg_ok (hs _ (by simp [Image.segments])) (by decide) hm
  · exact seg_ok (hs _ (by simp [Image.segments])) (by decide) hm
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
    rw [seg3Main_length] at hi
    have hv3 : Image.seg3.vaddr.toNat = 0x417000 := rfl
    have hm3 : Image.seg3.memsz = 0x4026290 := rfl
    have hx := toNat_add_ofNat (a := Image.seg3.vaddr) (i := i) (by omega)
    refine ⟨mainMem_seg3 (hs _ (by simp [Image.segments])) hi, ?_⟩
    unfold UserAddr SafeJIT.Proc.Sys.userTop
    omega
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
    rw [memBytes_length] at hi
    have hx := toNat_add_ofNat (a := lo) (i := i) (by omega)
    obtain ⟨v, e⟩ := hcells (lo + BitVec.ofNat 64 i) (by omega) (by omega)
    have hst : stackTop.toNat = 0x443d290 := rfl
    rw [mainMem_skip (by omega), e, memBytes_getD hi, e]
    exact ⟨rfl, by unfold UserAddr SafeJIT.Proc.Sys.userTop; omega⟩

theorem seg_key {s : Segment} {x : Addr} {c : Cell} (hm : (x, c) ∈ cellsOf s.vaddr s.perm (segBytes s))
    (hw : s.vaddr.toNat + s.memsz ≤ 2 ^ 64) : s.vaddr.toNat ≤ x.toNat ∧ x.toNat < s.vaddr.toNat + s.memsz := by
  have := cellsOf_key hm (by rwa [segBytes_length]); rwa [segBytes_length] at this

theorem boot_nodup {μ₀ : Mem} {lo hi : Addr} (h46 : 2 ^ 46 ≤ lo.toNat) (hhi : hi.toNat ≤ 2 ^ 47) :
    NoDupKeys (bootCells μ₀ lo hi) := by
  unfold NoDupKeys bootCells
  have k0 : ∀ {x c}, (x, c) ∈ cellsOf Image.seg0.vaddr Image.seg0.perm (segBytes Image.seg0) →
      0x400000 ≤ x.toNat ∧ x.toNat < 0x4001b4 := fun hm => by
    have hv : Image.seg0.vaddr.toNat = 0x400000 := rfl
    have hn : Image.seg0.memsz = 0x4001b4 - 0x400000 := rfl
    have := seg_key hm (by omega); omega
  have k1 : ∀ {x c}, (x, c) ∈ cellsOf Image.seg1.vaddr Image.seg1.perm (segBytes Image.seg1) →
      0x401000 ≤ x.toNat ∧ x.toNat < 0x4112d3 := fun hm => by
    have hv : Image.seg1.vaddr.toNat = 0x401000 := rfl
    have hn : Image.seg1.memsz = 0x4112d3 - 0x401000 := rfl
    have := seg_key hm (by omega); omega
  have k2 : ∀ {x c}, (x, c) ∈ cellsOf Image.seg2.vaddr Image.seg2.perm (segBytes Image.seg2) →
      0x412000 ≤ x.toNat ∧ x.toNat < 0x416420 := fun hm => by
    have hv : Image.seg2.vaddr.toNat = 0x412000 := rfl
    have hn : Image.seg2.memsz = 0x416420 - 0x412000 := rfl
    have := seg_key hm (by omega); omega
  have k3 : ∀ {x c}, (x, c) ∈ cellsOf Image.seg3.vaddr Image.seg3.perm seg3Main →
      0x417000 ≤ x.toNat ∧ x.toNat < 0x443d290 := fun hm => by
    have := cellsOf_key hm (by rw [seg3Main_length]; decide)
    rwa [seg3Main_length] at this
  refine cellsOf_nodup_append (cellsOf_nodup_append (cellsOf_nodup_append
    (cellsOf_nodup_append (cellsOf_nodup _ _ _ (by simp only [segBytes_length]; decide)) (by simp only [segBytes_length]; decide) ?_) (by simp only [segBytes_length]; decide) ?_)
    (by rw [seg3Main_length]; decide) ?_) (by rw [memBytes_length]; omega) ?_
  · intro x c hm; have := k0 hm; left; show _ < 0x401000; omega
  · intro x c hm
    rcases List.mem_append.1 hm with hm | hm
    · have := k0 hm; left; show _ < 0x412000; omega
    · have := k1 hm; left; show _ < 0x412000; omega
  · intro x c hm
    rw [seg3Main_length]
    rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · have := k0 hm; left; show _ < 0x417000; omega
      · have := k1 hm; left; show _ < 0x417000; omega
    · have := k2 hm; left; show _ < 0x417000; omega
  · intro x c hm
    left
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · have := k0 hm; omega
    · have := k1 hm; omega
    · have := k2 hm; omega
    · have := k3 hm; omega

/-! ## Byte ranges -/

variable [G : X86GS]

theorem bytesQ_append {dq : DFrac} {p : Perm} :
    ∀ (bs cs : List Byte) (a : Addr),
    bytesQ a dq p (bs ++ cs) ⊣⊢ bytesQ a dq p bs ∗ bytesQ (a + BitVec.ofNat 64 bs.length) dq p cs
  | [], cs, a => by simp only [List.nil_append, bytesQ, List.length_nil, BitVec.add_zero]; exact emp_sep.symm
  | b :: bs, cs, a => by
    simp only [List.cons_append, bytesQ, List.length_cons]
    rw [show a + BitVec.ofNat 64 (bs.length + 1) = a + 1 + BitVec.ofNat 64 bs.length by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (bytesQ_append bs cs (a + 1))).trans sep_assoc.symm

theorem bytesQ_split {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (a : Addr) :
    bytesQ a dq p bs ⊣⊢
      bytesQ a dq p (bs.take i) ∗ bytesQ (a + BitVec.ofNat 64 (min i bs.length)) dq p (bs.drop i) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [← List.length_take]
  exact bytesQ_append _ _ a

/-- A persistent range contains each of its slices. -/
theorem bytesQ_slice {p : Perm} {a b : Addr} {bs piece : List Byte} (i : Nat)
    (hb : b = a + BitVec.ofNat 64 i) (hp : (bs.drop i).take piece.length = piece)
    (h : i + piece.length ≤ bs.length) :
    bytesQ a .discard p bs ⊢ bytesQ b .discard p piece := by
  subst hb; rw [← hp]; generalize piece.length = k at h ⊢
  refine (bytesQ_split bs i a).1.trans (sep_elim_right.trans ?_)
  rw [Nat.min_eq_left (by omega)]
  exact (bytesQ_split _ k _).1.trans sep_elim_left

theorem bytesQ_persist {p : Perm} :
    ∀ (bs : List Byte) (a : Addr) (dq : DFrac), ⊢ bytesQ a dq p bs ==∗ bytesQ a .discard p bs
  | [], _, _ => by iintro _; imodintro; simp only [bytesQ]; iempintro
  | b :: bs, a, dq => by
    simp only [bytesQ]
    iintro ⟨H0, Hr⟩
    imod ptsC_persist $$ H0 with H0
    imod bytesQ_persist bs (a + 1) dq $$ Hr with Hr
    imodintro; iframe

theorem cellsOf_bootW {p : Perm} (hw : p.w = true) : ∀ (a : Addr) (bs : List Byte),
    ([∗list] kv ∈ cellsOf a p bs, bootCell kv.1 kv.2) ⊢ bytesAt a p bs
  | _, [] => .rfl
  | a, b :: bs => by
    simp only [cellsOf, bytesQ]
    refine BigSepL.bigSepL_cons.1.trans (sep_mono ?_ (cellsOf_bootW hw (a + 1) bs))
    dsimp only [bootCell]; rw [if_pos hw]

theorem cellsOf_bootR {p : Perm} (hw : p.w = false) : ∀ (a : Addr) (bs : List Byte),
    ([∗list] kv ∈ cellsOf a p bs, bootCell kv.1 kv.2) ⊢ bytesQ a .discard p bs
  | _, [] => .rfl
  | a, b :: bs => by
    simp only [cellsOf, bytesQ]
    refine BigSepL.bigSepL_cons.1.trans (sep_mono ?_ (cellsOf_bootR hw (a + 1) bs))
    dsimp only [bootCell]; rw [if_neg (by simp [hw])]

/-! ## `argv` -/

/-- The C string `s` at `a`, persistent. -/
def cstrQ (a : Addr) (p : Perm) (s : List Byte) : IP :=
  iprop(⌜0 ∉ s⌝ ∗ bytesQ a .discard p (s ++ [0]))

/-- The `argv` array at `a`: pointers to the given strings, then `NULL`. -/
def argvAt : Addr → List (Addr × List Byte) → IP
  | a, [] => bytesQ a .discard stackPerm (qword 0)
  | a, e :: t => iprop(bytesQ a .discard stackPerm (qword e.1) ∗ ⌜e.1 ≠ 0⌝ ∗
      cstrQ e.1 stackPerm e.2 ∗ argvAt (a + 8) t)

instance {a l} : Persistent (argvAt (G := G) a l) := by
  induction l generalizing a with
  | nil => simp only [argvAt]; infer_instance
  | cons e t ih => simp only [argvAt, cstrQ]; infer_instance

/-- A persistent range contains everything read from inside it. -/
theorem stack_slice {μ : Mem} {lo x : Addr} {L k : Nat} {s : List Byte} {p : Perm}
    (hl : s.length = k)
    (hg : ∀ j < k, ∃ c : Cell, μ (x + BitVec.ofNat 64 j) = some c ∧ c.val = s.getD j 0)
    (hlo : lo.toNat ≤ x.toNat) (hhi : x.toNat + k ≤ lo.toNat + L) :
    bytesQ lo .discard p (memBytes μ lo L) ⊢ bytesQ x .discard p s := by
  refine bytesQ_slice (x.toNat - lo.toNat) ?_ ?_ (by rw [memBytes_length]; omega)
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [hl]; exact (memBytes_slice hl hg hlo hhi).symm

theorem argv_from {μ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    (hf : StackFrame μ sp lo hi argv) :
    ∀ m j, j + m = argv.length →
      bytesQ lo .discard stackPerm (memBytes μ lo (hi.toNat - lo.toNat)) ⊢
        ∃ args : List (Addr × List Byte), ⌜args.map (·.2) = argv.drop j⌝ ∗
          argvAt (sp + BitVec.ofNat 64 (8 * (j + 1))) args := by
  obtain ⟨h46, hhi, -, hlsp, hsphi, -, -, hargs, hnull, -⟩ := hf
  have hut : Sys.userTop = 2 ^ 47 - 4096 := rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj; subst hj
    iintro #H
    iexists []
    isplitl []; · ipureintro; simp
    simp only [argvAt]
    iapply stack_slice (lo := lo) (L := hi.toNat - lo.toNat) (by simp [qword]) (load8_get hnull)
      (by rw [toNat_add_ofNat] <;> omega) (by rw [toNat_add_ofNat] <;> omega)
    iexact H
  | succ m ih =>
    intro j hj
    have hjl : j < argv.length := by omega
    obtain ⟨p, hl, ⟨-, hc, hz⟩, hplo, hphi⟩ := hargs j hjl
    iintro #H
    ihave ⟨%args, %hm, #HA⟩ := ih (j + 1) (by omega) $$ H
    iexists (p, argv[j]) :: args
    isplitl []; · ipureintro; simp [hm]
    simp only [argvAt]
    isplitl []
    · iapply stack_slice (lo := lo) (L := hi.toNat - lo.toNat) (by simp [qword]) (load8_get hl)
        (by rw [toNat_add_ofNat] <;> omega) (by rw [toNat_add_ofNat] <;> omega)
      iexact H
    isplitl []
    · ipureintro
      intro h0
      have : p.toNat = 0 := by rw [h0]; rfl
      omega
    isplitl []
    · unfold cstrQ; isplitl []; · ipureintro; exact hz
      have ⟨hl', hg'⟩ := loadList_get hc
      iapply stack_slice (L := hi.toNat - lo.toNat) hl' hg' hplo (by omega); iexact H
    rw [show sp + BitVec.ofNat 64 (8 * (j + 1)) + 8 = sp + BitVec.ofNat 64 (8 * (j + 1 + 1)) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    iexact HA

/-! ## The top-level theorem -/

theorem seg1_code {bs : List Byte} :
    bytesQ Image.seg1.vaddr .discard Image.seg1.perm bs ⊢ codeAt Image.seg1.vaddr bs := .rfl

/-- The registers when `main` starts (see `MainEntry`). -/
structure MainRegs (f : Regs) (argc : Nat) (argv : Addr) : Prop where
  cfg : Cfg f
  rip : f .RIP = 0x401030#64
  rsp : (f .GPR)[4]! = stackTop - 24
  rbp : (f .GPR)[5]! = 0
  rdi : (f .GPR)[7]! = BitVec.ofNat 64 argc
  rsi : (f .GPR)[6]! = argv
  argc_lt : argc < 2 ^ 31

omit G in
/-- **`main`'s obligation**: from its entry, with the image's resources, the
`argv` array and the initial kernel state, `main` (and everything it returns
to) runs safely. -/
def MainSepSpec : Prop :=
  ∀ [G : X86GS] (f : Regs) (args : List (Addr × List Byte)) (argv : Addr) (fs : List Byte → Option (List Byte)),
    MainRegs f args.length argv →
    ⊢ bytesQ Image.seg0.vaddr .discard Image.seg0.perm (segBytes Image.seg0) -∗
      codeAt Image.seg1.vaddr (segBytes Image.seg1) -∗
      bytesQ Image.seg2.vaddr .discard Image.seg2.perm (segBytes Image.seg2) -∗
      bytesAt Image.seg3.vaddr Image.seg3.perm seg3Main -∗
      argvAt argv args -∗ osIs (initOS fs) -∗
      WP (AExpr.run f) {{ _v, iprop(True) }}

/-- The boot cells, split into the image's segments and the stack. -/
theorem boot_split {μ₀ : Mem} {lo hi : Addr} :
    ([∗list] kv ∈ bootCells μ₀ lo hi, bootCell kv.1 kv.2) ⊢
      (((bytesQ Image.seg0.vaddr .discard Image.seg0.perm (segBytes Image.seg0) ∗
        bytesQ Image.seg1.vaddr .discard Image.seg1.perm (segBytes Image.seg1)) ∗
        bytesQ Image.seg2.vaddr .discard Image.seg2.perm (segBytes Image.seg2)) ∗
        bytesAt Image.seg3.vaddr Image.seg3.perm seg3Main) ∗
        bytesAt lo stackPerm (memBytes μ₀ lo (hi.toNat - lo.toNat)) := by
  unfold bootCells
  refine BigSepL.bigSepL_append.1.trans (sep_mono ?_ (cellsOf_bootW rfl _ _))
  refine BigSepL.bigSepL_append.1.trans (sep_mono ?_ (cellsOf_bootW rfl _ _))
  refine BigSepL.bigSepL_append.1.trans (sep_mono ?_ (cellsOf_bootR rfl _ _))
  exact BigSepL.bigSepL_append.1.trans (sep_mono (cellsOf_bootR rfl _ _) (cellsOf_bootR rfl _ _))

/-- The boot resources, split up, suffice for `main`. (Stated for abstract
segment contents so that no tactic ever looks inside the image's bytes.) -/
theorem boot_wp {b0 b1 b2 b3 : List Byte} {μ₀ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    {f : Regs} {os : OS} (hf : StackFrame μ₀ sp lo hi argv)
    (hM : ∀ args : List (Addr × List Byte), args.length = argv.length →
      ⊢ bytesQ Image.seg0.vaddr .discard Image.seg0.perm b0 -∗ codeAt Image.seg1.vaddr b1 -∗
        bytesQ Image.seg2.vaddr .discard Image.seg2.perm b2 -∗ bytesAt Image.seg3.vaddr Image.seg3.perm b3 -∗
        argvAt (sp + BitVec.ofNat 64 (8 * (0 + 1))) args -∗ osIs os -∗ WP (AExpr.run f) {{ _v, iprop(True) }}) :
    ⊢ ((((bytesQ Image.seg0.vaddr .discard Image.seg0.perm b0 ∗
        bytesQ Image.seg1.vaddr .discard Image.seg1.perm b1) ∗
        bytesQ Image.seg2.vaddr .discard Image.seg2.perm b2) ∗
        bytesAt Image.seg3.vaddr Image.seg3.perm b3) ∗
        bytesAt lo stackPerm (memBytes μ₀ lo (hi.toNat - lo.toNat))) -∗ osIs os -∗
      WP (AExpr.run f) {{ _v, iprop(True) }} := by
  iintro ⟨⟨⟨⟨#H0, #H1⟩, #H2⟩, H3⟩, Hs⟩ Hos
  ihave #H1 := seg1_code $$ H1
  imod bytesQ_persist _ _ _ $$ Hs with #Hs
  ihave ⟨%args, %hm, #HA⟩ := argv_from hf argv.length 0 (by omega) $$ Hs
  have hlen : args.length = argv.length := by
    rw [← List.length_map (f := (·.2)), hm]; rfl
  iapply (hM args hlen) $$ H0 H1 H2 H3 HA Hos

omit G in
/-- **Safety of the binary** from `main`'s separation-logic obligation. -/
theorem safe_of_mainSep (hmain : MainSepSpec) : Safe Image.entry Image.segments := by
  refine safe_of_main fun n σ hm => ?_
  obtain ⟨hcfg, hrip, hrsp, hrbp, argv, fs, μ₀, sp₀, lo, hi, hseg, hf, -, -, hos, h7, h6, hmem⟩ := hm
  refine safeN_of_safeFrom n σ ?_
  have hf' := hf
  obtain ⟨h46, hhi, -, -, -, -, -, -, -, hl31⟩ := hf'
  have hut : Sys.userTop = 2 ^ 47 - 4096 := rfl
  show SafeFrom (.run σ.regs, ⟨σ.mem, σ.os⟩)
  refine sep_adequacy _ ⟨σ.mem, σ.os⟩ (bootCells μ₀ lo hi) (boot_nodup h46 (by omega))
    (by rw [hmem]; exact boot_ok hseg hf) fun {G} => ?_
  iintro Hm Hos
  ihave H := boot_split $$ Hm
  rw [hos]
  iapply (boot_wp hf fun args hlen => hmain σ.regs args _ fs
    ⟨hcfg, hrip, hrsp, hrbp, by rw [h7, hlen], by rw [h6]; rfl, by omega⟩) $$ H Hos

end SafeJIT.X86.Sep
