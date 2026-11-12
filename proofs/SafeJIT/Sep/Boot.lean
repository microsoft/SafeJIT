/-
Start-up: the top-level safety theorem.

From the kernel's initial memory, the start-up proof builds the resources `main_spec`
needs: the text segment becomes the persistent `textCode` and read-only data
(`BootData`), the data segment is carved into the runtime's globals, buffers and the
static stack, and the initial stack frame becomes the persistent `argvAt`.
`memory_safe_of_cp` chains this with `sep_adequacy` and the start-up code.
-/
import SafeJIT.Sep.BootData
import SafeJIT.Prog.Start
import SafeJIT.Jit.JcSpec
import SafeJIT.Sep.MainSpec

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## `.bss` -/

abbrev zBase : Addr := &cur_line#64
/-- The zero bytes of `.bss` up to `stackTop - 8`. -/
abbrev zLen : Nat := 0x4012f00

theorem zcarve (s i n e : Nat) (b : Addr) (hb : zBase + BitVec.ofNat 64 i = b)
    (hs : s ≤ i) (he : i + n = e) (h : e ≤ zLen) :
    bytesAt (zBase + BitVec.ofNat 64 s) rwPerm ((List.replicate zLen 0).drop s) ⊢
      bytesAt b rwPerm (List.replicate n 0) ∗
        bytesAt (zBase + BitVec.ofNat 64 e) rwPerm ((List.replicate zLen 0).drop e) :=
  carve_at s i n e hb hs he (zeros_piece (by omega)) (by simp; omega)

theorem wordsBytes_zero : ∀ k, wordsBytes (List.replicate k 0) = List.replicate (8 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, wordsBytes, List.flatMap_cons, ← wordsBytes, wordsBytes_zero k, bytesOf_zero,
      List.replicate_append_replicate]; congr 1; omega

section heap
variable [HG : HeapGS]

theorem valOks_zero : ∀ k : Nat, ⊢ [∗list] v ∈ List.replicate k (0 : BitVec 64), valOk v
  | 0 => by iintro; simp only [List.replicate, BigSepL.bigSepL_nil]; iempintro
  | k + 1 => by
    iintro
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply isNum_valOk; unfold IsNum; decide
    iapply valOks_zero k

theorem mtW_le : mtW ≤ 0x7d0000 := by unfold mtW; decide

theorem bnAt_zero {a : Addr} (h : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    bytesAt a rwPerm (List.replicate 512 0) ∗ bytesAt (a + 512) rwPerm (List.replicate 4 0) ⊢ bnAt a := by
  iintro ⟨H1, H2⟩
  isplitl []; · ipureintro; exact h
  isplitl [H1]; · iexists List.replicate 512 0; isplitl []; · ipureintro; exact List.length_replicate
                  iexact H1
  iexists 0; isplitl []; · ipureintro; decide
  iapply zeros_ptsN 4 $$ H2

omit G in
theorem stk_addr (m : Nat) (h : m ≤ 0x3e80000) :
    (stackTop - 16 - 112 - BitVec.ofNat 64 m : Addr) = zBase + BitVec.ofNat 64 (0x4012f08 - 128 - m) := by
  rw [show (stackTop - 16 - 112 : Addr) = &bss+0x4012e10#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show (2 ^ 64 - m % 2 ^ 64 + &bss+0x4012e10) % 2 ^ 64 = (&cur_line + (0x4012f08 - 128 - m) % 2 ^ 64) % 2 ^ 64
  omega

omit G in
theorem stk_addr2 (m : Nat) (h : m ≤ 0x3e80000) :
    (stackTop - 16 - 112 : Addr) = (stackTop - 16 - 112 - BitVec.ofNat 64 m) + BitVec.ofNat 64 m := by
  rw [BitVec.sub_add_cancel]

/-- The collector's zeroed globals in `.bss`. -/
def gcBss : IP := iprop(word8 gcCapA ∗ word8 gcNA ∗ word8 gcStkA ∗ word8 gcCountA ∗
  ptsN gcFnsA (.own 1) rwPerm 8 0 ∗ ptsN gcObjsA (.own 1) rwPerm 8 0)

/-- The collector's state at start-up: no objects, no functions. -/
theorem gcSt_boot : gcBss ∗ word8 gcLimitA ⊢ gcSt (∅ : MemF Kind) [] [] := by
  unfold gcBss gcSt
  iintro ⟨⟨Hk, Hn, Hs, Hc, Hf, Ho⟩, Hl⟩
  isplitl []
  · ipureintro
    refine ⟨List.nodup_nil, fun p => ?_, fun p fi h => ?_, fun p h => ?_, fun p h => ?_⟩
    · simp [get?_empty]
    · simp [get?_empty] at h
    · cases h
    · cases h
  iframe Hk Hn Hs Hc Hl
  isplitl [Ho]; · rw [show gcHead [] = 0 from rfl]; iexact Ho
  iexists 0; iframe Hf; unfold fnReg; ipureintro; rfl

/-- The zeroed `.bss`: the runtime's mutable globals, buffers, and `main`'s stack. -/
theorem bss_boot (S : Addr) (hS : S = stackTop - 16) :
    bytesAt zBase rwPerm (List.replicate zLen 0) ⊢
      cpVars ∗ cdIs 0 ∗ vmVars ∗ globalsInv ∗ joinSt 0 ∗ allocInv ∗ errno ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗ sdWorld ∗ gcBss ∗
      slots (S - 112 - BitVec.ofNat 64 (8 * mtW)) mtW ∗ slots (S - 112) 14 := by
  subst hS
  have hm := mtW_le
  have hz : zLen = 0x4012f00 := rfl
  iintro H
  ihave H := carve0 $$ H
  ihave ⟨Hl, H⟩ := zcarve 0 0 4 4 &cur_line#64 (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hfn, H⟩ := zcarve _ 0x8 8 0x10 &cur_filename#64 (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgk, H⟩ := zcarve _ 0x10 8 0x18 gcCapA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgn', H⟩ := zcarve _ 0x18 8 0x20 gcNA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgs, H⟩ := zcarve _ 0x20 8 0x28 gcStkA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgcc, H⟩ := zcarve _ 0x28 8 0x30 gcCountA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgf, H⟩ := zcarve _ 0x30 8 0x38 gcFnsA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgo, H⟩ := zcarve _ 0x38 8 0x40 gcObjsA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hcd, H⟩ := zcarve _ 0x40 4 0x44 cdA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hve, H⟩ := zcarve _ 0x48 8 0x50 &vm_stack_end#64 (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hvs, H⟩ := zcarve _ 0x50 8 0x58 &vm_stack#64 (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgc, H⟩ := zcarve _ 0x58 4 0x5c gCount (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hnj, H⟩ := zcarve _ 0x5c 4 0x60 njA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hen, H⟩ := zcarve _ 0x60 8 0x68 endAddr (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hcu, H⟩ := zcarve _ 0x68 8 0x70 curAddr (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Her, H⟩ := zcarve _ 0x70 4 0x74 errnoAddr (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgn, H⟩ := zcarve _ 0x78 0x8000 0x8078 gNames (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hgv, H⟩ := zcarve _ 0x8078 0x8000 0x10078 gVals (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hja, H⟩ := zcarve _ 0x10078 8000 0x11fb8 joinA (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨He1, H⟩ := zcarve _ 0x11fb8 512 0x121b8 eBn (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨He2, H⟩ := zcarve _ 0x121b8 4 0x121bc (eBn + 512) (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hed, H⟩ := zcarve _ 0x121c0 780 0x124cc eDig (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hbi, H⟩ := zcarve _ 0x124d0 760 0x127c8 binsAddr (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hsd, H⟩ := zcarve _ 0x127c8 801 0x12ae9 sdDig (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hn1, H⟩ := zcarve _ 0x12af0 512 0x12cf0 sdNum (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hn2, H⟩ := zcarve _ 0x12cf0 4 0x12cf4 (sdNum + 512) (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hd1, H⟩ := zcarve _ 0x12cf8 512 0x12ef8 sdDen (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hd2, H⟩ := zcarve _ 0x12ef8 4 0x12efc (sdDen + 512) (by decide) (by omega) rfl (by omega) $$ H
  ihave ⟨Hst, -⟩ := zcarve _ (0x4012f08 - 128 - 8 * mtW) (8 * mtW + 8 * 14) 0x4012ef8
    (stackTop - 16 - 112 - BitVec.ofNat 64 (8 * mtW))
    (stk_addr _ (by omega)).symm (by omega) (by omega) (by omega) $$ H
  ihave ⟨Hs1, Hs2⟩ := (zeros_split (8 * mtW + 8 * 14) (8 * mtW) (b := stackTop - 16 - 112) (by omega)
    (stk_addr2 _ (by omega))).1 $$ Hst
  rw [show 8 * mtW + 8 * 14 - 8 * mtW = 8 * 14 by omega]
  isplitl [Hl Hfn]
  · unfold cpVars; isplitl [Hfn]; · iexists 0; iapply zeros_ptsN 8 $$ Hfn
    iexists 0; iapply zeros_ptsN 4 $$ Hl
  isplitl [Hcd]; · unfold cdIs; iapply zeros_ptsN 4 $$ Hcd
  isplitl [Hve Hvs]
  · unfold vmVars; iexists 0, 0
    isplitl [Hvs]; · iapply zeros_ptsN 8 $$ Hvs
    iapply zeros_ptsN 8 $$ Hve
  isplitl [Hgc Hgn Hgv]
  · unfold globalsInv globalsAt
    iexists [], List.replicate 4096 0, List.replicate 4096 0
    isplitl []; · ipureintro; simp only [List.length_nil, List.length_replicate, Nat.zero_add, and_self]
    isplitl [Hgc]; · iapply zeros_ptsN 4 $$ Hgc
    rw [List.nil_append, wordsBytes_zero]
    isplitl [Hgn]; · iexact Hgn
    isplitl [Hgv]; · iexact Hgv
    isplitl []; · imodintro; first | iempintro | (iapply BigSepL.bigSepL_nil.2; iempintro)
    imodintro; iapply valOks_zero
  isplitl [Hnj Hja]
  · unfold joinSt; isplitl []; · ipureintro; omega
    isplitl [Hnj]; · iapply zeros_ptsN 4 $$ Hnj
    iapply zeros_slots 1000 $$ Hja
  isplitl [Hen Hcu Hbi]
  · iapply allocInv_boot
    isplitl [Hcu]; · iapply zeros_ptsN 8 $$ Hcu
    isplitl [Hen]; · iapply zeros_ptsN 8 $$ Hen
    iexact Hbi
  isplitl [Her]; · unfold errno; iexists 0; iapply zeros_ptsN 4 $$ Her
  isplitl [He1 He2]; · iapply bnAt_zero (by decide); isplitl [He1]; · iexact He1
                       iexact He2
  isplitl [Hed]; · iapply zeros_any $$ Hed
  isplitl [Hsd Hn1 Hn2 Hd1 Hd2]
  · isplitl [Hsd]; · iapply zeros_any $$ Hsd
    isplitl [Hn1 Hn2]; · iapply bnAt_zero (by decide); isplitl [Hn1]; · iexact Hn1
                         iexact Hn2
    iapply bnAt_zero (by decide); isplitl [Hd1]; · iexact Hd1
    iexact Hd2
  isplitl [Hgk Hgn' Hgs Hgcc Hgf Hgo]
  · unfold gcBss
    isplitl [Hgk]; · iexists 0; iapply zeros_ptsN 8 $$ Hgk
    isplitl [Hgn']; · iexists 0; iapply zeros_ptsN 8 $$ Hgn'
    isplitl [Hgs]; · iexists 0; iapply zeros_ptsN 8 $$ Hgs
    isplitl [Hgcc]; · iexists 0; iapply zeros_ptsN 8 $$ Hgcc
    isplitl [Hgf]; · iapply zeros_ptsN 8 $$ Hgf
    iapply zeros_ptsN 8 $$ Hgo
  isplitl [Hs1]; · iapply zeros_slots $$ Hs1
  iapply zeros_slots $$ Hs2

end heap

/-! ## The initial stack -/

omit G in
theorem toNat_add_ofNat {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A persistent memory range contains everything loaded from inside it. -/
theorem stack_slice {μ : Mem} {lo x : Addr} {L k : Nat} {s : List Byte} {p : Perm}
    (hs : μ.loadList x k = some s) (hlo : lo.toNat ≤ x.toNat) (hhi : x.toNat + k ≤ lo.toNat + L) :
    bytesQ lo .discard p (memBytes μ lo L) ⊢ bytesQ x .discard p s := by
  have hl := (loadList_get hs).1
  refine bytesQ_slice (x.toNat - lo.toNat) ?_ ?_ (by rw [memBytes_length]; omega)
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [hl]; exact (memBytes_slice hs hlo hhi).symm

theorem argv_from {μ : Mem} {sp lo hi : Addr} {argv : List (List Byte)} (hf : StackFrame μ sp lo hi argv) :
    ∀ m j, j + m = argv.length →
      bytesQ lo .discard rwPerm (memBytes μ lo (hi.toNat - lo.toNat)) ⊢
        ∃ args : List (Addr × List Byte), ⌜args.map (·.2) = argv.drop j⌝ ∗
          argvAt (sp + BitVec.ofNat 64 (8 * (j + 1))) args := by
  obtain ⟨h37, h38, -, hlsp, hsphi, -, -, hargs, hnull, -⟩ := hf
  intro m
  induction m with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj; subst hj
    iintro #H
    iexists []
    isplitl []; · ipureintro; simp
    simp only [argvAt]
    rw [ptsN_eq_bytes]
    iapply stack_slice (lo := lo) (L := hi.toNat - lo.toNat) (load_loadList hnull) (by rw [toNat_add_ofNat] <;> omega)
      (by rw [toNat_add_ofNat] <;> omega)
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
    · rw [ptsN_eq_bytes]
      iapply stack_slice (lo := lo) (L := hi.toNat - lo.toNat) (load_loadList hl) (by rw [toNat_add_ofNat] <;> omega)
        (by rw [toNat_add_ofNat] <;> omega)
      iexact H
    isplitl []; · ipureintro; constructor
                  · intro h0
                    have : p.toNat = 0 := by rw [show p = 0 from h0]; rfl
                    omega
                  · omega
    isplitl []
    · unfold cstrQ; isplitl []; · ipureintro; exact hz
      iapply stack_slice (L := hi.toNat - lo.toNat) hc hplo (by omega); iexact H
    rw [show sp + BitVec.ofNat 64 (8 * (j + 1)) + 8 = sp + BitVec.ofNat 64 (8 * (j + 1 + 1)) by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]; congr 2]
    iexact HA

/-! ## The initial owned cells -/

omit G in
/-- The initial data segment up to `stackTop - 8`. -/
theorem dataInit_eq : dataInit = dataBytes ++ List.replicate zLen 0 := rfl

/-- The cells the proof starts out owning: the text segment, the data segment below
`stackTop - 8` and the kernel's stack. -/
def bootCells (μ₀ : Mem) (lo hi : Addr) : List (Addr × Cell) :=
  cellsOf &__ehdr_start#64 rxPerm textSegment.data ++ cellsOf dBase rwPerm dataInit ++
    cellsOf lo rwPerm (memBytes μ₀ lo (hi.toNat - lo.toNat))

omit G in
theorem getD_app_zeros (l : List Byte) (n i : Nat) : (l ++ List.replicate n 0).getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := l) (by omega),
      List.getElem?_replicate]
    split <;> rfl

omit G in
theorem store_skip {μ : Mem} {x : Addr} {n : Nat} {w : BitVec (8 * n)}
    (h : x.toNat < &bss+0x4012e88 ∨ &__libc_stack_top ≤ x.toNat) (hn : n = 8) :
    μ.store (stackTop - 8) n w x = μ x := by
  subst hn
  have : ¬ (x - (stackTop - 8)).toNat < 8 := by simp only [stackTop]; bv_omega
  show (if _ then _ else _) = _
  rw [if_neg (by simpa [Mem.inRange] using this)]

omit G in
theorem boot_ok {μ₀ : Mem} {sp lo hi : Addr} {argv : List (List Byte)} {w : BitVec (8 * 8)}
    (ht : textSegment.loaded μ₀) (hd : dataSegment.loaded μ₀) (hf : StackFrame μ₀ sp lo hi argv)
    (hs : μ₀.Sane) : MemOK (PartialMap.ofList (bootCells μ₀ lo hi)) (μ₀.store (stackTop - 8) 8 w) := by
  obtain ⟨h37, h38, -, -, -, hcells, -⟩ := hf
  refine memOK_ofList fun x c hm => ?_
  have user : ∀ c', μ₀ x = some c' → x.toNat < 2 ^ 38 → UserAddr x := fun c' h h' =>
    ⟨by unfold Sys.userTop; omega, (hs x c' h).2⟩
  simp only [bootCells, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
    rw [textData_length] at hi
    have hx : (&__ehdr_start#64 + BitVec.ofNat 64 i).toNat = &__ehdr_start + i :=
      toNat_add_ofNat (by show &__ehdr_start + i < 2 ^ 64; omega)
    have e := ht i hi
    rw [store_skip (by omega) rfl]
    exact ⟨e, user _ e (by omega)⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
    rw [dataInit_length] at hi
    have hx : (dBase + BitVec.ofNat 64 i).toNat = &op_names + i :=
      toNat_add_ofNat (by show &op_names + i < 2 ^ 64; omega)
    have e : μ₀ (dBase + BitVec.ofNat 64 i) = some ⟨rwPerm, dataBytes.getD i 0⟩ :=
      hd i (by show i < 0x401e1f0; omega)
    rw [store_skip (by omega) rfl, e, dataInit_eq, getD_app_zeros]
    exact ⟨rfl, user _ e (by omega)⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
    rw [memBytes_length] at hi
    have hx := toNat_add_ofNat (a := lo) (i := i) (by omega)
    obtain ⟨v, e⟩ := hcells (lo + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [store_skip (by omega) rfl, e, memBytes_getD hi, e]
    exact ⟨rfl, user _ e (by omega)⟩

omit G in
theorem sepSafe_ofList {r : ARegs} {os : OS} {l : List (Addr × Cell)} (hd : NoDupKeys l)
    (h : ∀ [EngineGS], ⊢ ([∗list] kv ∈ l, kv.1 ↦ₘ kv.2) -∗ osIs os -∗
      WP (AExpr.run r) {{ _v, iprop(True) }}) :
    SepSafe r (PartialMap.ofList l) os := by
  intro G
  iintro Hm Hos
  ihave Hm := (BigSepM.bigSepM_ofList (Φ := fun a c => iprop(a ↦ₘ c)) hd).1 $$ Hm
  iapply h $$ Hm Hos

theorem boot_nodup {μ₀ : Mem} {lo hi : Addr} (h37 : 2 ^ 37 ≤ lo.toNat) (h38 : hi.toNat ≤ 2 ^ 38) :
    NoDupKeys (bootCells μ₀ lo hi) := by
  unfold NoDupKeys bootCells
  have e1 : (&__ehdr_start#64 : Addr).toNat = &__ehdr_start := rfl
  have e2 : dBase.toNat = &op_names := rfl
  have ht : (&__ehdr_start#64 : Addr).toNat + textSegment.data.length ≤ 2 ^ 64 := by
    rw [textData_length, e1]; omega
  have hd : dBase.toNat + dataInit.length ≤ 2 ^ 64 := by rw [dataInit_length, e2]; omega
  refine cellsOf_nodup_append (cellsOf_nodup_append (cellsOf_nodup _ _ _ ht) hd ?_)
    (by rw [memBytes_length]; omega) ?_
  · intro x c hm
    have := cellsOf_key hm ht
    rw [textData_length, e1] at this; left; rw [e2]; omega
  · intro x c hm
    left
    rcases List.mem_append.1 hm with hm | hm
    · have := cellsOf_key hm ht; rw [textData_length, e1] at this; omega
    · have := cellsOf_key hm hd; rw [dataInit_length, e2] at this; omega

/-! ## Calling `main` -/

section main
variable [HG : HeapGS]

/-- No debugging option is given. -/
def NoDbg (argv : List (List Byte)) : Prop := ∀ a ∈ argv.drop 1, ¬ Dbg a

theorem boot_main {x f : Nat → BitVec 64} {os : OS} {args : List (Addr × List Byte)} (hCP : ⊢ CP)
    (h1 : OutFd os 1) (h2 : OutFd os 2) (hx0 : x 0 = 0) (hra : x 1 = &__libc_start_main+0x10#64)
    (hsp : x 2 = stackTop - 16) (hgp : x 3 = gpAddr)
    (h10 : x 10 = BitVec.signExtend 64 ((BitVec.ofNat 64 args.length).extractLsb' 0 32))
    (hav : (x 11).toNat % 8 = 0) (hab : (x 11).toNat + 8 * (args.length + 1) < 2 ^ 64)
    (hlen : args.length < 2 ^ 31) (hnd : ∀ a ∈ args.drop 1, ¬ Dbg a.2) :
    ⊢ bytesQ &__ehdr_start#64 .discard rxPerm textSegment.data -∗ bytesAt dBase rwPerm dataBytes -∗
      bytesAt zBase rwPerm (List.replicate zLen 0) -∗ □ argvAt (x 11) args -∗
      (HG.γh ↪●MAP (∅ : MemF Kind)) -∗ osIs os -∗
      WP (AExpr.run ⟨&main#64, x, f⟩) {{ _v, iprop(True) }} := by
  have hm := mtW_le
  iintro #Ht Hd Hz #HA Hh Hos
  ihave ⟨#Hc, #Hr⟩ := text_ro $$ Ht
  ihave ⟨#Hf, #Hrt, #Hpe⟩ := ro_boot $$ Hr
  imod data_boot h1 h2 $$ Hd with ⟨Ho, Hor, Hss, Hfo, #Hmk, #Hnum, Hgl⟩
  ihave ⟨Hcp, Hcd, Hvv, Hg, Hj, Hal, He, Hbn, Hed, Hsd, Hgb, Hs1, Hs2⟩ := bss_boot (x 2) hsp $$ Hz
  ihave #HV := Jit.vc_holds $$ Hc
  ihave #HP := hCP
  ihave HC : rtCtx rxPerm $$ []
  · unfold rtCtx
    isplitl []; · ipureintro; rfl
    isplitl []; · iexact Hc
    isplitl []; · iexact Hf
    isplitl []; · iexact Hrt
    isplitl []; · isplitl []; · iexact Hmk
                  iexact Hnum
    iexact Hr
  icases HC with #HC
  ihave HΦ : □ (∀ _b : Byte, iprop(True : IP)) $$ []
  · imodintro; iintro %_; ipureintro; trivial
  icases HΦ with #HΦ
  ihave HW : rtWorld $$ [Hos Hss He Hal Hh Hbn Hed Hsd Hgb Hgl]
  · unfold rtWorld; iexists os
    isplitl [Hos]; · iexact Hos
    isplitl [Hss]; · iexact Hss
    isplitl [He]; · iexact He
    isplitl [Hal]; · iexact Hal
    isplitl [Hh Hgb Hgl]
    · unfold heapInv heapL; iexists ∅, [], []; isplitl [Hh]; · iexact Hh
      isplitl []; · iapply BigSepM.bigSepM_empty.2; iempintro
      iapply gcSt_boot; isplitl [Hgb]; · iexact Hgb
      iexact Hgl
    isplitl [Hbn]; · iexact Hbn
    isplitl [Hed]; · iexact Hed
    iexact Hsd
  iapply (main_spec (Φ := fun _ => iprop(True)) (pm := rxPerm) (args := args) (fd0 := 0) (af0 := 0)
    (pos0 := 0) hx0 hra (by rw [hsp]; decide) (by rw [hsp]; unfold mtW at hm ⊢; bv_omega) hgp h10 hav hab
    hlen hnd) $$ HV HP HC HΦ Hpe HA Ho Hor Hvv Hfo HW Hg Hcp Hj Hcd Hs1 Hs2

end main

/-! ## The top-level theorem -/

omit G in
/-- **Memory safety of `safejit`.**  Started on any arguments without the debugging options
and on any file system, the `safejit` executable never gets stuck: it never executes an
invalid instruction, never accesses memory outside the mappings it is allowed to access, and
only makes well-formed system calls — including in the code its JIT compiler generates.
The hypothesis `hCP` is the specification of the bytecode compiler `compile_program`. -/
theorem memory_safe_of_cp (hCP : ∀ [EngineGS] [HeapGS], ⊢ CP) : BinarySafeOn NoDbg := by
  refine binarySafe_of_main fun n s hs σ hσ hc _ => ?_
  obtain ⟨hpc, hx0, hra, hsp, hgp, -, argv, fs, μ₀, sp₀, lo, hi, hP, hseg, hf, -, hsane, -, hos, h10, h11,
    hmem⟩ := hs
  refine safeN_of_safeFrom n σ hc ?_
  have hconf : conf σ = (.run ⟨s.pc, s.x, s.f⟩, ⟨s.mem, s.os⟩) := by subst hσ; rfl
  rw [hconf]
  have ht := hseg textSegment (by simp [segments])
  have hd := hseg dataSegment (by simp [segments])
  have hf' := hf
  obtain ⟨h37, h38, hsp16, hlsp, hsphi, -, -, -, -, hl31⟩ := hf'
  refine sep_adequacy _ ⟨s.mem, s.os⟩ (PartialMap.ofList (bootCells μ₀ lo hi)) ?_ ?_
  · rw [hmem]; exact boot_ok ht hd hf hsane
  refine sepSafe_ofList (boot_nodup (μ₀ := μ₀) h37 h38) fun {G} => ?_
  iintro Hm Hos
  unfold bootCells
  ihave ⟨Hm, Hs⟩ := BigSepL.bigSepL_append.1 $$ Hm
  ihave ⟨Ht, Hd⟩ := BigSepL.bigSepL_append.1 $$ Hm
  ihave Ht := (cellsOf_sep _ _ _).1 $$ Ht
  ihave Hd := (cellsOf_sep _ _ _).1 $$ Hd
  ihave Hs := (cellsOf_sep _ _ _).1 $$ Hs
  imod bytesQ_persist _ _ _ $$ Ht with #Ht
  imod bytesQ_persist _ _ _ $$ Hs with #Hs
  rw [dataInit_eq]
  ihave ⟨Hd, Hz⟩ := (bytesQ_append _ _ _).1 $$ Hd
  rw [dataBytes_length, show dBase + BitVec.ofNat 64 45800 = zBase from rfl]
  ihave ⟨%args, %hm, #HA⟩ := argv_from hf argv.length 0 (by omega) $$ Hs
  imod (ghost_map_alloc (GF := EngineS) (H := MemF) (∅ : MemF Kind)) with ⟨%γ, Hh, -⟩
  letI HG : HeapGS := ⟨γ⟩
  have hlen : args.length = argv.length := by rw [← List.length_map (f := (·.2)), hm]; rfl
  rw [hpc, show sp₀ + BitVec.ofNat 64 (8 * (0 + 1)) = s.x 11 by rw [h11]; rfl]
  iapply (boot_main (HG := HG) (x := s.x) (f := s.f) (os := s.os) (args := args) hCP
    (by rw [hos]; exact ⟨1, rfl⟩) (by rw [hos]; exact ⟨2, rfl⟩) hx0 hra hsp hgp
    (by rw [h10, hlen]) (by rw [h11]; bv_omega) (by rw [h11, hlen]; bv_omega) (by omega)
    (fun a ha => by
      have := hP a.2 (by
        rw [List.drop_zero] at hm; rw [← hm, ← List.map_drop]; exact List.mem_map_of_mem ha)
      exact this)) $$ Ht Hd Hz HA Hh Hos

end SafeJIT.Sep
