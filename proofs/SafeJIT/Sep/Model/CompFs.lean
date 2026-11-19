import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompFin
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.CompFs`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open Em
omit LY J in
omit HG in
theorem fs_pany {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)
omit LY J in
omit HG in
theorem fs_aapp {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  unfold anyBytes
  iintro ⟨⟨%bs, %h1, H1⟩, ⟨%cs, %h2, H2⟩⟩
  iexists bs ++ cs
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append bs cs a).2
  iframe H1; rw [h1, ← hb]; iexact H2
omit LY J in
omit HG in
theorem fs_papp {a b : Addr} (n m : Nat) {w : BitVec (8 * m)} (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ ptsN b (.own 1) rwPerm m w ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩
  ihave H2 := fs_pany $$ H2
  iapply fs_aapp n m hb $$ [H1 H2]; iframe H1 H2
omit LY J in
omit HG in
theorem fs_eapp {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ (∃ w : BitVec (8 * m), ptsN b (.own 1) rwPerm m w) ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, ⟨%w, H2⟩⟩
  iapply fs_papp n m hb $$ [H1 H2]; iframe H1 H2
omit LY J in
omit HG in
theorem fs_any_slots (k : Nat) {a : Addr} {n : Nat} (h : n = 8 * k) : anyBytes a n ⊢ slots a k := by
  unfold anyBytes; iintro ⟨%bs, %hl, H⟩; iapply bytes_slots k a bs (by omega) $$ H
omit LY J in
omit HG in
theorem zcut {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    bytesAt a rwPerm (List.replicate (n + m) 0) ⊢
      ptsN a (.own 1) rwPerm n 0 ∗ bytesAt b rwPerm (List.replicate m 0) := by
  refine (zeros_split (n + m) n (by omega) hb).1.trans (sep_mono (zeros_ptsN n) ?_)
  rw [Nat.add_sub_cancel_left]
omit LY J in
omit HG in
theorem gbuf_nil0' {a : Addr} {n : Nat} {l : List Byte} (ha : a = 0) (hn : n = 0) (hl : l = []) :
    ⊢ gbuf a n l := by
  subst ha hn hl; unfold gbuf; iexists []; isplitr
  · ipureintro; simp
  ileft; ipureintro; simp
omit LY J in
omit HG in
theorem gbuf_nil0 : ⊢ gbuf 0 0 [] := by
  unfold gbuf; iexists []; isplitr
  · ipureintro; simp
  ileft; ipureintro; simp
omit LY J in
omit HG in
/-- The locals table, empty again, is its slots. -/
theorem locArr_slots (s : Addr) : ∀ (ls : List Loc) (i : Nat), i + ls.length ≤ 1024 →
    locArr s i ls ∗ slots (lcE s (i + ls.length)) (3 * (1024 - (i + ls.length))) ⊢
      slots (lcE s i) (3 * (1024 - i))
  | [], i, _ => by simp only [locArr, List.length_nil, Nat.add_zero]; exact emp_sep.1
  | l :: ls, i, h => by
    simp only [List.length_cons] at h
    simp only [locArr, List.length_cons]
    iintro ⟨⟨E, A⟩, S⟩
    ihave S := locArr_slots s ls (i + 1) (by omega) $$ [A S]
    · iframe A; rw [show i + 1 + ls.length = i + (ls.length + 1) by omega]; iexact S
    ihave E := entAt_slots _ l $$ E
    rw [show 3 * (1024 - i) = 3 + 3 * (1024 - (i + 1)) by omega]
    iapply (slots_split (a := lcE s i) (b := lcE s (i + 1)) 3 _ (lcE_succ s i (by omega))).2
    iframe
omit LY J in
/-- The padding of a `FnState`. -/
def fsPad (s : Addr) : IP :=
  iprop(anyBytes (s + 57#64) 7 ∗ anyBytes (s + 24669#64) 3 ∗ anyBytes (s + 24692#64) 4)
omit LY J in
/-- The emitter of a fresh function with `k` locals (the parameters). -/
def e0 (k : Nat) : Em := ⟨[], [], [], 0, 0, false, 0, -1, -1, 0, k, 0⟩
omit LY J in
omit G HG in
theorem e0_inv (k : Nat) : (e0 k).Inv [] := by
  refine ⟨rfl, rfl, by simp [e0, len], le_refl _, by simp [e0], rfl, le_refl _,
    fun h => by simp [e0] at h, fun pc h => by simp [e0, len] at h, Or.inl ⟨rfl, rfl⟩, Or.inl rfl,
    List.nodup_nil, fun a d h => by simp at h⟩
omit J in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A zeroed `FnState` (but for `last_op = prev_op = -1`) is a fresh one. -/
theorem fs_init (s : Addr) (k : Nat) :
    bytesAt (s + 16#64) rwPerm (List.replicate 24664 0) ∗
      ptsN (s + 24680#64) (.own 1) rwPerm 8 18446744073709551615#64 ∗
      bytesAt (s + 24688#64) rwPerm (List.replicate 24 0) ⊢
    emAt s (e0 k) ∗ csAt s [] 0 ∗ lcAt s [] 0 ∗ tlAt s 0#8 ∗ lpAt s [] ∗ fsPad s := by
  iintro ⟨Z, M, Z2⟩
  ihave ⟨F16, Z⟩ := zcut (a := s + 16#64) (b := s + 24#64) 8 24656 (by bv_omega) $$ Z
  ihave ⟨F24, Z⟩ := zcut (a := s + 24#64) (b := s + 28#64) 4 24652 (by bv_omega) $$ Z
  ihave ⟨F28, Z⟩ := zcut (a := s + 28#64) (b := s + 32#64) 4 24648 (by bv_omega) $$ Z
  ihave ⟨F32, Z⟩ := zcut (a := s + 32#64) (b := s + 40#64) 8 24640 (by bv_omega) $$ Z
  ihave ⟨F40, Z⟩ := zcut (a := s + 40#64) (b := s + 48#64) 8 24632 (by bv_omega) $$ Z
  ihave ⟨F48, Z⟩ := zcut (a := s + 48#64) (b := s + 52#64) 4 24628 (by bv_omega) $$ Z
  ihave ⟨F52, Z⟩ := zcut (a := s + 52#64) (b := s + 56#64) 4 24624 (by bv_omega) $$ Z
  ihave ⟨F56, Z⟩ := zcut (a := s + 56#64) (b := s + 57#64) 1 24623 (by bv_omega) $$ Z
  ihave ⟨P57, Z⟩ := zcut (a := s + 57#64) (b := s + 64#64) 7 24616 (by bv_omega) $$ Z
  ihave ⟨F64, Z⟩ := zcut (a := s + 64#64) (b := s + 72#64) 8 24608 (by bv_omega) $$ Z
  ihave ⟨F72, Z⟩ := zcut (a := s + 72#64) (b := s + 76#64) 4 24604 (by bv_omega) $$ Z
  ihave ⟨F76, Z⟩ := zcut (a := s + 76#64) (b := s + 80#64) 4 24600 (by bv_omega) $$ Z
  ihave ⟨ZL, Z⟩ := (zeros_split (a := s + 80#64) (b := s + 24656#64) 24600 24576 (by omega)
    (by bv_omega)).1 $$ Z
  ihave ⟨F656, Z⟩ := zcut (a := s + 24656#64) (b := s + 24660#64) 4 20 (by bv_omega) $$ Z
  ihave ⟨F660, Z⟩ := zcut (a := s + 24660#64) (b := s + 24664#64) 4 16 (by bv_omega) $$ Z
  ihave ⟨F664, Z⟩ := zcut (a := s + 24664#64) (b := s + 24668#64) 4 12 (by bv_omega) $$ Z
  ihave ⟨F668, Z⟩ := zcut (a := s + 24668#64) (b := s + 24669#64) 1 11 (by bv_omega) $$ Z
  ihave ⟨P669, Z⟩ := zcut (a := s + 24669#64) (b := s + 24672#64) 3 8 (by bv_omega) $$ Z
  ihave F672 := zeros_ptsN 8 $$ Z
  ihave ⟨F688, Z2⟩ := zcut (a := s + 24688#64) (b := s + 24692#64) 4 20 (by bv_omega) $$ Z2
  ihave ⟨P692, Z2⟩ := zcut (a := s + 24692#64) (b := s + 24696#64) 4 16 (by bv_omega) $$ Z2
  ihave ⟨I0, Z2⟩ := zcut (a := s + 24696#64) (b := s + 24704#64) 8 8 (by bv_omega) $$ Z2
  ihave ⟨I8, I12⟩ := zcut (a := s + 24704#64) (b := s + 24708#64) 4 4 (by bv_omega) $$ Z2
  ihave I12 := zeros_ptsN 4 $$ I12
  ihave ⟨M0, M4⟩ := cs_split8 _ _ $$ M
  ihave ZL := zeros_slots 3072 _ $$ ZL
  isplitl [F16 F24 F28 F32 F40 F48 F52 F56 M0 M4 F688]
  · unfold emAt bufAt
    isplitr; · ipureintro; simp [e0]
    isplitl [F16 F24 F28 F32 F40]
    · iexists 0, 0, 0, 0
      isplitr; · ipureintro; simp [e0]
      isplitl [F16]; · iexact F16
      isplitl [F24]; · iapply ptsN_cong rfl (by rfl) $$ F24
      isplitl [F28]; · iapply ptsN_cong rfl (by rfl) $$ F28
      isplitl [F32]; · iexact F32
      isplitl [F40]; · iexact F40
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0])
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0, halfsBytes])
      iapply gbuf_nil0' rfl rfl (by simp [e0])
    isplitl [F48]; · iapply ptsN_cong rfl (by rfl) $$ F48
    isplitl [F52]; · iapply ptsN_cong rfl (by rfl) $$ F52
    isplitl [F56]; · iapply ptsN_cong rfl (by rfl) $$ F56
    isplitl [M0]; · iapply ptsN_cong rfl (by simp only [e0]; decide) $$ M0
    isplitl [M4]; · iapply ptsN_cong (by bv_omega) (by simp only [e0]; decide) $$ M4
    iapply ptsN_cong rfl (by rfl) $$ F688
  isplitl [F64 F72 F76 I0 I8 I12]
  · unfold csAt
    isplitr [I0 I8 I12]
    rotate_left
    · unfold icTab; iexists 0, 0, []
      isplitr; · ipureintro; simp
      isplitl [I0]; · iexact I0
      isplitl [I8]; · iapply ptsN_cong rfl (by rfl) $$ I8
      isplitl [I12]; · iapply ptsN_cong rfl (by rfl) $$ I12
      isplitl
      · iapply gbuf_nil0' rfl rfl (by simp [icsBytes])
      · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
    unfold csAt0
    iexists 0, 0
    isplitr; · ipureintro; simp
    isplitl [F64]; · iexact F64
    isplitl [F72]; · iapply ptsN_cong rfl (by rfl) $$ F72
    isplitl [F76]; · iapply ptsN_cong rfl (by rfl) $$ F76
    isplitl; · iapply gbuf_nil0' rfl rfl (by simp [wordsBytes])
    imodintro; simp; ipureintro; trivial
  isplitl [ZL F656 F660 F664]
  · unfold lcAt
    isplitr; · ipureintro; simp [LocOk]
    isplitr; · simp [locArr]; ipureintro; trivial
    isplitl [ZL]; · iapply slots_mvk (by simp [lcE]) rfl $$ ZL
    isplitl [F656]; · iapply ptsN_cong rfl (by rfl) $$ F656
    isplitl [F660]; · iapply ptsN_cong rfl (by rfl) $$ F660
    isplitl [F664]; · iexists _; iexact F664
    imodintro; simp; ipureintro; trivial
  isplitl [F668]; · iapply ptsN_cong rfl (by rfl) $$ F668
  isplitl [F672]
  · unfold lpAt lpChain; iexists 0; iframe F672; ipureintro; rfl
  unfold fsPad
  ihave P57 := fs_pany $$ P57
  ihave P669 := fs_pany $$ P669
  ihave P692 := fs_pany $$ P692
  iframe
omit LY J in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The `FnState`, with the function finished, is its stack slots again. -/
theorem fs_fin {s a p : Addr} {ls : List Loc} {nl : Nat} {b : BitVec 8} :
    ptsN s (.own 1) rwPerm 8 a ∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p ∗ fsShell s ∗ lcAt s ls nl ∗
      tlAt s b ∗ lpAt s [] ∗ fsPad s ⊢ slots s 3089 := by
  unfold fsShell fsPad lpAt lpChain
  iintro ⟨F0, F8, ⟨F16, F24, F28, F32, F40, F48, F52, F56, F64, F72, F76, F680, F684, F688, I0, I8, I12⟩, Hl, F668,
    ⟨%h, F672, -⟩, P57, P669, P692⟩
  ihave ⟨%hok, HA, HS, F656, F660, F664, -⟩ := lcAt_eq.1 $$ Hl
  have hlen := hok.1
  ihave HL := locArr_slots s ls 0 (by omega) $$ [HA HS]
  · iframe HA; rw [Nat.zero_add]; iexact HS
  ihave HL := slots_any _ _ $$ HL
  ihave H := fs_pany $$ F0
  ihave H := fs_papp (a := s) (b := s + 8#64) 8 8 (by bv_omega) $$ [H F8]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 16#64) 16 8 (by bv_omega) $$ [H F16]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24#64) 24 4 (by bv_omega) $$ [H F24]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 28#64) 28 4 (by bv_omega) $$ [H F28]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 32#64) 32 8 (by bv_omega) $$ [H F32]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 40#64) 40 8 (by bv_omega) $$ [H F40]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 48#64) 48 4 (by bv_omega) $$ [H F48]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 52#64) 52 4 (by bv_omega) $$ [H F52]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 56#64) 56 1 (by bv_omega) $$ [H F56]; · iframe
  ihave H := fs_aapp (a := s) (b := s + 57#64) 57 7 (by bv_omega) $$ [H P57]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 64#64) 64 8 (by bv_omega) $$ [H F64]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 72#64) 72 4 (by bv_omega) $$ [H F72]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 76#64) 76 4 (by bv_omega) $$ [H F76]; · iframe
  ihave H := fs_aapp (a := s) (b := lcE s 0) 80 (8 * (3 * (1024 - 0))) (by simp [lcE]) $$ [H HL]; · iframe
  ihave H := fs_papp (a := s) (b := s + 24656#64) 24656 4 (by bv_omega) $$ [H F656]; · iframe
  ihave H := fs_papp (a := s) (b := s + 24660#64) 24660 4 (by bv_omega) $$ [H F660]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24664#64) 24664 4 (by bv_omega) $$ [H F664]; · iframe
  ihave H := fs_papp (a := s) (b := s + 24668#64) 24668 1 (by bv_omega) $$ [H F668]; · iframe
  ihave H := fs_aapp (a := s) (b := s + 24669#64) 24669 3 (by bv_omega) $$ [H P669]; · iframe
  ihave H := fs_papp (a := s) (b := s + 24672#64) 24672 8 (by bv_omega) $$ [H F672]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24680#64) 24680 4 (by bv_omega) $$ [H F680]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24684#64) 24684 4 (by bv_omega) $$ [H F684]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24688#64) 24688 4 (by bv_omega) $$ [H F688]; · iframe
  ihave H := fs_aapp (a := s) (b := s + 24692#64) 24692 4 (by bv_omega) $$ [H P692]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24696#64) 24696 8 (by bv_omega) $$ [H I0]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24704#64) 24704 4 (by bv_omega) $$ [H I8]; · iframe
  ihave H := fs_eapp (a := s) (b := s + 24708#64) 24708 4 (by bv_omega) $$ [H I12]; · iframe
  iapply fs_any_slots 3089 rfl $$ H
omit LY J in
/-- The fields of a zeroed `Function` besides `name` and `nparams`. -/
def fnZ (p : Addr) : IP := iprop(
  (∃ w : BitVec 32, ptsN p (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 20#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 24#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 32#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 40#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 48#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 56#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 64#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 72#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 80#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 88#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 92#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 96#64) (.own 1) rwPerm 4 w) ∗
  ptsN (p + 104#64) (.own 1) rwPerm 8 0#64 ∗
  (∃ w : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 w) ∗
  (∃ w : BitVec 64, ptsN (p + 120#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 128#64) (.own 1) rwPerm 4 w))
omit LY J in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
omit HG in
theorem fn_zero (p : Addr) :
    bytesAt p rwPerm (List.replicate 136 0) ⊢
      ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (p + 16#64) (.own 1) rwPerm 4 0 ∗ fnZ p := by
  iintro Z
  ihave ⟨F0, Z⟩ := zcut (a := p) (b := p + 4#64) 4 132 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 4#64) (b := p + 8#64) 4 128 (by bv_omega) $$ Z
  ihave ⟨F8, Z⟩ := zcut (a := p + 8#64) (b := p + 16#64) 8 120 (by bv_omega) $$ Z
  ihave ⟨F16, Z⟩ := zcut (a := p + 16#64) (b := p + 20#64) 4 116 (by bv_omega) $$ Z
  ihave ⟨F20, Z⟩ := zcut (a := p + 20#64) (b := p + 24#64) 4 112 (by bv_omega) $$ Z
  ihave ⟨F24, Z⟩ := zcut (a := p + 24#64) (b := p + 28#64) 4 108 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 28#64) (b := p + 32#64) 4 104 (by bv_omega) $$ Z
  ihave ⟨F32, Z⟩ := zcut (a := p + 32#64) (b := p + 40#64) 8 96 (by bv_omega) $$ Z
  ihave ⟨F40, Z⟩ := zcut (a := p + 40#64) (b := p + 44#64) 4 92 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 44#64) (b := p + 48#64) 4 88 (by bv_omega) $$ Z
  ihave ⟨F48, Z⟩ := zcut (a := p + 48#64) (b := p + 56#64) 8 80 (by bv_omega) $$ Z
  ihave ⟨F56, Z⟩ := zcut (a := p + 56#64) (b := p + 60#64) 4 76 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 60#64) (b := p + 64#64) 4 72 (by bv_omega) $$ Z
  ihave ⟨F64, Z⟩ := zcut (a := p + 64#64) (b := p + 72#64) 8 64 (by bv_omega) $$ Z
  ihave ⟨F72, Z⟩ := zcut (a := p + 72#64) (b := p + 80#64) 8 56 (by bv_omega) $$ Z
  ihave ⟨F80, Z⟩ := zcut (a := p + 80#64) (b := p + 88#64) 8 48 (by bv_omega) $$ Z
  ihave ⟨F88, Z⟩ := zcut (a := p + 88#64) (b := p + 92#64) 4 44 (by bv_omega) $$ Z
  ihave ⟨F92, Z⟩ := zcut (a := p + 92#64) (b := p + 96#64) 4 40 (by bv_omega) $$ Z
  ihave ⟨F96, Z⟩ := zcut (a := p + 96#64) (b := p + 100#64) 4 36 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 100#64) (b := p + 104#64) 4 32 (by bv_omega) $$ Z
  ihave ⟨F104, Z⟩ := zcut (a := p + 104#64) (b := p + 112#64) 8 24 (by bv_omega) $$ Z
  ihave ⟨F112, Z⟩ := zcut (a := p + 112#64) (b := p + 113#64) 1 23 (by bv_omega) $$ Z
  ihave ⟨-, Z⟩ := zcut (a := p + 113#64) (b := p + 120#64) 7 16 (by bv_omega) $$ Z
  ihave ⟨F120, Z⟩ := zcut (a := p + 120#64) (b := p + 128#64) 8 8 (by bv_omega) $$ Z
  ihave ⟨F128, -⟩ := zcut (a := p + 128#64) (b := p + 132#64) 4 4 (by bv_omega) $$ Z
  iframe F8 F16
  unfold fnZ
  isplitl [F0]; · iexists _; iexact F0
  isplitl [F20]; · iexists _; iexact F20
  isplitl [F24]; · iexists _; iexact F24
  isplitl [F32]; · iexists _; iexact F32
  isplitl [F40]; · iexists _; iexact F40
  isplitl [F48]; · iexists _; iexact F48
  isplitl [F56]; · iexists _; iexact F56
  isplitl [F64]; · iexists _; iexact F64
  isplitl [F72]; · iexists _; iexact F72
  isplitl [F80]; · iexists _; iexact F80
  isplitl [F88]; · iexists _; iexact F88
  isplitl [F92]; · iexists _; iexact F92
  isplitl [F96]; · iexists _; iexact F96
  isplitl [F104]; · iexact F104
  isplitl [F112]; · iexists _; iexact F112
  isplitl [F120]; · iexists _; iexact F120
  iexists _; iexact F128
omit LY J in
omit HG in
theorem fn_fresh {p nm : Addr} {np : Nat} {pn : Perm} {sn : List Byte}
    (h : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat) (hn : pn.r = true ∧ nm ≠ 0 ∧ sn.length < 2 ^ 32) :
    ptsN (p + 8#64) (.own 1) rwPerm 8 nm ∗ □ cstrQ nm .discard pn sn ∗
      ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 np) ∗ fnZ p ⊢ fnFresh p nm np := by
  unfold fnZ fnFresh
  iintro ⟨F8, #Hn, F16, F0, F20, F24, F32, F40, F48, F56, F64, F72, F80, F88, F92, F96, F104, F112, F120, F128⟩
  isplitr; · ipureintro; exact h
  iframe F0
  isplitl [F8]
  · iexists pn, sn; isplitr; · ipureintro; exact hn
    iframe F8; iexact Hn
  iframe

end SafeJIT.Sep
