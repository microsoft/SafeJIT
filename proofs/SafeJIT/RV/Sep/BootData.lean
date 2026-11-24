/-
Start-up, part 1: the text and data segments.

The text segment becomes the persistent `textCode` and read-only data (`text_ro`,
`ro_boot`); the initialized data segment is carved into `opt`, the standard streams, the
`fopen` slot and the read-only `double` constants (`data_boot`).
-/
import SafeJIT.RV.Sep.BootCells
import SafeJIT.RV.Jit.Intf.Dispatch
import SafeJIT.RV.Jit.Size
import SafeJIT.RV.Sep.Intf.MainTail

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The protection of the text segment. -/
abbrev rxPerm : Perm := ⟨true, false, true⟩

abbrev zBase : Addr := &cur_line#64
/-- The zero bytes of `.bss` below the top 32 bytes, where `__libc_start` and
`__libc_start_main` save their return addresses. -/
abbrev zLen : Nat := &__libc_stack_top - 32 - &cur_line

/-- The initial bytes of the data segment below `stackTop - 32`. -/
def dataInit : List Byte := dataBytes ++ List.replicate zLen 0

theorem flatMap8_length : ∀ ws : List Nat,
    (ws.flatMap fun w => (List.range 8).map fun i => BitVec.ofNat 8 (w >>> (8 * i))).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by rw [List.flatMap_cons, List.length_append, flatMap8_length ws]; simp; omega

theorem dataBytes_length : dataBytes.length = dataBytesLen := by
  rw [dataBytes, u64Bytes, List.length_take, flatMap8_length,
    show dataBytesWords.length = dataBytesWordsLen by decide +kernel]; rfl

theorem dataInit_length : dataInit.length = &__libc_stack_top - 32 - &op_names := by
  rw [dataInit, List.length_append, List.length_replicate, dataBytes_length]; rfl

theorem textData_length : textSegment.data.length = &__rx_end - &__ehdr_start := by
  simp only [textSegment, List.length_append, preText_length, length_flatMap_wordBytes, text_length,
    postText_length]; rfl

theorem bytesOf_wordBytes (w : BitVec 32) : bytesOf 4 w = wordBytes w := by
  simp only [bytesOf, wordBytes, List.cons.injEq]
  and_intros <;> first | rfl | trivial | bv_decide

variable [G : EngineGS]

/-- The words of a code list, read-only. -/
theorem flat_words {p : Perm} : ∀ (l : List TWord) (a : Addr),
    bytesQ a .discard p (l.flatMap fun t => wordBytes t.encode) ⊢
      □ ∀ k t, ⌜l[k]? = some t⌝ → bytesQ (a + BitVec.ofNat 64 (4 * k)) .discard p (wordBytes t.encode)
  | [], a => by
    iintro -; imodintro; iintro %k %t %h; simp at h
  | t :: l, a => by
    rw [List.flatMap_cons]
    iintro H
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ _).1 $$ H
    ihave #IH := flat_words l _ $$ H2
    imodintro
    iintro %k %t' %h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]; iexact H1
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      ihave H3 := IH $$ %k %t' %h
      rw [wordBytes_length, add_ofNat_add, show 4 + 4 * k = 4 * (k + 1) by omega]
      iexact H3

/-- The text segment, read-only: its code and its read-only data. -/
theorem text_ro :
    bytesQ &__ehdr_start#64 .discard rxPerm textSegment.data ∗
      cleanN &__ehdr_start#64 textSegment.data.length ⊢ textCode ∗ roImg rxPerm := by
  have hcl : ∀ k < textLen, cleanN &__ehdr_start#64 (&__rx_end - &__ehdr_start) ⊢
      cleanN (textAddr k) 4 := fun k hk =>
    cleanN_slice (380 + 4 * k) 4 (by
      unfold textAddr
      rw [show textBase = (&__ehdr_start#64 : Addr) + BitVec.ofNat 64 380 from rfl, add_ofNat_add])
      (by rw [textLen_eq] at hk; show 380 + 4 * k + 4 ≤ &__rx_end - &__ehdr_start; omega)
  rw [textData_length]
  iintro ⟨#H, #Hk⟩
  simp only [textSegment, List.append_assoc]
  ihave ⟨-, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨#Ht, #Hr⟩ := (bytesQ_append _ _ _).1 $$ H
  rw [preText_length, preTextLen_eq, length_flatMap_wordBytes, text_length, textLen_eq,
    add_ofNat_add]
  isplitl []
  · ihave #Hw := flat_words text _ $$ Ht
    unfold textCode
    imodintro
    iintro %k %hk
    have hk' : k < text.length := by rw [text_length]; exact hk
    ihave H := Hw $$ %k %(textAt k) %(by rw [List.getElem?_eq_getElem hk', text_getElem])
    ihave #Hn := hcl k hk $$ Hk
    unfold instrAt
    iexists rxPerm
    isplitr; · ipureintro; rfl
    isplitr [Hn]
    · rw [ptsN_eq_bytes, bytesOf_wordBytes]
      unfold textAddr
      rw [show textBase = (&__ehdr_start#64 : Addr) + BitVec.ofNat 64 380 from rfl]
      rw [add_ofNat_add]
      iexact H
    · iexact Hn
  · unfold roImg
    rw [show (&_etext#64 : Addr) = (&__ehdr_start#64 : Addr) + BitVec.ofNat 64 (380 + 4 * 24481) from rfl]
    iexact Hr

/-! ## Read-only data -/

instance {pm : Perm} : Persistent (roImg pm) := by unfold roImg; infer_instance

omit G in
theorem take16_length {j : Nat} (h : j + 16 ≤ postTextLen) : ((postText.drop j).take 16).length = 16 := by
  rw [List.length_take, List.length_drop, postText_length]; omega

omit G in
theorem psep {P Q R : IP} [Persistent P] (h1 : P ⊢ Q) (h2 : P ⊢ R) : P ⊢ Q ∗ R := by
  iintro #H
  isplitl []
  · iapply h1; iexact H
  · iapply h2; iexact H

theorem ro_at {pm : Perm} (j : Nat) {a : Addr} {piece : List Byte} (ha : &_etext#64 + BitVec.ofNat 64 j = a)
    (hp : (postText.drop j).take piece.length = piece) (hj : j + piece.length ≤ postTextLen) :
    roImg pm ⊢ bytesQ a .discard pm piece := by
  unfold roImg; exact bytesQ_slice j ha.symm hp (by rw [postText_length]; exact hj)

/-- `ro_at` at the offset of `a` in the read-only data. -/
theorem ro_sym {pm : Perm} {a : Addr} {piece : List Byte}
    (hp : (postText.drop (a.toNat - (&_etext#64 : Addr).toNat)).take piece.length = piece)
    (hj : (&_etext#64 : Addr).toNat ≤ a.toNat ∧
      a.toNat - (&_etext#64 : Addr).toNat + piece.length ≤ postTextLen) :
    roImg pm ⊢ bytesQ a .discard pm piece :=
  ro_at _ (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    have h1 := hj.1
    simp only [BitVec.toNat_ofNat] at h1 ⊢
    omega) hp hj.2

set_option maxRecDepth 100000 in
theorem ro_dudl {pm : Perm} : roImg pm ⊢ ∃ du dl : List Byte, ⌜du.length = 16 ∧ dl.length = 16⌝ ∗
    bytesQ &"0123456789ABCDEF"#64 .discard pm du ∗ bytesQ &"0123456789abcdef"#64 .discard pm dl := by
  have l1 := take16_length (j := (&"0123456789ABCDEF"#64 : Addr).toNat - (&_etext#64 : Addr).toNat)
    (by decide)
  have l2 := take16_length (j := (&"0123456789abcdef"#64 : Addr).toNat - (&_etext#64 : Addr).toNat)
    (by decide)
  have h1 := ro_sym (pm := pm) (a := &"0123456789ABCDEF"#64) (by rw [l1]) (by rw [l1]; decide)
  have h2 := ro_sym (pm := pm) (a := &"0123456789abcdef"#64) (by rw [l2]) (by rw [l2]; decide)
  iintro #H
  iexists _, _
  isplitl []; · ipureintro; exact ⟨l1, l2⟩
  isplitl []
  · iapply h1; iexact H
  · iapply h2; iexact H

set_option maxRecDepth 100000 in
theorem ro_boot {pm : Perm} : roImg pm ⊢ fmtRo pm ∗ rtRo pm ∗ perrRo pm := by
  unfold fmtRo eStrs rtRo perrRo
  refine psep (psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_) ?_
  · refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep ro_dudl ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    refine psep (ro_sym (by decide +kernel) (by decide +kernel)) ?_
    exact ro_sym (by decide +kernel) (by decide +kernel)
  · refine psep (psep (ro_sym (by decide +kernel) (by decide +kernel))
      (ro_sym (by decide +kernel) (by decide +kernel))) ?_
    exact psep (ro_sym (by decide +kernel) (by decide +kernel))
      (ro_sym (by decide +kernel) (by decide +kernel))

/-! ## Carving owned ranges -/

theorem carve0 {dq : DFrac} {p : Perm} {a : Addr} {bs : List Byte} :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 0) dq p (bs.drop 0) := by
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.drop_zero]; exact .rfl

/-- Cut the piece `[i, i + n)` off a range whose first `s ≤ i` bytes are gone. -/
theorem carve_at {dq : DFrac} {p : Perm} {a : Addr} {bs : List Byte} (s i n e : Nat) {b : Addr}
    {piece : List Byte} (hb : a + BitVec.ofNat 64 i = b) (hs : s ≤ i) (he : i + n = e)
    (hp : (bs.drop i).take n = piece) (h : e ≤ bs.length) :
    bytesQ (a + BitVec.ofNat 64 s) dq p (bs.drop s) ⊢
      bytesQ b dq p piece ∗ bytesQ (a + BitVec.ofNat 64 e) dq p (bs.drop e) := by
  have hd : (bs.drop s).drop (i - s) = bs.drop i := by rw [List.drop_drop]; congr 1; omega
  have hd2 : (bs.drop s).drop (i - s + n) = bs.drop e := by rw [List.drop_drop]; congr 1; omega
  refine (bytesQ_carve (i - s) n (b := b) ?_ (by rw [hd, hp]) (by simp; omega)).trans ?_
  · rw [add_ofNat_add, ← hb]; congr 2; omega
  · rw [hd2, ← hb, add_ofNat_add, he]

theorem zeros_piece {N i n : Nat} (h : i + n ≤ N) :
    ((List.replicate N (0 : Byte)).drop i).take n = List.replicate n 0 := by
  simp only [List.drop_replicate, List.take_replicate]; congr 1; omega

/-! ## The data segment -/

/-- The first part of a `FILE`: `fd`, `u`, `af`, padding and `pos = 0`. -/
def fileHdr (fd u af : BitVec 32) : List Byte :=
  bytesOf 4 fd ++ (bytesOf 4 u ++ (bytesOf 4 af ++ (bytesOf 4 0 ++ bytesOf 8 0)))

theorem file_boot {fp : Addr} {fd u af : BitVec 32} (h : fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64) :
    bytesAt fp rwPerm (fileHdr fd u af) ∗ bytesAt (fp + 24) rwPerm (List.replicate 4096 0) ⊢
      fileAt fp fd u af 0 := by
  unfold fileHdr
  iintro ⟨H, Hb⟩
  ihave ⟨H1, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H2, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H3, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H4, H5⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length, add_ofNat_add]
  isplitl []; · ipureintro; exact ⟨h.1, h.2, by omega⟩
  isplitl [H1]; · rw [ptsN_eq_bytes]; iexact H1
  isplitl [H2]; · rw [ptsN_eq_bytes, show fp + 4 = fp + BitVec.ofNat 64 4 from rfl]; iexact H2
  isplitl [H3]; · rw [ptsN_eq_bytes, show fp + 8 = fp + BitVec.ofNat 64 (4 + 4) from rfl]; iexact H3
  isplitl [H4]
  · iexists 0; rw [ptsN_eq_bytes, show fp + 12 = fp + BitVec.ofNat 64 (4 + (4 + 4)) from rfl]; iexact H4
  isplitl [H5]
  · rw [ptsN_eq_bytes, show fp + 16 = fp + BitVec.ofNat 64 (4 + (4 + (4 + 4))) from rfl]; iexact H5
  iapply zeros_any $$ Hb

theorem opt_split :
    bytesAt optA rwPerm (optOb 1 200 8 0 0 0) ⊢ optSt ∗ optRest := by
  unfold optOb optSt optRest
  iintro H
  ihave ⟨H1, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H2, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H3, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H4, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H5, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H6, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H7, H8⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length, List.length_cons, List.length_nil, add_ofNat_add, Nat.reduceAdd, optA,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  isplitl [H1 H3 H4 H5 H6 H7]
  · iexists 1, 200, 8, 0, 0, 0
    simp only [ptsN_eq_bytes]
    isplitl [H1]; · iexact H1
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    iexact H7
  · isplitl [H2]; · iexact H2
    iexact H8

/-- `[a, a + 8 * (k + 1))` holding words. -/
theorem words_cons {dq : DFrac} {p : Perm} (a b : Addr) (w : BitVec 64) (ws : List (BitVec 64)) (hb : a + 8 = b) :
    bytesQ a dq p (wordsBytes (w :: ws)) ⊢ ptsN a dq p 8 w ∗ bytesQ b dq p (wordsBytes ws) := by
  unfold wordsBytes
  rw [List.flatMap_cons, ptsN_eq_bytes, ← hb]
  exact (bytesQ_append _ _ _).1.trans (sep_mono .rfl (by rw [bytesOf_length]; exact .rfl))

abbrev dBase : Addr := &op_names#64

/-- The words at `&__SDATA_BEGIN__`: `mk_number`'s and the runtime's `double` constants, then
`gc_limit`, `stderr` and `stdout`. -/
def dWords : List (BitVec 64) :=
  [0xc1e0000000000000, 0x41dfffffffc00000, 0x412e848000000000, 0x408f400000000000,
   0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x3ff0000000000000,
   0x7fefffffffffffff, 0x41f0000000000000, 0x4197d78400000000, 0x41efffffffe00000,
   100000, &files+0x2030, &files+0x1018]

theorem dcarve (s i n e : Nat) (b : Addr) (piece : List Byte) (hb : dBase + BitVec.ofNat 64 i = b)
    (hs : s ≤ i) (he : i + n = e) (hp : (dataBytes.drop i).take n = piece) (h : e ≤ dataBytesLen) :
    bytesAt (dBase + BitVec.ofNat 64 s) rwPerm (dataBytes.drop s) ⊢
      bytesAt b rwPerm piece ∗ bytesAt (dBase + BitVec.ofNat 64 e) rwPerm (dataBytes.drop e) :=
  carve_at s i n e hb hs he hp (by rw [dataBytes_length]; exact h)

/-- `dcarve` at the offset of `b` in the data segment. -/
theorem dsym (s n : Nat) (b : Addr) (piece : List Byte) (hs : s + dBase.toNat ≤ b.toNat)
    (hp : (dataBytes.drop (b.toNat - dBase.toNat)).take n = piece)
    (h : b.toNat - dBase.toNat + n ≤ dataBytesLen) :
    bytesAt (dBase + BitVec.ofNat 64 s) rwPerm (dataBytes.drop s) ⊢
      bytesAt b rwPerm piece ∗
        bytesAt (dBase + BitVec.ofNat 64 (b.toNat - dBase.toNat + n)) rwPerm
          (dataBytes.drop (b.toNat - dBase.toNat + n)) :=
  dcarve s _ n _ b piece (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    have h1 := hs
    simp only [dBase, BitVec.toNat_ofNat] at h1 ⊢
    omega)
    (by omega) rfl hp h

theorem roWord_of {a : Addr} {w : BitVec 64} : ptsN a .discard rwPerm 8 w ⊢ roWord a := by
  unfold roWord; iintro H; iexists w; iexact H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem data_boot {os : OS} (h1 : OutFd os 1) (h2 : OutFd os 2) :
    bytesAt dBase rwPerm dataBytes ⊢ |==> (optSt ∗ optRest ∗ stdStreams os ∗ fileAt fopenSlot 0 0 0 0 ∗
      mkRo rwPerm ∗ numRo ∗ dbgRo ∗ word8 gcLimitA) := by
  iintro H
  ihave H := carve0 $$ H
  ihave ⟨Hdb, H⟩ := dsym 0 360 dBase (dataBytes.take 360) (by decide) (by simp) (by decide) $$ H
  imod bytesQ_persist _ _ _ $$ Hdb with #Hdb
  ihave ⟨Ho, H⟩ := dsym _ 16 optA (optOb 1 200 8 0 0 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hh1, H⟩ := dsym _ 24 &files+0x1018#64 (fileHdr 1 1 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hb1, H⟩ := dsym _ 4096 (&files+0x1018#64 + 24) (List.replicate 4096 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hh2, H⟩ := dsym _ 24 &files+0x2030#64 (fileHdr 2 1 1) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hb2, H⟩ := dsym _ 4096 (&files+0x2030#64 + 24) (List.replicate 4096 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hh3, H⟩ := dsym _ 24 fopenSlot (fileHdr 0 0 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hb3, H⟩ := dsym _ 4096 (fopenSlot + 24) (List.replicate 4096 0) (by decide)
    (by decide +kernel) (by decide) $$ H
  ihave ⟨Hw, -⟩ := dsym _ 120 &__SDATA_BEGIN__#64 (wordsBytes dWords) (by decide)
    (by decide +kernel) (by decide) $$ H
  unfold dWords
  ihave ⟨W0, Hw⟩ := words_cons _ &sdata+0x8#64 _ _ (by decide) $$ Hw
  ihave ⟨W1, Hw⟩ := words_cons _ &sdata+0x10#64 _ _ (by decide) $$ Hw
  ihave ⟨W2, Hw⟩ := words_cons _ &sdata+0x18#64 _ _ (by decide) $$ Hw
  ihave ⟨W3, Hw⟩ := words_cons _ &sdata+0x20#64 _ _ (by decide) $$ Hw
  ihave ⟨W4, Hw⟩ := words_cons _ &sdata+0x28#64 _ _ (by decide) $$ Hw
  ihave ⟨W5, Hw⟩ := words_cons _ &sdata+0x30#64 _ _ (by decide) $$ Hw
  ihave ⟨W6, Hw⟩ := words_cons _ &sdata+0x38#64 _ _ (by decide) $$ Hw
  ihave ⟨W7, Hw⟩ := words_cons _ &sdata+0x40#64 _ _ (by decide) $$ Hw
  ihave ⟨W8, Hw⟩ := words_cons _ &sdata+0x48#64 _ _ (by decide) $$ Hw
  ihave ⟨W9, Hw⟩ := words_cons _ &sdata+0x50#64 _ _ (by decide) $$ Hw
  ihave ⟨W10, Hw⟩ := words_cons _ &sdata+0x58#64 _ _ (by decide) $$ Hw
  ihave ⟨W11, Hw⟩ := words_cons _ &gc_limit#64 _ _ (by decide) $$ Hw
  ihave ⟨Wgl, Hw⟩ := words_cons _ &stderr#64 _ _ (by decide) $$ Hw
  ihave ⟨Wpe, Hw⟩ := words_cons _ &stdout#64 _ _ (by decide) $$ Hw
  ihave ⟨Wpo, -⟩ := words_cons _ &stdin#64 _ _ (by decide) $$ Hw
  imod ptsN_persist _ _ _ _ $$ W0 with #W0
  imod ptsN_persist _ _ _ _ $$ W1 with #W1
  imod ptsN_persist _ _ _ _ $$ W2 with #W2
  imod ptsN_persist _ _ _ _ $$ W3 with #W3
  imod ptsN_persist _ _ _ _ $$ W4 with #W4
  imod ptsN_persist _ _ _ _ $$ W5 with #W5
  imod ptsN_persist _ _ _ _ $$ W6 with #W6
  imod ptsN_persist _ _ _ _ $$ W7 with #W7
  imod ptsN_persist _ _ _ _ $$ W8 with #W8
  imod ptsN_persist _ _ _ _ $$ W9 with #W9
  imod ptsN_persist _ _ _ _ $$ W10 with #W10
  imod ptsN_persist _ _ _ _ $$ W11 with #W11
  imod ptsN_persist _ _ _ _ $$ Wpe with #Wpe
  imodintro
  ihave ⟨Hos, Hor⟩ := opt_split $$ Ho
  isplitl [Hos]; · iexact Hos
  isplitl [Hor]; · iexact Hor
  isplitl [Wpo Hh1 Hb1 Hh2 Hb2]
  · iexists &files+0x1018#64, &files+0x2030#64, 1, 1, 0, 2, 1, 1, 0, 0
    isplitl [Wpo]; · iexact Wpo
    isplitl []; · iexact Wpe
    isplitl [Hh1 Hb1]; · iapply file_boot (by decide); isplitl [Hh1]; · iexact Hh1
                         iexact Hb1
    isplitl [Hh2 Hb2]; · iapply file_boot (by decide); isplitl [Hh2]; · iexact Hh2
                         iexact Hb2
    ipureintro; exact ⟨h1, h2, by decide, by decide⟩
  isplitl [Hh3 Hb3]; · iapply file_boot (by decide); isplitl [Hh3]; · iexact Hh3
                       iexact Hb3
  isplitl []; · unfold mkRo; isplitl []; · iexact W0
                iexact W1
  isplitl []
  · unfold numRo
    isplitl []; · iapply roWord_of; iexact W4
    isplitl []; · iapply roWord_of; iexact W5
    isplitl []; · iapply roWord_of; iexact W6
    isplitl []; · iapply roWord_of; iexact W7
    isplitl []; · iapply roWord_of; iexact W2
    isplitl []; · iapply roWord_of; iexact W3
    isplitl []; · iapply roWord_of; iexact W8
    isplitl []; · iapply roWord_of; iexact W9
    isplitl []; · iapply roWord_of; iexact W10
    iapply roWord_of; iexact W11
  isplitl []; · unfold dbgRo; iexact Hdb
  iexists _; iexact Wgl

end SafeJIT.Sep
