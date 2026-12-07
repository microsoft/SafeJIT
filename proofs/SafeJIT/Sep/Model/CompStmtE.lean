import SafeJIT.Holds
import SafeJIT.Proc.Mem
import SafeJIT.Proc.MemFacts
import SafeJIT.Proc.Syscall
import SafeJIT.Sep.BootMem
import SafeJIT.Sep.Bytecode
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Ghost
import SafeJIT.Sep.Kind
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompStmtC
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompStmtE`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
/-- A `Loop`'s fields at `p` (off the chain). -/
def lpS (p : Addr) (l : Lp) : IP :=
  iprop((∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx) ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
    (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
    plAt (p + 32#64) (pl32 l.co))
omit LY J in
omit G HG in
theorem intsBytes_split (ps : List (BitVec 32)) (i : Nat) (h : i < ps.length) :
    intsBytes ps = intsBytes (ps.take i) ++ bytesOf 4 (ps[i]) ++ intsBytes (ps.drop (i + 1)) := by
  have e := List.take_append_drop i ps
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [intsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
omit LY J in
omit G HG in
theorem bytesOf4_inj {a b : BitVec 32} (h : bytesOf 4 a = bytesOf 4 b) : a = b := by
  simp only [bytesOf, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  bv_decide
omit LY J in
omit HG in
/-- Entry `i` of a growable buffer of `int`s. -/
theorem gbuf_getI {p : Addr} {cap : Nat} {ps : List (BitVec 32)} (i : Nat) (h : i < ps.length)
    (hc : 4 * ps.length ≤ cap) :
    gbuf p cap (intsBytes ps) ⊢ ⌜(p + BitVec.ofNat 64 (4 * i)).toNat = p.toNat + 4 * i ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ps[i] ∗
      (ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ps[i] -∗ gbuf p cap (intsBytes ps)) := by
  have hl : (intsBytes ps).length = 4 * ps.length := intsBytes_length ps
  iintro H
  ihave ⟨%w, %⟨h1, h16, hw⟩, Hw, K⟩ := gbuf_set (4 * i) 4 (by omega) (by omega) (by omega) $$ H
  have hA : (intsBytes (ps.take i)).length = 4 * i := by rw [intsBytes_length]; simp; omega
  have hwi : w = ps[i] := by
    apply bytesOf4_inj
    rw [hw, intsBytes_split ps i h, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by rw [hA] <;> exact Nat.le_refl _), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  subst hwi
  isplitr; · ipureintro; exact ⟨h1, h16⟩
  iframe Hw
  iintro Hw
  ihave Hg := K $$ %_ Hw
  have e : ∀ (l : List Byte) k, l.take k ++ (l.drop k).take 4 ++ l.drop (k + 4) = l := by
    intro l k
    rw [List.append_assoc, show l.drop (k + 4) = (l.drop k).drop 4 by rw [List.drop_drop]; try omega,
      List.take_append_drop, List.take_append_drop]
  rw [hw, e]
  iexact Hg
omit LY J in
omit G HG in
theorem sh2 {i : Nat} (h : i < 2 ^ 60) : BitVec.ofNat 64 i <<< 2#6 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
omit LY J in
omit G HG in
theorem addw1' {m : Nat} (h : m < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m + 1#64)) = BitVec.ofNat 64 (m + 1) := by
  have k : ∀ b : BitVec 64, b < 1073741824#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) = b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega
omit LY J in
omit G HG in
theorem ofNat_add1 {m : Nat} : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp
omit LY J in
omit HG in
theorem plAt_nil (a : Addr) :
    ptsN a (.own 1) rwPerm 8 0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 0 ∗ ptsN (a + 12#64) (.own 1) rwPerm 4 0 ⊢
      plAt a [] := by
  unfold plAt gbuf
  iintro ⟨A, B, C⟩
  iexists 0, 0
  isplitr; · ipureintro; exact ⟨Nat.le_refl _, by decide⟩
  iframe A; iframe B; iframe C
  iexists []
  isplitr; · ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  ileft; ipureintro; exact ⟨rfl, rfl⟩
omit LY J in
omit HG in
/-- The zeroed `Loop` at `p`. -/
theorem lp_zero (p : Addr) :
    bytesAt p rwPerm (List.replicate 48 0) ⊢ ptsN p (.own 1) rwPerm 8 0 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 0 ∗ ptsN (p + 12#64) (.own 1) rwPerm 4 0 ∗
      plAt (p + 16#64) [] ∗ plAt (p + 32#64) [] := by
  iintro H
  ihave ⟨H0, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p) (b := p + 8#64) 48 8 (by omega) rfl).1 $$ H
  ihave ⟨H1, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 8#64) (b := p + 12#64) 40 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 12#64) (b := p + 16#64) 36 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H3, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 16#64) (b := p + 24#64) 32 8 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H4, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 24#64) (b := p + 28#64) 24 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H5, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 28#64) (b := p + 32#64) 20 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 32#64) (b := p + 40#64) 16 8 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H7, H8⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 40#64) (b := p + 44#64) 8 4 (by omega) (by bv_omega)).1 $$ H
  ihave H0 := zeros_ptsN 8 $$ H0
  ihave H1 := zeros_ptsN 4 $$ H1
  ihave H2 := zeros_ptsN 4 $$ H2
  ihave H3 := zeros_ptsN 8 $$ H3
  ihave H4 := zeros_ptsN 4 $$ H4
  ihave H5 := zeros_ptsN 4 $$ H5
  ihave H6 := zeros_ptsN 8 $$ H6
  ihave H7 := zeros_ptsN 4 $$ H7
  ihave H8 := zeros_ptsN 4 $$ H8
  iframe H0; iframe H1; iframe H2
  isplitl [H3 H4 H5]
  · iapply plAt_nil
    rw [show p + 16#64 + 8#64 = p + 24#64 by bv_omega, show p + 16#64 + 12#64 = p + 28#64 by bv_omega]
    iframe
  · iapply plAt_nil
    rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, show p + 32#64 + 12#64 = p + 44#64 by bv_omega]
    iframe
omit LY J in
/-- A loop record whose patch lists are gone. -/
abbrev lpRaw (p : Addr) (l : Lp) (p1 p2 : Addr) (n1 c1 n2 c2 : BitVec 32) : IP :=
  iprop((∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx) ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
    (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗
    ptsN (p + 16#64) (.own 1) rwPerm 8 p1 ∗ ptsN (p + 16#64 + 8#64) (.own 1) rwPerm 4 n1 ∗
    ptsN (p + 16#64 + 12#64) (.own 1) rwPerm 4 c1 ∗
    ptsN (p + 32#64) (.own 1) rwPerm 8 p2 ∗ ptsN (p + 32#64 + 8#64) (.own 1) rwPerm 4 n2 ∗
    ptsN (p + 32#64 + 12#64) (.own 1) rwPerm 4 c2)
omit LY J in
omit HG in
theorem lpRaw_slots (p : Addr) (l : Lp) (p1 p2 : Addr) (n1 c1 n2 c2 : BitVec 32) :
    lpRaw p l p1 p2 n1 c1 n2 c2 ⊢ slots p 6 := by
  iintro ⟨⟨%nx, A⟩, B, ⟨%w, C⟩, D1, D2, D3, E1, E2, E3⟩
  simp only [slots]
  isplitl [A]; · iexists _; iexact A
  isplitl [B C]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 = p + 8#64 by rfl, show p + 8#64 + 4 = p + 12#64 by bv_omega]; iframe
  isplitl [D1]
  · iexists _; rw [show p + 8 + 8 = p + 16#64 by bv_omega]; iexact D1
  isplitl [D2 D3]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 + 8 + 8 = p + 16#64 + 8#64 by bv_omega,
      show p + 16#64 + 8#64 + 4 = p + 16#64 + 12#64 by bv_omega]; iframe
  isplitl [E1]
  · iexists _; rw [show p + 8 + 8 + 8 + 8 = p + 32#64 by bv_omega]; iexact E1
  isplitl [E2 E3]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 + 8 + 8 + 8 + 8 = p + 32#64 + 8#64 by bv_omega,
      show p + 32#64 + 8#64 + 4 = p + 32#64 + 12#64 by bv_omega]; iframe
  iempintro
omit LY J in
omit G HG in
theorem lp_hd_ct {l l' : Lp} {L L' : List Lp} (h : (l' :: L').map Lp.hd = (l :: L).map Lp.hd) :
    l'.ct = l.ct ∧ L'.map Lp.hd = L.map Lp.hd := by
  simp only [List.map_cons, List.cons.injEq] at h
  exact ⟨congrArg Prod.snd h.1, h.2⟩
omit LY J in
omit HG in
/-- `fs->barrier = fs->len`. -/
theorem emAt_label {s : Addr} {e : Em} :
    emAt s e ⊢ ⌜e.len < 0x10000⌝ ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) ∗
      (∃ b, ptsN (s + 24688#64) (.own 1) rwPerm 4 b) ∗
      (ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗
        ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗ emAt s e.label) := by
  unfold emAt bufAt Em.len
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; omega
  isplitl [Hlen]; · iexact Hlen
  isplitl [H6]; · iexists _; iexact H6
  iintro Hlen H6
  dsimp only [Em.label, Em.len]
  isplitr; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, by omega⟩
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact hinv
    iframe
  iframe H1 H2 H4 H5 H6
  iapply ptsN_cong rfl (by rfl) $$ H3
omit LY J in
omit G HG in
@[simp] theorem Em.label_sp (e : Em) : e.label.sp = e.sp := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.label_nc (e : Em) : e.label.nconsts = e.nconsts := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.label_nl (e : Em) : e.label.nlocals = e.nlocals := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.label_ni (e : Em) : e.label.nics = e.nics := rfl

end SafeJIT.Sep
