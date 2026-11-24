/-
Lemmas for `finish_function` (`0x403d00`): its code, freezing the `FnState`'s buffers into a
function object, and the 16-byte field moves.
-/
import SafeJIT.X86.Sep.Intf.CompFin
import SafeJIT.X86.Sep.Intf.Memset
import SafeJIT.X86.Sep.CompOpEffect
import SafeJIT.X86.Sep.StrtolParse
import SafeJIT.X86.Sep.CompObjLitA
import SafeJIT.Sep.Model.CompInc
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.CompIdent
import SafeJIT.Sep.Model.CompStmtF
import SafeJIT.Sep.Model.CompFin

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The bytes of `finish_function`, `0x403d00`–`0x403de9`. -/
def ffCode : List Byte :=
  [0x48, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x48,
   0x83, 0xec, 0x08, 0x48, 0x8b, 0xaf, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x01, 0xe2, 0xff, 0xff, 0x31,
   0xc9, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xbe, 0x25, 0x00, 0x00, 0x00, 0xe8, 0x4d,
   0xdd, 0xff, 0xff, 0x48, 0x8b, 0x5d, 0x08, 0x48, 0x8b, 0x45, 0x10, 0x48, 0x63, 0x7d, 0x18, 0x66,
   0x0f, 0x6e, 0x85, 0x54, 0x60, 0x00, 0x00, 0x48, 0x89, 0x43, 0x20, 0x48, 0x8b, 0x45, 0x40, 0x89,
   0x7b, 0x28, 0x48, 0x89, 0x43, 0x30, 0x8b, 0x45, 0x48, 0xc7, 0x03, 0x02, 0x00, 0x00, 0x00, 0x89,
   0x43, 0x38, 0x48, 0x8b, 0x85, 0x78, 0x60, 0x00, 0x00, 0x48, 0x89, 0x43, 0x78, 0x8b, 0x85, 0x80,
   0x60, 0x00, 0x00, 0x89, 0x83, 0x80, 0x00, 0x00, 0x00, 0xf3, 0x0f, 0x6f, 0x4d, 0x20, 0x0f, 0x11,
   0x4b, 0x40, 0x8b, 0x45, 0x34, 0x83, 0xc0, 0x01, 0x66, 0x0f, 0x6e, 0xd0, 0x66, 0x0f, 0x62, 0xc2,
   0x66, 0x0f, 0xd6, 0x43, 0x14, 0xe8, 0xc6, 0x23, 0x00, 0x00, 0x48, 0x63, 0x53, 0x28, 0x31, 0xf6,
   0x48, 0x89, 0x43, 0x50, 0x48, 0x89, 0xc7, 0xe8, 0x84, 0x6f, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8,
   0x7c, 0x11, 0x00, 0x00, 0x80, 0x3d, 0xc3, 0xe3, 0x01, 0x00, 0x00, 0x75, 0x13, 0x48, 0x83, 0xc4,
   0x08, 0x48, 0x89, 0xd8, 0x5b, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x3d, 0xa9, 0xe3, 0x01, 0x00, 0x48, 0x89, 0xde, 0xe8, 0xa1, 0xfe, 0xff, 0xff, 0x48,
   0x83, 0xc4, 0x08, 0x48, 0x89, 0xd8, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem ff_code : textCode ⊢ codeAt 0x403d00#64 ffCode := textCode_code (by decide +kernel)

theorem xff_undef : IsSpecial 0xfffa000000000003#64 := by
  unfold IsSpecial ptrMask; constructor <;> decide

theorem xff_setXmm_lo (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  simp only [setXmm]; bv_decide

theorem xff_bytesOf_16 (w : BitVec 128) :
    bytesOf 16 w = bytesOf 8 (w.extractLsb' 0 64) ++ bytesOf 8 (w.extractLsb' 64 64) := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

/-- Two 8-byte fields as one 16-byte block. -/
theorem xff_join16 {a : Addr} (w0 w1 : BitVec 64) :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 w1 ⊣⊢
      bytesAt a rwPerm (bytesOf 16 (w1 ++ w0)) := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, xff_bytesOf_16,
    show (w1 ++ w0).extractLsb' 0 64 = w0 by bv_decide,
    show (w1 ++ w0).extractLsb' 64 64 = w1 by bv_decide]
  have := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 8 w0) (bytesOf 8 w1) a
  simp only [bytesOf_length] at this
  exact this.symm

theorem xff_const_ok {e0 e : Em} {opn : List (Nat × Nat)} {cs : List (BitVec 64)} {val : BitVec 64}
    (h : ExprOk e0 e opn 0) (hn : e.nconsts = cs.length) (hl : cs.length ≤ 65535)
    (hm : (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))).maxSp ≤ 30000)
    (hL : (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))).len ≤ 65535) :
    ExprOk e0 (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))) opn 1 := by
  have ha := addC_idx cs val
  have h' := ok_nc (k := (addC cs val).length) h (by omega)
  have hu := u16l_u16b (cs.idxOf val) (by omega)
  have := oins_ok h' (by decide) (by decide) rfl (eff_const _) (Nat.le_refl _) hm hL
    (fun _ => by rw [hu]; exact ha.1) (by onop) (by onop)
  simpa using this

/-- A growable buffer is aligned. -/
theorem xff_gbuf_al {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜p.toNat % 16 = 0⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %h, Ho⟩
  icases Ho with (%h0 | Hm)
  · isplitr; · ipureintro; rw [h0.1]; rfl
    iexists rest; isplitr; · ipureintro; exact h
    ileft; ipureintro; exact h0
  · unfold mblock
    icases Hm with ⟨%hm, H1, H2, Hb⟩
    isplitr; · ipureintro; exact hm.1
    iexists rest; isplitr; · ipureintro; exact h
    iright; unfold mblock; isplitr; · ipureintro; exact hm
    iframe

/-- A growable buffer, once complete, becomes read-only. -/
theorem xff_gbuf_freeze {p : Addr} {cap : Nat} {bs : List Byte} (hne : bs ≠ []) :
    ⊢ gbuf p cap bs ==∗ ⌜p.toNat % 16 = 0⌝ ∗ bytesQ p .discard rwPerm bs := by
  unfold gbuf
  iintro ⟨%rest, %-, Ho⟩
  ihave ⟨%hm, Hb, -⟩ := oldBlk_bytes (by simp [hne]) $$ Ho
  ihave ⟨Hb, -⟩ := (bytesQ_append bs rest p).1 $$ Hb
  imod bytesQ_persist bs p _ $$ Hb with #Hb
  imodintro
  isplitr
  · ipureintro; exact hm.1
  iexact Hb

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xff_icBytes_cell (a : Addr) (n : Nat) : bytesAt a rwPerm (icBytes n) ⊢ icCell a n := by
  have he : icBytes n = (bytesOf 8 (0 : BitVec 64) ++ bytesOf 8 (0 : BitVec 64)) ++
      (bytesOf 4 (BitVec.ofNat 32 n) ++ bytesOf 4 (0 : BitVec 32)) := by
    have z8 : bytesOf 8 (0 : BitVec 64) = List.replicate 8 0 := by decide
    have z4 : bytesOf 4 (0 : BitVec 32) = List.replicate 4 0 := by decide
    simp only [icBytes, z8, z4, List.append_assoc]; rfl
  rw [he]
  unfold icCell
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨S0, S8⟩ := (bytesQ_append _ _ a).1 $$ H1
  ihave ⟨S16, S20⟩ := (bytesQ_append _ _ _).1 $$ H2
  iexists 0, 0, 0
  simp only [ptsN_eq_bytes, bytesOf_length, List.length_append]
  rw [show a + BitVec.ofNat 64 (8 + 8) = a + 16#64 from rfl,
    show a + 16#64 + BitVec.ofNat 64 4 = a + 20#64 by bv_omega,
    show a + BitVec.ofNat 64 8 = a + 8#64 from rfl]
  iframe
  unfold icOk; ileft; ipureintro; rfl

theorem xff_icsBytes_cells : ∀ (ns : List Nat) (a : Addr),
    bytesAt a rwPerm (icsBytes ns) ⊢ [∗list] k ↦ n ∈ ns, icCell (a + BitVec.ofNat 64 (24 * k)) n
  | [], _ => BigSepL.bigSepL_nil.2
  | n :: ns, a => by
    simp only [icsBytes, List.flatMap_cons]
    refine (bytesQ_append _ _ a).1.trans (sep_mono ?_ ?_)
    · show _ ⊢ icCell (a + BitVec.ofNat 64 (24 * 0)) n
      rw [show a + BitVec.ofNat 64 (24 * 0) = a by simp]; exact xff_icBytes_cell a n
    · refine (xff_icsBytes_cells ns _).trans (BigSepL.bigSepL_mono fun _ => ?_)
      rw [show (icBytes n).length = 24 by simp [icBytes]]
      rw [show ∀ k : Nat, a + BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * k) =
        a + BitVec.ofNat 64 (24 * (k + 1)) by
          intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]

/-- The `FnState`'s inline caches, handed to the function. -/
theorem xff_gbuf_ics {p : Addr} {cap : Nat} {ns : List Nat} :
    gbuf p cap (icsBytes ns) ⊢ [∗list] k ↦ n ∈ ns, icCell (p + BitVec.ofNat 64 (24 * k)) n := by
  cases ns with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons n ns =>
    unfold gbuf
    iintro ⟨%rest, %-, Ho⟩
    ihave ⟨%-, Hb, -⟩ := oldBlk_bytes (by simp [icsBytes, icBytes]) $$ Ho
    ihave ⟨Hb, -⟩ := (bytesQ_append _ rest p).1 $$ Hb
    iapply xff_icsBytes_cells $$ Hb

end heap

end SafeJIT.X86.Sep
