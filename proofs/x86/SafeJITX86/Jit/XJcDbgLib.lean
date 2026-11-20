import SafeJITX86.Jit.XJcDbgBase

set_option linter.unusedSectionVars false

/-! # `jit_compile`'s `dump_jit` listing: formats, `.rodata`, code and helpers

The pieces of `xjc_dbg` (`0x40caa1` → `0x40b836`) shared by the loops of the listing: its
`fprintf` formats, the strings and tables of `.rodata` it prints, its code, `strategy`, the
type feedback out of the world and the frame slots it accesses in halves. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Formats -/

def xjdHdF2 : List Byte := sb " bytes, " ++ 37 :: 100 :: sb " guards) ==\n"
def xjdHdF1 : List Byte := sb " (" ++ 37 :: 100 :: xjdHdF2
/-- `0x412c88`: `"== x86-64 code for %s (%d bytes, %d guards) ==\n"`. -/
def xjdHdF : List Byte := sb "== x86-64 code for " ++ 37 :: 115 :: xjdHdF1

def xjdTrF3 : List Byte := sb " x86-64 bytes, " ++ 37 :: 100 :: sb " guards\n"
def xjdTrF2 : List Byte := sb " bytecode bytes -> " ++ 37 :: 100 :: xjdTrF3
def xjdTrF1 : List Byte := sb ": " ++ 37 :: 100 :: xjdTrF2
/-- `0x412c40`: `"[jit] compiled %s: %d bytecode bytes -> %d x86-64 bytes, %d guards\n"`. -/
def xjdTrF : List Byte := sb "[jit] compiled " ++ 37 :: 115 :: xjdTrF1

/-- `0x41250c`: `"    %4x: "`. -/
def xjdRwF : List Byte := sb "    " ++ 37 :: 52 :: 120 :: sb ": "
/-- `0x412516`: `" %02x"`. -/
def xjdByF : List Byte := sb " " ++ [37, 48, 50, 120]
/-- `0x41252d`: `"%s%s"`. -/
def xjdSsF : List Byte := [37, 115, 37, 115]
/-- `0x412532`: `" -> %s"`. -/
def xjdArF : List Byte := sb " -> " ++ [37, 115]

theorem xjd_ro_hd : RoHas 0x412c88#64 (xjdHdF ++ [0]) := by decide +kernel
theorem xjd_ro_tr : RoHas 0x412c40#64 (xjdTrF ++ [0]) := by decide +kernel
theorem xjd_ro_rw : RoHas 0x41250c#64 (xjdRwF ++ [0]) := by decide +kernel
theorem xjd_ro_by : RoHas 0x412516#64 (xjdByF ++ [0]) := by decide +kernel
theorem xjd_ro_ss : RoHas 0x41252d#64 (xjdSsF ++ [0]) := by decide +kernel
theorem xjd_ro_ar : RoHas 0x412532#64 (xjdArF ++ [0]) := by decide +kernel
/-- `0x41251c`: `"  ;"` (`fwrite`n, no terminator). -/
theorem xjd_ro_semi : RoHas 0x41251c#64 (sb "  ;") := by decide +kernel
/-- `0x412520`: `"   feedback="`. -/
theorem xjd_ro_fbk : RoHas 0x412520#64 (sb "   feedback=") := by decide +kernel
/-- The separators of the feedback list: `","` and `""`. -/
theorem xjd_ro_com : RoHas 0x412119#64 (sb "," ++ [0]) := by decide +kernel
theorem xjd_ro_emp : RoHas 0x412397#64 ([] ++ [0]) := by decide +kernel

/-- `0x413980`: the names of the feedback bits. -/
def xjdNm : List (BitVec 64) := [0x4124d0, 0x412539, 0x41253d, 0x412542, 0x412546]
def xjdNmS : List (List Byte) := [sb "int", sb "dbl", sb "bool", sb "arr", sb "other"]
/-- `0x4139e0`: `strategy_names`. -/
def xjdSt : List (BitVec 64) := [0x41254c, 0x4124d0, 0x412554, 0x41253d, 0x4124b0, 0x41255b]
def xjdStS : List (List Byte) :=
  [sb "generic", sb "int", sb "double", sb "bool", sb "array", sb "deopt"]

theorem xjd_ro_nm : RoHas 0x413980#64 (wordsBytes xjdNm) := by decide +kernel
theorem xjd_ro_st : RoHas 0x4139e0#64 (wordsBytes xjdSt) := by decide +kernel
theorem xjd_ro_nmS : ∀ j < 5, RoHas (xjdNm.getD j 0) (xjdNmS.getD j [] ++ [0]) ∧ 0 ∉ xjdNmS.getD j [] ∧
    (xjdNmS.getD j []).length ≤ 8 ∧ xjdNm.getD j 0 ≠ 0 := by decide +kernel
theorem xjd_ro_stS : ∀ j < 6, RoHas (xjdSt.getD j 0) (xjdStS.getD j [] ++ [0]) ∧ 0 ∉ xjdStS.getD j [] ∧
    (xjdStS.getD j []).length ≤ 8 ∧ xjdSt.getD j 0 ≠ 0 := by decide +kernel

theorem xjd_hd_fmt (a b c : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS xjdHdF [a, b, c] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "== x86-64 code for ") (t := 37 :: 115 :: xjdHdF1) (by decide +kernel) <|
    FmtS.dS (r := xjdHdF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb " (") (t := 37 :: 100 :: xjdHdF2) (by decide +kernel) <|
    xjd_FmtS_dI (r := xjdHdF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytes, ") (t := 37 :: 100 :: sb " guards) ==\n") (by decide +kernel) <|
    xjd_FmtS_dI (r := sb " guards) ==\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards) ==\n")) ▸ FmtS.lits (sb " guards) ==\n") (by decide +kernel) (FmtS.nil _)⟩

theorem xjd_tr_fmt (a b c d : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS xjdTrF [a, b, c, d] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "[jit] compiled ") (t := 37 :: 115 :: xjdTrF1) (by decide +kernel) <|
    FmtS.dS (r := xjdTrF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb ": ") (t := 37 :: 100 :: xjdTrF2) (by decide +kernel) <|
    xjd_FmtS_dI (r := xjdTrF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytecode bytes -> ") (t := 37 :: 100 :: xjdTrF3) (by decide +kernel) <|
    xjd_FmtS_dI (r := xjdTrF3) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " x86-64 bytes, ") (t := 37 :: 100 :: sb " guards\n") (by decide +kernel) <|
    xjd_FmtS_dI (r := sb " guards\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards\n")) ▸ FmtS.lits (sb " guards\n") (by decide +kernel) (FmtS.nil _)⟩

theorem xjd_rw_fmt (a : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS xjdRwF [a] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb "    ") (t := 37 :: 52 :: 120 :: sb ": ") (by decide +kernel) <|
    xjd_FmtS_dI (r := sb ": ") (wl := 4) (c := 120) rfl (by decide) (by decide) <|
    (List.append_nil (sb ": ")) ▸ FmtS.lits (sb ": ") (by decide +kernel) (FmtS.nil _)⟩

theorem xjd_by_fmt (a : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS xjdByF [a] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb " ") (t := [37, 48, 50, 120]) (by decide +kernel) <|
    xjd_FmtS_dI (r := []) (wl := 2) (c := 120) rfl (by decide) (by decide) (FmtS.nil _)⟩

theorem xjd_ss_fmt (a b : BitVec 64) (p1 p2 : Perm) (s1 s2 : List Byte) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp1 : p1.r = true) (hp2 : p2.r = true) (h1 : 0 ∉ s1) (h2 : 0 ∉ s2) :
    ∃ m, m ≤ s1.length + s2.length ∧
      FmtS xjdSsF [a, b] [⟨a, .discard, p1, s1⟩, ⟨b, .discard, p2, s2⟩] m :=
  ⟨_, by simp, FmtS.dS (r := [37, 115]) rfl ha rfl hp1 h1 <| FmtS.dS (r := []) rfl hb rfl hp2 h2 (FmtS.nil _)⟩

theorem xjd_ar_fmt (a : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 10 ∧ FmtS xjdArF [a] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb " -> ") (t := [37, 115]) (by decide +kernel) <| FmtS.dS (r := []) rfl ha rfl hp h0 (FmtS.nil _)⟩

theorem xjd_hd_va {R : List (BitVec 64)} {a b c : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b)
    (h4 : R.getD 4 0 = c) : VaF R [] xjdHdF ⟨16, 48, 0⟩ [a, b, c] :=
  VaF.lits (sb "== x86-64 code for ") (by decide +kernel) <|
    xjd_vaD (r := xjdHdF1) rfl (by decide) (by decide) h2 (hk := rfl) <|
    VaF.lits (sb " (") (by decide +kernel) <|
    xjd_vaD (r := xjdHdF2) rfl (by decide) (by decide) h3 (hk := rfl) <|
    VaF.lits (sb " bytes, ") (by decide +kernel) <|
    xjd_vaD (r := sb " guards) ==\n") rfl (by decide) (by decide) h4 (hk := rfl) <|
    xjd_vaEnd _ (by decide +kernel)

theorem xjd_tr_va {R : List (BitVec 64)} {a b c d : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b)
    (h4 : R.getD 4 0 = c) (h5 : R.getD 5 0 = d) : VaF R [] xjdTrF ⟨16, 48, 0⟩ [a, b, c, d] :=
  VaF.lits (sb "[jit] compiled ") (by decide +kernel) <|
    xjd_vaD (r := xjdTrF1) rfl (by decide) (by decide) h2 (hk := rfl) <|
    VaF.lits (sb ": ") (by decide +kernel) <|
    xjd_vaD (r := xjdTrF2) rfl (by decide) (by decide) h3 (hk := rfl) <|
    VaF.lits (sb " bytecode bytes -> ") (by decide +kernel) <|
    xjd_vaD (r := xjdTrF3) rfl (by decide) (by decide) h4 (hk := rfl) <|
    VaF.lits (sb " x86-64 bytes, ") (by decide +kernel) <|
    xjd_vaD (r := sb " guards\n") rfl (by decide) (by decide) h5 (hk := rfl) <|
    xjd_vaEnd _ (by decide +kernel)

theorem xjd_rw_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xjdRwF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb "    ") (by decide +kernel) <|
    xjd_vaD (r := sb ": ") rfl (by decide) (by decide) h2 (hk := rfl) <| xjd_vaEnd _ (by decide +kernel)

theorem xjd_by_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xjdByF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb " ") (by decide +kernel) <|
    xjd_vaD (r := []) rfl (by decide) (by decide) h2 (hk := rfl) <| xjd_vaEnd _ (by decide)

theorem xjd_ss_va {R : List (BitVec 64)} {a b : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b) :
    VaF R [] xjdSsF ⟨16, 48, 0⟩ [a, b] :=
  xjd_vaD (r := [37, 115]) rfl (by decide) (by decide) h2 (hk := rfl) <|
    xjd_vaD (r := []) rfl (by decide) (by decide) h3 (hk := rfl) <| xjd_vaEnd _ (by decide)

theorem xjd_ar_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xjdArF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb " -> ") (by decide +kernel) <|
    xjd_vaD (r := []) rfl (by decide) (by decide) h2 (hk := rfl) <| xjd_vaEnd _ (by decide)

theorem xjd_strategy_le (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc ≤ 5 := by
  unfold Jit.strategy
  simp only [Jit.S_NO_FEEDBACK, Jit.S_ARRAY, Jit.S_GENERIC, Jit.S_BOOL, Jit.S_INT, Jit.S_DOUBLE]
  repeat' split
  all_goals omega


variable [G : EngineGS]

/-- `0x40caa1` … `0x40cdb1`: the debugging output after a successful compilation. -/
def xjdDC : List Byte := [
  0x80, 0x3d, 0xd4, 0xa6, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x36, 0x01, 0x00, 0x00, 0x80, 0x3d, 0xc8, 
  0xa6, 0x00, 0x00, 0x00, 0x0f, 0x84, 0x7b, 0xed, 0xff, 0xff, 0x4c, 0x8b, 0x4c, 0x24, 0x60, 0x8b, 
  0x4c, 0x24, 0x3c, 0xbe, 0x88, 0x2c, 0x41, 0x00, 0x31, 0xc0, 0x4c, 0x8b, 0x2d, 0xae, 0xa6, 0x00, 
  0x00, 0x4d, 0x8b, 0x34, 0x24, 0x44, 0x89, 0x54, 0x24, 0x08, 0x49, 0x8b, 0x51, 0x08, 0x44, 0x8b, 
  0x84, 0x24, 0x9c, 0x01, 0x00, 0x00, 0x4c, 0x89, 0x0c, 0x24, 0x4c, 0x89, 0xef, 0xe8, 0x1d, 0x34, 
  0x00, 0x00, 0x4c, 0x8b, 0x0c, 0x24, 0x45, 0x31, 0xdb, 0x41, 0x8b, 0x41, 0x28, 0x85, 0xc0, 0x0f, 
  0x88, 0x30, 0xed, 0xff, 0xff, 0x48, 0x89, 0x6c, 0x24, 0x30, 0x44, 0x8b, 0x54, 0x24, 0x08, 0x4c, 
  0x89, 0x64, 0x24, 0x48, 0x4c, 0x89, 0x7c, 0x24, 0x40, 0x4d, 0x89, 0xcf, 0x0f, 0x1f, 0x00, 0x45, 
  0x89, 0xdc, 0x44, 0x39, 0xd8, 0x0f, 0x8e, 0x79, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x4c, 0x24, 0x30, 
  0x42, 0x8b, 0x0c, 0x99, 0x89, 0x0c, 0x24, 0x85, 0xc9, 0x0f, 0x88, 0x44, 0x02, 0x00, 0x00, 0x8b, 
  0x04, 0x24, 0x49, 0x63, 0xea, 0x41, 0x8d, 0x5a, 0x0f, 0x8d, 0x48, 0x0e, 0x41, 0x39, 0xc2, 0x0f, 
  0x8d, 0xd9, 0x00, 0x00, 0x00, 0x44, 0x89, 0x64, 0x24, 0x18, 0x4c, 0x89, 0x5c, 0x24, 0x20, 0x4c, 
  0x89, 0x7c, 0x24, 0x28, 0x89, 0x4c, 0x24, 0x08, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x44, 
  0x8d, 0x63, 0xf1, 0xbe, 0x0c, 0x25, 0x41, 0x00, 0x4c, 0x89, 0xef, 0x31, 0xc0, 0x44, 0x89, 0xe2, 
  0xe8, 0x8a, 0x33, 0x00, 0x00, 0x8b, 0x04, 0x24, 0x41, 0x39, 0xc4, 0x7d, 0x34, 0x44, 0x8b, 0x64, 
  0x24, 0x08, 0x49, 0x89, 0xef, 0x41, 0x29, 0xdc, 0x49, 0x01, 0xec, 0xeb, 0x0b, 0x66, 0x90, 0x49, 
  0x83, 0xc7, 0x01, 0x44, 0x39, 0xfb, 0x7c, 0x19, 0x43, 0x0f, 0xb6, 0x14, 0x3e, 0x31, 0xc0, 0xbe, 
  0x16, 0x25, 0x41, 0x00, 0x4c, 0x89, 0xef, 0xe8, 0x53, 0x33, 0x00, 0x00, 0x4d, 0x39, 0xfc, 0x75, 
  0xde, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xee, 0x48, 0x83, 0xc5, 0x10, 0xe8, 0x6d, 0x34, 
  0x00, 0x00, 0x8b, 0x3c, 0x24, 0x8d, 0x43, 0x10, 0x83, 0xc3, 0x01, 0x39, 0xfb, 0x7d, 0x40, 0x89, 
  0xc3, 0xeb, 0x8c, 0x41, 0x8b, 0x4e, 0x28, 0x49, 0x8b, 0x56, 0x08, 0xbe, 0x40, 0x2c, 0x41, 0x00, 
  0x31, 0xc0, 0x44, 0x8b, 0x44, 0x24, 0x3c, 0x44, 0x8b, 0x8c, 0x24, 0x9c, 0x01, 0x00, 0x00, 0x44, 
  0x89, 0x14, 0x24, 0x48, 0x8b, 0x3d, 0x75, 0xa5, 0x00, 0x00, 0xe8, 0x00, 0x33, 0x00, 0x00, 0x44, 
  0x8b, 0x14, 0x24, 0xe9, 0x95, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x44, 
  0x8b, 0x64, 0x24, 0x18, 0x4c, 0x8b, 0x5c, 0x24, 0x20, 0x4c, 0x8b, 0x7c, 0x24, 0x28, 0x45, 0x3b, 
  0x67, 0x28, 0x0f, 0x84, 0x58, 0x01, 0x00, 0x00, 0x44, 0x89, 0xdd, 0x4c, 0x89, 0xe9, 0xba, 0x03, 
  0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0xbf, 0x1c, 0x25, 0x41, 0x00, 0x4c, 0x89, 0x5c, 
  0x24, 0x08, 0xe8, 0xc8, 0x35, 0x00, 0x00, 0x89, 0xea, 0x4c, 0x89, 0xfe, 0x4c, 0x89, 0xef, 0xe8, 
  0xbb, 0x6e, 0xff, 0xff, 0x49, 0x8b, 0x47, 0x20, 0x4c, 0x8b, 0x5c, 0x24, 0x08, 0x42, 0x0f, 0xb6, 
  0x04, 0x18, 0x3c, 0x29, 0x0f, 0x87, 0xea, 0x00, 0x00, 0x00, 0x48, 0xb9, 0x00, 0xff, 0xff, 0xff, 
  0x8d, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xa3, 0xc1, 0x41, 0x0f, 0x92, 0xc1, 0x45, 0x84, 0xc9, 0x44, 
  0x88, 0x4c, 0x24, 0x08, 0x0f, 0x84, 0xca, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe9, 0xba, 0x0c, 0x00, 
  0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0xbf, 0x20, 0x25, 0x41, 0x00, 0x4c, 0x89, 0x5c, 0x24, 
  0x18, 0xe8, 0x69, 0x35, 0x00, 0x00, 0x4c, 0x8b, 0x5c, 0x24, 0x18, 0x49, 0x8b, 0x47, 0x50, 0x4c, 
  0x89, 0xee, 0xbf, 0x7b, 0x00, 0x00, 0x00, 0x42, 0x0f, 0xb6, 0x1c, 0x18, 0xe8, 0x6e, 0x33, 0x00, 
  0x00, 0x4c, 0x8b, 0x5c, 0x24, 0x18, 0x44, 0x0f, 0xb6, 0x4c, 0x24, 0x08, 0x45, 0x31, 0xc0, 0x4d, 
  0x89, 0xc4, 0x4c, 0x89, 0x5c, 0x24, 0x08, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x44, 
  0x0f, 0xa3, 0xe3, 0x73, 0x2b, 0x45, 0x84, 0xc9, 0xb8, 0x19, 0x21, 0x41, 0x00, 0xba, 0x97, 0x23, 
  0x41, 0x00, 0x4c, 0x89, 0xef, 0x48, 0x0f, 0x44, 0xd0, 0x4a, 0x8b, 0x0c, 0xe5, 0x80, 0x39, 0x41, 
  0x00, 0xbe, 0x2d, 0x25, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xf2, 0x31, 0x00, 0x00, 0x45, 0x31, 0xc9, 
  0x49, 0x83, 0xc4, 0x01, 0x49, 0x83, 0xfc, 0x05, 0x75, 0xc5, 0x4c, 0x89, 0xee, 0xbf, 0x7d, 0x00, 
  0x00, 0x00, 0xe8, 0x08, 0x33, 0x00, 0x00, 0x49, 0x8b, 0x77, 0x50, 0x49, 0x8b, 0x7f, 0x20, 0x89, 
  0xea, 0xe8, 0x69, 0xb7, 0xff, 0xff, 0xbe, 0x32, 0x25, 0x41, 0x00, 0x4c, 0x89, 0xef, 0x48, 0x98, 
  0x48, 0x8b, 0x14, 0xc5, 0xe0, 0x39, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xb0, 0x31, 0x00, 0x00, 0x4c, 
  0x8b, 0x5c, 0x24, 0x08, 0x4c, 0x89, 0xee, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0x5c, 0x24, 
  0x08, 0xe8, 0xc9, 0x32, 0x00, 0x00, 0x44, 0x8b, 0x14, 0x24, 0x41, 0x8b, 0x47, 0x28, 0x4c, 0x8b, 
  0x5c, 0x24, 0x08, 0x49, 0x83, 0xc3, 0x01, 0x44, 0x39, 0xd8, 0x0f, 0x8d, 0x8f, 0xfd, 0xff, 0xff, 
  0x48, 0x8b, 0x6c, 0x24, 0x30, 0x4c, 0x8b, 0x7c, 0x24, 0x40, 0x4c, 0x8b, 0x64, 0x24, 0x48, 0xe9, 
  0x91, 0xea, 0xff, 0xff, 0x8b, 0x44, 0x24, 0x3c, 0x89, 0x04, 0x24, 0xe9, 0x8f, 0xfd, 0xff, 0xff]

theorem xjd_dc : textCode ⊢ codeAt 0x40caa1#64 xjdDC := textCode_code (by decide +kernel)

/-! ## Frame slots in halves -/

theorem xjd_b84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

/-- A word as two 4-byte halves. -/
theorem xjd_w2h {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  rw [xjd_b84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length]
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe H1
  iexact H2

theorem xjd_h2w {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢
      ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  have e : a + 4#64 = a + BitVec.ofNat 64 (bytesOf 4 x).length := by simp
  rw [e]
  iintro ⟨H1, H2⟩
  ihave H := (bytesQ_append (bytesOf 4 x) (bytesOf 4 y) a).2 $$ [H1 H2]
  · iframe H1; iexact H2
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 x ++ bytesOf 4 y) (by simp)
  rw [← hw]
  iexists w; iexact H

theorem xjd_s2h {a : Addr} : slots a 1 ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  ihave ⟨%w, H⟩ := xjd_unslot $$ H
  iapply xjd_w2h $$ H

theorem xjd_h2s {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢ slots a 1 := by
  iintro H
  ihave ⟨%w, H⟩ := xjd_h2w $$ H
  iapply xjd_slot $$ H

variable [HG : HeapGS]

/-! ## `.rodata` tables -/

theorem xjd_tbl {pm : Perm} {vs : List (BitVec 64)} {base : Addr} (hT : RoHas base (wordsBytes vs))
    (j : Nat) (hj : j < vs.length) :
    roImg pm ⊢ bytesQ (base + BitVec.ofNat 64 (8 * j)) .discard pm (bytesOf 8 (vs.getD j 0)) := by
  iintro #HR
  ihave #Hd := roImg_bytes hT $$ HR
  ihave ⟨Hw, -⟩ := args_elem vs j _ hj $$ Hd
  rw [show vs.getD j 0 = vs[j] by simp [hj], ← ptsN_eq_bytes]; iexact Hw

/-! ## The type feedback -/

/-- The type feedback of a live function out of the world. -/
theorem xjd_rtWorld_fb {p : Addr} {fi : FnInfo} :
    ⊢ □ objAt p (.fn fi) -∗ rtWorld -∗ ∃ fb : List Byte, ⌜fb.length = fi.fc.len⌝ ∗
      bytesQ fi.fbP (.own 1) rwPerm fb ∗ (bytesQ fi.fbP (.own 1) rwPerm fb -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd', Hj, #Hjo, Hn, #Hcs⟩
  iexists fb
  iframe Hfb
  isplitr
  · ipureintro; exact hfb
  iintro Hfb
  ihave HH := Hcl $$ [Hfb Hc Hl Hd' Hj Hn Hi]
  · iframe Hi
    iexists fb, calls, loops, deopts, j, nj
    iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs
  iexists os; iframe


section calls
variable [SafeJIT.Holds xh_strategy_spec.Stmt]

/-- `strategy(fn->code, fn->feedback, pc)`, entered with the return address `ra` at `S - 8`:
`eax` is one of the six strategies. -/
theorem xjd_strat {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra cp fp : Addr} {pm : Perm} {fi : FnInfo}
    {fb : List Byte} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &strategy#64) (h4 : (f .GPR)[4]! = S - 8#64) (hal : S.toNat % 16 = 0)
    (hS : 16 ≤ S.toNat) (h7 : (f .GPR)[7]! = cp) (h6 : (f .GPR)[6]! = fp)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc) (hpc : pc < fi.fc.len) (hfb : fb.length = fi.fc.len)
    (hpc' : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ bytesQ cp .discard rwPerm fi.fc.code -∗ bytesQ fp (.own 1) rwPerm fb -∗
      bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f' ∧ (∃ t, t ≤ 5 ∧ (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 t) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        bytesQ fp (.own 1) rwPerm fb -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Hc Hf Hr K
  have M := xh_strategy_spec (E := E) (Φ := Φ) (pm := pm) (dqc := .discard) (dqf := .own 1)
    (i := { fc := fi.fc, consts := [], tgts := [], fb := fb, ics := 0 }) (pc := pc)
    (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
    h2 hpc (by simp only; omega) hpc'
  rw [h4, h6, h7] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ HC HΦ Hc Hf Hr
  iintro %f' %hx ⟨%⟨h0, hk⟩, -, Hf⟩ Hr
  iapply K $$ %f' [] Hf
  · ipureintro; exact ⟨hx, ⟨_, xjd_strategy_le _ _, h0⟩, hk⟩
  · rw [bytesOf_qword]; iexact Hr

end calls

end SafeJIT.X86.Sep
