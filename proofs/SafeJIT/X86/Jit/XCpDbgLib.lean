import SafeJIT.X86.Jit.XCpDbgBase
import SafeJIT.X86.Jit.Intf.Helpers

set_option linter.unusedSectionVars false

/-! # `compile_pass`'s `dump_jit` listing: formats, `.rodata`, code and helpers

The pieces of `xcp_dbg` (`0x4117f0` → `0x411963`) shared by the loops of the listing: its
`fprintf` formats, the strings and tables of `.rodata` it prints, its code, `strategy`, the
type feedback out of the world and the frame slots it accesses in halves. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Formats -/

def xcdHdF2 : List Byte := sb " bytes, " ++ 37 :: 100 :: sb " guards) ==\n"
def xcdHdF1 : List Byte := sb " (" ++ 37 :: 100 :: xcdHdF2
/-- `0x419c68`: `"== x86-64 code for %s (%d bytes, %d guards) ==\n"`. -/
def xcdHdF : List Byte := sb "== x86-64 code for " ++ 37 :: 115 :: xcdHdF1

def xcdTrF3 : List Byte := sb " x86-64 bytes, " ++ 37 :: 100 :: sb " guards\n"
def xcdTrF2 : List Byte := sb " bytecode bytes -> " ++ 37 :: 100 :: xcdTrF3
def xcdTrF1 : List Byte := sb ": " ++ 37 :: 100 :: xcdTrF2
/-- `0x419c08`: `"[jit] compiled %s: %d bytecode bytes -> %d x86-64 bytes, %d guards\n"`. -/
def xcdTrF : List Byte := sb "[jit] compiled " ++ 37 :: 115 :: xcdTrF1

/-- `0x419c98`: `"    %4x: "`. -/
def xcdRwF : List Byte := sb "    " ++ 37 :: 52 :: 120 :: sb ": "
/-- `0x419ca2`: `" %02x"`. -/
def xcdByF : List Byte := sb " " ++ [37, 48, 50, 120]
/-- `0x419cb9`: `"%s%s"`. -/
def xcdSsF : List Byte := [37, 115, 37, 115]
/-- `0x419cbe`: `" -> %s"`. -/
def xcdArF : List Byte := sb " -> " ++ [37, 115]

theorem xcd_ro_hd : RoHas 0x419c68#64 (xcdHdF ++ [0]) := by decide +kernel
theorem xcd_ro_tr : RoHas 0x419c08#64 (xcdTrF ++ [0]) := by decide +kernel
theorem xcd_ro_rw : RoHas 0x419c98#64 (xcdRwF ++ [0]) := by decide +kernel
theorem xcd_ro_by : RoHas 0x419ca2#64 (xcdByF ++ [0]) := by decide +kernel
theorem xcd_ro_ss : RoHas 0x419cb9#64 (xcdSsF ++ [0]) := by decide +kernel
theorem xcd_ro_ar : RoHas 0x419cbe#64 (xcdArF ++ [0]) := by decide +kernel
/-- `0x419ca8`: `"  ;"` (`fwrite`n, no terminator). -/
theorem xcd_ro_semi : RoHas 0x419ca8#64 (sb "  ;") := by decide +kernel
/-- `0x419cac`: `"   feedback="`. -/
theorem xcd_ro_fbk : RoHas 0x419cac#64 (sb "   feedback=") := by decide +kernel
/-- The separators of the feedback list: `","` and `""`. -/
theorem xcd_ro_com : RoHas 0x419c01#64 (sb "," ++ [0]) := by decide +kernel
theorem xcd_ro_emp : RoHas 0x419c00#64 ([] ++ [0]) := by decide +kernel

/-- `0x419d20`: the names of the feedback bits. -/
def xcdNm : List (BitVec 64) := [0x419cec, 0x419cf0, 0x419cf4, 0x419cf9, 0x419cfd]
def xcdNmS : List (List Byte) := [sb "int", sb "dbl", sb "bool", sb "arr", sb "other"]
/-- `0x419da0`: `strategy_names`. -/
def xcdSt : List (BitVec 64) := [0x419d68, 0x419cec, 0x419d70, 0x419cf4, 0x419d77, 0x419d7d]
def xcdStS : List (List Byte) :=
  [sb "generic", sb "int", sb "double", sb "bool", sb "array", sb "deopt"]

theorem xcd_ro_nm : RoHas 0x419d20#64 (wordsBytes xcdNm) := by decide +kernel
theorem xcd_ro_st : RoHas 0x419da0#64 (wordsBytes xcdSt) := by decide +kernel
theorem xcd_ro_nmS : ∀ j < 5, RoHas (xcdNm.getD j 0) (xcdNmS.getD j [] ++ [0]) ∧ 0 ∉ xcdNmS.getD j [] ∧
    (xcdNmS.getD j []).length ≤ 8 ∧ xcdNm.getD j 0 ≠ 0 := by decide +kernel
theorem xcd_ro_stS : ∀ j < 6, RoHas (xcdSt.getD j 0) (xcdStS.getD j [] ++ [0]) ∧ 0 ∉ xcdStS.getD j [] ∧
    (xcdStS.getD j []).length ≤ 8 ∧ xcdSt.getD j 0 ≠ 0 := by decide +kernel

theorem xcd_hd_fmt (a b c : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS xcdHdF [a, b, c] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "== x86-64 code for ") (t := 37 :: 115 :: xcdHdF1) (by decide +kernel) <|
    FmtS.dS (r := xcdHdF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb " (") (t := 37 :: 100 :: xcdHdF2) (by decide +kernel) <|
    xcd_FmtS_dI (r := xcdHdF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytes, ") (t := 37 :: 100 :: sb " guards) ==\n") (by decide +kernel) <|
    xcd_FmtS_dI (r := sb " guards) ==\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards) ==\n")) ▸ FmtS.lits (sb " guards) ==\n") (by decide +kernel) (FmtS.nil _)⟩

theorem xcd_tr_fmt (a b c d : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS xcdTrF [a, b, c, d] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "[jit] compiled ") (t := 37 :: 115 :: xcdTrF1) (by decide +kernel) <|
    FmtS.dS (r := xcdTrF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb ": ") (t := 37 :: 100 :: xcdTrF2) (by decide +kernel) <|
    xcd_FmtS_dI (r := xcdTrF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytecode bytes -> ") (t := 37 :: 100 :: xcdTrF3) (by decide +kernel) <|
    xcd_FmtS_dI (r := xcdTrF3) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " x86-64 bytes, ") (t := 37 :: 100 :: sb " guards\n") (by decide +kernel) <|
    xcd_FmtS_dI (r := sb " guards\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards\n")) ▸ FmtS.lits (sb " guards\n") (by decide +kernel) (FmtS.nil _)⟩

theorem xcd_rw_fmt (a : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS xcdRwF [a] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb "    ") (t := 37 :: 52 :: 120 :: sb ": ") (by decide +kernel) <|
    xcd_FmtS_dI (r := sb ": ") (wl := 4) (c := 120) rfl (by decide) (by decide) <|
    (List.append_nil (sb ": ")) ▸ FmtS.lits (sb ": ") (by decide +kernel) (FmtS.nil _)⟩

theorem xcd_by_fmt (a : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS xcdByF [a] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb " ") (t := [37, 48, 50, 120]) (by decide +kernel) <|
    xcd_FmtS_dI (r := []) (wl := 2) (c := 120) rfl (by decide) (by decide) (FmtS.nil _)⟩

theorem xcd_ss_fmt (a b : BitVec 64) (p1 p2 : Perm) (s1 s2 : List Byte) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp1 : p1.r = true) (hp2 : p2.r = true) (h1 : 0 ∉ s1) (h2 : 0 ∉ s2) :
    ∃ m, m ≤ s1.length + s2.length ∧
      FmtS xcdSsF [a, b] [⟨a, .discard, p1, s1⟩, ⟨b, .discard, p2, s2⟩] m :=
  ⟨_, by simp, FmtS.dS (r := [37, 115]) rfl ha rfl hp1 h1 <| FmtS.dS (r := []) rfl hb rfl hp2 h2 (FmtS.nil _)⟩

theorem xcd_ar_fmt (a : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 10 ∧ FmtS xcdArF [a] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb " -> ") (t := [37, 115]) (by decide +kernel) <| FmtS.dS (r := []) rfl ha rfl hp h0 (FmtS.nil _)⟩

theorem xcd_hd_va {R : List (BitVec 64)} {a b c : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b)
    (h4 : R.getD 4 0 = c) : VaF R [] xcdHdF ⟨16, 48, 0⟩ [a, b, c] :=
  VaF.lits (sb "== x86-64 code for ") (by decide +kernel) <|
    xcd_vaD (r := xcdHdF1) rfl (by decide) (by decide) h2 (hk := rfl) <|
    VaF.lits (sb " (") (by decide +kernel) <|
    xcd_vaD (r := xcdHdF2) rfl (by decide) (by decide) h3 (hk := rfl) <|
    VaF.lits (sb " bytes, ") (by decide +kernel) <|
    xcd_vaD (r := sb " guards) ==\n") rfl (by decide) (by decide) h4 (hk := rfl) <|
    xcd_vaEnd _ (by decide +kernel)

theorem xcd_tr_va {R : List (BitVec 64)} {a b c d : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b)
    (h4 : R.getD 4 0 = c) (h5 : R.getD 5 0 = d) : VaF R [] xcdTrF ⟨16, 48, 0⟩ [a, b, c, d] :=
  VaF.lits (sb "[jit] compiled ") (by decide +kernel) <|
    xcd_vaD (r := xcdTrF1) rfl (by decide) (by decide) h2 (hk := rfl) <|
    VaF.lits (sb ": ") (by decide +kernel) <|
    xcd_vaD (r := xcdTrF2) rfl (by decide) (by decide) h3 (hk := rfl) <|
    VaF.lits (sb " bytecode bytes -> ") (by decide +kernel) <|
    xcd_vaD (r := xcdTrF3) rfl (by decide) (by decide) h4 (hk := rfl) <|
    VaF.lits (sb " x86-64 bytes, ") (by decide +kernel) <|
    xcd_vaD (r := sb " guards\n") rfl (by decide) (by decide) h5 (hk := rfl) <|
    xcd_vaEnd _ (by decide +kernel)

theorem xcd_rw_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xcdRwF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb "    ") (by decide +kernel) <|
    xcd_vaD (r := sb ": ") rfl (by decide) (by decide) h2 (hk := rfl) <| xcd_vaEnd _ (by decide +kernel)

theorem xcd_by_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xcdByF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb " ") (by decide +kernel) <|
    xcd_vaD (r := []) rfl (by decide) (by decide) h2 (hk := rfl) <| xcd_vaEnd _ (by decide)

theorem xcd_ss_va {R : List (BitVec 64)} {a b : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b) :
    VaF R [] xcdSsF ⟨16, 48, 0⟩ [a, b] :=
  xcd_vaD (r := [37, 115]) rfl (by decide) (by decide) h2 (hk := rfl) <|
    xcd_vaD (r := []) rfl (by decide) (by decide) h3 (hk := rfl) <| xcd_vaEnd _ (by decide)

theorem xcd_ar_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xcdArF ⟨16, 48, 0⟩ [a] :=
  VaF.lits (sb " -> ") (by decide +kernel) <|
    xcd_vaD (r := []) rfl (by decide) (by decide) h2 (hk := rfl) <| xcd_vaEnd _ (by decide)

theorem xcd_strategy_le (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc ≤ 5 := by
  unfold Jit.strategy
  simp only [Jit.S_NO_FEEDBACK, Jit.S_ARRAY, Jit.S_GENERIC, Jit.S_BOOL, Jit.S_INT, Jit.S_DOUBLE]
  repeat' split
  all_goals omega


variable [G : EngineGS]

/-- `0x4117f0` … `0x411ba6`: the debugging output after `install_code`. -/
def xcdDC : List Byte := [0x80, 0x3d, 0x85, 0x09, 0x01, 0x00, 0x00, 0x49, 0x89, 0xc7, 0x0f, 0x84, 0xe4, 0x01, 0x00, 0x00,
  0x48, 0x8b, 0x55, 0x08, 0x48, 0x8b, 0x3d, 0x75, 0x09, 0x01, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84,
  0xfc, 0x01, 0x00, 0x00, 0x8b, 0x4d, 0x28, 0x44, 0x8b, 0x44, 0x24, 0x40, 0xbe, 0x08, 0x9c, 0x41,
  0x00, 0x31, 0xc0, 0x44, 0x8b, 0x8c, 0x24, 0x6c, 0x01, 0x00, 0x00, 0xe8, 0x40, 0x8d, 0xff, 0xff,
  0x80, 0x3d, 0x46, 0x09, 0x01, 0x00, 0x00, 0x0f, 0x84, 0x26, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x4c,
  0x24, 0x30, 0x8b, 0x4c, 0x24, 0x40, 0xbe, 0x68, 0x9c, 0x41, 0x00, 0x31, 0xc0, 0x4c, 0x8b, 0x25,
  0x2c, 0x09, 0x01, 0x00, 0x44, 0x8b, 0x84, 0x24, 0x6c, 0x01, 0x00, 0x00, 0x49, 0x8b, 0x51, 0x08,
  0x4d, 0x8b, 0x2f, 0x4c, 0x89, 0x0c, 0x24, 0x4c, 0x89, 0xe7, 0xe8, 0x01, 0x8d, 0xff, 0xff, 0x4c,
  0x8b, 0x0c, 0x24, 0x41, 0x8b, 0x41, 0x28, 0x85, 0xc0, 0x0f, 0x88, 0xe4, 0x00, 0x00, 0x00, 0x4c,
  0x89, 0x7c, 0x24, 0x28, 0x45, 0x31, 0xc0, 0x31, 0xd2, 0x4d, 0x89, 0xcf, 0x0f, 0x1f, 0x40, 0x00,
  0x45, 0x89, 0xc6, 0x44, 0x39, 0xc0, 0x0f, 0x8e, 0xfe, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x4c, 0x24,
  0x48, 0x42, 0x8b, 0x0c, 0x81, 0x89, 0x0c, 0x24, 0x85, 0xc9, 0x0f, 0x88, 0xd3, 0x02, 0x00, 0x00,
  0x8b, 0x04, 0x24, 0x8d, 0x5a, 0x0f, 0x48, 0x63, 0xea, 0x8d, 0x48, 0x0e, 0x39, 0xc2, 0x0f, 0x8d,
  0x73, 0x01, 0x00, 0x00, 0x4c, 0x89, 0x7c, 0x24, 0x10, 0x4c, 0x89, 0x44, 0x24, 0x18, 0x44, 0x89,
  0x74, 0x24, 0x24, 0x89, 0x4c, 0x24, 0x08, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x44, 0x8d, 0x73, 0xf1, 0xbe, 0x98, 0x9c, 0x41, 0x00, 0x4c, 0x89, 0xe7, 0x31, 0xc0, 0x44, 0x89,
  0xf2, 0xe8, 0x7a, 0x8c, 0xff, 0xff, 0x8b, 0x04, 0x24, 0x41, 0x39, 0xc6, 0x7d, 0x35, 0x44, 0x8b,
  0x74, 0x24, 0x08, 0x49, 0x89, 0xef, 0x41, 0x29, 0xde, 0x49, 0x01, 0xee, 0xeb, 0x0b, 0x66, 0x90,
  0x49, 0x83, 0xc7, 0x01, 0x44, 0x39, 0xfb, 0x7c, 0x1a, 0x43, 0x0f, 0xb6, 0x54, 0x3d, 0x00, 0x31,
  0xc0, 0xbe, 0xa2, 0x9c, 0x41, 0x00, 0x4c, 0x89, 0xe7, 0xe8, 0x42, 0x8c, 0xff, 0xff, 0x4d, 0x39,
  0xfe, 0x75, 0xdd, 0x4c, 0x89, 0xe6, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc5, 0x10, 0xe8,
  0x5c, 0x8d, 0xff, 0xff, 0x8d, 0x43, 0x10, 0x83, 0xc3, 0x01, 0x39, 0x1c, 0x24, 0x0f, 0x8e, 0xd5,
  0x00, 0x00, 0x00, 0x89, 0xc3, 0xeb, 0x89, 0x45, 0x84, 0xed, 0x0f, 0x85, 0x98, 0x00, 0x00, 0x00,
  0x45, 0x31, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x48, 0xe8, 0xc3, 0x86, 0xff, 0xff, 0x48, 0x8b, 0xbc,
  0x24, 0xa0, 0x01, 0x00, 0x00, 0xe8, 0xb6, 0x86, 0xff, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x38, 0xe8,
  0xac, 0x86, 0xff, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x50, 0xe8, 0xa2, 0x86, 0xff, 0xff, 0x48, 0x8b,
  0xbc, 0x24, 0x70, 0x01, 0x00, 0x00, 0xe8, 0x95, 0x86, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0x78,
  0x01, 0x00, 0x00, 0xe8, 0x88, 0x86, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0x80, 0x01, 0x00, 0x00,
  0xe8, 0x7b, 0x86, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x01, 0x00, 0x00, 0xe8, 0x6e, 0x86,
  0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xe8, 0x61, 0x86, 0xff, 0xff, 0x48,
  0x81, 0xc4, 0xf8, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xf8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41,
  0x5e, 0x41, 0x5f, 0xc3, 0x48, 0x85, 0xc0, 0x0f, 0x85, 0x43, 0xfe, 0xff, 0xff, 0xe9, 0x6e, 0xff,
  0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x80, 0x3d, 0x7d, 0x07, 0x01, 0x00, 0x00, 0x0f,
  0x84, 0x5b, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x55, 0x08, 0x48, 0x8b, 0x3d, 0x70, 0x07, 0x01, 0x00,
  0xbe, 0x4c, 0x9c, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x54, 0x8b, 0xff, 0xff, 0xe9, 0x3f, 0xff, 0xff,
  0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x7c, 0x24, 0x10, 0x4c, 0x8b, 0x44,
  0x24, 0x18, 0x44, 0x8b, 0x74, 0x24, 0x24, 0x45, 0x39, 0x77, 0x28, 0x0f, 0x84, 0x4f, 0x01, 0x00,
  0x00, 0x44, 0x89, 0xc5, 0x4c, 0x89, 0xe1, 0xba, 0x03, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00,
  0x00, 0xbf, 0xa8, 0x9c, 0x41, 0x00, 0x4c, 0x89, 0x44, 0x24, 0x08, 0xe8, 0x20, 0x8e, 0xff, 0xff,
  0x89, 0xea, 0x4c, 0x89, 0xfe, 0x4c, 0x89, 0xe7, 0xe8, 0xb3, 0x20, 0xff, 0xff, 0x49, 0x8b, 0x47,
  0x20, 0x4c, 0x8b, 0x44, 0x24, 0x08, 0x42, 0x0f, 0xb6, 0x04, 0x00, 0x3c, 0x29, 0x0f, 0x87, 0xe2,
  0x00, 0x00, 0x00, 0x48, 0xb9, 0x00, 0xff, 0xff, 0xff, 0x8d, 0x03, 0x00, 0x00, 0x48, 0x0f, 0xa3,
  0xc1, 0x41, 0x0f, 0x92, 0xc2, 0x45, 0x84, 0xd2, 0x44, 0x88, 0x54, 0x24, 0x08, 0x0f, 0x84, 0xc2,
  0x00, 0x00, 0x00, 0x4c, 0x89, 0xe1, 0xba, 0x0c, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00,
  0x45, 0x31, 0xf6, 0xbf, 0xac, 0x9c, 0x41, 0x00, 0x4c, 0x89, 0x44, 0x24, 0x10, 0xe8, 0xbe, 0x8d,
  0xff, 0xff, 0x4c, 0x8b, 0x44, 0x24, 0x10, 0x49, 0x8b, 0x47, 0x50, 0x4c, 0x89, 0xe6, 0xbf, 0x7b,
  0x00, 0x00, 0x00, 0x42, 0x0f, 0xb6, 0x1c, 0x00, 0xe8, 0xc3, 0x8b, 0xff, 0xff, 0x4c, 0x8b, 0x44,
  0x24, 0x10, 0x44, 0x0f, 0xb6, 0x54, 0x24, 0x08, 0x4c, 0x89, 0x44, 0x24, 0x08, 0x0f, 0x1f, 0x00,
  0x44, 0x0f, 0xa3, 0xf3, 0x73, 0x2b, 0x45, 0x84, 0xd2, 0xb8, 0x01, 0x9c, 0x41, 0x00, 0xba, 0x00,
  0x9c, 0x41, 0x00, 0x4c, 0x89, 0xe7, 0x48, 0x0f, 0x44, 0xd0, 0x4a, 0x8b, 0x0c, 0xf5, 0x20, 0x9d,
  0x41, 0x00, 0xbe, 0xb9, 0x9c, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x52, 0x8a, 0xff, 0xff, 0x45, 0x31,
  0xd2, 0x49, 0x83, 0xc6, 0x01, 0x49, 0x83, 0xfe, 0x05, 0x75, 0xc5, 0x4c, 0x89, 0xe6, 0xbf, 0x7d,
  0x00, 0x00, 0x00, 0xe8, 0x68, 0x8b, 0xff, 0xff, 0x49, 0x8b, 0x77, 0x50, 0x49, 0x8b, 0x7f, 0x20,
  0x89, 0xea, 0xe8, 0xe9, 0xa0, 0xff, 0xff, 0xbe, 0xbe, 0x9c, 0x41, 0x00, 0x4c, 0x89, 0xe7, 0x48,
  0x98, 0x48, 0x8b, 0x14, 0xc5, 0xa0, 0x9d, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x10, 0x8a, 0xff, 0xff,
  0x4c, 0x8b, 0x44, 0x24, 0x08, 0x4c, 0x89, 0xe6, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0x4c, 0x89, 0x44,
  0x24, 0x08, 0xe8, 0x29, 0x8b, 0xff, 0xff, 0x8b, 0x14, 0x24, 0x41, 0x8b, 0x47, 0x28, 0x4c, 0x8b,
  0x44, 0x24, 0x08, 0x49, 0x83, 0xc0, 0x01, 0x44, 0x39, 0xc0, 0x0f, 0x8d, 0x00, 0xfd, 0xff, 0xff,
  0x4c, 0x8b, 0x7c, 0x24, 0x28, 0xe9, 0xc9, 0xfd, 0xff, 0xff, 0x8b, 0x44, 0x24, 0x40, 0x89, 0x04,
  0x24, 0xe9, 0x0a, 0xfd, 0xff, 0xff]

theorem xcd_dc : textCode ⊢ codeAt 0x4117f0#64 xcdDC := textCode_code (by decide +kernel)

/-! ## Frame slots in halves -/

theorem xcd_b84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

/-- A word as two 4-byte halves. -/
theorem xcd_w2h {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  rw [xcd_b84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length]
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe H1
  iexact H2

theorem xcd_h2w {a : Addr} {x y : BitVec 32} :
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

theorem xcd_s2h {a : Addr} : slots a 1 ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  ihave ⟨%w, H⟩ := xcd_unslot $$ H
  iapply xcd_w2h $$ H

theorem xcd_h2s {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢ slots a 1 := by
  iintro H
  ihave ⟨%w, H⟩ := xcd_h2w $$ H
  iapply xcd_slot $$ H

variable [HG : HeapGS]

/-! ## `.rodata` tables -/

theorem xcd_tbl {pm : Perm} {vs : List (BitVec 64)} {base : Addr} (hT : RoHas base (wordsBytes vs))
    (j : Nat) (hj : j < vs.length) :
    roImg pm ⊢ bytesQ (base + BitVec.ofNat 64 (8 * j)) .discard pm (bytesOf 8 (vs.getD j 0)) := by
  iintro #HR
  ihave #Hd := roImg_bytes hT $$ HR
  ihave ⟨Hw, -⟩ := args_elem vs j _ hj $$ Hd
  rw [show vs.getD j 0 = vs[j] by simp [hj], ← ptsN_eq_bytes]; iexact Hw

/-! ## The type feedback -/

/-- The type feedback of a live function out of the world. -/
theorem xcd_rtWorld_fb {p : Addr} {fi : FnInfo} :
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
variable [SafeJIT.Holds strategy_spec.Stmt]

/-- `strategy(fn->code, fn->feedback, pc)`, entered with the return address `ra` at `S - 8`:
`eax` is one of the six strategies. -/
theorem xcd_strat {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra cp fp : Addr} {pm : Perm} {fi : FnInfo}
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
  have M := strategy_spec (E := E) (Φ := Φ) (pm := pm) (dqc := .discard) (dqf := .own 1)
    (i := { fc := fi.fc, consts := [], tgts := [], fb := fb, ics := 0 }) (pc := pc)
    (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
    h2 hpc (by simp only; omega) hpc'
  rw [h4, h6, h7] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ HC HΦ Hc Hf Hr
  iintro %f' %hx ⟨%⟨h0, hk⟩, -, Hf⟩ Hr
  iapply K $$ %f' [] Hf
  · ipureintro; exact ⟨hx, ⟨_, xcd_strategy_le _ _, h0⟩, hk⟩
  · rw [bytesOf_qword]; iexact Hr

end calls

end SafeJIT.X86.Sep
