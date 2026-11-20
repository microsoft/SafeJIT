/-
The debugging output in the separation logic, as on RV64 (`SafeJIT.Sep.Disasm`):
`print_value` (`0x406c50`), `disasm_insn` (`0x403b20`) and `disasm_function` (`0x403c80`),
on top of `to_string_spec`, `fprintf_spec`, `fputc_spec` and `fwrite_spec`.
-/
import SafeJITX86.Sep.Intf.Disasm
import SafeJITX86.Sep.NatBase
import SafeJITX86.Sep.PropLemmas
import SafeJITX86.Sep.InterpCode
import SafeJITX86.Sep.Intf.Stdio
import SafeJITX86.Sep.Intf.Vfprintf
import SafeJITX86.Sep.Intf.ToStr
import SafeJIT.Sep.Model.InterpRun
import SafeJIT.Sep.Model.InterpProp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Code -/

/-- The bytes of `print_value`, `0x406c50`–`0x406ce9`. -/
def pvCode : List Byte :=
  [0x41, 0x54, 0x49, 0x89, 0xf4, 0x55, 0x48, 0x89, 0xfd, 0x48, 0x89, 0xf7, 0x53, 0xe8, 0xee, 0xf6,
   0xff, 0xff, 0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff,
   0x00, 0x00, 0x74, 0x1c, 0x8b, 0x53, 0x04, 0x48, 0x8d, 0x7b, 0x08, 0x48, 0x89, 0xe9, 0x5b, 0xbe,
   0x01, 0x00, 0x00, 0x00, 0x5d, 0x41, 0x5c, 0xe9, 0x94, 0x95, 0x00, 0x00, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x49, 0x21, 0xc4, 0x41, 0x8b, 0x14,
   0x24, 0x85, 0xd2, 0x75, 0x0d, 0x48, 0x89, 0xee, 0xbf, 0x22, 0x00, 0x00, 0x00, 0xe8, 0x8e, 0x93,
   0x00, 0x00, 0x8b, 0x53, 0x04, 0x48, 0x8d, 0x7b, 0x08, 0x48, 0x89, 0xe9, 0xbe, 0x01, 0x00, 0x00,
   0x00, 0xe8, 0x5a, 0x95, 0x00, 0x00, 0x41, 0x8b, 0x04, 0x24, 0x85, 0xc0, 0x74, 0x0a, 0x5b, 0x5d,
   0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x5b, 0x48, 0x89, 0xee, 0xbf, 0x22, 0x00, 0x00,
   0x00, 0x5d, 0x41, 0x5c, 0xe9, 0x57, 0x93, 0x00, 0x00]

/-- The bytes of `disasm_insn`, `0x403b20`–`0x403c7c`. -/
def diCode : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x4c, 0x63, 0xf2, 0x41, 0x55, 0x44, 0x89, 0xf2, 0x49, 0x89, 0xfd, 0x41,
   0x54, 0x55, 0x48, 0x89, 0xf5, 0x53, 0x4c, 0x89, 0xf3, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x46,
   0x20, 0xbe, 0x53, 0x21, 0x41, 0x00, 0x46, 0x0f, 0xb6, 0x3c, 0x30, 0x31, 0xc0, 0x4a, 0x8b, 0x0c,
   0xfd, 0x00, 0x70, 0x41, 0x00, 0xe8, 0xb6, 0xc3, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x20, 0x4a, 0x8d,
   0x44, 0x30, 0x01, 0x41, 0x80, 0xff, 0x24, 0x0f, 0x84, 0xf3, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xfc,
   0x77, 0x3e, 0x45, 0x84, 0xff, 0x0f, 0x84, 0xb5, 0x00, 0x00, 0x00, 0x41, 0x83, 0xec, 0x06, 0x41,
   0x80, 0xfc, 0x01, 0x0f, 0x87, 0x7f, 0x00, 0x00, 0x00, 0x0f, 0xb7, 0x00, 0xbe, 0x67, 0x21, 0x41,
   0x00, 0x4c, 0x89, 0xef, 0x48, 0x8b, 0x0c, 0xc5, 0x20, 0x23, 0x42, 0x00, 0x48, 0x89, 0xc2, 0x31,
   0xc0, 0xe8, 0x6a, 0xc3, 0x00, 0x00, 0x42, 0x8b, 0x2c, 0xbd, 0xa0, 0x31, 0x41, 0x00, 0xeb, 0x3e,
   0x41, 0x83, 0xec, 0x2b, 0x41, 0x80, 0xfc, 0x01, 0x77, 0x4e, 0x0f, 0xb7, 0x00, 0x48, 0x8b, 0x4d,
   0x78, 0xbe, 0x71, 0x21, 0x41, 0x00, 0x4c, 0x89, 0xef, 0x48, 0x89, 0xc2, 0x48, 0x8d, 0x04, 0x40,
   0x48, 0x8d, 0x04, 0xc1, 0x8b, 0x40, 0x10, 0x48, 0x8b, 0x0c, 0xc5, 0x40, 0x23, 0x43, 0x00, 0x31,
   0xc0, 0xe8, 0x2a, 0xc3, 0x00, 0x00, 0x42, 0x8b, 0x2c, 0xbd, 0xa0, 0x31, 0x41, 0x00, 0x48, 0x83,
   0xc4, 0x08, 0x8d, 0x44, 0x1d, 0x01, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x42, 0x8b, 0x2c, 0xbd, 0xa0, 0x31, 0x41, 0x00,
   0x83, 0xfd, 0x02, 0x75, 0xd9, 0x0f, 0xb7, 0x10, 0xbe, 0x61, 0x23, 0x41, 0x00, 0x4c, 0x89, 0xef,
   0x31, 0xc0, 0xe8, 0xe9, 0xc2, 0x00, 0x00, 0xeb, 0xc5, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x0f, 0xb7, 0x10, 0xbe, 0x5e, 0x21, 0x41, 0x00, 0x4c, 0x89, 0xef, 0x31, 0xc0, 0x49, 0x89, 0xd4,
   0xe8, 0xcb, 0xc2, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x30, 0x4c, 0x89, 0xef, 0xbd, 0x02, 0x00, 0x00,
   0x00, 0x4a, 0x8b, 0x34, 0xe0, 0xe8, 0xf6, 0x2f, 0x00, 0x00, 0xeb, 0x92, 0x0f, 0x1f, 0x40, 0x00,
   0x0f, 0xb6, 0x10, 0xbe, 0x61, 0x23, 0x41, 0x00, 0x4c, 0x89, 0xef, 0x31, 0xc0, 0xbd, 0x01, 0x00,
   0x00, 0x00, 0xe8, 0x99, 0xc2, 0x00, 0x00, 0xe9, 0x72, 0xff, 0xff, 0xff]

/-- The bytes of `disasm_function`, `0x403c80`–`0x403cf1`. -/
def dfCode : List Byte :=
  [0x41, 0x54, 0x31, 0xc0, 0x49, 0x89, 0xfc, 0x55, 0x48, 0x89, 0xf5, 0x53, 0x8b, 0x4e, 0x10, 0x48,
   0x8b, 0x56, 0x08, 0x44, 0x8b, 0x4e, 0x18, 0x44, 0x8b, 0x46, 0x14, 0xbe, 0xd0, 0x27, 0x41, 0x00,
   0xe8, 0x6b, 0xc2, 0x00, 0x00, 0x8b, 0x45, 0x28, 0x85, 0xc0, 0x7e, 0x40, 0x31, 0xdb, 0x66, 0x90,
   0x48, 0x8b, 0x55, 0x48, 0x48, 0x63, 0xc3, 0x4c, 0x89, 0xe6, 0x80, 0x3c, 0x02, 0x01, 0x19, 0xff,
   0x83, 0xe7, 0xe2, 0x83, 0xc7, 0x3e, 0xe8, 0x75, 0xc3, 0x00, 0x00, 0x89, 0xda, 0x48, 0x89, 0xee,
   0x4c, 0x89, 0xe7, 0xe8, 0x48, 0xfe, 0xff, 0xff, 0x4c, 0x89, 0xe6, 0xbf, 0x0a, 0x00, 0x00, 0x00,
   0x89, 0xc3, 0xe8, 0x59, 0xc3, 0x00, 0x00, 0x39, 0x5d, 0x28, 0x7f, 0xc4, 0x5b, 0x5d, 0x41, 0x5c,
   0xc3]

/-! ## Format strings -/

/-- `"%-13s"` -/
def fA2 : List Byte := [37, 45, 49, 51, 115]
/-- `"%5d  %-13s"` (`0x412153`) -/
def fA : List Byte := 37 :: 53 :: 100 :: 32 :: 32 :: fA2
/-- `"#%-5d ; "` (`0x41215e`) -/
def fK : List Byte := [35, 37, 45, 53, 100, 32, 59, 32]
/-- `"%s"` -/
def fS : List Byte := [37, 115]
/-- `"%-6d ; %s"` (`0x412167`) -/
def fG : List Byte := 37 :: 45 :: 54 :: 100 :: 32 :: 59 :: 32 :: fS
/-- `"%-6d ; .%s"` (`0x412171`) -/
def fP : List Byte := 37 :: 45 :: 54 :: 100 :: 32 :: 59 :: 32 :: 46 :: fS
/-- `"%d"` (`0x412361`) -/
def fD : List Byte := [37, 100]
def fH4 : List Byte := [41, 32, 61, 61, 10]
def fH3 : List Byte := 37 :: 100 :: fH4
def fH2 : List Byte := 37 :: 100 :: [32, 115, 116, 97, 99, 107, 61] ++ fH3
def fH1 : List Byte := 37 :: 100 :: [32, 108, 111, 99, 97, 108, 115, 61] ++ fH2
def fH0 : List Byte := 37 :: 115 :: [32, 40, 112, 97, 114, 97, 109, 115, 61] ++ fH1
/-- `"== bytecode for %s (params=%d locals=%d stack=%d) ==\n"` (`0x4127d0`) -/
def fH : List Byte := [61, 61, 32, 98, 121, 116, 101, 99, 111, 100, 101, 32, 102, 111, 114, 32] ++ fH0

theorem fA_ro : RoHas 0x412153#64 (fA ++ [0]) := by decide +kernel
theorem fK_ro : RoHas 0x41215e#64 (fK ++ [0]) := by decide +kernel
theorem fG_ro : RoHas 0x412167#64 (fG ++ [0]) := by decide +kernel
theorem fP_ro : RoHas 0x412171#64 (fP ++ [0]) := by decide +kernel
theorem fD_ro : RoHas 0x412361#64 (fD ++ [0]) := by decide +kernel
theorem fH_ro : RoHas 0x4127d0#64 (fH ++ [0]) := by decide +kernel

theorem ds_lits {t : List Byte} {args : List (BitVec 64)} {ss : List StrR} {m : Nat} :
    ∀ l : List Byte, 37 ∉ l → FmtS t args ss m → FmtS (l ++ t) args ss (l.length + m)
  | [], _, h => by simpa using h
  | c :: l, hl, h => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm]
    exact FmtS.lit _ _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (ds_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem ds_vaLits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (ds_vaLits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

/-- A `%s` argument: `NULL` (printed as `(null)`) or a C string. -/
def SArg (a : Addr) (ss : List StrR) (l : Nat) : Prop :=
  (a = 0 ∧ ss = [] ∧ l = 6) ∨
  (∃ s : StrR, a ≠ 0 ∧ ss = [s] ∧ s.a = a ∧ s.p.r = true ∧ 0 ∉ s.bs ∧ s.bs.length = l ∧ l < 2 ^ 47)

theorem FmtS.dWd {t r : List Byte} {w : Nat} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, w, none, 0, 100, r⟩) (hw : w < 2 ^ 64) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (max w 26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax,
      Nat.mod_eq_of_lt hw]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem FmtS.dWs {t r : List Byte} {w : Nat} {a : BitVec 64} {args : List (BitVec 64)} {s1 ss : List StrR}
    {l m : Nat} (h : parseDir t = ⟨false, w, none, 0, 115, r⟩) (hw : w < 2 ^ 64) (ha : SArg a s1 l)
    (hr : FmtS r args ss m) : FmtS (37 :: t) (a :: args) (s1 ++ ss) (max w l + m) := by
  refine FmtS.dir _ _ _ _ _ _ ?_ ?_
  · rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨s, ha, rfl, hsa, hp, h0, hl, -⟩
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot,
        Nat.mod_eq_of_lt hw]
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot,
        Nat.mod_eq_of_lt hw]
      exact ⟨ha, fun _ => ⟨hsa, hp, h0, by omega⟩⟩
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem fA_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fA (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 5) (r := 32 :: 32 :: fA2) rfl (by decide) <| ds_lits [32, 32] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 13) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

theorem fK_fmt (v : BitVec 64) (args : List (BitVec 64)) : ∃ mr, FmtS fK (v :: args) [] mr ∧ mr < 2 ^ 64 :=
  ⟨_, FmtS.lit _ _ _ _ _ (by decide) <| FmtS.dWd (w := 5) (r := [32, 59, 32]) rfl (by decide) <|
    ds_lits [32, 59, 32] (by decide) (FmtS.nil _), by decide⟩

theorem fG_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fG (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 6) (r := 32 :: 59 :: 32 :: fS) rfl (by decide) <| ds_lits [32, 59, 32] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

theorem fP_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fP (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 6) (r := 32 :: 59 :: 32 :: 46 :: fS) rfl (by decide) <|
    ds_lits [32, 59, 32, 46] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

theorem fD_fmt (v : BitVec 64) (args : List (BitVec 64)) : ∃ mr, FmtS fD (v :: args) [] mr ∧ mr < 2 ^ 64 :=
  ⟨_, FmtS.dWd (w := 0) (r := []) rfl (by decide) (FmtS.nil _), by decide⟩

theorem fH_fmt (a b c d : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fH (a :: b :: c :: d :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, ds_lits _ (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := [32, 40, 112, 97, 114, 97, 109, 115, 61] ++ fH1) rfl (by decide) ha <|
    ds_lits _ (by decide) <| FmtS.dWd (w := 0) (r := [32, 108, 111, 99, 97, 108, 115, 61] ++ fH2) rfl (by decide) <|
    ds_lits _ (by decide) <| FmtS.dWd (w := 0) (r := [32, 115, 116, 97, 99, 107, 61] ++ fH3) rfl (by decide) <|
    ds_lits _ (by decide) <| FmtS.dWd (w := 0) (r := fH4) rfl (by decide) <|
    (List.append_nil fH4) ▸ ds_lits _ (by decide) (FmtS.nil _), ?_⟩
  simp only [fH4, List.length_cons, List.length_nil]; omega

/-- A `%d` or `%s` directive of width `w` takes the next general-purpose register argument. -/
theorem ds_vaD {t r : List Byte} {w : Nat} {cv : Byte} {R : List (BitVec 64)} {c : VaCur} {v : BitVec 64}
    {args : List (BitVec 64)} (h : parseDir t = ⟨false, w, none, 0, cv, r⟩) (hcv : cv = 115 ∨ cv = 100)
    (hc : c.gp < 48) (hv : R.getD (c.gp / 8) 0 = v) (hr : VaF R [] r ⟨c.gp + 8, c.fp, c.k⟩ args)
    (hk : c.k = 0) : VaF R [] (37 :: t) c (v :: args) := by
  rw [List.getD_eq_getElem?_getD] at hv
  refine VaF.dir _ _ ⟨c.gp + 8, c.fp, c.k⟩ _ ?_ ?_ (by simp [hk]) ?_
  · rcases hcv with rfl | rfl <;>
      simp [h, vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs, hc] <;> exact hv
  · rcases hcv with rfl | rfl <;> simp [h, Dir.hasArg, Dir.isInt, Dir.nargs]
  · rcases hcv with rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem ds_va2 {R : List (BitVec 64)} {f : Regs} (hR : RsaOk f 2 R) :
    R.getD 2 0 = (f .GPR)[2]! ∧ R.getD 3 0 = (f .GPR)[1]! ∧ R.getD 4 0 = (f .GPR)[8]! ∧
      R.getD 5 0 = (f .GPR)[9]! :=
  ⟨hR.2.1 2 (by decide) (by decide), hR.2.1 3 (by decide) (by decide), hR.2.1 4 (by decide) (by decide),
    hR.2.1 5 (by decide) (by decide)⟩

theorem fA_va {R : List (BitVec 64)} {a b : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b) :
    VaF R [] fA ⟨16, 48, 0⟩ [a, b] :=
  ds_vaD (w := 5) (r := 32 :: 32 :: fA2) rfl (.inr rfl) (by decide) h2
    (ds_vaLits [32, 32] (by decide) (ds_vaD (w := 13) (r := []) rfl (.inl rfl) (by decide) h3 (VaF.nil _ _) rfl)) rfl

theorem fK_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] fK ⟨16, 48, 0⟩ [a] :=
  VaF.lit _ _ _ _ (by decide) (ds_vaD (w := 5) (r := [32, 59, 32]) rfl (.inr rfl) (by decide) h2
    (ds_vaLits [32, 59, 32] (by decide) (VaF.nil _ _)) rfl)

theorem fG_va {R : List (BitVec 64)} {a b : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b) :
    VaF R [] fG ⟨16, 48, 0⟩ [a, b] :=
  ds_vaD (w := 6) (r := 32 :: 59 :: 32 :: fS) rfl (.inr rfl) (by decide) h2
    (ds_vaLits [32, 59, 32] (by decide) (ds_vaD (w := 0) (r := []) rfl (.inl rfl) (by decide) h3 (VaF.nil _ _) rfl)) rfl

theorem fP_va {R : List (BitVec 64)} {a b : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b) :
    VaF R [] fP ⟨16, 48, 0⟩ [a, b] :=
  ds_vaD (w := 6) (r := 32 :: 59 :: 32 :: 46 :: fS) rfl (.inr rfl) (by decide) h2
    (ds_vaLits [32, 59, 32, 46] (by decide) (ds_vaD (w := 0) (r := []) rfl (.inl rfl) (by decide) h3 (VaF.nil _ _) rfl)) rfl

theorem fD_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] fD ⟨16, 48, 0⟩ [a] :=
  ds_vaD (w := 0) (r := []) rfl (.inr rfl) (by decide) h2 (VaF.nil _ _) rfl

theorem fH_va {R : List (BitVec 64)} {a b c d : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = b)
    (h4 : R.getD 4 0 = c) (h5 : R.getD 5 0 = d) :
    VaF R [] fH ⟨16, 48, 0⟩ [a, b, c, d] := by
  refine ds_vaLits _ (by decide) ?_
  refine ds_vaD (w := 0) (r := [32, 40, 112, 97, 114, 97, 109, 115, 61] ++ fH1) rfl (.inl rfl) (by decide) h2 ?_ rfl
  refine ds_vaLits [32, 40, 112, 97, 114, 97, 109, 115, 61] (by decide) ?_
  refine ds_vaD (w := 0) (r := [32, 108, 111, 99, 97, 108, 115, 61] ++ fH2) rfl (.inr rfl) (by decide) h3 ?_ rfl
  refine ds_vaLits [32, 108, 111, 99, 97, 108, 115, 61] (by decide) ?_
  refine ds_vaD (w := 0) (r := [32, 115, 116, 97, 99, 107, 61] ++ fH3) rfl (.inr rfl) (by decide) h4 ?_ rfl
  refine ds_vaLits [32, 115, 116, 97, 99, 107, 61] (by decide) ?_
  refine ds_vaD (w := 0) (r := fH4) rfl (.inr rfl) (by decide) h5 ?_ rfl
  exact (List.append_nil fH4) ▸ ds_vaLits _ (by decide) (VaF.nil _ _)

/-! ## Small facts -/

theorem ds_sx32 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 64 n).setWidth 32) = BitVec.ofNat 64 n := by
  have key : ∀ x : BitVec 64, x < 0x80000000#64 → BitVec.signExtend 64 (x.setWidth 32) = x := by
    intro x hx; bv_decide
  exact key _ (by apply BitVec.lt_def.2; simp; omega)

theorem ds_u16_bytes (b1 b2 : Byte) :
    bytesOf 2 (BitVec.ofNat 16 (b1.toNat + 256 * b2.toNat)) = [b1, b2] := by
  have h1 := b1.isLt; have h2 := b2.isLt
  simp only [bytesOf, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem ds_u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  unfold FnCode.u16 FnCode.byte
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt; omega

theorem tag_not_num {v : BitVec 64} (h : v >>> 48 = 65532#64) : ¬ IsNum v := by
  unfold IsNum; bv_decide

theorem tag_not_special {v : BitVec 64} (h : v >>> 48 = 65532#64) : ¬ IsSpecial v := by
  unfold IsSpecial; rintro ⟨h1, -⟩; bv_decide

theorem opPtrs_nz : ∀ i < 45, opPtrs.getD i 0 ≠ 0 := by decide

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem pv_code : textCode ⊢ codeAt 0x406c50#64 pvCode := textCode_code (by decide +kernel)
theorem di_code : textCode ⊢ codeAt 0x403b20#64 diCode := textCode_code (by decide +kernel)
theorem df_code : textCode ⊢ codeAt 0x403c80#64 dfCode := textCode_code (by decide +kernel)

theorem ds_fmtRo {pm : Perm} : roImg pm ⊢ fmtRo pm := by
  iintro #H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · iexists sb "0123456789ABCDEF", sb "0123456789abcdef"
    isplitr; · ipureintro; decide +kernel
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  iapply roImg_bytes (by decide +kernel) $$ H

/-- A callee's block of `w` words below the return-address slot `b = sp - 8 (k + 1)`, in the
part of the stack below the top `k` words. -/
theorem ds_blk {sp b : Addr} {N : Nat} (k w : Nat) (hb : b = sp - BitVec.ofNat 64 (8 * (k + 1)))
    (h : k + 1 + w ≤ N) (_hsl : 8 * N ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * N)) (N - k) ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * N)) (N - k - 1 - w) ∗
      slots (b - BitVec.ofNat 64 (8 * w)) w ∗ slots b 1 := by
  subst hb
  have h1 := slots_split_top (a := sp - BitVec.ofNat 64 (8 * N))
    (b := sp - BitVec.ofNat 64 (8 * (k + 1)) - BitVec.ofNat 64 (8 * w)) (k := N - k) (w + 1) (by omega)
    (by bv_omega)
  have h2 := slots_split (a := sp - BitVec.ofNat 64 (8 * (k + 1)) - BitVec.ofNat 64 (8 * w))
    (b := sp - BitVec.ofNat 64 (8 * (k + 1))) w 1 (by bv_omega)
  rw [show N - k - (w + 1) = N - k - 1 - w by omega] at h1
  exact h1.trans (sep_congr_right h2)

section heap
variable [HG : HeapGS]

/-- `stderr` (whose pointer is `pe`), `printf`'s scratch and the heap out of the world. -/
theorem ds_errH {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt &x#64 ∗
      anyBytes &edig#64 780 ∗ heapInv ∗
      (∀ os' fe' ue' ae' q', ⌜SameFds os os' ∧ OutFd os' fe'⌝ -∗ osIs os' -∗ fileAt pe fe' ue' ae' q' -∗
        bnAt &x#64 -∗ anyBytes &edig#64 780 -∗ heapInv -∗ rtWorld) := by
  iintro #Hp HW
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd HH
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %fe' %ue' %ae' %q' %⟨hs, he'⟩ Hos HFe Hbn Hd HH
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe', ue', ae', qo, q'; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, he', hpo, hpe⟩

/-- The pointer `stderr` is not `NULL`. -/
theorem ds_pe_nz {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗ ⌜pe ≠ 0⌝ ∗ rtWorld := by
  iintro #Hp HW
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HF, %⟨ho, hpe⟩, Hbn, Hd, HH, Hcl⟩ := ds_errH $$ Hp HW
  isplitr; · ipureintro; exact hpe
  iapply Hcl $$ %os %fe %ue %ae %qe %⟨SameFds.refl os, ho⟩ Hos HF Hbn Hd HH

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- At `fputc`'s entry: `fputc(c, stderr)`. -/
theorem de_fputc {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {pe s ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = &fputc#64) (hpr' : pm'.r = true)
    (h4 : (f .GPR)[4]! = s) (h6 : (f .GPR)[6]! = pe) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ slots (s - 128) 16 -∗ rtWorld -∗
      bytesQ s dq' pm' (qword ra) -∗
      retK E Φ s ra dq' pm' (f .GPR) (fun _ => iprop(slots (s - 128) 16 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp A HW B K
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HF, %⟨ho, -⟩, Hbn, Hd, HH, HWc⟩ := ds_errH $$ Hp HW
  have M := fputc_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr' ho
  rw [h4, h6] at M
  iapply M $$ Ht A Hos HF B
  iintro %f3 %hr ⟨%os', %pos', %hs, A, Hos, HF⟩ B
  ihave HW := HWc $$ %os' %fe %ue %ae %pos' %⟨hs, ho.of_same hs⟩ Hos HF Hbn Hd HH
  iapply K $$ %f3 %hr [A HW] B
  isplitl [A]
  · iexact A
  · iexact HW

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- At `fwrite`'s entry: `fwrite(s->chars, 1, s->len, stderr)` for the string `s` at `q`. -/
theorem de_fwrite {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {pe s ra q : Addr} {dq' : DFrac}
    {pm' : Perm} {cs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &fwrite#64) (hpr' : pm'.r = true)
    (h4 : (f .GPR)[4]! = s) (h1 : (f .GPR)[1]! = pe) (h7 : (f .GPR)[7]! = q + 8#64)
    (h6 : (f .GPR)[6]! = 1#64) (h2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 cs.length)) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt q (.str cs) -∗ slots (s - 112) 14 -∗
      rtWorld -∗ bytesQ s dq' pm' (qword ra) -∗
      retK E Φ s ra dq' pm' (f .GPR) (fun _ => iprop(slots (s - 112) 14 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho A HW B K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hcs := objAt_str_len $$ Ho
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HF, %⟨ho, -⟩, Hbn, Hd, HH, HWc⟩ := ds_errH $$ Hp HW
  ihave ⟨%dq0, H0, H1, H2, Hhc⟩ := heap_str (LS := []) $$ HH Ho
  ihave ⟨Hcs, Hz0⟩ := (bytesQ_append _ _ _).1 $$ H2
  have hlen : cs.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [h6, h2]; unfold maxStrLen at hcs; simp; omega
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (dq := dq0) (p := rwPerm) (bs := cs) (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr' ho hlen rfl
  rw [h4, h1, h7] at M
  iapply M $$ Ht A Hos HF Hcs B
  iintro %f3 %hr ⟨%os', %pos', %hs, A, Hos, HF, Hcs⟩ B
  ihave HH := Hhc $$ H0 H1 [Hcs Hz0]
  · iapply (bytesQ_append _ _ _).2; iframe Hcs; iexact Hz0
  ihave HW := HWc $$ %os' %fe %ue %ae %pos' %⟨hs, ho.of_same hs⟩ Hos HF Hbn Hd HH
  iapply K $$ %f3 %hr [A HW] B
  isplitl [A]
  · iexact A
  · iexact HW

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- At `fprintf`'s entry: `fprintf(stderr, fmt, …)` with the format `fs` at `fa` in `.rodata`. -/
theorem de_fprintf {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {pe s ra fa : Addr}
    {fs : List Byte} {args : List (BitVec 64)} {ss : List StrR}
    (hcfg : Cfg f) (hrip : f .RIP = &fprintf#64) (h4 : (f .GPR)[4]! = s) (hal : s.toNat % 16 = 8)
    (hsl : 1576 ≤ s.toNat) (h7 : (f .GPR)[7]! = pe) (h6 : (f .GPR)[6]! = fa) (hro : RoHas fa (fs ++ [0]))
    (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 2 R → VaF R [] fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ strsAt ss -∗ slots (s - 1568) 196 -∗
      rtWorld -∗ bytesQ s (.own 1) rwPerm (qword ra) -∗
      retK E Φ s ra (.own 1) rwPerm (f .GPR) (fun _ => iprop(slots (s - 1568) 196 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp Hss A HW B K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HR := rtCtx_ro $$ HC
  ihave #HF := ds_fmtRo $$ HR
  ihave #Hfs := roImg_bytes hro $$ HR
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, HH, HWc⟩ := ds_errH $$ Hp HW
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := 2 ^ 64 - 1) (dqf := .discard) (pf := pm) (fs := fs) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := args) (ss := ss) (pm := pm) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [h4]; exact hal) hpm rfl h0 (by omega) hfs hpm hva
    (let ⟨m, h1, h2⟩ := hV; ⟨m, h1, by omega⟩) (by rw [h7]; exact hpe) ho (by rw [h4]; exact hsl)
  rw [h4, h7, h6] at M
  iapply M $$ Ht HF A Hos HFe Hfs [] Hss Hbn Hd B
  · simp only [argsAt]; iempintro
  iintro %f3 %hr ⟨%os1, %hs1, A, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, -, -, -, Hbn, Hd⟩ B
  ihave HW := HWc $$ %os1 %fd1 %u1 %af1 %pos1 %⟨hs1, hout1.of_same hs1⟩ Hos HFe Hbn Hd HH
  iapply K $$ %f3 %hr [A HW] B
  isplitl [A]
  · iexact A
  · iexact HW

/-! ## Model accessors (as in `InterpDisp`, `InterpPropA` and RV's `Disasm`) -/

theorem ds_ab_addr {k : Nat} (hk : k < 45) :
    BitVec.setWidth 64 (BitVec.ofNat 8 k) <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * k) := by
  have key : ∀ x : BitVec 8, BitVec.setWidth 64 x <<< 2#2 + 4272544#64 =
      4272544#64 + BitVec.setWidth 64 x * 4#64 := by intro x; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The 16-bit operand at `i` of a live function's code. -/
theorem ds_code_u16 {p : Addr} {fi : FnInfo} {i : Nat} (h : i + 1 < fi.fc.len) :
    objAt p (.fn fi) ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 2 (BitVec.ofNat 16 (fi.fc.u16 i))) := by
  iintro #Ho
  ihave #H1 := code_cell (i := i) (by omega) $$ Ho
  ihave #H2 := code_cell (i := i + 1) h $$ Ho
  unfold FnCode.u16 FnCode.byte
  rw [ds_u16_bytes, bytesQ_cons, bytesQ_cons, show fi.codeP + BitVec.ofNat 64 i + 1 =
    fi.codeP + BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
  iframe H1 H2
  simp only [bytesQ]; iempintro

/-- A constant of a live function. -/
theorem ds_const_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    objAt p (.fn fi) ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 fi.consts[i] := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, Hp, -, -, -, -, -, Hc, -⟩, -⟩
  iframe Hp
  have e := arr_elem (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hc
  iexact Hb

/-- The code pointer of a live function. -/
theorem ds_objAt_code {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, -⟩, -⟩
  iexact H32

/-- The inline-cache loans out of the globals. -/
theorem ds_globalsInv_ic : globalsInv ⊢ icLoans ∗ (icLoans -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  iframe H8
  iintro H8
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption

/-- The inline caches of a live function. -/
theorem ds_rtWorld_ics {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnIcs fi ∗ (fnIcs fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hi
  iintro Hi
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iexists os; iframe

/-- The constants of a live function are valid. -/
theorem ds_consts {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ rtWorld ∗ □ [∗list] v ∈ fi.consts, valOk v := by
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
  isplitl [Hcl Hfb Hc Hl Hd' Hj Hn Hi Hos HS He HA Hbn Hd Hsd]
  · ihave HH := Hcl $$ [Hfb Hc Hl Hd' Hj Hn Hi]
    · iframe Hi
      iexists fb, calls, loops, deopts, j, nj
      iframe; isplitr; · ipureintro; exact hfb
      iframe Hjo; iexact Hcs
    iexists os; iframe
  iexact Hcs

/-- The name field of the `k`-th inline cache of a live function. -/
theorem ds_ic_name {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icLoans -∗
      ptsN (fi.icsP + BitVec.ofNat 64 (24 * k) + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 fi.ics[k]) ∗
      (ptsN (fi.icsP + BitVec.ofNat 64 (24 * k) + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 fi.ics[k]) -∗
        rtWorld ∗ icLoans) := by
  iintro #Ho HW Ha
  unfold icLoans; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := ds_rtWorld_ics $$ Ho HW
  unfold fnIcs
  ihave ⟨Hs, Hacc⟩ := (BigSepL.bigSepL_lookup_acc (List.getElem?_eq_getElem hk)).1 $$ Hi
  unfold icSlot
  icases Hs with (Hc | Hl)
  · unfold icCell
    icases Hc with ⟨%sh, %nx, %sl, H0, H8, H16, H20, Hok⟩
    iframe H16
    iintro H16
    ihave Hi := Hacc $$ %fi.ics[k] [H0 H8 H16 H20 Hok]
    · ileft; iexists sh, nx, sl; iframe
    rw [List.set_getElem_self hk]
    ihave HW := Hcl $$ Hi
    iframe HW; iexists m; iframe Ha; ipureintro; exact hm
  · unfold icLent
    ihave %h := ghost_map_lookup $$ Ha Hl
    rw [hm] at h; cases h

/-- The name of global `i` (`NULL` if undefined). -/
theorem ds_globals_name {i : Nat} (hi : i < 4096) :
    globalsInv ⊢ ∃ a, ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 a ∗ (⌜a = 0⌝ ∨ □ gName a) ∗
      (ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 a -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have h' : i < (ns ++ rest.map fun _ => 0).length := by simp; omega
  ihave ⟨Hp, Hcl⟩ := args_elem (dq := .own 1) (p := rwPerm) _ i gNames h' $$ Hn
  iexists _; iframe Hp
  isplitl []
  · by_cases hl' : i < ns.length
    · iright; rw [List.getElem_append_left hl']
      ihave #Hg := BigSepL.bigSepL_lookup (Φ := fun _ a => gName a) (List.getElem?_eq_getElem hl') $$ Hns
      imodintro; iexact Hg
    · ileft; ipureintro; rw [List.getElem_append_right (by omega)]; simp
  iintro Hp
  ihave Hn := Hcl $$ Hp
  iexists ns, rest, vals
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv HPo
  isplit <;> imodintro <;> iassumption

/-- A `%s` argument that is `NULL` or a constant C string. -/
theorem ds_wp_sarg {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} :
    ⊢ (⌜a = 0⌝ ∨ □ gName a) -∗ (∀ ss l, ⌜SArg a ss l⌝ -∗ strsAt ss -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Ha K
  by_cases h0 : a = 0
  · iapply K $$ %([] : List StrR) %6 %(Or.inl ⟨h0, rfl, rfl⟩)
    simp only [strsAt]; iempintro
  · icases Ha with (%h | #Hg)
    · exact absurd h h0
    unfold gName; icases Hg with ⟨%pn, %s, %hpn, Hs⟩
    unfold cstrQ; icases Hs with ⟨%hz, Hb⟩
    iapply wp_cstr_len $$ Hb
    iintro %hl Hb
    iapply K $$ %([⟨a, .discard, pn, s⟩] : List StrR) %s.length %(Or.inr ⟨_, h0, rfl, rfl, hpn, hz, rfl, hl⟩)
    simp only [strsAt]; iframe Hb

theorem ds_sarg_of {pm : Perm} {a : Addr} {s : List Byte} (ha : a ≠ 0) (hpm : pm.r = true)
    (hz : 0 ∉ s) (hl : s.length < 2 ^ 47) : SArg a [⟨a, .discard, pm, s⟩] s.length :=
  Or.inr ⟨_, ha, rfl, rfl, hpm, hz, rfl, hl⟩

theorem ds_cstr_sarg {pm : Perm} {a : Addr} {s : List Byte} (ha : a ≠ 0) (hpm : pm.r = true)
    (hl : s.length < 2 ^ 47) :
    cstrQ a .discard pm s ⊢ ⌜SArg a [⟨a, .discard, pm, s⟩] s.length⌝ ∗ strsAt [⟨a, .discard, pm, s⟩] := by
  iintro Hs
  unfold cstrQ; icases Hs with ⟨%hz, Hb⟩
  isplitl []
  · ipureintro; exact ds_sarg_of ha hpm hz hl
  simp only [strsAt]; iframe Hb

theorem ds_opName_sarg {pm : Perm} (op : Nat) (hop : op < 45) (hpm : pm.r = true) :
    rtCtx pm ⊢ ⌜SArg (opPtrs.getD op 0) [⟨opPtrs.getD op 0, .discard, pm, opName op⟩] (opName op).length⌝ ∗
      strsAt [⟨opPtrs.getD op 0, .discard, pm, opName op⟩] := by
  iintro #HC
  ihave ⟨-, Hs⟩ := rtCtx_opName op hop $$ HC
  iapply ds_cstr_sarg (opPtrs_nz op hop) hpm (Nat.lt_trans (opNames_ok op hop).2 (by decide))
  iexact Hs

/-! ## `print_value` -/

/-- `print_value`'s frame below its saved registers (`sp - 24`). -/
abbrev pvR (nj : Nat) (sp : Addr) : IP := slots (sp - BitVec.ofNat 64 (8 * pvWx nj)) (pvWx nj - 3)

/-- `print_value`'s saved registers, return address, untouched resources and continuation. -/
abbrev pvT (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  iprop(bytesQ (sp - 24) (.own 1) rwPerm (qword Gr[3]!) ∗ bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[5]!) ∗
    bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[12]!) ∗ bytesQ sp dq' pm' (qword ra) ∗ globalsInv ∗ joinSt nj ∗
    retK E Φ sp ra dq' pm' Gr (fun _ => iprop(
      slots (sp - BitVec.ofNat 64 (8 * pvWx nj)) (pvWx nj) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)))

theorem pv_close {nj : Nat} {sp a b c : BitVec 64} :
    pvR nj sp ∗ bytesQ (sp - 24) (.own 1) rwPerm (qword a) ∗ bytesQ (sp - 16) (.own 1) rwPerm (qword b) ∗
      bytesQ (sp - 8) (.own 1) rwPerm (qword c) ⊢ slots (sp - BitVec.ofNat 64 (8 * pvWx nj)) (pvWx nj) := by
  iintro ⟨R, S1, S2, S3⟩
  ihave S1 := nat_slot $$ S1
  ihave S2 := nat_slot $$ S2
  ihave S3 := nat_slot $$ S3
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S2 S3]
  · iframe S2; iexact S3
  ihave S := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [S1 S]
  · iframe S1; iexact S
  iapply (nat_top (sp := sp) (b := sp - 24) 3 (by rfl) (by unfold pvWx tsWx; omega)).2
  iframe R; iexact S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406cce`: restore the saved registers and return. -/
theorem pv_ret {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406cce#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ pvR nj sp -∗ rtWorld -∗ pvT E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC R HW ⟨S1, S2, S3, Hra, HG, HJ, K⟩
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  generalize hF : f .GPR = F at *
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [h4]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e1 := hgpr
  xstep Hc with S2 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e2 := hgpr
  xstep Hc with S3 (v := Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e3 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e1, e2, e3, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
          e1, e2, e3, hk 13 (by omega), hk 14 (by omega), hk 15 (by omega)]
  ihave S := pv_close $$ [R S1 S2 S3]
  · iframe R S1 S2; iexact S3
  iapply K $$ %f %hret [-Hra] Hra
  isplitl [S]; · iexact S
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iexact HJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406cd8`: restore the saved registers and tail-call `fputc('"', out)`. -/
theorem pv_tc {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe : Addr}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406cd8#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h5 : (f .GPR)[5]! = pe) (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ pvR nj sp -∗ rtWorld -∗
      pvT E Φ Gr sp ra dq' pm' nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp R HW ⟨S1, S2, S3, Hra, HG, HJ, K⟩
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  generalize hF : f .GPR = F at *
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [h4]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc with S2 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e4 := hgpr
  xstep Hc with S3 (v := Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, e3, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e5 := hgpr
  xstep Hc
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h4]; bv_omega
  have h6' : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h5]
  have hg : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rw [hgpr]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        e1, e2, e3, e4, e5, hk 13 (by omega), hk 14 (by omega), hk 15 (by omega)]
  ihave S := pv_close $$ [R S1 S2 S3]
  · iframe R S1 S2; iexact S3
  ihave ⟨R, A⟩ := (nat_top (sp := sp) (b := sp - 128) (N := pvWx nj) 16 (by rfl) (by unfold pvWx tsWx; omega)).1 $$ S
  iapply (de_fputc (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr' h4' h6') $$
    HC Hp A HW Hra
  iintro %f' %hr ⟨A, HW⟩ Hra
  ihave S := (nat_top (sp := sp) (b := sp - 128) (N := pvWx nj) 16 (by rfl) (by unfold pvWx tsWx; omega)).2 $$ [R A]
  · iframe R; iexact A
  iapply K $$ %f' %(hr.mono hg) [-Hra] Hra
  isplitl [S]; · iexact S
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iexact HJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406c74`: restore the saved registers and tail-call `fwrite(s, 1, len, out)`. -/
theorem pv_tw {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe q : Addr} {cs : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406c74#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h3 : (f .GPR)[3]! = q) (h5 : (f .GPR)[5]! = pe)
    (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt q (.str cs) -∗ pvR nj sp -∗
      rtWorld -∗ pvT E Φ Gr sp ra dq' pm' nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW ⟨S1, S2, S3, Hra, HG, HJ, K⟩
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  ihave ⟨%dq, H0, H1, H2, Hcl⟩ := rtWorld_str $$ HW Ho
  rw [ptsN_eq_bytes 4 (q + 4#64)]
  generalize hF : f .GPR = F at *
  xstep Hc with H1 (v := BitVec.ofNat 32 cs.length)
  all_goals nat_noniris (try (simp (disch := decide) only [h3]))
  all_goals nat_noniris pside
  have e0 := hgpr
  rw [← ptsN_eq_bytes]
  ihave HW := Hcl $$ H0 H1 H2
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e0, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc with S2 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e0, e1, e2, e3, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e5 := hgpr
  xstep Hc with S3 (v := Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e0, e1, e2, e3, e4, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 24 + 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e6 := hgpr
  xstep Hc
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, e4, e5, e6, h4]; bv_omega
  have h1' : (f .GPR)[1]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, e4, e5, e6, h5]
  have h7' : (f .GPR)[7]! = q + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, e4, e5, e6, h3]
  have h6' : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, e4, e5, e6]
  have h2' : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 cs.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, e4, e5, e6]
  have hg : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rw [hgpr]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        e0, e1, e2, e3, e4, e5, e6, hk 13 (by omega), hk 14 (by omega), hk 15 (by omega)]
  ihave S := pv_close $$ [R S1 S2 S3]
  · iframe R S1 S2; iexact S3
  ihave ⟨R, A⟩ := (nat_top (sp := sp) (b := sp - 112) (N := pvWx nj) 14 (by rfl) (by unfold pvWx tsWx; omega)).1 $$ S
  iapply (de_fwrite (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr' h4' h1' h7'
    h6' h2') $$ HC Hp Ho A HW Hra
  iintro %f' %hr ⟨A, HW⟩ Hra
  ihave S := (nat_top (sp := sp) (b := sp - 112) (N := pvWx nj) 14 (by rfl) (by unfold pvWx tsWx; omega)).2 $$ [R A]
  · iframe R; iexact A
  iapply K $$ %f' %(hr.mono hg) [-Hra] Hra
  isplitl [S]; · iexact S
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iexact HJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406cc6`: if the value was a string, close the quotes; then return. -/
theorem pv_end {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe a : Addr} {k : Kind}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406cc6#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h5 : (f .GPR)[5]! = pe) (h12 : (f .GPR)[12]! = a)
    (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt a k -∗ pvR nj sp -∗
      rtWorld -∗ pvT E Φ Gr sp ra dq' pm' nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  ihave ⟨%dq, H0, Hcl⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4 a]
  generalize hF : f .GPR = F at *
  xstep Hc with H0 (v := k.code)
  all_goals nat_noniris (try (simp (disch := decide) only [h12]))
  all_goals nat_noniris (try (rw [show a + 0#64 = a by bv_omega]))
  all_goals nat_noniris pside
  have e0 := hgpr
  rw [← ptsN_eq_bytes]
  ihave HW := Hcl $$ H0
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have h4' : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e0, h4]
  have hk' : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e0, e1, hk 13 (by omega), hk 14 (by omega),
        hk 15 (by omega)]
  split at hrip
  · have h5' : (f .GPR)[5]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e0, h5]
    iapply (pv_tc hpr' hcfg hrip h4' h5' hk') $$ HC Hp R HW T
  · iapply (pv_ret hpr' hcfg hrip h4' hk') $$ HC R HW T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406cb2`: `fwrite(s, 1, len, out)`, then `pv_end`. -/
theorem pv_fw {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe a q : Addr} {k : Kind} {cs : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406cb2#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h3 : (f .GPR)[3]! = q) (h5 : (f .GPR)[5]! = pe) (h12 : (f .GPR)[12]! = a)
    (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) (hsl : 8 * pvWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt a k -∗ □ objAt q (.str cs) -∗
      pvR nj sp -∗ rtWorld -∗ pvT E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ha #Ho R HW T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 14 (by rfl)
    (by unfold pvWx tsWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  ihave ⟨%dq, H0, H1, H2, Hcl⟩ := rtWorld_str $$ HW Ho
  rw [ptsN_eq_bytes 4 (q + 4#64)]
  generalize hF : f .GPR = F at *
  xstep Hc with H1 (v := BitVec.ofNat 32 cs.length)
  all_goals nat_noniris (try (simp (disch := decide) only [h3]))
  all_goals nat_noniris pside
  have e0 := hgpr
  rw [← ptsN_eq_bytes 4 (q + 4#64)]
  ihave HW := Hcl $$ H0 H1 H2
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0, e1, e2, h4]; bv_omega
  have hs8' : F[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406cc6#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h1c : (f .GPR)[1]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, h5]
  have h7c : (f .GPR)[7]! = q + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3, h3]
  have h6c : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 cs.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e0, e1, e2, e3]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e0, e1, e2, e3]
  ihave A := (show slots (sp - 32 - BitVec.ofNat 64 (8 * 14)) 14 ⊢ slots (sp - 32 - 112) 14
    from .rfl) $$ A
  iapply (de_fwrite (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl h4c h1c
    h7c h6c h2c) $$ HC Hp Ho A HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW⟩ B
  ihave B := nat_slot $$ B
  ihave R := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 14 (by rfl)
    (by unfold pvWx tsWx; omega) hsl).2 $$ [R A B]
  · iframe R B; iexact A
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F[i]! := fun i hi => (hk3 i hi).trans (g i hi)
  iapply (pv_end hpr' hcfg3 (by rw [hrip3, hra1]) (by rw [h43]; bv_omega)
    (by rw [hk3' 5 (by decide), h5]) (by rw [hk3' 12 (by decide), h12])
    (fun i hi => by rcases hi with rfl | rfl | rfl <;> exact (hk3' _ (by decide)).trans (hk _ (by omega)))) $$
    HC Hp Ha R HW T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406c90`: a pointer; for a string, open the quotes, then `pv_fw`. -/
theorem pv_ptr {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe v q : Addr} {k : Kind} {cs : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406c90#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h3 : (f .GPR)[3]! = q) (h5 : (f .GPR)[5]! = pe) (h12 : (f .GPR)[12]! = v)
    (hk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]!) (hsl : 8 * pvWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt (v &&& ptrMask) k -∗
      □ objAt q (.str cs) -∗ pvR nj sp -∗ rtWorld -∗ pvT E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ha #Ho R HW T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  generalize hF : f .GPR = F at *
  xstep Hc
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  have h12' : (f .GPR)[12]! = v &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e0, h12]
    rfl
  generalize ha : v &&& ptrMask = a at *
  ihave ⟨%dq, H0, Hcl⟩ := rtWorld_ty $$ HW Ha
  rw [ptsN_eq_bytes 4 a]
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with H0 (v := k.code)
  all_goals nat_noniris (try (simp (disch := decide) only [h12']))
  all_goals nat_noniris (try (rw [show a + 0#64 = a by bv_omega]))
  all_goals nat_noniris pside
  have e2 := hgpr
  rw [← ptsN_eq_bytes 4 a]
  ihave HW := Hcl $$ H0
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have h4' : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e3]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, e0, h4]
  have hcs : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e2, e3]
  have k3 : (f .GPR)[3]! = q := by
    rw [hcs 3 (by omega), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, e0, h3]
  have k5 : (f .GPR)[5]! = pe := by
    rw [hcs 5 (by omega), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, e0, h5]
  have k12 : (f .GPR)[12]! = a := by rw [hcs 12 (by omega), h12']
  have kk : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hcs i (by omega), e1]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e0, hk 13 (by omega), hk 14 (by omega),
        hk 15 (by omega)]
  split at hrip
  · iapply (pv_fw hpr' hcfg hrip h4' k3 k5 k12 kk hsl) $$ HC Hp Ha Ho R HW T
  clear hcs
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 16 (by rfl)
    (by unfold pvWx tsWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  generalize hF2 : f .GPR = F2 at *
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e4, h4']; bv_omega
  have hs8' : F2[4]! - 8 = sp - 32 := by rw [h4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406cb2#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h6c : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e4, e5, k5]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F2[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e4, e5]
  ihave A := (show slots (sp - 32 - BitVec.ofNat 64 (8 * 16)) 16 ⊢ slots (sp - 32 - 128) 16
    from .rfl) $$ A
  iapply (de_fputc (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl h4c
    h6c) $$ HC Hp A HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW⟩ B
  ihave B := nat_slot $$ B
  ihave R := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 16 (by rfl)
    (by unfold pvWx tsWx; omega) hsl).2 $$ [R A B]
  · iframe R B; iexact A
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F2[i]! := fun i hi => (hk3 i hi).trans (g i hi)
  iapply (pv_fw hpr' hcfg3 (by rw [hrip3, hra1]) (by rw [h43]; bv_omega)
    (by rw [hk3' 3 (by decide), k3]) (by rw [hk3' 5 (by decide), k5]) (by rw [hk3' 12 (by decide), k12])
    (fun i hi => by rcases hi with rfl | rfl | rfl <;> exact (hk3' _ (by decide)).trans (kk _ (by omega)))
    hsl) $$ HC Hp Ha Ho R HW T

variable [SafeJIT.Holds to_string_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds print_value_spec := by
  replace hrip : f .RIP = 0x406c50#64 := hrip
  iintro #HC #HΦ #Hp #Hv Hs HW HG HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := pv_code $$ Ht
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  have hal' : sp.toNat % 16 = 8 := hal
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  ihave ⟨R, S⟩ := (nat_top (sp := sp) (b := sp - 24) 3 (by rfl) (by unfold pvWx; omega)).1 $$ Hs
  ihave ⟨S1, S⟩ := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).1 $$ S
  ihave ⟨S2, S3⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ S
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ S2
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ S3
  rw [ptsN_eq_bytes 8 (sp - 8) w3, ptsN_eq_bytes 8 (sp - 16) w2, ptsN_eq_bytes 8 (sp - 24) w1]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hsp]))
  all_goals nat_noniris pside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (first | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] | rw [show sp - 8 - 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris pside
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, e3, e4, e5, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (first | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] | rw [show sp - 8 - 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris pside
  rw [bytesOf_qword Gr[12]!, bytesOf_qword Gr[5]!, bytesOf_qword Gr[3]!]
  have e6 := hgpr
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, hsp]; bv_omega
  have k7 : (f .GPR)[7]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, e5]
  have k12 : (f .GPR)[12]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, e5]
  have k5 : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, e5]
  have kk : ∀ i, i = 3 ∨ i = 13 ∨ i = 14 ∨ i = 15 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, e5]
  clear hgpr e1 e2 e3 e4 e5 e6
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 (tsWx nj) (by rfl)
    (by unfold pvWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406c62#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have M := to_string_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold pvWx at hsl; bv_omega)
  rw [h4c, g 7 (by decide), k7] at M
  iapply M $$ HC HΦ Hv A HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%cs, #Ho, A, HW, HJ⟩ B
  ihave B := nat_slot $$ B
  ihave R := (ds_blk (sp := sp) (b := sp - 32) (N := pvWx nj) 3 (tsWx nj) (by rfl)
    (by unfold pvWx; omega) hsl).2 $$ [R A B]
  · iframe R A B
  clear hcfg hrip M
  rw [hra1] at hrip3
  generalize hq : (f3 .GPR)[0]! = q at *
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have k3 : ∀ i ∈ calleeSaved, F3[i]! = F0[i]! := fun i hi =>
    (hk3 i hi).trans (g i (by simp [calleeSaved] at hi; omega))
  have h4' : (f3 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43]; bv_omega
  have h3' : (f3 .GPR)[3]! = F3[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5' : (f3 .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k3 5 (by decide), k5]
  have h12' : (f3 .GPR)[12]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k3 12 (by decide), k12]
  have hk' : ∀ i, i = 13 ∨ i = 14 ∨ i = 15 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, k3 13 (by decide), k3 14 (by decide),
        k3 15 (by decide), kk 13 (by omega), kk 14 (by omega), kk 15 (by omega)]
  simp (disch := decide) only [vector_set!_getElem!_self, Functions.RAX, k3 12 (by decide), k12] at hrip
  split at hrip
  · rename_i hc
    have hv : Gr[6]! >>> 48 = 65532#64 := by
      revert hc; bv_decide
    ihave Hv := (show valOk Gr[6]! ⊢ iprop(⌜IsNum Gr[6]!⌝ ∨ ⌜IsSpecial Gr[6]!⌝ ∨
      ∃ k, ⌜Gr[6]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[6]! &&& ptrMask) k) from .rfl) $$ Hv
    icases Hv with (%hn | %hs | ⟨%k, -, #Ha⟩)
    · exact absurd hn (tag_not_num hv)
    · exact absurd hs (tag_not_special hv)
    iapply (pv_ptr (Gr := Gr) (ra := ra) (dq' := dq') hpr' hcfg hrip h4' (h3'.trans hq) h5' h12' hk' hsl) $$
      HC Hp Ha Ho R HW [S1 S2 S3 Hra HG HJ K]
    unfold pvT; iframe S1 S2 S3 Hra HG HJ; iexact K
  · iapply (pv_tw (Gr := Gr) (ra := ra) (dq' := dq') hpr' hcfg hrip h4' (h3'.trans hq) h5' hk') $$
      HC Hp Ho R HW [S1 S2 S3 Hra HG HJ K]
    unfold pvT; iframe S1 S2 S3 Hra HG HJ; iexact K


/-! ## `disasm_insn` -/

theorem ds_lea {n pc : Nat} (h : pc + 1 + n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + BitVec.ofNat 64 pc + 1#64)) =
      BitVec.ofNat 64 (pc + 1 + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- Normalize `disasm_insn`'s stack addresses (pushes and pops around `sp`). -/
macro "di_sp" : tactic => `(tactic| first
  | rw [show sp - 56 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = sp + 8 by bv_omega]
  | rw [show sp - 56 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = sp by bv_omega]
  | rw [show sp - 56 + 8 + 8 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega]
  | rw [show sp - 56 + 8 + 8 + 8 + 8 + 8 = sp - 16 by bv_omega]
  | rw [show sp - 56 + 8 + 8 + 8 + 8 = sp - 24 by bv_omega]
  | rw [show sp - 56 + 8 + 8 + 8 = sp - 32 by bv_omega]
  | rw [show sp - 56 + 8 + 8 = sp - 40 by bv_omega]
  | rw [show sp - 56 + 8 = sp - 48 by bv_omega]
  | rw [show sp - 48 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = sp + 8 by bv_omega]
  | rw [show sp - 48 + 8 + 8 + 8 + 8 + 8 + 8 = sp by bv_omega]
  | rw [show sp - 48 + 8 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega]
  | rw [show sp - 48 + 8 + 8 + 8 + 8 = sp - 16 by bv_omega]
  | rw [show sp - 48 + 8 + 8 + 8 = sp - 24 by bv_omega]
  | rw [show sp - 48 + 8 + 8 = sp - 32 by bv_omega]
  | rw [show sp - 48 + 8 = sp - 40 by bv_omega]
  | rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 - 8 = sp - 56 by bv_omega]
  | rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  | rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  | rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  | rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  | skip)

/-- `disasm_insn`'s frame below its saved registers and padding (`sp - 56`). -/
abbrev diR (nj : Nat) (sp : Addr) : IP := slots (sp - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj - 7)

/-- `disasm_insn`'s saved registers, padding, return address and continuation (returning `v`). -/
abbrev diT (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj v : Nat) : IP :=
  iprop(bytesQ (sp - 48) (.own 1) rwPerm (qword Gr[3]!) ∗ bytesQ (sp - 40) (.own 1) rwPerm (qword Gr[5]!) ∗
    bytesQ (sp - 32) (.own 1) rwPerm (qword Gr[12]!) ∗ bytesQ (sp - 24) (.own 1) rwPerm (qword Gr[13]!) ∗
    bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[14]!) ∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[15]!) ∗
    slots (sp - 56) 1 ∗ bytesQ sp dq' pm' (qword ra) ∗
    retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜(f' .GPR)[0]! = BitVec.ofNat 64 v⌝ ∗
      slots (sp - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)))

theorem di_close {nj : Nat} {sp a b c d e g : BitVec 64} :
    diR nj sp ∗ slots (sp - 56) 1 ∗ bytesQ (sp - 48) (.own 1) rwPerm (qword a) ∗
      bytesQ (sp - 40) (.own 1) rwPerm (qword b) ∗ bytesQ (sp - 32) (.own 1) rwPerm (qword c) ∗
      bytesQ (sp - 24) (.own 1) rwPerm (qword d) ∗ bytesQ (sp - 16) (.own 1) rwPerm (qword e) ∗
      bytesQ (sp - 8) (.own 1) rwPerm (qword g) ⊢ slots (sp - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) := by
  iintro ⟨R, S0, S1, S2, S3, S4, S5, S6⟩
  ihave S1 := nat_slot $$ S1
  ihave S2 := nat_slot $$ S2
  ihave S3 := nat_slot $$ S3
  ihave S4 := nat_slot $$ S4
  ihave S5 := nat_slot $$ S5
  ihave S6 := nat_slot $$ S6
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S5 S6]
  · iframe S5; iexact S6
  ihave S := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [S4 S]
  · iframe S4; iexact S
  ihave S := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2 $$ [S3 S]
  · iframe S3; iexact S
  ihave S := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2 $$ [S2 S]
  · iframe S2; iexact S
  ihave S := (slots_split (a := sp - 48) (b := sp - 40) 1 5 (by bv_omega)).2 $$ [S1 S]
  · iframe S1; iexact S
  ihave S := (slots_split (a := sp - 56) (b := sp - 48) 1 6 (by bv_omega)).2 $$ [S0 S]
  · iframe S0; iexact S
  iapply (nat_top (sp := sp) (b := sp - 56) 7 (by rfl) (by unfold diWx tsWx; omega)).2
  iframe R; iexact S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403bee`: return `pc + 1 + n` (`rbx = pc`, `rbp = n`) and restore the saved registers. -/
theorem di_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pc n v : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403bee#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 n)
    (hv : pc + 1 + n = v) (hvl : v < 2 ^ 32) :
    ⊢ □ rtCtx pm -∗ diR nj sp -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj v -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC R HW HG HJ ⟨S1, S2, S3, S4, S5, S6, S0, Hra, K⟩
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  generalize hF : f .GPR = F at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  have h0 : (f .GPR)[0]! = BitVec.ofNat 64 v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, h3, h5]
    rw [ds_lea (by omega), hv]
  have h4' : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, h4]
    bv_omega
  clear e1 e2 hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e3 := hgpr
  xstep Hc with S2 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e4 := hgpr
  xstep Hc with S3 (v := Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, e4, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e5 := hgpr
  xstep Hc with S4 (v := Gr[13]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, e4, e5, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e6 := hgpr
  xstep Hc with S5 (v := Gr[14]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, e4, e5, e6, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e7 := hgpr
  xstep Hc with S6 (v := Gr[15]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, e4, e5, e6, e7, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e8 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e3, e4, e5, e6, e7, e8, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4']))
  all_goals nat_noniris di_sp
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have e9 := hgpr
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e3, e4, e5, e6, e7, e8, h4']
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3, e4, e5, e6, e7, e8]
  have hr0 : (f .GPR)[0]! = BitVec.ofNat 64 v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e3, e4, e5, e6, e7, e8, h0]
  ihave S := di_close $$ [R S0 S1 S2 S3 S4 S5 S6]
  · iframe R S0 S1 S2 S3 S4 S5; iexact S6
  iapply K $$ %f %hret [-Hra] Hra
  isplitl []; · ipureintro; exact hr0
  isplitl [S]; · iexact S
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iexact HJ


set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- At `fprintf`'s entry from `disasm_insn` (return address at `sp - 64`). -/
theorem di_fprintf {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {pe sp ra1 fa : Addr} {nj : Nat}
    {fs : List Byte} {args : List (BitVec 64)} {ss : List StrR}
    (hcfg : Cfg f) (hrip : f .RIP = &fprintf#64) (h4 : (f .GPR)[4]! = sp - 64) (h7 : (f .GPR)[7]! = pe)
    (h6 : (f .GPR)[6]! = fa) (hro : RoHas fa (fs ++ [0])) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 2 R → VaF R [] fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64)
    (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ strsAt ss -∗
      slots (sp - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj - 7 - 1 - 196) -∗
      slots (sp - 64 - BitVec.ofNat 64 (8 * 196)) 196 -∗ rtWorld -∗
      bytesQ (sp - 64) (.own 1) rwPerm (qword ra1) -∗
      (∀ f3, ⌜XRet (f .GPR) (sp - 64) ra1 f3⌝ -∗ diR nj sp -∗ rtWorld -∗
        WP (AExpr.run f3) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp Hss R A HW B K
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  ihave A := (show slots (sp - 64 - BitVec.ofNat 64 (8 * 196)) 196 ⊢ slots (sp - 64 - 1568) 196
    from .rfl) $$ A
  iapply (de_fprintf (E := E) (Φ := Φ) (ra := ra1) hcfg hrip h4 (by unfold diWx at hsl; bv_omega)
    (by unfold diWx at hsl; bv_omega) h7 h6 hro h0 hfs hva hV) $$ HC Hp Hss A HW B
  iintro %f3 %hr ⟨A, HW⟩ B
  ihave B := nat_slot $$ B
  ihave R := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
    (by unfold diWx; omega) hsl).2 $$ [R A B]
  · iframe R B; iexact A
  iapply K $$ %f3 %hr R HW

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403c60`: `JMP_IF`-style one-byte operand (op 36): `fprintf(out, "%d", code[pc + 1])`. -/
theorem di_c36 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe p : Addr} {fi : FnInfo} {pc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403c60#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h0 : (f .GPR)[0]! = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = pe) (hop : fi.fc.byte pc = 36) (hd : 0 ≤ fi.fc.depthAt pc)
    (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗ diR nj sp -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj (pc + opSize (fi.fc.byte pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW HG HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  ihave %⟨hwf, -⟩ := objAt_fn $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hsz := (wf_at hwf hdk).2.1
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  rw [hop] at hsz
  have hsz' : opSize 36 = 2 := by decide
  rw [hsz'] at hsz
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb1 := cell_ptsN1 $$ Hb1
  rw [ptsN_eq_bytes 1]
  generalize hF : f .GPR = F at *
  xstep Hc with Hb1 (v := fi.fc.code.getD (pc + 1) 0)
  all_goals nat_noniris (try (simp only [h0, BitVec.add_zero]))
  all_goals nat_noniris (try pside)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
    (by unfold diWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 64) w0]
  have hs8 : (f .GPR)[4]! - 8 = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, h4]; bv_omega
  have hs8' : F[4]! - 8 = sp - 64 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403c77#64 := ⟨_, rfl⟩
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h7c : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h13]
  have h6c : (f .GPR)[6]! = 0x412361#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (fi.fc.code.getD (pc + 1) 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : F1[3]! = BitVec.ofNat 64 pc := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, h3]
  have k5 : F1[5]! = 1#64 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  iapply (di_fprintf (E := E) (Φ := Φ) (fs := fD) (ss := []) hcfg hrip h4c h7c h6c fD_ro (by decide)
    (by decide) (fun R hR => fD_va ((ds_va2 hR).1.trans h2c)) (fD_fmt _ _) hal hsl) $$ HC Hp [] R A HW B
  · simp only [strsAt]; iempintro
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
  rw [hra1] at hrip3
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc
  iapply (di_tail (pc := pc) (n := 1) hpr' hcfg hrip (by simp only [hgpr, h43]; bv_omega)
    (by simp only [hgpr, hk3 3 (by decide), g 3 (by decide), k3])
    (by simp only [hgpr, hk3 5 (by decide), g 5 (by decide), k5])
    (by rw [hop, hsz']) (by rw [hop, hsz']; omega)) $$ HC R HW HG HJ T


theorem ds_ab_addr64 {k : Nat} (hk : k < 45) :
    BitVec.ofNat 64 k <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * k) := by
  have key : ∀ x : BitVec 64, x <<< 2#2 + 4272544#64 = 4272544#64 + x * 4#64 := by intro x; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ds_argb_lt (op : Nat) : opArgBytes op < 3 := by
  unfold opArgBytes; split <;> (try split) <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403c08`: other ops: `fprintf(out, "%d", u16(pc + 1))` if the operand has two bytes. -/
theorem di_def {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe p : Addr} {fi : FnInfo} {pc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403c08#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h0 : (f .GPR)[0]! = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = pe) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.byte pc))
    (hd : 0 ≤ fi.fc.depthAt pc) (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗ diR nj sp -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj (pc + opSize (fi.fc.byte pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW HG HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave %⟨hwf, -⟩ := objAt_fn $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hop := (wf_at hwf hdk).1
  have hsz := (wf_at hwf hdk).2.1
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  generalize hop' : fi.fc.byte pc = op at *
  replace hop : op < 45 := hop
  ihave #Tb := vb_ab (pm := pm) hop $$ HC
  have ea : (f .GPR)[15]! <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * op) := by
    rw [h15]; exact ds_ab_addr64 hop
  generalize hF : f .GPR = F at *
  xstep Hc with Tb (v := BitVec.ofNat 32 (opArgBytes op))
  all_goals nat_noniris (try rw [ea])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [bytesOf])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 4) (off := 0) (by simp [bytesOf])))
  all_goals nat_noniris (try (exact hdat.load4 hfit))
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have hn3 := ds_argb_lt op
  have h5n : BitVec.setWidth 64 (BitVec.ofNat 32 (opArgBytes op)) = BitVec.ofNat 64 (opArgBytes op) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  split at hrip
  · iapply (di_tail (pc := pc) (n := opArgBytes op) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, h5n])
      (by unfold opSize; omega) (by unfold opSize at hsz ⊢; omega)) $$ HC R HW HG HJ T
  · rename_i hc
    rw [gpr32, e1] at hc
    simp (disch := decide) only [vector_set!_getElem!_self] at hc
    have hn2 : opArgBytes op = 2 := by
      generalize opArgBytes op = n at hc hn3
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> revert hc <;> decide
    rw [hn2] at h5n
    ihave #Hu := ds_code_u16 (i := pc + 1) (by unfold opSize at hsz; omega) $$ Ho
    xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
    all_goals nat_noniris (try (simp only [h0, BitVec.add_zero]))
    all_goals nat_noniris (try pside)
    have e3 := hgpr
    xstep Hc
    have e4 := hgpr
    xstep Hc
    have e5 := hgpr
    xstep Hc
    have e6 := hgpr
    ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
      (by unfold diWx; omega) hsl).1 $$ R
    ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
    rw [ptsN_eq_bytes 8 (sp - 64) w0]
    have hs8 : (f .GPR)[4]! - 8 = sp - 64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e3, e4, e5, h4]; bv_omega
    have hs8' : F[4]! - 8 = sp - 64 := by rw [h4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403c27#64 := ⟨_, rfl⟩
    generalize hF1 : f .GPR = F1 at *
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals nat_noniris (try (rw [hs8]))
    all_goals nat_noniris (try (rw [hs8']))
    all_goals nat_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
    have h7c : (f .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e3, e4, e5, e6, h13]
    have h6c : (f .GPR)[6]! = 0x412361#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e3, e4, e5, e6]
    have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 16 (fi.fc.u16 (pc + 1))) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e3, e4, e5, e6]
    have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
      intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have k3 : F1[3]! = BitVec.ofNat 64 pc := by
      rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e3, e4, e5, h3]
    have k5 : F1[5]! = BitVec.ofNat 64 2 := by
      rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e3, e4, e5,
        hn2, h5n]
    iapply (di_fprintf (E := E) (Φ := Φ) (fs := fD) (ss := []) hcfg hrip h4c h7c h6c fD_ro (by decide)
      (by decide) (fun R hR => fD_va ((ds_va2 hR).1.trans h2c)) (fD_fmt _ _) hal hsl) $$ HC Hp [] R A HW B
    · simp only [strsAt]; iempintro
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
    rw [hra1] at hrip3
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc
    iapply (di_tail (pc := pc) (n := 2) hpr' hcfg hrip (by simp only [hgpr, h43]; bv_omega)
      (by simp only [hgpr, hk3 3 (by decide), g 3 (by decide), k3])
      (by simp only [hgpr, hk3 5 (by decide), g 5 (by decide), k5])
      (by unfold opSize; omega) (by unfold opSize at hsz ⊢; omega)) $$ HC R HW HG HJ T

theorem ds_gn_addr {i : Nat} (hi : i < 4096) :
    BitVec.setWidth 64 (BitVec.ofNat 16 i) <<< 3#2 + 4334368#64 = gNames + BitVec.ofNat 64 (8 * i) := by
  have key : ∀ x : BitVec 16, BitVec.setWidth 64 x <<< 3#2 + 4334368#64 =
      4334368#64 + BitVec.setWidth 64 x * 8#64 := by intro x; bv_decide
  rw [key]
  show _ = 4334368#64 + _
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403b89`: `GET_GLOBAL`/`SET_GLOBAL`: `fprintf(out, "%-6d ; %s", i, vm_global_names[i])`. -/
theorem di_glob {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe p : Addr} {fi : FnInfo} {pc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403b89#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h0 : (f .GPR)[0]! = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = pe) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.byte pc))
    (hop : fi.fc.byte pc = 6 ∨ fi.fc.byte pc = 7)
    (hd : 0 ≤ fi.fc.depthAt pc) (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗ diR nj sp -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj (pc + opSize (fi.fc.byte pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW HG HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave %⟨hwf, -⟩ := objAt_fn $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hsz := (wf_at hwf hdk).2.1
  have hgl := (wf_at hwf hdk).2.2.2.2.2.2.2.2.1 hop
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  have hsz2 : opSize (fi.fc.byte pc) = 3 := by rcases hop with h | h <;> rw [h] <;> decide
  rw [hsz2] at hsz
  generalize hu : fi.fc.u16 (pc + 1) = u at *
  ihave #Hu := ds_code_u16 (i := pc + 1) (by omega) $$ Ho
  rw [hu]
  generalize hF : f .GPR = F at *
  xstep Hc with Hu (v := BitVec.ofNat 16 u)
  all_goals nat_noniris (try (simp only [h0, BitVec.add_zero]))
  all_goals nat_noniris (try pside)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  ihave ⟨%a, Hn, Ha, Hcl⟩ := ds_globals_name hgl $$ HG
  rw [ptsN_eq_bytes 8 (gNames + BitVec.ofNat 64 (8 * u)) a, bytesOf_qword a]
  xstep Hc with Hn (v := a)
  all_goals nat_noniris (try rw [ds_gn_addr hgl])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  have e4 := hgpr
  ihave HG := Hcl $$ Hn
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  iapply ds_wp_sarg $$ Ha
  iintro %ss %l %hsa Hss
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
    (by unfold diWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 64) w0]
  have hs8 : (f .GPR)[4]! - 8 = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, e5, h4]; bv_omega
  have hs8' : F[4]! - 8 = sp - 64 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403ba6#64 := ⟨_, rfl⟩
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h7c : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, h13]
  have h6c : (f .GPR)[6]! = 0x412167#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 16 u) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6]
  have h1c : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : F1[3]! = BitVec.ofNat 64 pc := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h3]
  have k15 : F1[15]! = BitVec.ofNat 64 (fi.fc.byte pc) := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h15]
  iapply (di_fprintf (E := E) (Φ := Φ) (fs := fG) (ss := ss) hcfg hrip h4c h7c h6c fG_ro (by decide)
    (by decide) (fun R hR => fG_va ((ds_va2 hR).1.trans h2c) ((ds_va2 hR).2.1.trans h1c))
    (fG_fmt _ _ _ ss l hsa) hal hsl) $$ HC Hp Hss R A HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
  rw [hra1] at hrip3
  generalize hop' : fi.fc.byte pc = op at *
  have hop45 : op < 45 := by omega
  ihave #Tb := vb_ab (pm := pm) hop45 $$ HC
  have ea : (f3 .GPR)[15]! <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * op) := by
    rw [hk3 15 (by decide), g 15 (by decide), k15]; exact ds_ab_addr64 hop45
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc with Tb (v := BitVec.ofNat 32 (opArgBytes op))
  all_goals nat_noniris (try rw [ea])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [bytesOf])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 4) (off := 0) (by simp [bytesOf])))
  all_goals nat_noniris (try (exact hdat.load4 hfit))
  have e7 := hgpr
  xstep Hc
  have hn2 : opArgBytes op = 2 := by rcases hop with rfl | rfl <;> decide
  have h5n : BitVec.setWidth 64 (BitVec.ofNat 32 (opArgBytes op)) = BitVec.ofNat 64 (opArgBytes op) := by
    rw [hn2]; decide
  iapply (di_tail (pc := pc) (n := opArgBytes op) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, h43]; bv_omega)
    (by simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, hk3 3 (by decide), g 3 (by decide), k3])
    (by simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_self, h5n])
    (by unfold opSize; omega) (by unfold opSize; omega)) $$ HC R HW HG HJ T

theorem ds_pn_addr {n : Nat} (hn : n < 4096) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 3#2 + 4399936#64 = propNamesA + BitVec.ofNat 64 (8 * n) := by
  have key : ∀ x : BitVec 32, BitVec.setWidth 64 x <<< 3#2 + 4399936#64 =
      4399936#64 + BitVec.setWidth 64 x * 8#64 := by intro x; bv_decide
  rw [key]
  show _ = 4399936#64 + _
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ds_ic_addr {u : Nat} (q : Addr) (hu : u < 2 ^ 16) :
    q + (BitVec.setWidth 64 (BitVec.ofNat 16 u) + BitVec.setWidth 64 (BitVec.ofNat 16 u) <<< 1#2) <<< 3#2 + 16#64 =
      q + BitVec.ofNat 64 (24 * u) + 16#64 := by
  have h24 : BitVec.ofNat 64 (24 * u) = BitVec.setWidth 64 (BitVec.ofNat 16 u) * 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := u) (by omega), Nat.mod_eq_of_lt (a := u) (by omega)]
    omega
  rw [h24]
  generalize BitVec.ofNat 16 u = x
  bv_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403bba`: `GET_PROP`/`SET_PROP`: `fprintf(out, "%-6d ; .%s", k, vm_prop_names[ics[k].name])`. -/
theorem di_prop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe p : Addr} {fi : FnInfo} {pc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403bba#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h0 : (f .GPR)[0]! = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc)
    (h5 : (f .GPR)[5]! = p)
    (h13 : (f .GPR)[13]! = pe) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.byte pc))
    (hop : fi.fc.byte pc = 43 ∨ fi.fc.byte pc = 44)
    (hd : 0 ≤ fi.fc.depthAt pc) (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗ diR nj sp -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj (pc + opSize (fi.fc.byte pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hp #Ho R HW HG HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave %⟨hwf, -⟩ := objAt_fn $$ Ho
  ihave ⟨%⟨hics, hical, hicr⟩, #H120, #Hpn⟩ := objAt_ics $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hsz := (wf_at hwf hdk).2.1
  have hk := hicr pc hd hop
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  have hsz2 : opSize (fi.fc.byte pc) = 3 := by rcases hop with h | h <;> rw [h] <;> decide
  rw [hsz2] at hsz
  generalize hu : fi.fc.u16 (pc + 1) = u at *
  ihave #Hu := ds_code_u16 (i := pc + 1) (by omega) $$ Ho
  rw [hu]
  generalize hF : f .GPR = F at *
  xstep Hc with Hu (v := BitVec.ofNat 16 u)
  all_goals nat_noniris (try (simp only [h0, BitVec.add_zero]))
  all_goals nat_noniris (try pside)
  have e1 := hgpr
  rw [ptsN_eq_bytes 8 (p + 120#64) fi.icsP, bytesOf_qword fi.icsP]
  xstep Hc with H120 (v := fi.icsP)
  all_goals nat_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, h5]))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc
  have e7 := hgpr
  ihave ⟨HL, HGc⟩ := ds_globalsInv_ic $$ HG
  ihave ⟨Hn, Hncl⟩ := ds_ic_name hk $$ Ho HW HL
  rw [ptsN_eq_bytes 4]
  xstep Hc with Hn (v := BitVec.ofNat 32 fi.ics[u])
  all_goals nat_noniris (try rw [ds_ic_addr _ (by omega)])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [bytesOf])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])))
  all_goals nat_noniris (try (exact hdat.load4 hfit))
  have e8 := hgpr
  ihave ⟨HW, HL⟩ := Hncl $$ Hn
  ihave HG := HGc $$ HL
  ihave Hq := BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk) $$ Hpn
  unfold propName
  icases Hq with ⟨%a, %hn, Hq, #Hg⟩
  rw [ptsN_eq_bytes 8 _ a, bytesOf_qword a]
  xstep Hc with Hq (v := a)
  all_goals nat_noniris (try rw [ds_pn_addr hn])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  have e9 := hgpr
  xstep Hc
  have e10 := hgpr
  iapply ds_wp_sarg (a := a)
  · iright; iexact Hg
  iintro %ss %l %hsa Hss
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
    (by unfold diWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 64) w0]
  have hs8 : (f .GPR)[4]! - 8 = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, e5, e6, e7, e8, e9, h4]
    bv_omega
  have hs8' : F[4]! - 8 = sp - 64 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403be6#64 := ⟨_, rfl⟩
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h7c : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, h13]
  have h6c : (f .GPR)[6]! = 0x412171#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 16 u) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have h1c : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : F1[3]! = BitVec.ofNat 64 pc := by
    rw [e10]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, h3]
  have k15 : F1[15]! = BitVec.ofNat 64 (fi.fc.byte pc) := by
    rw [e10]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, h15]
  iapply (di_fprintf (E := E) (Φ := Φ) (fs := fP) (ss := ss) hcfg hrip h4c h7c h6c fP_ro (by decide)
    (by decide) (fun R hR => fP_va ((ds_va2 hR).1.trans h2c) ((ds_va2 hR).2.1.trans h1c))
    (fP_fmt _ _ _ ss l hsa) hal hsl) $$ HC Hp Hss R A HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
  rw [hra1] at hrip3
  generalize hop' : fi.fc.byte pc = op at *
  have hop45 : op < 45 := by omega
  ihave #Tb := vb_ab (pm := pm) hop45 $$ HC
  have ea : (f3 .GPR)[15]! <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * op) := by
    rw [hk3 15 (by decide), g 15 (by decide), k15]; exact ds_ab_addr64 hop45
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc with Tb (v := BitVec.ofNat 32 (opArgBytes op))
  all_goals nat_noniris (try rw [ea])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [bytesOf])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 4) (off := 0) (by simp [bytesOf])))
  all_goals nat_noniris (try (exact hdat.load4 hfit))
  have hn2 : opArgBytes op = 2 := by rcases hop with rfl | rfl <;> decide
  have h5n : BitVec.setWidth 64 (BitVec.ofNat 32 (opArgBytes op)) = BitVec.ofNat 64 (opArgBytes op) := by
    rw [hn2]; decide
  iapply (di_tail (pc := pc) (n := opArgBytes op) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h43]; bv_omega)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3 3 (by decide), g 3 (by decide), k3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, h5n])
    (by unfold opSize; omega) (by unfold opSize; omega)) $$ HC R HW HG HJ T

theorem ds_k_addr {u : Nat} (q : Addr) (hu : u < 2 ^ 16) :
    q + BitVec.setWidth 64 (BitVec.ofNat 16 u) <<< 3#2 = q + BitVec.ofNat 64 (8 * u) := by
  have h8 : BitVec.ofNat 64 (8 * u) = BitVec.setWidth 64 (BitVec.ofNat 16 u) * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := u) (by omega), Nat.mod_eq_of_lt (a := u) (by omega)]
    omega
  rw [h8]
  generalize BitVec.ofNat 16 u = x
  bv_decide

variable [SafeJIT.Holds print_value_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x403c30`: `CONST`: `fprintf(out, "#%-5d ; ", k); print_value(out, fn->consts[k])`. -/
theorem di_const {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {pe p : Addr} {fi : FnInfo} {pc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403c30#64) (h4 : (f .GPR)[4]! = sp - 56)
    (h0 : (f .GPR)[0]! = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 pc)
    (h5 : (f .GPR)[5]! = p) (h13 : (f .GPR)[13]! = pe) (hop : fi.fc.byte pc = 0)
    (hd : 0 ≤ fi.fc.depthAt pc) (hal : sp.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗ diR nj sp -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗ diT E Φ Gr sp ra dq' pm' nj (pc + opSize (fi.fc.byte pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hp #Ho R HW HG HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := di_code $$ Ht
  ihave %⟨hwf, -, hnc, -⟩ := objAt_fn $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hsz := (wf_at hwf hdk).2.1
  have hcs := (wf_at hwf hdk).2.2.2.2.2.2.1 hop
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  have htw : 230 ≤ tsWx nj := by unfold tsWx; omega
  have hsz2 : opSize (fi.fc.byte pc) = 3 := by rw [hop]; decide
  rw [hsz2] at hsz
  rw [hsz2]
  generalize hu : fi.fc.u16 (pc + 1) = u at *
  have hk : u < fi.consts.length := by omega
  have hu16 : u < 2 ^ 16 := by
    rw [← hu]; unfold FnCode.u16 FnCode.byte
    have := (fi.fc.code.getD (pc + 1) 0).isLt; have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  ihave #Hu := ds_code_u16 (i := pc + 1) (by omega) $$ Ho
  rw [hu]
  generalize hF : f .GPR = F at *
  xstep Hc with Hu (v := BitVec.ofNat 16 u)
  all_goals nat_noniris (try (simp only [h0, BitVec.add_zero]))
  all_goals nat_noniris (try pside)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 196 (by rfl)
    (by unfold diWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 64) w0]
  have hs8 : (f .GPR)[4]! - 8 = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, h4]; bv_omega
  have hs8' : F[4]! - 8 = sp - 64 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403c45#64 := ⟨_, rfl⟩
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h7c : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5, h13]
  have h6c : (f .GPR)[6]! = 0x41215e#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 16 u) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, e5]
  have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : F1[3]! = BitVec.ofNat 64 pc := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, h3]
  have k5 : F1[5]! = p := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, h5]
  have k12 : F1[12]! = BitVec.setWidth 64 (BitVec.ofNat 16 u) := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4]
  have k13 : F1[13]! = pe := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e1, e2, e3, e4, h13]
  iapply (di_fprintf (E := E) (Φ := Φ) (fs := fK) (ss := []) hcfg hrip h4c h7c h6c fK_ro (by decide)
    (by decide) (fun R hR => fK_va ((ds_va2 hR).1.trans h2c)) (fK_fmt _ _) hal hsl) $$ HC Hp [] R A HW B
  · simp only [strsAt]; iempintro
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
  rw [hra1] at hrip3
  have h53 : (f3 .GPR)[5]! = p := by rw [hk3 5 (by decide), g 5 (by decide), k5]
  have h123 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 16 u) := by
    rw [hk3 12 (by decide), g 12 (by decide), k12]
  have h133 : (f3 .GPR)[13]! = pe := by rw [hk3 13 (by decide), g 13 (by decide), k13]
  have h33 : (f3 .GPR)[3]! = BitVec.ofNat 64 pc := by rw [hk3 3 (by decide), g 3 (by decide), k3]
  clear hcfg hrip
  ihave ⟨#Hcp, #Hk⟩ := ds_const_cell hk $$ Ho
  ihave ⟨HW, #Hcs⟩ := ds_consts $$ Ho HW
  ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hk) $$ Hcs
  generalize hF3 : f3 .GPR = F3 at *
  rw [ptsN_eq_bytes 8 (p + 48#64) fi.constsP, bytesOf_qword fi.constsP]
  xstep Hc with Hcp (v := fi.constsP)
  all_goals nat_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, h53]))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  have e6 := hgpr
  xstep Hc
  have e7 := hgpr
  xstep Hc
  have e8 := hgpr
  rw [ptsN_eq_bytes 8 _ fi.consts[u], bytesOf_qword fi.consts[u]]
  xstep Hc with Hk (v := fi.consts[u])
  all_goals nat_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h123, e6, e7]))
  all_goals nat_noniris (try rw [ds_k_addr _ hu16])
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  have e9 := hgpr
  ihave ⟨R, A, B⟩ := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 (pvWx nj) (by rfl)
    (by unfold diWx pvWx; omega) hsl).1 $$ R
  ihave ⟨⟨%w1, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 64) w1]
  have hs8 : (f3 .GPR)[4]! - 8 = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e6, e7, e8, h43]; bv_omega
  have hs8' : F3[4]! - 8 = sp - 64 := by rw [h43]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403c5a#64 := ⟨_, rfl⟩
  generalize hF4 : f3 .GPR = F4 at *
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4d : (f3 .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h7d : (f3 .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e6, e7, e8, e9, h133]
  have h6d : (f3 .GPR)[6]! = fi.consts[u] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e6, e7, e8, e9]
  have g2 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F4[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have q3 : F4[3]! = BitVec.ofNat 64 pc := by
    rw [e9]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e6, e7, e8, h33]
  have q5 : F4[5]! = BitVec.ofNat 64 2 := by
    rw [e9]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e6, e7, e8]
    try rfl
  have M := print_value_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4d]; bv_omega) (by rw [h4d]; unfold diWx pvWx at *; bv_omega)
  rw [h4d, h7d, h6d] at M
  iapply M $$ HC HΦ Hp Hv A HW HG HJ B
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨A, HW, HG, HJ⟩ B
  ihave B := nat_slot $$ B
  ihave R := (ds_blk (sp := sp) (b := sp - 64) (N := diWx nj) 7 (pvWx nj) (by rfl)
    (by unfold diWx pvWx; omega) hsl).2 $$ [R A B]
  · iframe R B; iexact A
  clear hcfg hrip M
  rw [hra2] at hrip5
  generalize hF5 : f5 .GPR = F5 at *
  xstep Hc
  iapply (di_tail (pc := pc) (n := 2) hpr' hcfg hrip (by simp only [hgpr, h45]; bv_omega)
    (by simp only [hgpr, hk5 3 (by decide), g2 3 (by decide), q3])
    (by simp only [hgpr, hk5 5 (by decide), g2 5 (by decide), q5])
    (by omega) (by omega)) $$ HC R HW HG HJ T

end heap

end SafeJIT.X86.Sep
