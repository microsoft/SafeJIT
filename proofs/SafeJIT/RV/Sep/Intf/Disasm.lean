import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToStrArr
import SafeJIT.RV.Sep.Intf.Globals
import SafeJIT.RV.Sep.Intf.Vfprintf

/-! The interface of the debugging output: `rv_disasm` (`SafeJIT.Sep.RvDisasm`), and
`print_value`, `disasm_insn` and `disasm_function` (`SafeJIT.Sep.Disasm`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `op_names` -/

/-- `op_names`: pointers to the opcode names in `.rodata`. -/
def opPtrs : List (BitVec 64) :=
  [0x40018560, 0x40018568, 0x40018570, 0x40018578, 0x40018580, 0x40018590, 0x400185a0, 0x400185b0,
   0x400185c0, 0x400185c8, 0x400185d0, 0x400185d8, 0x400185e0, 0x400185e8, 0x400185f0, 0x400185f8,
   0x40018600, 0x40018608, 0x40018610, 0x40018618, 0x40018620, 0x40018628, 0x40018630, 0x40018638,
   0x40018640, 0x40018648, 0x40018650, 0x40018658, 0x40018660, 0x40018668, 0x40018670, 0x40018678,
   0x40018680, 0x40018688, 0x40018690, 0x400186a0, 0x400186b0, 0x400186b8, 0x400186c0, 0x400186d0,
   0x400186e0, 0x400186f0, 0x40018700, 0x40018710, 0x40018720]
/-- The offset of opcode `i`'s name in `.rodata`. -/
def opOff (i : Nat) : Nat := (opPtrs.getD i 0 - &_etext#64).toNat
/-- Opcode `i`'s name. -/
def opName (i : Nat) : List Byte := (postText.drop (opOff i)).takeWhile (· ≠ 0)
omit G HG in
theorem opPtrs_bytes : dataBytes.take 360 = wordsBytes opPtrs := by decide +kernel
omit G HG in
theorem opNames_ok : ∀ i < 45, opOff i ≤ postTextLen ∧
    &_etext#64 + BitVec.ofNat 64 (opOff i) = opPtrs.getD i 0 ∧
    (postText.drop (opOff i)).take ((opName i).length + 1) = opName i ++ [0] ∧
    (opName i).length < 16 := by decide +kernel
omit G HG in
theorem nz_takeWhile : ∀ l : List Byte, 0 ∉ l.takeWhile (· ≠ 0)
  | [] => by simp
  | b :: l => by
    by_cases hb : b = 0
    · simp [hb]
    · have := nz_takeWhile l
      rw [List.takeWhile_cons_of_pos (by simpa using hb)]
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb h.symm, this⟩
omit G HG in
theorem opName_nz (i : Nat) : 0 ∉ opName i := nz_takeWhile _
omit G HG in
theorem opPtrs_length : opPtrs.length = 45 := rfl
/-- `op_names[i]` (`i < 45`) points to the C string `opName i` in `.rodata`. -/
theorem rtCtx_opName {pm : Perm} (i : Nat) (hi : i < 45) :
    rtCtx pm ⊢ ptsN (&op_names#64 + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 (opPtrs.getD i 0) ∗
      cstrQ (opPtrs.getD i 0) .discard pm (opName i) := by
  iintro #HC
  obtain ⟨h1, h2, h3, -⟩ := opNames_ok i hi
  have hl : i < opPtrs.length := by rw [opPtrs_length]; exact hi
  isplitl []
  · ihave #Hd := rtCtx_dbg $$ HC
    unfold dbgRo; rw [opPtrs_bytes]
    ihave ⟨Hw, -⟩ := args_elem opPtrs i &op_names#64 hl $$ Hd
    rw [show opPtrs.getD i 0 = opPtrs[i] by simp [hl]]; iexact Hw
  · unfold rtCtx
    icases HC with ⟨-, -, -, -, -, #Hr⟩
    ihave Hs := roImg_str (opOff i) (opName i) h3 h1 $$ Hr
    rw [h2]
    unfold cstrQ; isplitl []; · ipureintro; exact opName_nz i
    iexact Hs

/-! ## `rv_disasm` -/

/-- `rv_disasm`'s stack: its 12-word frame, a 2-word buffer and `fprintf`'s or `snprintf`'s. -/
def rvW : Nat := 180

section rv
variable (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP)
/-- The continuation of `rv_disasm(o, w, addr)`: the stream `o` is given back. -/
abbrev rvK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * rvW)) rvW -∗ osIs os' -∗
    (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end rv

section rvs
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}

/-- `rv_disasm(o, w, addr)` (`src/rvdisasm.c`) prints any instruction word `w` to the output
stream `o`. -/
spec_theorem rv_disasm_spec (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * rvW ≤ (x 2).toNat) (pm : Perm) (hpm : pm.r = true) (hfp : x 10 ≠ 0)
    (hout : OutFd os fd) :
    ⊢ □ rtCtx pm -∗ slots (x 2 - BitVec.ofNat 64 (8 * rvW)) rvW -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bnAt eBn -∗ anyBytes eDig 780 -∗ rvK x f os Φ -∗ WP (AExpr.run ⟨&rv_disasm#64, x, f⟩) {{ Φ }}

end rvs

/-! ## `print_value`, `disasm_insn` and `disasm_function` -/

/-- `print_value`'s stack at join depth `nj`: `to_string`'s and its own frame. -/
def pvW (nj : Nat) : Nat := tsW nj + 8
/-- `disasm_insn`'s stack at join depth `nj`. -/
def diW (nj : Nat) : Nat := tsW nj + 16
/-- `disasm_function`'s stack at join depth `nj`. -/
def dfW (nj : Nat) : Nat := tsW nj + 24

section dbg
variable (x f : Nat → BitVec 64) (nj W : Nat) (Φ : Byte → IP)
/-- The continuation of the debugging printers (with `W` stack words): the world, the globals
and `to_string`'s state come back. -/
abbrev dbgK (R : (Nat → BitVec 64) → Prop) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ R x'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end dbg

section dbgs
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}

/-- `print_value(out, v)` (`src/runtime.c`) prints the valid value `v` to `out = stderr`. -/
spec_theorem print_value_spec (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * pvW nj ≤ (x 2).toNat) (hpm : pm.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * pvW nj)) (pvW nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      dbgK x f nj (pvW nj) Φ (fun _ => True) -∗ WP (AExpr.run ⟨&print_value#64, x, f⟩) {{ Φ }}

/-- `disasm_insn(out, fn, pc)` (`src/compiler.c`) prints the instruction of the live function `p`
at the instruction start `pc` to `out = stderr`, and returns the next `pc`. -/
spec_theorem disasm_insn_spec {p : Addr} {fi : FnInfo} {pc : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * diW nj ≤ (x 2).toNat)
    (hpm : pm.r = true) (hp : x 11 = p) (hpc : x 12 = BitVec.ofNat 64 pc)
    (hd : 0 ≤ fi.fc.depthAt pc) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * diW nj)) (diW nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      dbgK x f nj (diW nj) Φ (fun x' => x' 10 = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc))) -∗
      WP (AExpr.run ⟨&disasm_insn#64, x, f⟩) {{ Φ }}

/-- `disasm_function(out, fn)` (`src/compiler.c`) prints the bytecode of the live function `p` to
`out = stderr`. -/
spec_theorem disasm_function_spec {p : Addr} {fi : FnInfo} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * dfW nj ≤ (x 2).toNat) (hpm : pm.r = true)
    (hp : x 11 = p) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * dfW nj)) (dfW nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      dbgK x f nj (dfW nj) Φ (fun _ => True) -∗ WP (AExpr.run ⟨&disasm_function#64, x, f⟩) {{ Φ }}

end dbgs

end SafeJIT.Sep
