import SafeJIT.Holds
import SafeJIT.Jit.Intf.Inv

/-!
# The code of the virtual operand stack

The words that `load_local`, `load_const`, `materialize` and the stub's materialization of the
snapshot (`stubN`) append to the code buffer.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep

/-- The words of `boxInt r`. -/
def boxWr (r : Nat) : List W :=
  [(Instr.slli (rg r) (rg r) (BitVec.ofInt 6 32)).encode, (Instr.srli (rg r) (rg r) (BitVec.ofInt 6 32)).encode,
    (Instr.or (rg r) (rg r) (rg S2)).encode]
theorem exec_boxInt {r : Nat} (h : r < 32) (i : JIn) (s : JS) :
    exec (boxInt r) i s = ((), { s with buf := s.buf ++ boxWr r }) := by
  simp [boxInt, exec_bind, boxWr,
    SLLI_eq h h (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    SRLI_eq h h (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    OR_eq h h (show S2 < 32 by decide)]

theorem preg_lt (k : Nat) : preg k < 32 := by
  unfold preg pool NPOOL
  have : k % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize k % 8 = j at this
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [A4, A5, A6, A7, T2, T3, T4, T5] <;> omega

theorem stackOff_exec (k : Int) (i : JIn) (s : JS) :
    exec (stackOff k) i s = (((i.fc.nlocals : Int) + k) * 8, s) := rfl

/-- `addi rd, a, 0`. -/
abbrev wMV (rd a : Nat) : W := (Instr.addi (rg rd) (rg a) (BitVec.ofInt 12 0)).encode

/-- The words of `loadLocal rd l`. -/
def lLocW (rd : Nat) (l : Int) : List W :=
  if l < NLREG then [wMV rd (locReg l.toNat)] else ldxCode rd S1 (localOff l)
/-- The words of `loadConst rd v`. -/
def lConstW (rd : Nat) (v : BitVec 64) : List W :=
  if v >>> 48 = 0xFFF9#64 then liCode rd (v.setWidth 32).toInt ++ boxWr rd else liCode rd v.toInt

/-- A small local index (as `loadLocal` gets them). -/
abbrev SmallL (l : Int) : Prop := l.natAbs < 2 ^ 40

theorem exec_loadLocal {rd : Nat} (h : rd < 32) {l : Int} (hl : SmallL l) (i : JIn) (s : JS) :
    exec (loadLocal rd l) i s = ((), { s with buf := s.buf ++ lLocW rd l }) := by
  unfold loadLocal lLocW
  split
  · simp [ADDI_eq 0 h (locReg_lt _)]; rfl
  · rw [exec_LDX h (by decide) _ (by unfold localOff; omega) (by unfold localOff; omega)]

theorem exec_loadConst {rd : Nat} (h : rd < 32) (v : BitVec 64) (i : JIn) (s : JS) :
    exec (loadConst rd v) i s = ((), { s with buf := s.buf ++ lConstW rd v }) := by
  have h1 := (v.setWidth 32).toInt_lt; have h2 := (v.setWidth 32).le_toInt
  have h3 := v.toInt_lt; have h4 := v.le_toInt
  simp only [Nat.reduceSub] at h1 h2 h3 h4
  unfold loadConst lConstW
  split
  · rw [exec_bind, exec_LI h _ (by omega) (by omega)]; simp only [exec_boxInt h, List.append_assoc]
  · rw [exec_LI h _ (by omega) (by omega)]

/-- The words of `materialize k kind a` (in a function with `nl` locals). -/
def matW (nl : Nat) (k : Int) (kind : Nat) (a : BitVec 64) : List W :=
  if kind = P_REG then sdxCode (preg k.toNat) S1 ((nl + k) * 8)
  else if kind = P_LOCAL ∧ a.toInt < NLREG then sdxCode (locReg a.toNat) S1 ((nl + k) * 8)
  else (if kind = P_LOCAL then lLocW T1 (a.setWidth 32).toInt else lConstW T1 a) ++
    sdxCode T1 S1 ((nl + k) * 8)

/-- A small stack index. -/
abbrev SmallS (i : JIn) (k : Int) : Prop := ((i.fc.nlocals : Int) + k).natAbs < 2 ^ 40

theorem exec_materialize {k : Int} (i : JIn) (hk : SmallS i k) (kind : Nat) (a : BitVec 64) (s : JS) :
    exec (materialize k kind a) i s =
      ((), { s with buf := s.buf ++ matW i.fc.nlocals k kind a }) := by
  have hl : SmallL (a.setWidth 32).toInt := by
    have h1 := (a.setWidth 32).toInt_lt; have h2 := (a.setWidth 32).le_toInt
    simp only [Nat.reduceSub] at h1 h2; unfold SmallL; omega
  unfold materialize matW
  split
  · rw [exec_bind, stackOff_exec, exec_SDX (preg_lt _) (by decide) _ (by omega) (by omega)]
  split
  · rw [exec_bind, stackOff_exec, exec_SDX (locReg_lt _) (by decide) _ (by omega) (by omega)]
  split
  · simp only [exec_bind, stackOff_exec, exec_loadLocal (show T1 < 32 by decide) hl,
      exec_SDX (show T1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
      List.append_assoc]
  · simp only [exec_bind, stackOff_exec, exec_loadConst (show T1 < 32 by decide),
      exec_SDX (show T1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
      List.append_assoc]

/-- The words of `stubN k c` with the snapshot `spb`, `spk`, `spa`. -/
def stubW (nl spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) : Nat → Nat → List W
  | _, 0 => []
  | k, c + 1 => matW nl k (spk.getD (k - spb) 0) (spa.getD (k - spb) 0) ++ stubW nl spb spk spa (k + 1) c

theorem exec_stubN (i : JIn) (k c : Nat) (hk : c ≠ 0 → i.fc.nlocals + k + c < 2 ^ 40) (s : JS) :
    exec (stubN k c) i s =
      ((), { s with buf := s.buf ++ stubW i.fc.nlocals s.spb s.spk s.spa k c }) := by
  induction c generalizing k s with
  | zero => simp [stubN, stubW]
  | succ c ih =>
    simp only [stubN, stubW, exec_bind, exec_get]
    rw [exec_materialize i (by unfold SmallS; have := hk (by omega); omega)]
    simp only
    rw [ih (k + 1) (fun _ => by have := hk (by omega); omega)]
    simp [List.append_assoc]

/-- The words of `flushN k c` from the pending state `pkind`, `parg`. -/
def flushW (nl : Nat) (pkind : List Nat) (parg : List (BitVec 64)) : Nat → Nat → List W
  | _, 0 => []
  | k, c + 1 => matW nl k (pkind.getD k 0) (parg.getD k 0) ++ flushW nl pkind parg (k + 1) c

theorem exec_flushN (i : JIn) (k c : Nat) (hk : i.fc.nlocals + k + c < 2 ^ 40) (s : JS) :
    exec (flushN k c) i s =
      ((), { s with buf := s.buf ++ flushW i.fc.nlocals s.pkind s.parg k c }) := by
  induction c generalizing k s with
  | zero => simp [flushN, flushW]
  | succ c ih =>
    simp only [flushN, flushW, exec_bind, exec_get]
    rw [exec_materialize i (by unfold SmallS; omega)]
    simp only
    rw [ih (k + 1) (by omega)]
    simp [List.append_assoc]

end SafeJIT.Jit
