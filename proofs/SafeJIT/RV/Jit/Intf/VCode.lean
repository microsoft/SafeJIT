import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Inv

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

theorem preg_mem (k : Nat) : preg k ∈ pool := by
  unfold preg NPOOL
  have : k % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize k % 8 = j at this
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [pool] <;> omega
theorem preg_cs (k : Nat) : preg k ∈ callerSaved :=
  (by decide : ∀ r ∈ pool, r ∈ callerSaved) _ (preg_mem k)
theorem preg_nT6 (k : Nat) : preg k ≠ T6 := fun h => absurd (h ▸ preg_mem k) (by decide)
theorem preg_nT0 (k : Nat) : preg k ≠ T0 := fun h => absurd (h ▸ preg_mem k) (by decide)
theorem preg_nS2 (k : Nat) : preg k ≠ S2 := fun h => absurd (h ▸ preg_mem k) (by decide)
theorem preg_nA0 (k : Nat) : preg k ≠ A0 := fun h => absurd (h ▸ preg_mem k) (by decide)
theorem preg_ne0 (k : Nat) : preg k ≠ 0 := fun h => absurd (h ▸ preg_mem k) (by decide)
/-- Different slots of a window of `NPOOL` have different registers. -/
theorem preg_ne {k j : Nat} (h : k < j) (h' : j < k + NPOOL) : preg k ≠ preg j := by
  unfold preg NPOOL at *
  intro e
  have hk : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have hj : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have : k % 8 ≠ j % 8 := by omega
  revert e this
  generalize k % 8 = a at hk; generalize j % 8 = b at hj
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;>
    simp [pool, A4, A5, A6, A7, T2, T3, T4, T5] <;> omega
theorem preg_ne' {k j : Nat} (h : k ≠ j) (h1 : k < j + NPOOL) (h2 : j < k + NPOOL) : preg k ≠ preg j := by
  rcases Nat.lt_or_gt_of_ne h with c | c
  · exact preg_ne c h2
  · exact fun e => preg_ne c h1 e.symm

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

/-- The words of `loadStack rd k` in the state `s`. -/
def lsW (nl : Nat) (s : JS) (rd : Nat) (k : Int) : List W :=
  if k < s.pb ∨ s.virt = false then ldxCode rd S1 ((nl + k) * 8)
  else if s.pkind.getD k.toNat 0 = P_REG then [wMV rd (preg k.toNat)]
  else if s.pkind.getD k.toNat 0 = P_LOCAL then lLocW rd ((s.parg.getD k.toNat 0).setWidth 32).toInt
  else lConstW rd (s.parg.getD k.toNat 0)

theorem exec_loadStack {rd : Nat} (h : rd < 32) {k : Int} (i : JIn) (hk : SmallS i k) (s : JS) :
    exec (loadStack rd k) i s = ((), { s with buf := s.buf ++ lsW i.fc.nlocals s rd k }) := by
  have hl : SmallL ((s.parg.getD k.toNat 0).setWidth 32).toInt := by
    have h1 := ((s.parg.getD k.toNat 0).setWidth 32).toInt_lt
    have h2 := ((s.parg.getD k.toNat 0).setWidth 32).le_toInt
    simp only [Nat.reduceSub] at h1 h2; unfold SmallL; omega
  unfold loadStack lsW
  simp only [exec_bind, exec_get]
  split
  · rw [exec_bind, stackOff_exec]; exact exec_LDX h (by decide) _ (by omega) (by omega) _ _
  split
  · simp [ADDI_eq 0 h (preg_lt _)]; rfl
  split
  · exact exec_loadLocal h hl _ _
  · exact exec_loadConst h _ _ _

@[simp] theorem lsW_buf {nl : Nat} {s : JS} {b : List W} {rd : Nat} {k : Int} :
    lsW nl { s with buf := b } rd k = lsW nl s rd k := rfl

theorem lsW_len2 {nl : Nat} (s : JS) (k : Nat) :
    ({ s with buf := s.buf ++ (lsW nl s A0 k ++ lsW nl s A1 ((k : Int) + 1)) } : JS).buf.length =
      s.buf.length + (lsW nl s A0 k).length + (lsW nl s A1 ((k : Int) + 1)).length := by
  simp; omega

theorem lsW_nv {nl : Nat} {s : JS} (h : s.virt = false) (rd : Nat) (k : Int) :
    lsW nl s rd k = ldxCode rd S1 ((nl + k) * 8) := by
  simp [lsW, h]

/-- The words of `storeStack rs k` (with `virt` as given). -/
def ssW (nl : Nat) (virt : Bool) (rs : Nat) (k : Int) : List W :=
  if virt then [wMV (preg k.toNat) rs] else sdxCode rs S1 ((nl + k) * 8)

theorem exec_storeStack {rs : Nat} (h : rs < 32) {k : Int} (i : JIn) (hk : SmallS i k) (t : Nat) (s : JS) :
    exec (storeStack rs k t) i s = ((), { s with
      buf := (s.buf ++ ssW i.fc.nlocals s.virt rs k),
      pkind := (if s.virt then s.pkind.set k.toNat P_REG else s.pkind),
      parg := (if s.virt then s.parg.set k.toNat 0 else s.parg),
      pb := (if s.virt ∧ k < s.pb then k.toNat else s.pb),
      stype := s.stype.set k.toNat t, ssrc := s.ssrc.set k.toNat (-1) }) := by
  unfold storeStack ssW
  cases hv : s.virt
  · simp [exec_bind, exec_get, hv, stackOff_exec, exec_modify,
      exec_SDX h (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)]
  · simp [exec_bind, exec_get, hv, setPending, exec_modify, ADDI_eq 0 (preg_lt k.toNat) h]
    rfl

theorem lsW_congr {nl : Nat} {s s' : JS} {rd : Nat} {k : Int} (hb : k < s'.pb ↔ k < s.pb)
    (hv : s'.virt = s.virt) (hk : s'.pkind.getD k.toNat 0 = s.pkind.getD k.toNat 0)
    (ha : s'.parg.getD k.toNat 0 = s.parg.getD k.toNat 0) : lsW nl s' rd k = lsW nl s rd k := by
  unfold lsW; rw [hv, hk, ha]; simp only [hb]

/-- Whether slot `k` is a pending copy of local `l`. -/
abbrev IsLoc (l : Nat) (pk : List Nat) (pa : List (BitVec 64)) (k : Nat) : Prop :=
  pk.getD k 0 = P_LOCAL ∧ pa.getD k 0 = BitVec.ofNat 64 l
/-- The words of `convLocal l k c`. -/
def convW (l : Nat) (pa : List (BitVec 64)) : List Nat → Nat → Nat → List W
  | _, _, 0 => []
  | pk, k, c + 1 => (if IsLoc l pk pa k then lLocW (preg k) l else []) ++
      convW l pa (if IsLoc l pk pa k then pk.set k P_REG else pk) (k + 1) c
/-- The pending kinds after `convLocal l k c`. -/
def convK (l : Nat) (pa : List (BitVec 64)) : List Nat → Nat → Nat → List Nat
  | pk, _, 0 => pk
  | pk, k, c + 1 => convK l pa (if IsLoc l pk pa k then pk.set k P_REG else pk) (k + 1) c

theorem convK_getD_lt {l : Nat} {pa : List (BitVec 64)} : ∀ (c : Nat) (pk : List Nat) (k j : Nat), j < k →
    (convK l pa pk k c).getD j 0 = pk.getD j 0
  | 0, _, _, _, _ => rfl
  | c + 1, pk, k, j, h => by
    simp only [convK]; rw [convK_getD_lt c _ (k + 1) j (by omega)]
    split
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ j by omega)]
    · rfl
/-- After `convLocal l k c`, no slot in `[k, k + c)` is a pending copy of `l`. -/
theorem convK_noLoc {l : Nat} {pa : List (BitVec 64)} : ∀ (c : Nat) (pk : List Nat) (k j : Nat), k ≤ j →
    j < k + c → ¬ IsLoc l (convK l pa pk k c) pa j
  | 0, _, _, _, h1, h2 => by omega
  | c + 1, pk, k, j, h1, h2 => by
    simp only [convK]
    by_cases e : j = k
    · subst e
      intro hL
      have := hL.1
      rw [convK_getD_lt c _ (j + 1) j (by omega)] at this
      by_cases hk : IsLoc l pk pa j
      · rw [if_pos hk] at this
        by_cases hj : j < pk.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hj, P_REG, P_LOCAL] at this
        · have h := hk.1
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show pk.length ≤ j by omega), P_LOCAL] at h
      · rw [if_neg hk] at this; exact hk ⟨this, hL.2⟩
    · exact convK_noLoc c _ (k + 1) j (by omega) (by omega)

theorem exec_convLocal {l : Nat} (hl : l < 2 ^ 40) (i : JIn) (k c : Nat) (s : JS) :
    exec (convLocal l k c) i s = ((), { s with
      buf := s.buf ++ convW l s.parg s.pkind k c, pkind := convK l s.parg s.pkind k c }) := by
  induction c generalizing k s with
  | zero => simp [convLocal, convW, convK]
  | succ c ih =>
    simp only [convLocal, convW, convK, exec_bind, exec_get]
    by_cases h : IsLoc l s.pkind s.parg k
    · rw [if_pos h, if_pos h, if_pos h]
      simp only [exec_bind, exec_loadLocal (preg_lt k) (show SmallL (l : Int) by unfold SmallL; omega),
        exec_modify]
      rw [ih]; simp [List.append_assoc]
    · rw [if_neg h, if_neg h, if_neg h]
      try simp only [exec_pure]
      rw [ih]; simp

end SafeJIT.Jit
