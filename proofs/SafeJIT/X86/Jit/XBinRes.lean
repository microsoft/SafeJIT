import SafeJIT.X86.Jit.Intf.Inv
import SafeJIT.Sep.Model.InterpRun
import SafeJIT.Sep.Model.CompInc

/-! # x86 JIT: the VM stack in `xjRes`

Reading, overwriting and popping operand stack entries of `xjRes`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

theorem xb_addr8 (a : Addr) (x : Nat) : a + BitVec.ofNat 64 (8 * x) + 8 = a + BitVec.ofNat 64 (8 * (x + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem xb_addr_add (a : Addr) (x y : Nat) :
    a + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) = a + BitVec.ofNat 64 (8 * (x + y)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- Overwrite stack entry `k` and drop the entries above it. -/
theorem xb_res0_store {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xjRes0 ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      ∀ v, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 v -∗ □ valOk v -∗
        xjRes0 ε Φ ls (st.take k ++ [v]) := by
  have e : ls ++ st = (ls ++ st.take k) ++ (st[k] :: st.drop (k + 1)) := by
    rw [List.append_assoc, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have S := (vstk_split (a := ε.a) (ls ++ st.take k) (st[k] :: st.drop (k + 1)) rfl).1
  rw [← e] at S
  simp only [vstk, List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at S
  unfold xjRes0
  iintro ⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, Hsl, H9, H10⟩
  ihave ⟨Hlo, Hp, -, Hrest⟩ := S $$ Hv
  iframe Hp
  iintro %v Hp #Hok
  ihave Hrs := vstk_slots _ _ $$ Hrest
  have J := slots_join (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + k)) + 8)
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (st.drop (k + 1)).length
    (ε.N - (ls.length + st.length)) (ε.N - (ls.length + (k + 1))) (by
      rw [xb_addr8, xb_addr_add]; congr 2; simp; omega) (by simp; omega)
  ihave Hsl := J $$ Hrs Hsl
  ihave Hv := vstk_push (a := ε.a) (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + k)))
    (vs := ls ++ st.take k) (v := v)
    (by simp [Nat.min_eq_left (Nat.le_of_lt hk)]) $$ [Hlo Hp]
  · isplitl [Hlo]; · iexact Hlo
    isplitl [Hp]; · iexact Hp
    iexact Hok
  simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), List.length_singleton,
    List.append_assoc]
  rw [xb_addr8]
  iframe
  ipureintro; omega

/-- Drop the stack entries from `k` on. -/
theorem xb_res0_pop {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {k : Nat} (hk : k ≤ st.length) :
    xjRes0 ε Φ ls st ⊢ xjRes0 ε Φ ls (st.take k) := by
  have e : ls ++ st = (ls ++ st.take k) ++ st.drop k := by rw [List.append_assoc, List.take_append_drop]
  have S := (vstk_split (a := ε.a) (ls ++ st.take k) (st.drop k) rfl).1
  rw [← e] at S
  simp only [List.length_append, List.length_take, Nat.min_eq_left hk] at S
  unfold xjRes0
  iintro ⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, Hsl, H9, H10⟩
  ihave ⟨Hlo, Hrest⟩ := S $$ Hv
  ihave Hrs := vstk_slots _ _ $$ Hrest
  have J := slots_join (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + k)))
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (st.drop k).length
    (ε.N - (ls.length + st.length)) (ε.N - (ls.length + k)) (by
      rw [xb_addr_add]; congr 2; simp; omega) (by simp; omega)
  ihave Hsl := J $$ Hrs Hsl
  simp only [List.length_take, Nat.min_eq_left hk]
  iframe
  ipureintro; omega

/-- Overwrite stack entry `k` and drop the entries above it. -/
theorem xb_res_store {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xjRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      ∀ v, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 v -∗ □ valOk v -∗
        xjRes ε Φ ls (st.take k ++ [v]) := by
  unfold xjRes xjResM
  iintro ⟨%lm, %hlm, ⟨H0, Ha⟩, #Hok⟩
  ihave H0 := xb_res0_store hk $$ H0
  rw [hlm.1]
  icases H0 with ⟨Hp, Hk⟩
  iframe Hp
  iintro %v Hp #Hv
  ihave H0 := Hk $$ %v Hp Hv
  iexists lm
  isplitr; · ipureintro; exact hlm
  iframe
  iexact Hok

/-- Drop the stack entries from `k` on. -/
theorem xb_res_pop {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {k : Nat} (hk : k ≤ st.length) :
    xjRes ε Φ ls st ⊢ xjRes ε Φ ls (st.take k) := by
  unfold xjRes xjResM
  iintro ⟨%lm, %hlm, ⟨H0, Ha⟩, #Hok⟩
  ihave H0 := xb_res0_pop hk $$ H0
  iexists lm
  isplitr; · ipureintro; exact hlm
  iframe
  iexact Hok

end

end SafeJIT.X86.Jit
