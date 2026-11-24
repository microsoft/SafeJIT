import SafeJIT.X86.Jit.Intf.XGenW
import SafeJIT.X86.Jit.Intf.Helpers

/-! # Array entries of the compiler state (`stype`, `ssrc`, `ltype`, …)

Cutting one entry (a byte, an `int`) out of an `mblock`, with a closure that puts any new value
back (`List.set`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xg_i32_len (vs : List (BitVec 32)) : (xjI32 vs).length = 4 * vs.length := by
  induction vs <;> simp_all [xjI32]; try omega

theorem xg_i32_set (vs : List (BitVec 32)) (n : Nat) (w : BitVec 32) (h : n < vs.length) :
    xjI32 (vs.set n w) = (xjI32 vs).take (4 * n) ++ bytesOf 4 w ++ (xjI32 vs).drop (4 * n + 4) := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp [xjI32]
    | succ n =>
      simp only [List.set_cons_succ, List.length_cons] at h ⊢
      have := ih n (by omega)
      simp only [xjI32, List.flatMap_cons] at this ⊢
      rw [this]
      have hv : (bytesOf 4 v).length = 4 := by simp [bytesOf]
      rw [show 4 * (n + 1) = (bytesOf 4 v).length + 4 * n by omega,
        show (bytesOf 4 v).length + 4 * n + 4 = (bytesOf 4 v).length + (4 * n + 4) by omega,
        List.take_append, List.drop_append]
      simp only [List.take_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + 4 * n by omega),
        List.drop_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + (4 * n + 4) by omega)]
      simp

theorem xg_set1 (L : List Byte) (k : Nat) (h : k < L.length) (b : BitVec 8) :
    L.set k b = L.take k ++ bytesOf 1 (b : BitVec (8 * 1)) ++ L.drop (k + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [h, bytesOf]

/-- The abstract types after `refine k t`. -/
theorem xg_refine_inv {st lt : List Nat} {ss : List Int} {k t : Nat} (h : xjTyInv st ss lt) (ht : t < 256) :
    xjTyInv (st.set k t) ss (if 0 ≤ ss.getD k (-1) then lt.set (ss.getD k (-1)).toNat t else lt) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hl : (if 0 ≤ ss.getD k (-1) then lt.set (ss.getD k (-1)).toNat t else lt).length = lt.length := by
    split <;> simp
  refine ⟨by simp [h1], by simp [h2], by omega, by omega, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h5 x hx
    · exact ht
  · split
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact h6 x hx
      · exact ht
    · exact h6
  · intro x hx; rw [hl]; exact h7 x hx

/-- The stack-slot displacement as computed by `shl $3`. -/
theorem xg_stackOff_bv (k : Int) (nl : Nat) :
    BitVec.ofInt 32 (((nl : Int) + k) * 8) = (BitVec.ofInt 32 k + BitVec.ofNat 32 nl) <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_comm]
  rfl

theorem xg_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [Jit.emitB, Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    Jit.le32] <;> (repeat' split) <;> omega

/-- `emit` appends at most 10 bytes. -/
theorem xg_emit_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) i s).2.buf.length ≤ s.buf.length + 10 := by
  rw [Jit.jexec_emit]
  have := xg_emitB_len pfx w opc reg mem rm disp
  simp only [List.length_append]; omega

/-- `LI` appends at most 10 bytes. -/
theorem xg_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 10 := by
  unfold Jit.liB
  (repeat' split) <;> simp [Jit.emitB, Jit.le32] <;> (repeat' split) <;> simp

/-- `loadStack` appends at most 10 bytes (a load, a `mov` or an `LI`). -/
theorem xg_loadStack_len (rd : Nat) (k : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.loadStack rd k) i s).2.buf.length ≤ s.buf.length + 10 := by
  unfold Jit.loadStack Jit.loadLocal Jit.loadConst Jit.stackOff
  simp only [Jit.jexec_bind, Jit.jexec_get]
  (repeat' split) <;>
    simp only [Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, Jit.jexec_LOAD, Jit.jexec_LI, Jit.MOV,
      Jit.jexec_emit, List.length_append] <;>
    first
    | exact Nat.add_le_add_left (xg_emitB_len ..) _
    | exact Nat.add_le_add_left (xg_liB_len ..) _

variable [G : EngineGS]

theorem xg_cv {P Q : IP} (h : P = Q) : P ⊢ Q := h ▸ .rfl

set_option hygiene false in
/-- A register of `f` after some steps (`hgpr` the `Vector.set!` chain). -/
macro "xreg" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option hygiene false in
/-- Side goals of a 4-byte access. -/
macro "xgside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.load4 hfit
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

/-- Byte `k` of an `mblock`, to be overwritten. -/
theorem xg_mset8 {p : Addr} {n : Nat} {L : List Byte} {k : Nat} (h : k < L.length) :
    mblock p n L ⊢ ptsN (p + BitVec.ofNat 64 k) (.own 1) rwPerm 1 (L[k] : BitVec (8 * 1)) ∗
      (∀ b : BitVec 8, ptsN (p + BitVec.ofNat 64 k) (.own 1) rwPerm 1 (b : BitVec (8 * 1)) -∗
        mblock p n (L.set k b)) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, H3⟩
  have E := (bytesQ_set_word (dq := .own 1) (p := rwPerm) L k 1 p (L[k] : BitVec (8 * 1)) (by omega)).symm
  rw [← xg_set1 L k h, List.set_getElem_self] at E
  ihave ⟨A, P, C⟩ := E.1 $$ H3
  iframe P
  iintro %b P
  isplitr
  · ipureintro; simp only [List.length_set]; exact hm
  iframe H1 H2
  rw [xg_set1 L k h b]
  iapply (bytesQ_set_word L k 1 p (b : BitVec (8 * 1)) (by omega)).1
  iframe

/-- `int` `k` of an `mblock`, to be overwritten. -/
theorem xg_mset32 {p : Addr} {n : Nat} {vs : List (BitVec 32)} {k : Nat} (h : k < vs.length) :
    mblock p n (xjI32 vs) ⊢ ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 vs[k] ∗
      (∀ w : BitVec 32, ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 w -∗
        mblock p n (xjI32 (vs.set k w))) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, H3⟩
  have hl : 4 * k + 4 ≤ (xjI32 vs).length := by rw [xg_i32_len]; omega
  have hg : xjI32 vs = (xjI32 vs).take (4 * k) ++ bytesOf 4 vs[k] ++ (xjI32 vs).drop (4 * k + 4) := by
    have := xg_i32_set vs k vs[k] h
    rwa [List.set_getElem_self] at this
  have E := (bytesQ_set_word (dq := .own 1) (p := rwPerm) (xjI32 vs) (4 * k) 4 p vs[k] hl).symm
  rw [← hg] at E
  ihave ⟨A, P, C⟩ := E.1 $$ H3
  iframe P
  iintro %w P
  isplitr
  · ipureintro; rw [xg_i32_len, List.length_set, ← xg_i32_len]; exact hm
  iframe H1 H2
  rw [xg_i32_set vs k w h]
  iapply (bytesQ_set_word (xjI32 vs) (4 * k) 4 p w hl).1
  iframe

end SafeJIT.X86.Sep
