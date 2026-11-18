import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpEm
import SafeJITX86.Jit.XhGuardIntBase
import SafeJITX86.Jit.XJcIterOpObjM

/-! # `xji_case` for the object instructions: frame, stack and state lemmas -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- Opening `jit_compile`'s frame: `j.fn`, the eleven spill slots at `S + 8` and `m` slots
below `S`. -/
theorem xjo10_fr_open {S : Addr} {f : Regs} {p : Addr} (m : Nat) (hm : m ≤ 257) :
    xjcFr0 S f p ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ slots (S + 8#64) 11 ∗
      slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S + 8#64) 11 -∗
        slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjcFr0 S f p) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  unfold xjcFr0 xjcFr1
  iintro ⟨Ha, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp Ha
  iintro Hp Ha Hs2
  iframe Ha
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

/-- A block of `m` slots below `S`, cut for a call with the return address at `S - 8q` and `k`
slots for the callee below it. -/
theorem xjo10_layc {S : Addr} (m q k : Nat) (hq : 1 ≤ q) (hm : q + k ≤ m) (hm2 : 8 * m < 2 ^ 64) :
    slots (S - BitVec.ofNat 64 (8 * m)) m ⊢
      slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + k)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + k))) k ∗
      (∃ w : BitVec 64, bytesAt (S - BitVec.ofNat 64 (8 * q)) rwPerm (bytesOf 8 w)) ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 8#64) (q - 1) := by
  iintro Hs
  rw [show m = (m - (q + k)) + (k + (1 + (q - 1))) by omega]
  ihave ⟨H0, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * (q + k))) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H1, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q)) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H2, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q) + 8#64) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave H2 := xjo5_cell $$ H2
  rw [show m - (q + k) + (k + (1 + (q - 1))) - (q + k) = m - (q + k) by omega]
  iframe

theorem xjo10_unlayc {S : Addr} (m q k : Nat) (hq : 1 ≤ q) (hm : q + k ≤ m) (hm2 : 8 * m < 2 ^ 64) :
    slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + k)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + k))) (k + 1) ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 8#64) (q - 1) ⊢ slots (S - BitVec.ofNat 64 (8 * m)) m := by
  iintro ⟨H0, H1, H2⟩
  ihave H1 := (slots_split (a := S - BitVec.ofNat 64 (8 * (q + k))) (b := S - BitVec.ofNat 64 (8 * q) + 8#64) (k + 1) (q - 1)
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H1 H2]
  · iframe
  ihave H := (slots_split (a := S - BitVec.ofNat 64 (8 * m)) (b := S - BitVec.ofNat 64 (8 * (q + k))) (m - (q + k)) (k + 1 + (q - 1))
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H0 H1]
  · iframe
  rw [show m - (q + k) + (k + 1 + (q - 1)) = m by omega]
  iexact H

/-- The return-address cell and the callee's slots, merged back. -/
theorem xjo10_ra {a : Addr} {k : Nat} {w : BitVec 64} :
    slots (a - BitVec.ofNat 64 (8 * k)) k ∗ bytesAt a rwPerm (bytesOf 8 w) ⊢
      slots (a - BitVec.ofNat 64 (8 * k)) (k + 1) := by
  iintro ⟨H0, H1⟩
  ihave H1 := xjo5_uncell $$ H1
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * k)) (b := a) k 1 (by bv_omega)).2
  iframe

/-- `fn->code`. -/
theorem xjo10_codeP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ (p + 32#64) .discard rwPerm (bytesOf 8 fi.codeP) := by
  unfold fnRo
  iintro ⟨-, -, -, -, H, -⟩
  rw [ptsN_eq_bytes]
  iexact H

/-- `fn->ics`. -/
theorem xjo10_icsP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ (p + 120#64) .discard rwPerm (bytesOf 8 fi.icsP) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H⟩
  rw [ptsN_eq_bytes]
  iexact H

/-- The opcode at `pc`. -/
theorem xjo10_code_byte {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 1 (BitVec.ofNat 8 (fi.fc.byte i) : BitVec (8 * 1))) := by
  iintro #Hf
  ihave #H := xjo5_code_b (i := i) h $$ Hf
  have : bytesOf 1 (BitVec.ofNat 8 (fi.fc.byte i) : BitVec (8 * 1)) = [fi.fc.code.getD i 0] := by
    rw [xgi_bytesOf1]; simp [FnCode.byte]
  rw [this]
  iexact H

theorem xjo10_tyinv {st : List Nat} {ss : List Int} {lt : List Nat} {k : Nat}
    (h : xjTyInv st ss lt) : xjTyInv (st.set k 0) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simpa using h2, h3, h4, ?_, h6, ?_⟩
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h5 t ht
    · omega
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h7 t ht
    · omega

theorem xjo10_i32_len : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by rw [xgi_i32_cons, List.length_append, xjo10_i32_len ws]; simp; omega

/-- `store_stack`'s update of the abstract types: the cells `stype[k]` and `ssrc[k]`. -/
theorem xjo10_sst {j pmp : Addr} {s : Jit.JS} {k : Nat} (hk : k < s.stype.length) :
    xjSt j pmp s ⊢ ∃ ps pq : Addr, bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) ∗
      (∃ v : BitVec (8 * 1), bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 v)) ∗
      (∃ w : BitVec 32, bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 w)) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗ bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (0#8 : BitVec (8 * 1))) -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 (BitVec.ofInt 32 (-1))) -∗
        xjSt j pmp { s with stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) }) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  have hinv' := xjo10_tyinv (k := k) hinv
  obtain ⟨hTsl, -⟩ := hinv
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 8 (j + 320#64) ps, ptsN_eq_bytes 8 (j + 328#64) pq]
  iexists ps, pq
  iframe Pps Ppq
  isplitl [Bk]
  · iexists _; iexact Bk
  isplitl [Wk]
  · iexists _; iexact Wk
  iintro Pps Ppq Bk Wk
  ihave Ms := Kb $$ %_ Bk
  ihave Mq := Kw $$ %_ Wk
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  iframe Pps Ppq Ppl Ml
  have e1 : (s.stype.map (BitVec.ofNat 8)).set k (0#8 : BitVec (8 * 1)) = (s.stype.set k 0).map (BitVec.ofNat 8) := by
    rw [List.map_set]
  have e2 : (s.ssrc.map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 (-1)) = (s.ssrc.set k (-1)).map (BitVec.ofInt 32) := by
    rw [List.map_set]
  rw [e1, e2, List.length_set, List.length_set]
  isplitl [Ms1 Ms2 Ms]
  · iframe Ms1 Ms2
    isplitr
    · ipureintro; simpa using hms
    iexact Ms
  · iframe Mq1 Mq2
    isplitr
    · ipureintro; refine ⟨hmq.1, hmq.2.1, by simpa using hmq.2.2.1, ?_⟩; rw [xjo10_i32_len]; simp
    iexact Mq

end SafeJIT.X86.Sep
