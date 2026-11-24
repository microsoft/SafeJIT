import SafeJIT.X86.Jit.XG.Materialize

/-! `flush_below` (`src/x86_64/jit.c`): code, model lemmas and the access to the virtual operand
stack fields used by the proof of `flush_below_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `flush_below`, `0x40cf90`–`0x40d006`. -/
def xfbCode : List Byte :=
  [0x41, 0x55, 0x41, 0x89, 0xf5, 0x41, 0x54, 0x44, 0x89, 0xe8, 0x41, 0xbc, 0x04, 0x00, 0x00, 0x00,
   0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x8b, 0xb7, 0x7c, 0x01, 0x00, 0x00, 0x29,
   0xf0, 0x44, 0x39, 0xe0, 0x44, 0x0f, 0x4e, 0xe0, 0x85, 0xc0, 0x7e, 0x33, 0x31, 0xed, 0x01, 0xee,
   0x48, 0x8b, 0x93, 0x88, 0x01, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x83, 0xc5, 0x01, 0x48, 0x63, 0xc6,
   0x48, 0x8b, 0x0c, 0xc2, 0x48, 0x8b, 0x93, 0x80, 0x01, 0x00, 0x00, 0x0f, 0xb6, 0x14, 0x02, 0xe8,
   0xdc, 0xfe, 0xff, 0xff, 0x8b, 0xb3, 0x7c, 0x01, 0x00, 0x00, 0x41, 0x39, 0xec, 0x7f, 0xcf, 0x41,
   0x39, 0xf5, 0x7e, 0x07, 0x44, 0x89, 0xab, 0x7c, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x5b,
   0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3]

/-- `materialize` only appends (at most 20 bytes) to the buffer. -/
theorem xfb_mat (k : Int) (kind : Nat) (a : BitVec 64) (i : Jit.JIn) (s : Jit.JS) :
    ∃ bm : List Byte, (Jit.jexec (Jit.materialize k kind a) i s).2 = { s with buf := s.buf ++ bm } ∧
      bm.length ≤ 20 := by
  unfold Jit.materialize Jit.loadConst Jit.stackOff
  (repeat' split) <;>
    simp only [Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, Jit.jexec_LOAD, Jit.jexec_LI,
      Jit.jexec_STORE, List.append_assoc]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals try simp only [Jit.stB, Jit.ldB, List.length_append]
  · exact le_trans (xg_emitB_len ..) (by omega)
  · exact le_trans (xg_emitB_len ..) (by omega)
  · have := xg_emitB_len 0 1 0x8b Jit.T1 true Jit.R_SLOTS (Jit.localOff a.toNat)
    have := xg_emitB_len 0 1 0x89 Jit.T1 true Jit.R_SLOTS ((i.fc.nlocals + k) * 8)
    omega
  · have := xg_liB_len Jit.T1 (Jit.constVal a).toInt
    have := xg_emitB_len 0 1 0x89 Jit.T1 true Jit.R_SLOTS ((i.fc.nlocals + k) * 8)
    omega

theorem xfb_step (k c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.flushN k (c + 1)) i s).2 =
      (Jit.jexec (Jit.flushN (k + 1) c) i
        (Jit.jexec (Jit.materialize k (s.pkind.getD k 0) (s.parg.getD k 0)) i s).2).2 := by
  rw [Jit.flushN, Jit.jexec_bind]; rfl

/-- `flushN` only appends (at most `20 c` bytes) to the buffer. -/
theorem xfb_flushN (i : Jit.JIn) : ∀ (c k : Nat) (s : Jit.JS),
    ∃ B : List Byte, (Jit.jexec (Jit.flushN k c) i s).2 = { s with buf := B } ∧
      B.length ≤ s.buf.length + 20 * c
  | 0, _, s => ⟨s.buf, rfl, by omega⟩
  | c + 1, k, s => by
    rw [xfb_step]
    obtain ⟨bm, hm, hl⟩ := xfb_mat k (s.pkind.getD k 0) (s.parg.getD k 0) i s
    rw [hm]
    obtain ⟨B, hB, hBl⟩ := xfb_flushN i c (k + 1) { s with buf := s.buf ++ bm }
    refine ⟨B, hB, ?_⟩
    simp only [List.length_append] at hBl; omega

theorem xfb_model (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.flushBelow d) i s).2 =
      if (s.pb : Int) < d then
        { (Jit.jexec (Jit.flushN s.pb (min (d - s.pb).toNat 4)) i s).2 with pb := d.toNat }
      else (Jit.jexec (Jit.flushN s.pb (min (d - s.pb).toNat 4)) i s).2 := by
  simp only [Jit.flushBelow, Jit.jexec_bind, Jit.jexec_get, Jit.NPOOL]
  split <;> rfl

/-- `ofNat m <<< 3` -/
theorem xfb_sh3 (m : Nat) (h : m < 2 ^ 31) : BitVec.ofNat 64 m <<< 3#2 = BitVec.ofNat 64 (8 * m) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- A signed comparison of two non-negative `int`s (`jle`). -/
theorem xfb_jle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have hx : BitVec.ofNat 32 a < 2147483648#32 := by rw [BitVec.lt_def]; simp; omega
  have hy : BitVec.ofNat 32 b < 2147483648#32 := by rw [BitVec.lt_def]; simp; omega
  have key : (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔
      BitVec.ofNat 32 a ≤ BitVec.ofNat 32 b := by
    revert hx hy; generalize BitVec.ofNat 32 a = x; generalize BitVec.ofNat 32 b = y; bv_decide
  rw [key, BitVec.le_def]; simp; omega

variable [G : EngineGS]

theorem xfbCode_code : textCode ⊢ codeAt 0x40cf90#64 xfbCode := textCode_code (by decide +kernel)

/-- The fields of the virtual operand stack read by `flush_below` (`pb`, `pkind`, `parg`), of a
state `s` with any buffer `b`; any new `pb` closes it. -/
theorem xfb_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {b : List Byte} :
    xgW e n sp { s with buf := b } ⊢ ⌜XVInv e.i s⌝ ∗ ∃ pk pa : Addr,
      ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗ mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) ∗
      ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) ∗
      (∀ v : Nat, ⌜v < 2 ^ 31⌝ -∗ ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 v) -∗
        ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk -∗
        mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) -∗
        ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa -∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) -∗
        xgW e n sp { s with buf := b, pb := v }) := by
  iintro HW
  ihave ⟨%ht, HV, HC⟩ := xgW_virt $$ HW
  ihave ⟨%pk, %pa, %hv, Hvt, Hpb, Hpk, Mk, Hpa, Ma, Hsb, Hsk, Hsa⟩ := HV
  isplitr; · ipureintro; exact hv
  iexists pk, pa
  iframe Hpb Hpk Mk Hpa Ma
  iintro %v %hv' Hpb Hpk Mk Hpa Ma
  iapply HC $$ %s.virt %v %s.pkind %s.parg %s.spb %s.spk %s.spa
  iexists pk, pa
  iframe Hvt Hpb Hpk Mk Hpa Ma Hsb Hsk Hsa
  ipureintro
  obtain ⟨_, h2, h3⟩ := hv
  exact ⟨hv', h2, h3⟩

end SafeJIT.X86.Sep
