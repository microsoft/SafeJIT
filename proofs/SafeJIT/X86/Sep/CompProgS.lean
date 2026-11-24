/-
`compile_program` (`0x404c90`): the compiler struct `c` on the stack, cut into the pieces its
initialisation writes, and put together again.
-/
import SafeJIT.X86.Sep.CompProgA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xcp_curf : (&cur_filename#64 : Addr) = 0x42d2c8#64 := rfl

theorem xcp_dup (x : BitVec 64) :
    ((x.setWidth 128).extractLsb' 0 64 ++ (x.setWidth 128).extractLsb' 0 64).extractLsb' 0 64 = x ∧
    ((x.setWidth 128).extractLsb' 0 64 ++ (x.setWidth 128).extractLsb' 0 64).extractLsb' 64 64 = x := by
  constructor <;> bv_decide

theorem xcp_b16 (V : BitVec 128) :
    bytesOf 16 V = bytesOf 8 (V.extractLsb' 0 64) ++ bytesOf 8 (V.extractLsb' 64 64) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 200000 in
/-- The 18 words of `c`, cut at the stores before the `rep stosq`. -/
theorem xcp_c_open (c : Addr) :
    slots c 18 ⊢ ∃ (w0 : BitVec (8 * 16)) (w16 : BitVec (8 * 8)) (w24 : BitVec (8 * 4))
      (w28 : BitVec (8 * 8)) (M : List Byte) (w136 : BitVec (8 * 8)), ⌜M.length = 100⌝ ∗
      bytesAt c rwPerm (bytesOf 16 w0) ∗ ptsN (c + 16#64) (.own 1) rwPerm 8 w16 ∗
      ptsN (c + 24#64) (.own 1) rwPerm 4 w24 ∗ ptsN (c + 28#64) (.own 1) rwPerm 8 w28 ∗
      bytesAt (c + 36#64) rwPerm M ∗ ptsN (c + 136#64) (.own 1) rwPerm 8 w136 := by
  iintro S
  ihave S := slots_any 18 c $$ S
  ihave ⟨%L, %hL, B⟩ := anyBytes_open _ _ $$ S
  ihave ⟨%w0, %L1, %⟨-, h1⟩, B0, B⟩ := bytes_cut 16 128 (by omega) $$ B
  ihave ⟨%w16, %L2, %⟨-, h2⟩, B16, B⟩ := bytes_cut 8 120 h1 $$ B
  ihave ⟨%w24, %L3, %⟨-, h3⟩, B24, B⟩ := bytes_cut 4 116 h2 $$ B
  ihave ⟨%w28, %L4, %⟨-, h4⟩, B28, B⟩ := bytes_cut 8 108 h3 $$ B
  ihave ⟨%wM, %L5, %⟨-, h5⟩, BM, B⟩ := bytes_cut 100 8 h4 $$ B
  ihave ⟨%w136, %L6, %⟨-, h6⟩, B136, -⟩ := bytes_cut 8 0 h5 $$ B
  ihave B16 := ptsN_of_bytes $$ B16
  ihave B24 := ptsN_of_bytes $$ B24
  ihave B28 := ptsN_of_bytes $$ B28
  ihave B136 := ptsN_of_bytes $$ B136
  iexists w0, w16, w24, w28, bytesOf 100 wM, w136
  isplitr
  · ipureintro; exact bytesOf_length _ _
  rw [show c + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = c + 24#64 by bv_omega,
    show c + 24#64 + BitVec.ofNat 64 4 = c + 28#64 by bv_omega,
    show c + 28#64 + BitVec.ofNat 64 8 = c + 36#64 by bv_omega,
    show c + 36#64 + BitVec.ofNat 64 100 = c + 136#64 by bv_omega]
  iframe

set_option maxRecDepth 200000 in
/-- After the two `movq $0` stores: `c + 28` and the bytes `c + 32 .. c + 144` to clear. -/
theorem xcp_c_mid (c : Addr) {M : List Byte} (hM : M.length = 100) :
    ptsN (c + 28#64) (.own 1) rwPerm 8 0 ∗ bytesAt (c + 36#64) rwPerm M ∗
      ptsN (c + 136#64) (.own 1) rwPerm 8 0 ⊢
    word4 (c + 28#64) ∗ bytesAt (c + 32#64) rwPerm (List.replicate 4 0 ++ M ++ List.replicate 8 0) := by
  rw [ptsN_eq_bytes 8 (c + 28#64) 0, ptsN_eq_bytes 8 (c + 136#64) 0, bytesOf_zero]
  iintro ⟨P28, HM, P136⟩
  ihave ⟨W, Z⟩ := zcut (a := c + 28#64) (b := c + 32#64) 4 4 (by bv_omega) $$ P28
  isplitl [W]
  · iexists _; iexact W
  iapply (bytesQ_append _ _ _).2
  isplitl [Z HM]
  · iapply (bytesQ_append _ _ _).2
    isplitl [Z]
    · iexact Z
    rw [List.length_replicate, show c + 32#64 + BitVec.ofNat 64 4 = c + 36#64 by bv_omega]
    iexact HM
  rw [List.length_append, List.length_replicate, hM,
    show c + 32#64 + BitVec.ofNat 64 (4 + 100) = c + 136#64 by bv_omega]
  iexact P136

set_option maxRecDepth 200000 in
/-- The cleared bytes `c + 32 .. c + 144`: the two tokens, `c->fs`, the nesting and padding. -/
theorem xcp_c_z (c : Addr) :
    bytesAt (c + 32#64) rwPerm (List.replicate (8 * 14) 0) ⊢
    tokW (c + 32#64) ∗ tokW (c + 80#64) ∗ word8 (c + 128#64) ∗ nestAt c 0 ∗ word4 (c + 140#64) := by
  iintro Z
  rw [show 8 * 14 = 112 from rfl]
  ihave ⟨T1, Z⟩ := (zeros_split (a := c + 32#64) (b := c + 80#64) 112 48 (by omega)
    (by bv_omega)).1 $$ Z
  rw [show 112 - 48 = 64 from rfl]
  ihave ⟨T2, Z⟩ := (zeros_split (a := c + 80#64) (b := c + 128#64) 64 48 (by omega)
    (by bv_omega)).1 $$ Z
  rw [show 64 - 48 = 8 + 8 from rfl]
  ihave ⟨W8, Z⟩ := zcut (a := c + 128#64) (b := c + 136#64) 8 8 (by bv_omega) $$ Z
  ihave ⟨N, Z⟩ := (zeros_split (a := c + 136#64) (b := c + 140#64) 8 4 (by omega)
    (by bv_omega)).1 $$ Z
  rw [show 8 - 4 = 4 from rfl]
  ihave N := zeros_ptsN 4 $$ N
  ihave Z := zeros_ptsN 4 $$ Z
  ihave T1 := (zeros_slots 6 (c + 32#64) : bytesAt _ rwPerm (List.replicate 48 0) ⊢ _) $$ T1
  ihave T2 := (zeros_slots 6 (c + 80#64) : bytesAt _ rwPerm (List.replicate 48 0) ⊢ _) $$ T2
  ihave T1 := (slots_tokW _).1 $$ T1
  ihave T2 := (slots_tokW _).1 $$ T2
  iframe T1 T2
  isplitl [W8]
  · iexists _; iexact W8
  isplitl [N]
  · unfold nestAt; iexact N
  iexists _; iexact Z

set_option maxRecDepth 200000 in
/-- After the stores to `c`, `c + 16` and `c + 24`: the lexer's state. -/
theorem xcp_c_fin {c src fa : Addr} {bs : List Byte} (V : BitVec 128)
    (h0 : V.extractLsb' 0 64 = src) (h1 : V.extractLsb' 64 64 = src) :
    bytesAt c rwPerm (bytesOf 16 V) ∗ ptsN (c + 16#64) (.own 1) rwPerm 8 fa ∗
      ptsN (c + 24#64) (.own 1) rwPerm 4 1#32 ⊢ cxX c ∗ lxAt c src bs 0 1#32 := by
  rw [xcp_b16 V, h0, h1]
  iintro ⟨B, P16, P24⟩
  ihave ⟨B0, B8⟩ := (bytesQ_append _ _ _).1 $$ B
  ihave B0 := ptsN_of_bytes $$ B0
  ihave B8 := ptsN_of_bytes $$ B8
  unfold cxX lxAt
  isplitl [B0 P16]
  · isplitl [B0]
    · iexists _; iexact B0
    iexists _; iexact P16
  isplitr
  · ipureintro; omega
  rw [bytesOf_length, show src + BitVec.ofNat 64 0 = src by simp]
  iframe

end SafeJIT.X86.Sep
