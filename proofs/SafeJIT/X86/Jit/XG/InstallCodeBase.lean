/-
`install_code` (`0x40bb40`, `src/x86_64/jit.c`): shared definitions — the code bytes, pure
facts (`pageUp`, the `pc_map` bounds) and openers of the generator state.
-/
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.Jit.XFinal
import SafeJIT.X86.Jit.XPcMap
import SafeJIT.X86.Jit.XStart
import SafeJIT.X86.Sep.Intf.LibcSys
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.Sep.Model.Fmt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `install_code`, `0x40bb40`–`0x40bc2c`. -/
def xicCode : List Byte :=
  [0x41, 0x55, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xb9, 0x22, 0x00, 0x00, 0x00,
   0x41, 0x54, 0xba, 0x03, 0x00, 0x00, 0x00, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08,
   0x48, 0x63, 0x6f, 0x10, 0x31, 0xff, 0x48, 0x81, 0xc5, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x81, 0xe5,
   0x00, 0xf0, 0xff, 0xff, 0x48, 0x89, 0xee, 0xe8, 0x64, 0xfb, 0xff, 0xff, 0x48, 0x83, 0xf8, 0xff,
   0x0f, 0x84, 0x95, 0x00, 0x00, 0x00, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x73, 0x08, 0x49, 0x89,
   0xc4, 0x48, 0x89, 0xc7, 0xe8, 0x27, 0xf1, 0xff, 0xff, 0xba, 0x05, 0x00, 0x00, 0x00, 0x48, 0x89,
   0xee, 0x4c, 0x89, 0xe7, 0xe8, 0xe7, 0xfb, 0xff, 0xff, 0x85, 0xc0, 0x75, 0x63, 0xbf, 0x20, 0x00,
   0x00, 0x00, 0xe8, 0xa9, 0xa5, 0xff, 0xff, 0x4c, 0x89, 0x20, 0x49, 0x89, 0xc5, 0x48, 0x89, 0x68,
   0x08, 0x8b, 0x43, 0x10, 0x41, 0x89, 0x45, 0x18, 0x48, 0x8b, 0x03, 0x48, 0x63, 0x78, 0x28, 0x48,
   0xc1, 0xe7, 0x02, 0xe8, 0x88, 0xa5, 0xff, 0xff, 0x48, 0x8b, 0x33, 0x49, 0x89, 0x45, 0x10, 0x8b,
   0x56, 0x28, 0x85, 0xd2, 0x7e, 0x19, 0x48, 0x8b, 0x7b, 0x18, 0x31, 0xd2, 0x0f, 0x1f, 0x40, 0x00,
   0x8b, 0x0c, 0x97, 0x89, 0x0c, 0x90, 0x48, 0x83, 0xc2, 0x01, 0x39, 0x56, 0x28, 0x7f, 0xf1, 0x48,
   0x83, 0xc4, 0x08, 0x4c, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x0f, 0x1f, 0x00,
   0x48, 0x89, 0xee, 0x4c, 0x89, 0xe7, 0xe8, 0x35, 0xfb, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x08, 0x45,
   0x31, 0xed, 0x5b, 0x4c, 0x89, 0xe8, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3]

/-! ## Pure facts -/

theorem xic_pageUp (n : Nat) (hn : n < 2 ^ 29) :
    (BitVec.ofNat 64 n + 0xfff#64) &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pageUp n) := by
  have h1 : ∀ x : BitVec 64, x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by intro x; bv_decide
  rw [h1]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, pageUp, SafeJIT.Proc.pageSize, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem xic_pageUp_lt (n : Nat) (hn : n < 2 ^ 29) : pageUp n < 2 ^ 30 := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xic_pageUp_pos (n : Nat) (h : 0 < n) : 0 < pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xic_pageUp_ge (n : Nat) : n ≤ pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xic_pageUp_mod (n : Nat) : pageUp n % SafeJIT.Proc.pageSize = 0 := by
  unfold pageUp; exact Nat.mul_mod_left _ _

theorem xic_pageUp_idem (n : Nat) : pageUp (pageUp n) = pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xic_buf_pos (i : Jit.JIn) : 0 < (Jit.compile i).buf.length := by
  have h := Jit.xj_traj_buf_le i 0
  simp only [Jit.xjTraj, Jit.xjStart_eq, List.length_append] at h
  have : 0 < Jit.xjEpiB.length := by decide
  omega

theorem xic_ofProt3 : Perm.ofProt (((3#64 : BitVec 64).setWidth 32).signExtend 64) = rwPerm := by decide
theorem xic_ofProt5 : Perm.ofProt (((5#64 : BitVec 64).setWidth 32).signExtend 64) = ⟨true, false, true⟩ := by
  decide

theorem xic_rep_split (n : Nat) : List.replicate (pageUp n) (0 : Byte) =
    List.replicate n 0 ++ List.replicate (pageUp n - n) 0 := by
  rw [List.replicate_append_replicate]; congr 1; unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xic_xm32 : xmSize 32#64 = 32 := by decide

theorem xic_rdi4 (N : Nat) (hN : N ≤ 65535) :
    BitVec.signExtend 64 (BitVec.ofNat 32 N) <<< (2#8 &&& 63#8) = BitVec.ofNat 64 (4 * N) := by
  have h0 : ∀ b : BitVec 32, b < 65536#32 →
      BitVec.signExtend 64 b <<< (2#8 &&& 63#8) = BitVec.setWidth 64 b * 4#64 := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem xic_jle (N : Nat) (h0 : 0 < N) (hN : N ≤ 65535) :
    ¬(BitVec.ofBool (BitVec.ofNat 32 N == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 N).msb ≠ 0) := by
  have h : ∀ b : BitVec 32, b ≠ 0 → b < 65536#32 →
      ¬(BitVec.ofBool (b == 0) = 1#1 ∨ BitVec.ofBool b.msb ≠ 0) := by
    intro b h1 h2; bv_decide
  apply h
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rw [BitVec.lt_def]; simp; omega

theorem xic_jgb (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

theorem xic_jg (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb =
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ k < n := by
  rw [xic_jgb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

theorem xic_shl2 (a : Addr) (k : Nat) (hk : k < 2 ^ 60) :
    a + BitVec.ofNat 64 k <<< 2#2 + 0#64 = a + BitVec.ofNat 64 (4 * k) := by
  have : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    omega
  rw [this]; simp

theorem xic_shl2' (a : Addr) (k : Nat) (hk : k < 2 ^ 60) :
    a + BitVec.ofNat 64 k <<< 2#2 = a + BitVec.ofNat 64 (4 * k) := by
  have := xic_shl2 a k hk; simpa using this

theorem xic_set_step {ws : List (BitVec 32)} {k n : Nat} (hk : k < n) (hn : ws.length = n) :
    (ws.take k ++ List.replicate (n - k) 0).set k ws[k] = ws.take (k + 1) ++ List.replicate (n - (k + 1)) 0 := by
  apply List.ext_getElem (by first | omega | (simp; omega))
  intro t h1 h2
  simp only [List.getElem_set, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_replicate]
  by_cases ht : t = k
  · subst ht; simp; omega
  · rw [if_neg (Ne.symm ht)]
    simp only [List.length_append, List.length_take, List.length_replicate] at h1 h2
    by_cases h3 : t < k
    · rw [dif_pos (by first | omega | (simp; omega)), dif_pos (by first | omega | (simp; omega))]
    · rw [dif_neg (by first | omega | (simp; omega)), dif_neg (by first | omega | (simp; omega))]

theorem xic_zeros (n : Nat) : List.replicate (4 * n) (0 : Byte) = xjI32 (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate, ih, List.replicate_succ]
    simp only [xjI32, List.flatMap_cons]
    rfl

theorem xic_pcMap_len (i : Jit.JIn) : (Jit.compile i).pcMap.length = i.fc.len := by
  rw [(Jit.xj_compile_facts i).1, Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1

/-- The `pc_map` entries are `-1` or code offsets. -/
theorem xic_pcMap_bound (i : Jit.JIn) (hl : (Jit.compile i).buf.length < 2 ^ 31) :
    ∀ v ∈ (Jit.compile i).pcMap, -1 ≤ v ∧ v < 2 ^ 31 := by
  rw [(Jit.xj_compile_facts i).1]
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  have hlen : (Jit.xjLoopEnd i).pcMap.length = i.fc.len := by
    rw [Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1
  obtain ⟨v, hv', h1, h2⟩ := Jit.xjLoopEnd_pcMap i (t := t) (by omega)
  rw [List.getElem?_eq_getElem ht] at hv'
  cases hv'
  refine ⟨h1, ?_⟩
  by_cases h0 : 0 ≤ (Jit.xjLoopEnd i).pcMap[t]
  · obtain ⟨m, -, -, he⟩ := h2 h0
    have := Jit.xj_traj_buf_le i m; omega
  · omega

theorem xic_jcmap (i : Jit.JIn) (pc : Nat) (h : pc < (Jit.compile i).pcMap.length)
    (hb : ∀ v ∈ (Jit.compile i).pcMap, -1 ≤ v) :
    ((Jit.compile i).pcMap.map (BitVec.ofInt 32))[pc]'(by simpa using h) = x86JcMap i pc := by
  unfold x86JcMap
  have h1 := hb _ (List.getElem_mem h)
  simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  split
  · rfl
  · congr 1; omega

/-! ## Resources -/

variable [G : EngineGS]

theorem xic_code : textCode ⊢ codeAt 0x40bb40#64 xicCode := textCode_code (by decide +kernel)

theorem xic_pa {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem xic_ps {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  refine xic_pa.trans ?_
  unfold anyBytes
  iintro ⟨%bs, %hbs, H⟩
  iapply bytes_slots 1 a bs hbs $$ H

/-- Entry `k` of a read-only array of `int`s. -/
theorem xic_ints_disc {p : Addr} {ws : List (BitVec 32)} (k : Nat) (h : k < ws.length) :
    bytesQ p .discard rwPerm (xjI32 ws) ⊢ ptsN (p + BitVec.ofNat 64 (4 * k)) .discard rwPerm 4 ws[k] := by
  have hl : 4 * k + 4 ≤ (xjI32 ws).length := by rw [xg_i32_len]; omega
  have hg : xjI32 ws = (xjI32 ws).take (4 * k) ++ bytesOf 4 ws[k] ++ (xjI32 ws).drop (4 * k + 4) := by
    have := xg_i32_set ws k ws[k] h
    rwa [List.set_getElem_self] at this
  have E := (bytesQ_set_word (dq := .discard) (p := rwPerm) (xjI32 ws) (4 * k) 4 p ws[k] hl).symm
  rw [← hg] at E
  iintro H
  ihave ⟨-, P, -⟩ := E.1 $$ H
  iexact P

theorem xic_mb_open {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ ⌜p.toNat % 16 = 0 ∧ bs.length = n⌝ ∗ bytesAt p rwPerm bs := by
  unfold mblock; iintro ⟨%h, -, -, Hb⟩; isplitr
  · ipureintro; exact ⟨h.1, h.2.2.2⟩
  · iexact Hb

theorem xic_split32 {R : Addr} : bytesAt R rwPerm (List.replicate 32 0) ⊢
    ptsN R (.own 1) rwPerm 8 0 ∗ ptsN (R + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (R + 16#64) (.own 1) rwPerm 8 0 ∗
    ptsN (R + 24#64) (.own 1) rwPerm 4 0 := by
  rw [show List.replicate 32 (0 : Byte) = bytesOf 8 0 ++ (bytesOf 8 0 ++ (bytesOf 8 0 ++ (bytesOf 4 0 ++
    bytesOf 4 0))) by decide]
  iintro H
  ihave ⟨H1, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H2, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H3, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H4, -⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length, ptsN_eq_bytes]
  rw [show R + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = R + 16#64 by bv_omega,
    show R + 16#64 + BitVec.ofNat 64 8 = R + 24#64 by bv_omega]
  iframe

theorem xic_fnlen {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, H, -⟩; iexact H

theorem xic_gbuf_open {p : Addr} {cap : Nat} {bs : List Byte} (hne : bs ≠ []) :
    gbuf p cap bs ⊢ bytesAt p rwPerm bs ∗ (bytesAt p rwPerm bs -∗ gbuf p cap bs) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  have hne' : bs ++ rest ≠ [] := by simp [hne]
  ihave ⟨%hm, Hb, K⟩ := oldBlk_bytes hne' $$ Ho
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ Hb
  iframe HA
  iintro HA
  iexists rest; isplitr; · ipureintro; exact hr
  iapply K $$ %(bs ++ rest) %rfl
  iapply (bytesQ_append _ _ p).2
  iframe

/-- The `JitCode` `R`. -/
theorem xic_jit {i : Jit.JIn} {p : Addr} {fi : FnInfo} {R v pmA : Addr} (hin : x86JitIn fi i)
    (hR : R.toNat % 8 = 0) (hA : pmA.toNat % 4 = 0) (hfit : x86JitFits v (Jit.compile i).buf.length)
    (hb : ∀ x ∈ (Jit.compile i).pcMap, -1 ≤ x) :
    ⊢ ptsN R .discard rwPerm 8 v -∗ ptsN (R + 16#64) .discard rwPerm 8 pmA -∗ codeAt v (Jit.compile i).buf -∗
      bytesQ pmA .discard rwPerm (xjI32 ((Jit.compile i).pcMap.map (BitVec.ofInt 32))) -∗ jitOk p fi R := by
  iintro H0 H16 Hc #Hp
  unfold jitOk; iright; rw [jitCode_x86]
  iexists i, v, pmA
  isplitr; · ipureintro; exact ⟨hin, hR, hA⟩
  isplitl [H0]; · iexact H0
  isplitl [H16]; · iexact H16
  isplitl [Hc]
  · unfold x86JitCode; isplitl; · iexact Hc
    ipureintro; exact hfit
  imodintro
  iintro %pc %hpc
  have hl : pc < (Jit.compile i).pcMap.length := by rw [xic_pcMap_len, hin.1]; exact hpc
  rw [← xic_jcmap i pc hl hb]
  have hl' : pc < ((Jit.compile i).pcMap.map (BitVec.ofInt 32)).length := by simp [hl]
  have E := xic_ints_disc (p := pmA) pc hl'
  iapply E
  iexact Hp

end SafeJIT.X86.Sep
