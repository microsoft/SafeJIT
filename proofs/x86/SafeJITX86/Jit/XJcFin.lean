import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcOut
import SafeJITX86.Sep.Intf.LibcSys
import SafeJITX86.Sep.Intf.Runtime

/-! # The end of `jit_compile` (`0x40c9ce`, or the failure path `0x40b826`)

On success, `jit_compile` `mmap`s `pageUp len` bytes, copies the code there and makes it
read-execute (`xjn_s1`, `xjn_s2`), allocates the `JitCode` (`code`, `size`, `pc_map`,
`len`) and copies `pc_map` into it (`xjn_s3`), and then returns it after freeing the compiler
state (`xjn_s4`, `xjn_out`). If the compilation failed, or `mmap`/`mprotect` did, it returns
`NULL` (`xjn_fail`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false

theorem xjn_pageUp (n : Nat) (hn : n < 2 ^ 29) :
    (BitVec.ofNat 64 n + 0xfff#64) &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pageUp n) := by
  have h1 : ∀ x : BitVec 64, x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by intro x; bv_decide
  rw [h1]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, pageUp, SafeJIT.Proc.pageSize, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem xjn_pageUp_lt (n : Nat) (hn : n < 2 ^ 29) : pageUp n < 2 ^ 30 := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xjn_pageUp_pos (n : Nat) (h : 0 < n) : 0 < pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xjn_pageUp_ge (n : Nat) : n ≤ pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xjn_pageUp_mod (n : Nat) : pageUp n % SafeJIT.Proc.pageSize = 0 := by
  unfold pageUp; exact Nat.mul_mod_left _ _

theorem xjn_pageUp_idem (n : Nat) : pageUp (pageUp n) = pageUp n := by
  unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xjn_buf_pos (i : Jit.JIn) : 0 < (Jit.compile i).buf.length := by
  have h := Jit.xj_traj_buf_le i 0
  simp only [Jit.xjTraj, Jit.xjStart_eq, List.length_append] at h
  have : 0 < Jit.xjEpiB.length := by decide
  omega

theorem xjn_ofProt3 : Perm.ofProt (((3#64 : BitVec 64).setWidth 32).signExtend 64) = rwPerm := by decide
theorem xjn_ofProt5 : Perm.ofProt (((5#64 : BitVec 64).setWidth 32).signExtend 64) = ⟨true, false, true⟩ := by decide

theorem xjn_rep_split (n : Nat) : List.replicate (pageUp n) (0 : Byte) =
    List.replicate n 0 ++ List.replicate (pageUp n - n) 0 := by
  rw [List.replicate_append_replicate]; congr 1; unfold pageUp SafeJIT.Proc.pageSize; omega

theorem xjn_xm32 : xmSize 32#64 = 32 := by decide

theorem xjn_rdi4 (N : Nat) (hN : N ≤ 65535) :
    BitVec.signExtend 64 (BitVec.ofNat 32 N) <<< (2#8 &&& 63#8) = BitVec.ofNat 64 (4 * N) := by
  have h0 : ∀ b : BitVec 32, b < 65536#32 →
      BitVec.signExtend 64 b <<< (2#8 &&& 63#8) = BitVec.setWidth 64 b * 4#64 := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem xjn_jle (N : Nat) (h0 : 0 < N) (hN : N ≤ 65535) :
    ¬(BitVec.ofBool (BitVec.ofNat 32 N == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 N).msb ≠ 0) := by
  have h : ∀ b : BitVec 32, b ≠ 0 → b < 65536#32 →
      ¬(BitVec.ofBool (b == 0) = 1#1 ∨ BitVec.ofBool b.msb ≠ 0) := by
    intro b h1 h2; bv_decide
  apply h
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rw [BitVec.lt_def]; simp; omega

variable [G : EngineGS]

theorem xjn_half {a : Addr} : slots a 1 ⊢ anyBytes a 4 ∗ anyBytes (a + 4#64) 4 := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes]
  have e := (List.take_append_drop 4 (bytesOf 8 w)).symm
  rw [e]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  have h1 : (List.take 4 (bytesOf 8 w)).length = 4 := by simp [bytesOf_length]
  rw [h1]
  unfold anyBytes
  isplitl [H1]
  · iexists List.take 4 (bytesOf 8 w); isplitr; · ipureintro; exact h1
    iexact H1
  · iexists List.drop 4 (bytesOf 8 w); isplitr; · ipureintro; rw [List.length_drop, bytesOf_length]
    iexact H2

theorem xjn_unhalf {a : Addr} : ⊢ anyBytes a 4 -∗ anyBytes (a + 4#64) 4 -∗ slots a 1 := by
  iintro H1 H2
  unfold anyBytes
  icases H1 with ⟨%bs, %h1, H1⟩
  icases H2 with ⟨%cs, %h2, H2⟩
  ihave H := (bytesQ_append bs cs a).2 $$ [H1 H2]
  · rw [h1]; iframe
  iapply bytes_slots 1 a (bs ++ cs) (by simp [h1, h2]) $$ H

theorem xjn_any4 {a : Addr} : anyBytes a 4 ⊢ ∃ w : BitVec (8 * 4), ptsN a (.own 1) rwPerm 4 w := by
  unfold anyBytes
  iintro ⟨%bs, %hl, Hb⟩
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) hl
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

theorem xjn_ab4 {a : Addr} {w : BitVec 32} : bytesAt a rwPerm (bytesOf 4 w) ⊢ anyBytes a 4 :=
  anyBytes_of (bytesOf_length _ _)

theorem xjn_mb_open {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ ⌜p.toNat % 16 = 0 ∧ bs.length = n⌝ ∗ bytesAt p rwPerm bs := by
  unfold mblock; iintro ⟨%h, -, -, Hb⟩; isplitr
  · ipureintro; exact ⟨h.1, h.2.2.2⟩
  · iexact Hb

theorem xjn_split32 {R : Addr} : bytesAt R rwPerm (List.replicate 32 0) ⊢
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

theorem xjn_pb4 {a : Addr} {w : BitVec 32} : bytesAt a rwPerm (bytesOf 4 w) ⊢ ptsN a (.own 1) rwPerm 4 w := by
  rw [ptsN_eq_bytes]

theorem xjn_pb8 {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ ptsN a (.own 1) rwPerm 8 w := by
  rw [ptsN_eq_bytes]

set_option hygiene false in
macro "xjnq" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide))

macro "xjns" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

theorem xjn_fnwf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.1

theorem xjn_fnlen {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, H, -⟩; iexact H

/-- The rest of the frame pieces the debugging output uses. -/
def xjnFrX [EngineGS] (S p : Addr) : IP := iprop(anyBytes (S + 4#64) 4 ∗ slots (S + 8#64) 1 ∗
  slots (S + 0x18#64) 4 ∗ anyBytes (S + 0x38#64) 4 ∗ slots (S + 0x40#64) 4 ∗
  ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗ slots (S - 2056#64) 240)

/-- The frame pieces the success path uses. -/
theorem xjn_frE_open {S : Addr} {f : Regs} {p b : Addr} :
    xjcFrE S f p b ⊢ anyBytes S 4 ∗ ptsN (S + 0x10#64) (.own 1) rwPerm 8 b ∗ anyBytes (S + 0x3c#64) 4 ∗
      slots (S - 136#64) 16 ∗ slots (S - 8#64) 1 ∗ xjnFrX S p ∗
      (anyBytes S 4 -∗ ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ anyBytes (S + 0x3c#64) 4 -∗
        slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ xjnFrX S p -∗ xjcFrE S f p b) := by
  unfold xjcFrE xjcFr1 xjnFrX
  iintro ⟨HS0, HS8, H10, HS18, Hsl, Hfp, Hpad, HS1c0, Hsv⟩
  ihave ⟨Hsl, HW⟩ := (slots_split (b := S - 8#64) 256 1 (by bv_omega)).1 $$ Hsl
  ihave ⟨Hsl, Hm⟩ := (slots_split (b := S - 136#64) 240 16 (by bv_omega)).1 $$ Hsl
  ihave ⟨HA, HB⟩ := (slots_split (b := S + 0x38#64) 4 5 (by bv_omega)).1 $$ HS18
  ihave ⟨HB, HC⟩ := (slots_split (b := S + 0x40#64) 1 4 (by bv_omega)).1 $$ HB
  ihave ⟨HB1, HB2⟩ := xjn_half $$ HB
  ihave ⟨H01, H02⟩ := xjn_half $$ HS0
  rw [show S + 0x38#64 + 4#64 = S + 0x3c#64 by bv_omega]
  isplitl [H01]; · iexact H01
  isplitl [H10]; · iexact H10
  isplitl [HB2]; · iexact HB2
  isplitl [Hm]; · iexact Hm
  isplitl [HW]; · iexact HW
  isplitl [H02 HS8 HA HB1 HC Hfp Hsl]; · iframe
  iintro H01 H10 HB2 Hm HW ⟨H02, HS8, HA, HB1, HC, Hfp, Hsl⟩
  ihave HS0 := xjn_unhalf $$ H01 H02
  rw [← show S + 0x38#64 + 4#64 = S + 0x3c#64 by bv_omega]
  ihave HB := xjn_unhalf $$ HB1 HB2
  ihave HB := slots_cat 1 4 (by bv_omega) $$ HB HC
  ihave HS18 := slots_cat 4 (1 + 4) (by bv_omega) $$ HA HB
  ihave Hsl := slots_cat 240 16 (by bv_omega) $$ Hsl Hm
  ihave Hsl := slots_cat (240 + 16) 1 (by bv_omega) $$ Hsl HW
  iframe

/-- The frame for the debugging output. -/
theorem xjn_dbg_open [HeapGS] {S p : Addr} {n : Nat} {gt : BitVec 32} :
    ⊢ anyBytes S 4 -∗ ptsN (S + 0x3c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ slots (S - 136#64) 16 -∗
      slots (S - 8#64) 1 -∗ xjnFrX S p -∗ ptsN (S + 0x19c#64) (.own 1) rwPerm 4 gt -∗
      xjdFr S p n gt ∗ slots (S - 2056#64) 257 ∗ anyBytes (S + 0x38#64) 4 := by
  unfold xjnFrX xjdFr
  iintro H01 Hx Hm HW ⟨H02, HS8, HA, HB1, HC, Hfp, Hsl⟩ Hg
  ihave HS0 := xjn_unhalf $$ H01 H02
  ihave Hsl := slots_cat 240 16 (by bv_omega) $$ Hsl Hm
  ihave Hsl := slots_cat (240 + 16) 1 (by bv_omega) $$ Hsl HW
  iframe

theorem xjn_dbg_close [HeapGS] {S p : Addr} {n : Nat} {gt : BitVec 32} :
    ⊢ xjdFr S p n gt -∗ slots (S - 2056#64) 257 -∗ anyBytes (S + 0x38#64) 4 -∗
      anyBytes S 4 ∗ ptsN (S + 0x3c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ slots (S - 136#64) 16 ∗
      slots (S - 8#64) 1 ∗ xjnFrX S p ∗ ptsN (S + 0x19c#64) (.own 1) rwPerm 4 gt := by
  unfold xjnFrX xjdFr
  iintro ⟨HS0, HS8, HA, Hx, HC, Hfp, Hg⟩ Hsl HB1
  ihave ⟨H01, H02⟩ := xjn_half $$ HS0
  ihave ⟨Hsl, HW⟩ := (slots_split (b := S - 8#64) 256 1 (by bv_omega)).1 $$ Hsl
  ihave ⟨Hsl, Hm⟩ := (slots_split (b := S - 136#64) 240 16 (by bv_omega)).1 $$ Hsl
  iframe

/-- The parts of the compiler state the success path uses. -/
theorem xjn_st_open [HeapGS] {S pmp b fx : Addr} {s : Jit.JS} (hne : s.buf ≠ []) :
    xjStP (S + 0x60#64) pmp b fx s ⊢ ⌜s.buf.length < 2 ^ 29⌝ ∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗ bytesAt b rwPerm s.buf ∗
      bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 (if s.failed then 1 else 0) ∗
      ptsN (S + 0x19c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.nguardsTotal) ∗
      (ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ bytesAt b rwPerm s.buf -∗
        bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) -∗
        ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 (if s.failed then 1 else 0) -∗
        ptsN (S + 0x19c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.nguardsTotal) -∗ xjStP (S + 0x60#64) pmp b fx s) := by
  unfold xjStP xjBufAt xjPcMap xjFailed xjGuards
  rw [show S + 0x60#64 + 16#64 = S + 0x70#64 by bv_omega, show S + 0x60#64 + 344#64 = S + 0x1b8#64 by bv_omega,
    show S + 0x60#64 + 316#64 = S + 0x19c#64 by bv_omega]
  iintro ⟨⟨%cap, %hbc, Hb8, Hb16, Hb20, Hgb⟩, ⟨Hpp, Hpm⟩, Hfix, Hde, ⟨%vs, %hvs, Hgv, Hgn, Hgt⟩, Hty, Hfl⟩
  ihave ⟨Hbs, Kb⟩ := xjf_gbuf_open hne $$ Hgb
  ihave ⟨Hp, Kp⟩ := xjf_mblock_open $$ Hpm
  isplitr; · ipureintro; exact hbc.2
  isplitl [Hb16]; · iexact Hb16
  isplitl [Hbs]; · iexact Hbs
  isplitl [Hp]; · iexact Hp
  isplitl [Hfl]; · iexact Hfl
  isplitl [Hgt]; · iexact Hgt
  iintro Hb16 Hbs Hp Hfl Hgt
  ihave Hgb := Kb $$ Hbs
  ihave Hpm := Kp $$ Hp
  isplitl [Hb8 Hb16 Hb20 Hgb]
  · iexists cap; isplitr; · ipureintro; exact hbc
    iframe
  iframe
  ipureintro; exact hvs

omit G in
theorem xjn_pcMap_len (i : Jit.JIn) : (Jit.compile i).pcMap.length = i.fc.len := by
  rw [(Jit.xj_compile_facts i).1, Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1

omit G in
theorem xjn_jcmap (i : Jit.JIn) (pc : Nat) (h : pc < (Jit.compile i).pcMap.length)
    (hb : ∀ v ∈ (Jit.compile i).pcMap, -1 ≤ v) :
    ((Jit.compile i).pcMap.map (BitVec.ofInt 32))[pc]'(by simpa using h) = x86JcMap i pc := by
  unfold x86JcMap
  have h1 := hb _ (List.getElem_mem h)
  simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  split
  · rfl
  · congr 1; omega

/-- The `JitCode` `R`. -/
theorem xjn_jit {i : Jit.JIn} {p : Addr} {fi : FnInfo} {R v pmA : Addr} (hin : x86JitIn fi i)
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
  have hl : pc < (Jit.compile i).pcMap.length := by rw [xjn_pcMap_len, hin.1]; exact hpc
  rw [← xjn_jcmap i pc hl hb]
  iapply xjn_ints_disc pc (by first | done | simpa using hl) $$ Hp

variable [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds mmap_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds mprotect_spec.Stmt] [SafeJIT.Holds munmap_spec.Stmt]
  [SafeJIT.Holds xmalloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
theorem xjn_s1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S : Addr} {n : Nat} {fl : Bool} {os : OS}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c9ce#64) (h4 : (g .GPR)[4]! = S) (hn : n < 2 ^ 29) (hn0 : 0 < n) :
    ⊢ codeAt 0x40c9ce#64 xjcMapCode -∗ textCode -∗
      ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 (if fl then 1 else 0) -∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      anyBytes (S + 0x3c#64) 4 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ errno -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b826#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = (g .GPR)[5]! ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]!⌝ -∗
        ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 (if fl then 1 else 0) -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        anyBytes (S + 0x3c#64) 4 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ errno -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) ∧
      (∀ g' v, ⌜fl = false ∧ Cfg g' ∧ g' .RIP = 0x40ca21#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = (g .GPR)[5]! ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ (g' .GPR)[0]! = v ∧
          (g' .GPR)[3]! = v ∧ (g' .GPR)[12]! = BitVec.ofNat 64 n ∧
          (g' .GPR)[13]! = BitVec.ofNat 64 (pageUp n) ∧ MmapOk v (pageUp n)⌝ -∗
        ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 (if fl then 1 else 0) -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        ptsN (S + 0x3c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ slots (S - 8#64) 1 -∗ osIs os -∗ errno -∗
        bytesAt v rwPerm (List.replicate (pageUp n) 0) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hf Hl Hx Hr Hos Her KK
  generalize hG : g .GPR = G0 at *
  cases fl
  case true =>
    rw [if_pos rfl, ptsN_eq_bytes 1 _ 1]
    xstep Hc with Hf (v := 1)
    all_goals try (rw [h4])
    all_goals try pside
    xstep Hc
    xstep Hc
    rw [if_pos (by decide)] at hrip
    rw [← ptsN_eq_bytes 1 _ 1]
    icases KK with ⟨Kf, -⟩
    iapply Kf $$ %f %⟨hcfg, hrip, by xjnr; exact h4, by xjnr, by xjnr, by xjnr⟩ Hf Hl Hx Hr Hos Her
  case false =>
    rw [if_neg (by decide), ptsN_eq_bytes 1 _ 0]
    xstep Hc with Hf (v := 0)
    all_goals try (rw [h4])
    all_goals try pside
    xstep Hc
    xstep Hc
    rw [if_neg (by decide)] at hrip
    rw [← ptsN_eq_bytes 1 _ 0]
    have r4 : (f .GPR)[4]! = S := by xjnr; exact h4
    clear hzf hsf hpf hcf hof hzmm
    generalize hG1 : f .GPR = G1 at *
    have hk1 : ∀ i, i ≠ 0 → G1[i]! = G0[i]! := by intro i hi; rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)
    clear hgpr
    rw [ptsN_eq_bytes 4 (S + 0x70#64) (BitVec.ofNat 32 n)]
    xstep Hc with Hl (v := BitVec.ofNat 32 n)
    all_goals try (rw [r4])
    all_goals try pside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have e12 : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := cs_sext_ofNat (by omega)
    rw [e12] at hgpr
    have t12 : gpr32 f 12 = BitVec.ofNat 32 n := by
      simp only [gpr32]; xjnr; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have r4b : (f .GPR)[4]! = S := by xjnr; rw [hk1 4 (by decide), h4]
    ihave ⟨%w, Hx⟩ := xjn_any4 $$ Hx
    rw [ptsN_eq_bytes 4 (S + 0x3c#64) w]
    xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 n))
    all_goals try (rw [r4])
    all_goals try (rw [t12])
    all_goals try pside
    xstep Hc
    xstep Hc
    rw [xjn_pageUp n hn] at hgpr
    have r4c : (f .GPR)[4]! = S := by xjnr; exact r4
    clear hzf hsf hpf hcf hof hzmm
    have hgprA := hgpr
    generalize hG2 : f .GPR = G2 at *
    ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
    rw [ptsN_eq_bytes 8 (S - 8#64) w8]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ca14#64 := ⟨_, rfl⟩
    xstep Hc with HW writes (bytesOf 8 ra1)
    all_goals try (rw [r4c])
    all_goals try (rw [show G2[4]! - 8 = S - 8#64 by rw [r4c]; rfl])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword]
    have M := mmap_spec (E := E) (Φ := Φ) (os := os) (sp := S - 8#64) (ra := ra1) (dq' := .own 1)
      (pm' := rwPerm) hcfg (by rw [hrip]) (by xjnr; rw [r4c]; rfl) (by xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide)
      (by xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp; have := xjn_pageUp_pos n hn0; have := xjn_pageUp_lt n hn; omega)
      (by xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide) (by xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide) (by xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide) rfl
    iapply M $$ Ht Hos Her HW
    have e2 : (f .GPR)[2]! = 3#64 := by
      xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have e6 : (f .GPR)[6]!.toNat = pageUp n := by
      xjnr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have := xjn_pageUp_lt n hn; simp; omega
    rw [e6, e2, xjn_ofProt3]; try rw [xjn_pageUp_idem]
    iintro %f' %v %L %⟨hc', hr', h0', h4', hk', hres⟩ Hb Hos Her HW
    have k5 : (f' .GPR)[5]! = G0[5]! := by
      rw [hk' 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hgprA]
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk1 5 (by decide)
    have k14 : (f' .GPR)[14]! = G0[14]! := by
      rw [hk' 14 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hgprA]
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk1 14 (by decide)
    have k15 : (f' .GPR)[15]! = G0[15]! := by
      rw [hk' 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hgprA]
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk1 15 (by decide)
    have k12 : (f' .GPR)[12]! = BitVec.ofNat 64 n := by
      rw [hk' 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hgprA]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have k13 : (f' .GPR)[13]! = BitVec.ofNat 64 (pageUp n) := by
      rw [hk' 13 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hgprA]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have k4 : (f' .GPR)[4]! = S := by rw [h4']; bv_omega
    rw [hra1] at hr'
    clear hk' hgpr hgprA hk1 hrip hcfg hra1
    clear hzf hsf hpf hcf hof hzmm
    generalize hG3 : f' .GPR = G3 at *
    xstep Hc
    xstep Hc
    xstep Hc
    simp only [hG3, h0'] at hrip
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8#64) ra1]
    try rw [← ptsN_eq_bytes 4 (S + 0x70#64)]
    try rw [← ptsN_eq_bytes 4 (S + 0x3c#64)]
    try ihave Hx := xjn_pb4 $$ Hx
    ihave Hr := xjn_ps $$ HW
    rcases hres with ⟨rfl, rfl⟩ | ⟨hmo, rfl⟩
    · rw [if_pos (by decide)] at hrip
      ihave Hx := xjn_pa $$ Hx
      icases KK with ⟨Kf, -⟩
      iapply Kf $$ %f %⟨hcfg, hrip, by xjnr; exact k4, by xjnr; exact k5, by xjnr; exact k14,
        by xjnr; exact k15⟩ Hf Hl Hx Hr Hos Her
    · have hne : v ≠ -1 := by
        intro h; subst h; have h2 := hmo.2; have h3 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        simp only [SafeJIT.X86.Sys.userTop, SafeJIT.Proc.pageSize] at h2; omega
      have hz : (v - 18446744073709551615#64 == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hne; bv_omega
      rw [hz, if_neg (by decide)] at hrip
      icases KK with ⟨-, Ko⟩
      rw [xjn_pageUp_idem] at hmo ⊢
      iapply Ko $$ %f %v %⟨rfl, hcfg, hrip, by xjnr; exact k4, by xjnr; exact k5, by xjnr; exact k14,
        by xjnr; exact k15, by xjnr; exact h0', by xjnr; exact h0', by xjnr; exact k12, by xjnr; exact k13, hmo⟩
        Hf Hl Hx Hr Hos Her Hb

set_option maxHeartbeats 4000000 in
theorem xjn_s2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S v b : Addr} {n : Nat} {bs : List Byte}
    {dqb : DFrac} {pmb : Perm} {os : OS}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca21#64) (h4 : (g .GPR)[4]! = S) (h0 : (g .GPR)[0]! = v)
    (h3 : (g .GPR)[3]! = v) (h12 : (g .GPR)[12]! = BitVec.ofNat 64 n)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 (pageUp n)) (hmo : MmapOk v (pageUp n)) (hn : n < 2 ^ 29)
    (hbl : bs.length = n) (hpb : pmb.r = true) :
    ⊢ codeAt 0x40c9ce#64 xjcMapCode -∗ codeAt 0x40d588#64 xjcUnmapCode -∗ textCode -∗
      ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ bytesQ b dqb pmb bs -∗
      bytesAt v rwPerm (List.replicate (pageUp n) 0) -∗ slots (S - 8#64) 1 -∗ osIs os -∗ errno -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b826#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = (g .GPR)[5]! ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]!⌝ -∗
        ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ bytesQ b dqb pmb bs -∗ slots (S - 8#64) 1 -∗
        osIs os -∗ errno -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) ∧
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ca49#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = (g .GPR)[5]! ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ (g' .GPR)[3]! = v ∧
          (g' .GPR)[12]! = BitVec.ofNat 64 n ∧ (g' .GPR)[13]! = BitVec.ofNat 64 (pageUp n) ∧ (g' .GPR)[0]! = 0⌝ -∗
        ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ bytesQ b dqb pmb bs -∗
        bytesAt v ⟨true, false, true⟩ (bs ++ List.replicate (pageUp n - n) 0) -∗ slots (S - 8#64) 1 -∗
        osIs os -∗ errno -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hu #Ht Hb0 Hbs Hv Hr Hos Her KK
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 0x10#64) b]
  xstep Hc with Hb0 (v := b)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [← ptsN_eq_bytes 8 (S + 0x10#64) b]
  have r4 : (f .GPR)[4]! = S := by xjnq; exact h4
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ca31#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [r4])
  all_goals try (rw [show G1[4]! - 8 = S - 8#64 by rw [r4]; rfl])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword]
  rw [xjn_rep_split n]
  ihave ⟨Hv1, Hv2⟩ := (bytesQ_append _ _ v).1 $$ Hv
  have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [r4]; rfl
  have k6 : (f .GPR)[6]! = b := by xjnq; rw [hgprA]; xjns
  have k7 : (f .GPR)[7]! = v := by xjnq; rw [hgprA]; xjns; exact h0
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := bs) (ds := List.replicate n 0) (ra := ra1) (dq := dqb)
    (dq' := .own 1) (pm := pmb) (pd := rwPerm) (pm' := rwPerm) hcfg (by rw [hrip])
    (by xjnq; rw [hgprA]; xjns; rw [h12, hbl]; simp; omega) (by simp [hbl]) hpb ⟨rfl, rfl⟩ rfl
  rw [k4, k6, k7] at M
  iapply M $$ Ht Hbs Hv1 HW
  iintro %f3 %⟨hc3, hr3, r1, r8, hg3⟩ Hbs Hv1 HW
  rw [k6, k7]
  have q : ∀ i, i ≠ 0 → i ≠ 8 → i ≠ 1 → i ≠ 4 → i ≠ 6 → i ≠ 2 → i ≠ 7 → (f3 .GPR)[i]! = G0[i]! := by
    intro i a0 a8 a1 a4 a6 a2 a7
    rw [hg3, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a1),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm a8), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a0), hgpr,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm a4), hgprA, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a7),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm a2), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a6)]
  have q4 : (f3 .GPR)[4]! = S := by rw [hg3]; xjns; bv_omega
  have q3 := q 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q5 := q 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q12 := q 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q13 := q 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q14 := q 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q15 := q 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3] at q3; rw [h12] at q12; rw [h13] at q13
  rw [hra1] at hr3
  clear q hg3 hgpr hgprA hcfg hrip k4 k6 k7 hra1 M
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by xjnq; exact q4
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ca41#64 := ⟨_, rfl⟩
  rw [← bytesOf_qword]
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [r4])
  all_goals try (rw [show G4[4]! - 8 = S - 8#64 by rw [r4]; rfl])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword]
  have e : (List.replicate n (0 : Byte)).length = bs.length := by simp [hbl]
  rw [e]
  ihave Hv := (bytesQ_append _ _ v).2 $$ [Hv1 Hv2]
  · iframe
  have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [r4]; rfl
  have k2 : (f .GPR)[2]! = 5#64 := by xjnq; rw [hgprA]; xjns
  have k7 : (f .GPR)[7]! = v := by xjnq; rw [hgprA]; xjns; exact q3
  have hpg := xjn_pageUp_mod n
  have M := mprotect_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (p := rwPerm) (bs := bs ++ List.replicate (pageUp n - n) 0) hcfg (by rw [hrip])
    (by xjnq; rw [hgprA]; xjns; rw [q3]; exact hmo.1)
    (by xjnq; rw [hgprA]; xjns; rw [q13]; simp [hbl]; have := xjn_pageUp_lt n hn; have := xjn_pageUp_ge n; omega)
    (by simp [hbl]; have := xjn_pageUp_ge n; rw [show n + (pageUp n - n) = pageUp n by omega]; exact hpg) rfl
  rw [k4, k7] at M
  iapply M $$ Ht Hos Her Hv HW
  rw [k2, xjn_ofProt5]
  iintro %f5 %⟨hc5, hr5, h45, hk5⟩ ⟨%p', %hp, Hv, Hos, Her⟩ HW
  have u : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = (f3 .GPR)[i]! := by
    intro i hi; rw [hk5 i hi, hgpr, hgprA]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  have u4 : (f5 .GPR)[4]! = S := by rw [h45]; bv_omega
  have u3 := (u 3 (by decide)).trans q3
  have u5 := (u 5 (by decide)).trans q5
  have u12 := (u 12 (by decide)).trans q12
  have u13 := (u 13 (by decide)).trans q13
  have u14 := (u 14 (by decide)).trans q14
  have u15 := (u 15 (by decide)).trans q15
  rw [hra2] at hr5
  clear u hk5 h45 q3 q5 q12 q13 q14 q15 q4 hgpr hgprA hcfg hrip k4 k2 k7 M hra2 hc3 hr3
  xstep Hc
  xstep Hc
  rcases hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
  · rw [if_pos (by simp only [gpr32]; rw [he]; decide)] at hrip
    clear hzf hsf hpf hcf hof hzmm
    xstep Hu
    xstep Hu
    have r4 : (f .GPR)[4]! = S := by rw [hgpr]; xjns; exact u4
    have hgprA := hgpr
    clear hzf hsf hpf hcf hof hzmm
    generalize hG6 : f .GPR = G6 at *
    obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d593#64 := ⟨_, rfl⟩
    rw [← bytesOf_qword]
    xstep Hu with HW writes (bytesOf 8 ra3)
    all_goals try (rw [r4])
    all_goals try (rw [show G6[4]! - 8 = S - 8#64 by rw [r4]; rfl])
    all_goals try (subst hra3; mside)
    rw [bytesOf_qword]
    have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [r4]; rfl
    have k7 : (f .GPR)[7]! = v := by xjnq; rw [hgprA]; xjns; exact u3
    have M := munmap_spec (E := E) (Φ := Φ) (os := os) (ra := ra3) (dq' := .own 1) (pm' := rwPerm)
      (p := rwPerm) (bs := bs ++ List.replicate (pageUp n - n) 0) hcfg (by rw [hrip])
      (by xjnq; rw [hgprA]; xjns; rw [u3]; exact hmo.1)
      (by xjnq; rw [hgprA]; xjns; rw [u13]; simp [hbl]; have := xjn_pageUp_lt n hn; have := xjn_pageUp_ge n; omega)
      (by simp [hbl]; have := xjn_pageUp_ge n; rw [show n + (pageUp n - n) = pageUp n by omega]; exact hpg) rfl
    rw [k4, k7] at M
    iapply M $$ Ht Hos Her Hv HW
    iintro %f7 %⟨hc7, hr7, h47, hk7⟩ ⟨%bs', %-, -, Hos, Her⟩ HW
    have w : ∀ i ∈ calleeSaved, (f7 .GPR)[i]! = (f5 .GPR)[i]! := by
      intro i hi; rw [hk7 i hi, hgpr, hgprA]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
    have w4 : (f7 .GPR)[4]! = S := by rw [h47]; bv_omega
    have w5 := (w 5 (by decide)).trans u5
    have w14 := (w 14 (by decide)).trans u14
    have w15 := (w 15 (by decide)).trans u15
    rw [hra3] at hr7
    clear w hk7 h47 hgpr hgprA hcfg hrip k4 k7 M hra3
    xstep Hu
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8#64) ra3]
    ihave Hr := xjn_ps $$ HW
    icases KK with ⟨Kf, -⟩
    iapply Kf $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact w4, by rw [hgpr]; exact w5, by rw [hgpr]; exact w14,
      by rw [hgpr]; exact w15⟩ Hb0 Hbs Hr Hos Her
  · rw [if_neg (by simp only [gpr32]; rw [he]; decide)] at hrip
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8#64) ra2]
    ihave Hr := xjn_ps $$ HW
    icases KK with ⟨-, Ko⟩
    iapply Ko $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact u4, by rw [hgpr]; exact u5, by rw [hgpr]; exact u14,
      by rw [hgpr]; exact u15, by rw [hgpr]; exact u3, by rw [hgpr]; exact u12, by rw [hgpr]; exact u13,
      by first | (rw [hgpr]; exact he) | exact he | (rw [hgpr]; simp_all)⟩ Hb0 Hbs Hv Hr Hos Her

set_option maxHeartbeats 8000000 in
theorem xjn_s3 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S p pmp v : Addr} {N : Nat}
    {ws : List (BitVec 32)} {os : OS} {pm : Perm} {x : BitVec 32}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca49#64) (h4 : (g .GPR)[4]! = S) (h3 : (g .GPR)[3]! = v)
    (h14 : (g .GPR)[14]! = p) (h5 : (g .GPR)[5]! = pmp) (h0 : (g .GPR)[0]! = 0) (hws : ws.length = N) (hN : N ≤ 65535)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40c9ce#64 xjcMapCode -∗ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗
      ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 N) -∗
      anyBytes S 4 -∗ ptsN (S + 0x3c#64) (.own 1) rwPerm 4 x -∗ slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bytesAt pmp rwPerm (xjI32 ws) -∗
      (∀ g' R pmA, ⌜Cfg g' ∧ g' .RIP = 0x40caa1#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = pmp ∧
          (g' .GPR)[14]! = p ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ (g' .GPR)[12]! = R ∧ R.toNat % 8 = 0 ∧
          pmA.toNat % 4 = 0 ∧ (g' .GPR)[10]!.setWidth 32 = 0#32⌝ -∗
        ptsN R (.own 1) rwPerm 8 v -∗ ptsN (R + 16#64) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (xjI32 ws) -∗ bytesAt pmp rwPerm (xjI32 ws) -∗
        anyBytes S 4 -∗ ptsN (S + 0x3c#64) (.own 1) rwPerm 4 x -∗ slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗
        osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #Hrt #HΦ #Hl HS Hx Hm Hr Hos Hst Her HA Hp K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by xjnq; exact h4
  ihave ⟨%w, HS⟩ := xjn_any4 $$ HS
  rw [ptsN_eq_bytes 4 S w]
  have e0 : gpr32 f 0 = 0#32 := by unfold gpr32; xjnq; rw [h0]; rfl
  xstep Hc with HS writes (bytesOf 4 (gpr32 f 0))
  all_goals try (rw [r4])
  all_goals try (rw [h4])
  all_goals try pside
  rw [e0]
  have r4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have q3 : (f .GPR)[3]! = v := by xjnq; exact h3
  have q5 : (f .GPR)[5]! = pmp := by xjnq; exact h5
  have q14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have q15 : (f .GPR)[15]! = G0[15]! := by xjnq
  have q7 : (f .GPR)[7]! = 32#64 := by xjnq
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ca56#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [r4])
  all_goals try (rw [show G1[4]! - 8 = S - 8#64 by rw [r4]; rfl])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword]
  have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [r4]; rfl
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]) rfl hpm
  rw [k4, show S - 8#64 - 128 = S - 136#64 by bv_omega] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  have k7 : (f .GPR)[7]! = 32#64 := by xjnq; exact q7
  rw [k7, xjn_xm32]
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨HR, HA, Hm, Hos, Hst, Her⟩ HW
  ihave ⟨%hR, HR⟩ := xjn_mb_open $$ HR
  ihave ⟨HR0, HR8, HR16, HR24⟩ := xjn_split32 $$ HR
  obtain ⟨R, hR0⟩ : ∃ R, (f2 .GPR)[0]! = R := ⟨_, rfl⟩
  rw [hR0] at hR
  rw [hR0]
  have cs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := by
    intro i hi; rw [hk2 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  have s3 := (cs 3 (by decide)).trans q3
  have s5 := (cs 5 (by decide)).trans q5
  have s14 := (cs 14 (by decide)).trans q14
  have s15 := (cs 15 (by decide)).trans q15
  have s4 : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  rw [hra1] at hr2
  clear cs hk2 h42 hgpr hgprA hcfg hrip k4 k7 M hra1 q3 q5 q14 q15 q7 r4
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc with Hl (v := BitVec.ofNat 32 N)
  all_goals try (rw [s14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 N)]
  have t0 : (f .GPR)[0]! = R := by xjnq; exact hR0
  have t3 : (f .GPR)[3]! = v := by xjnq; exact s3
  rw [ptsN_eq_bytes 8 R 0]
  xstep Hc with HR0 writes (bytesOf 8 v)
  all_goals try (rw [t0])
  all_goals try (rw [t3])
  all_goals try (rw [hR0])
  all_goals try (rw [s3])
  all_goals try mside
  xstep Hc
  have u0 : (f .GPR)[0]! = R := by xjnq; exact hR0
  have u4 : (f .GPR)[4]! = S := by xjnq; exact s4
  rw [ptsN_eq_bytes 8 (R + 8#64) 0]
  xstep Hc with HR8 writes (bytesOf 8 ((f .GPR)[13]!))
  all_goals try (rw [u0])
  all_goals try (rw [hR0])
  all_goals try mside
  rw [ptsN_eq_bytes 4 (S + 0x3c#64) x]
  xstep Hc with Hx (v := x)
  all_goals try (rw [u4])
  all_goals try (rw [s4])
  all_goals try pside
  xstep Hc
  have v12 : (f .GPR)[12]! = R := by xjnq; exact hR0
  have v4 : (f .GPR)[4]! = S := by xjnq; exact s4
  have v7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * N) := by xjnq; exact xjn_rdi4 N hN
  have v5 : (f .GPR)[5]! = pmp := by xjnq; exact s5
  have v14 : (f .GPR)[14]! = p := by xjnq; exact s14
  have v15 : (f .GPR)[15]! = G0[15]! := by xjnq; exact s15
  clear hpost4
  rw [ptsN_eq_bytes 4 (R + 24#64) 0]
  xstep Hc with HR24 writes (bytesOf 4 (gpr32 f 0))
  all_goals try (rw [v12])
  all_goals try (rw [hR0])
  all_goals try pside
  iclear HR24
  have w4 : (f .GPR)[4]! = S := by xjnq; exact s4
  have w7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * N) := by xjnq; exact xjn_rdi4 N hN
  have w5 : (f .GPR)[5]! = pmp := by xjnq; exact s5
  have w12 : (f .GPR)[12]! = R := by xjnq; exact hR0
  have w14 : (f .GPR)[14]! = p := by xjnq; exact s14
  have w15 : (f .GPR)[15]! = G0[15]! := by xjnq; exact s15
  clear hzf hsf hpf hcf hof hzmm
  have hgprB := hgpr
  generalize hG3 : f .GPR = G3 at *
  rw [← bytesOf_qword]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ca76#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [w4])
  all_goals try (rw [show G3[4]! - 8 = S - 8#64 by rw [w4]; rfl])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [w4]; rfl
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]) rfl hpm
  rw [k4, show S - 8#64 - 128 = S - 136#64 by bv_omega] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * N) := by xjnq; exact w7
  rw [k7]
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ ⟨HP, HA, Hm, Hos, Hst, Her⟩ HW
  ihave ⟨%hP, HP⟩ := xjn_mb_open $$ HP
  obtain ⟨PA, hPA⟩ : ∃ a, (f3 .GPR)[0]! = a := ⟨_, rfl⟩
  rw [hPA] at hP
  rw [hPA]
  have cs : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi; rw [hk3 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  have x5 := (cs 5 (by decide)).trans w5
  have x12 := (cs 12 (by decide)).trans w12
  have x14 := (cs 14 (by decide)).trans w14
  have x15 := (cs 15 (by decide)).trans w15
  have x4 : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  rw [hra2] at hr3
  clear cs hk3 h43 hgpr hgprB hcfg hrip k4 k7 M hra2 w4 w5 w7 w12 w14 w15 v4 v5 v7 v12 v14 v15
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc with Hl (v := BitVec.ofNat 32 N)
  all_goals try (rw [x14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc
  have y4 : (f .GPR)[4]! = S := by xjnq; exact x4
  xstep Hc with HS (v := 0#32)
  all_goals try (rw [y4])
  all_goals try (rw [x4])
  all_goals try pside
  ihave HS := xjn_ab4 $$ HS
  have y10 : (f .GPR)[10]!.setWidth 32 = 0#32 := by xjnq <;> first | rfl | simp | bv_decide
  have y12 : (f .GPR)[12]! = R := by xjnq; exact x12
  have y0 : (f .GPR)[0]! = PA := by xjnq; exact hPA
  rw [ptsN_eq_bytes 8 (R + 16#64) 0]
  xstep Hc with HR16 writes (bytesOf 8 PA)
  all_goals try (rw [y12])
  all_goals try (rw [x12])
  all_goals try (rw [y0])
  all_goals try (rw [hPA])
  all_goals try mside
  have e1 : gpr32 f 1 = BitVec.ofNat 32 N := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have z4 : (f .GPR)[4]! = S := by xjnq; exact x4
  have z5 : (f .GPR)[5]! = pmp := by xjnq; exact x5
  have z12 : (f .GPR)[12]! = R := by xjnq; exact x12
  have z14 : (f .GPR)[14]! = p := by xjnq; exact x14
  have z15 : (f .GPR)[15]! = G0[15]! := by xjnq; exact x15
  have z0 : (f .GPR)[0]! = PA := by xjnq; exact hPA
  have z10 : (f .GPR)[10]!.setWidth 32 = 0#32 := by xjnq <;> exact y10
  have z2 : (f .GPR)[2]! = 0#64 := by xjnq
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G5 at *
  xstep Hc
  xstep Hc
  rw [e1] at hrip
  have hF : f .GPR = G5 := hgpr
  rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8#64) ra2]
  ihave HW := xjn_ps $$ HW
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [if_pos (by decide)] at hrip
    have hw0 : ws = [] := List.eq_nil_of_length_eq_zero hws
    subst hw0
    ihave Hpe : bytesAt PA rwPerm (xjI32 []) $$ []
    · simp only [xjI32, List.flatMap_nil, bytesQ_nil]; iempintro
    ihave HR0 := xjn_pb8 $$ HR0
    ihave HR16 := xjn_pb8 $$ HR16
    iapply K $$ %f %R %PA %⟨hcfg, hrip, by rw [hF]; exact z4, by rw [hF]; exact z5, by rw [hF]; exact z14,
      by rw [hF]; exact z15, by rw [hF]; exact z12, by omega, by omega, by rw [hF]; exact z10⟩ HR0 HR16 Hpe Hp HS Hx Hm HW Hos Hst Her HA
  · rw [if_neg (xjn_jle N hN0 hN)] at hrip
    xstep Hc
    have hF2 : f .GPR = G5 := by first | exact hgpr | (rw [hgpr]; exact hF)
    have hxs : xmSize (BitVec.ofNat 64 (4 * N)) = 4 * N := by
      unfold xmSize; rw [if_neg]; · simp; omega
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [hxs, show List.replicate (4 * N) (0 : Byte) = xjI32 (ws.take 0 ++ List.replicate (N - 0) 0) by
      simp only [List.take_zero, List.nil_append, Nat.sub_zero]; exact xjn_zeros N]
    iapply xjn_loop hws hN N 0 f (by omega) hN0 hcfg hrip (by rw [hF2]; exact z5) (by rw [hF2]; exact z0)
      (by rw [hF2]; exact z2) (by rw [hF2]; exact z14) $$ Hc Hl Hp HP
    iintro %g' %⟨hc', hr', hk'⟩ Hp HP
    ihave HR0 := xjn_pb8 $$ HR0
    ihave HR16 := xjn_pb8 $$ HR16
    have gk : ∀ i, i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = G5[i]! := by
      intro i h1 h2; rw [hk' i h1 h2, hF2]
    iapply K $$ %g' %R %PA %⟨hc', hr', by rw [gk 4 (by decide) (by decide)]; exact z4,
      by rw [gk 5 (by decide) (by decide)]; exact z5, by rw [gk 14 (by decide) (by decide)]; exact z14,
      by rw [gk 15 (by decide) (by decide)]; exact z15, by rw [gk 12 (by decide) (by decide)]; exact z12,
      by omega, by omega, by rw [gk 10 (by decide) (by decide)]; exact z10⟩ HR0 HR16 HP Hp HS Hx Hm HW Hos Hst Her HA

omit G in
theorem xjn_pv (i : Jit.JIn) (hl : (Jit.compile i).buf.length < 2 ^ 31) :
    (∀ (t : Nat) (w : Int), (Jit.compile i).pcMap[t]? = some w → 0 ≤ w →
      w ≤ (Jit.compile i).buf.length ∧ 0 ≤ i.fc.depthAt t) ∧
    (∀ w ∈ (Jit.compile i).pcMap, -1 ≤ w ∧ w < 2 ^ 31) := by
  have hb := xjf_pcMap_bound i hl
  rw [← (Jit.xj_compile_facts i).1] at hb
  refine ⟨fun t w ht hw => ?_, hb⟩
  have htl : t < i.fc.len := by
    rw [← xjn_pcMap_len i]; exact (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨v, hv, -, h2⟩ := Jit.xjLoopEnd_pcMap i htl
  rw [(Jit.xj_compile_facts i).1, hv] at ht
  cases ht
  obtain ⟨m, -, hd, he⟩ := h2 hw
  have := Jit.xj_traj_buf_le i m
  exact ⟨by omega, hd⟩

variable [SafeJIT.Holds xjc_ftr.Stmt] [SafeJIT.Holds xjc_dbg.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40caa1`: the debugging output (`xjc_dbg`), then return `R`. -/
theorem xjn_s4 {E : CoPset} {Φ : Byte → IP} {g f0 : Regs} {pm : Perm} {S p pmp b fx R v ra Ee : Addr}
    {ob : List Byte} {fi : FnInfo} {pc : Perm} {C : List Byte} {P : List Int} {gt : BitVec 32} {nj : Nat}
    {s : Jit.JS} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40caa1#64) (hS : (g .GPR)[4]! = S) (hT : S = xjcS (f0 .GPR)[4]!)
    (hal : (f0 .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * jcW ≤ (f0 .GPR)[4]!.toNat)
    (h5 : (g .GPR)[5]! = pmp) (h10 : (g .GPR)[10]!.setWidth 32 = 0#32) (h12 : (g .GPR)[12]! = R)
    (h14 : (g .GPR)[14]! = p) (h15 : (g .GPR)[15]! = fx) (hpr' : pm'.r = true)
    (hpc : pc.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ codeAt 0x40b826#64 xjcOutCode -∗ textCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗
      □ objAt p (.fn fi) -∗ □ ptsN R .discard rwPerm 8 v -∗ □ bytesQ v .discard pc C -∗
      xjdFr S p C.length gt -∗ slots (S - 2056#64) 257 -∗
      slots ((f0 .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      (bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ xjdFr S p C.length gt -∗
        slots (S - 2056#64) 257 -∗ xjcFrE S f0 p b ∗ xjStP (S + 0x60#64) pmp b fx s) -∗
      bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet (f0 .GPR) (f0 .GPR)[4]! ra f' ∧ (f' .GPR)[0]! = R⌝ -∗
        slots ((f0 .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗
        slots ((f0 .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) -∗ rtWorld -∗ globalsInv -∗
        joinSt nj -∗ bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #HC #HΦ #Hro #Hob #HR #Hcd Hfr Hsl Hlow HW Hg Hj Hp KF Hra K
  have hS16 : S.toNat % 16 = 0 := by subst hT; unfold xjcS; unfold jcW at hsl; bv_omega
  have eL : (f0 .GPR)[4]! - BitVec.ofNat 64 (8 * jcW) = S - BitVec.ofNat 64 (8 * (jcW - xjcN + 257)) := by
    subst hT; unfold xjcS jcW xjcN; unfold jcW at hsl; bv_omega
  have eM : S - 2056#64 = S - BitVec.ofNat 64 (8 * (jcW - xjcN + 257)) + BitVec.ofNat 64 (8 * (jcW - xjcN)) := by
    subst hT; unfold xjcS jcW xjcN; unfold jcW at hsl; bv_omega
  rw [eL]
  ihave Hst := slots_cat (jcW - xjcN) 257 eM $$ Hlow Hsl
  iapply xjc_dbg (K := jcW - xjcN + 257) (nj := nj) hcfg hrip hS h5 h10 h12 h14 hS16
    (by subst hT; unfold xjcS jcW xjcN; unfold jcW at hsl; bv_omega)
    (by unfold diWx tsWx jcW xjcN; omega) (by unfold jcW xjcN; omega) hpc hC hP hL hPv hP1
    $$ HC HΦ Hro Hob HR Hcd Hp Hfr Hst HW Hg Hj
  iintro %g1 %⟨hc1, hr1, k4, k5, k12, k15⟩ Hp Hfr Hst HW Hg Hj
  ihave ⟨Hlow, Hsl⟩ := (slots_split (jcW - xjcN) 257 eM).1 $$ Hst
  ihave ⟨Hfr, Hstp⟩ := KF $$ Hp Hfr Hsl
  ihave ⟨HA, KW⟩ := xjn_rtWorld_alloc $$ HW
  iapply xjn_out (S := S) (pmp := pmp) (fx := fx) (R := R) hc1 hr1 (by rw [k4, hS]) hT (by rw [k5, h5])
    (by rw [k12, h12]) (by rw [k15, h15]) hpr' $$ Hc Ht HA Hfr Hstp Hra
  iintro %f' %hx Hs HA Hra
  ihave HW := KW $$ HA
  iapply K $$ %f' %hx Hs Hlow HW Hg Hj Hra

set_option hygiene false in
macro "xjnkf" : tactic => `(tactic| (
  ihave Hw := KW $$ [Hos Hss Her HA]
  · iframe
  iapply xjn_fail (pmp := pmp) (fx := fx) hc' hr' h4' hSd.symm hal hN h5' h14' h15' hpr'
    $$ Ho Ht HC Hvm Hob Hw Hfr HJ Hra
  iintro %f' %⟨hx, h0⟩ Hsl Hw Hra
  iapply K $$ %f' %hx [Hsl Hlow Hw Hg Hj] Hra
  simp only [h0]
  isplitl []
  · unfold jitOk; ileft; ipureintro; rfl
  iframe))

set_option maxRecDepth 10000 in
spec_holds xjc_fin := by
  iintro #HC #HΦ #Hob #Hvm Hfr Hlow Hw Hg Hj HJ Hra K
  ihave #Hfn := xjc_objAt_fnRo $$ Hob
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  ihave #Hrt := (@SafeJIT.X86.Sep.rtCtx_rt G pm) $$ HC
  ihave %hpm := (@SafeJIT.X86.Sep.rtCtx_pm G pm) $$ HC
  ihave #Ho := xjn_out_code $$ Ht
  ihave #Hc := xjn_map_code $$ Ht
  ihave #Hu := xjn_unmap_code $$ Ht
  ihave #Hl := xjn_fnlen $$ Hfn
  ihave %hwf := xjn_fnwf $$ Hfn
  have hN : 8 * xjcN ≤ (f .GPR)[4]!.toNat := by unfold jcW at hsl; unfold xjcN; omega
  ihave ⟨%os, Hos, KW⟩ := xjn_rtWorld_os $$ Hw
  unfold xjOs
  icases Hos with ⟨Hos, Hss, Her, HA⟩
  generalize hSd : xjcS (f .GPR)[4]! = S at *
  rcases hrip with hrip | ⟨hrip, hfl⟩
  rotate_left
  · have hc' := hcfg; have hr' := hrip; have h4' := hS; have h5' := h5; have h14' := h14; have h15' := h15
    xjnkf
  have hne : (Jit.compile (xjcIn fi fb)).buf ≠ [] := List.ne_nil_of_length_pos (xjn_buf_pos _)
  ihave ⟨%hbl, Hlen, Hbs, Hpmb, Hfl, Hgt, KJ⟩ := xjn_st_open hne $$ HJ
  ihave ⟨HS0, H10, Hx, Hm, HW, HX, KR⟩ := xjn_frE_open $$ Hfr
  iapply xjn_s1 (fl := (Jit.compile (xjcIn fi fb)).failed) hcfg hrip hS hbl (xjn_buf_pos _)
    $$ Hc Ht Hfl Hlen Hx HW Hos Her
  isplit
  · iintro %g1 %⟨hc', hr', h4', h51, h141, h151⟩ Hfl Hlen Hx HW Hos Her
    have h5' := h51.trans h5; have h14' := h141.trans h14; have h15' := h151.trans h15
    ihave Hfr := KR $$ HS0 H10 Hx Hm HW HX
    ihave HJ := KJ $$ Hlen Hbs Hpmb Hfl Hgt
    xjnkf
  iintro %g1 %v %⟨hfl0, hc1, hr1, h41, h51, h141, h151, h01, h31, h121, h131, hmo⟩ Hfl Hlen Hx HW Hos Her Hv
  iapply xjn_s2 (dqb := .own 1) (pmb := rwPerm) hc1 hr1 h41 h01 h31 h121 h131 hmo hbl rfl rfl
    $$ Hc Hu Ht H10 Hbs Hv HW Hos Her
  isplit
  · iintro %g2 %⟨hc', hr', h4', h52, h142, h152⟩ H10 Hbs HW Hos Her
    have h5' := h52.trans (h51.trans h5); have h14' := h142.trans (h141.trans h14)
    have h15' := h152.trans (h151.trans h15)
    ihave Hx := xjn_pa $$ Hx
    ihave Hfr := KR $$ HS0 H10 Hx Hm HW HX
    ihave HJ := KJ $$ Hlen Hbs Hpmb Hfl Hgt
    xjnkf
  iintro %g2 %⟨hc2, hr2, h42, h52, h142, h152, h32, h122, h132, h02⟩ H10 Hbs Hcode HW Hos Her
  have hws : ((Jit.compile (xjcIn fi fb)).pcMap.map (BitVec.ofInt 32)).length = fi.fc.len := by
    rw [List.length_map, xjn_pcMap_len]; rfl
  iapply xjn_s3 (N := fi.fc.len) (x := BitVec.ofNat 32 (Jit.compile (xjcIn fi fb)).buf.length) hc2 hr2 h42 h32
    (h142.trans (h141.trans h14)) (h52.trans (h51.trans h5)) h02 hws hwf.2.1 hpm
    $$ Hc Ht Hrt HΦ Hl HS0 Hx Hm HW Hos Hss Her HA Hpmb
  iintro %g3 %Rj %pA %hh3 HR0 HR16 HpA Hpmb HS0 Hx Hm HW Hos Hss
    Her HA
  obtain ⟨hc3, hr3, h43, h53, h143, h153, h123, hR8, hpA, h103⟩ := hh3
  imod ptsN_persist 8 Rj _ _ $$ HR0 with #HR0
  imod ptsN_persist 8 (Rj + 16#64) _ _ $$ HR16 with HR16
  imod bytesQ_persist _ pA _ $$ HpA with HpA
  ihave ⟨Hcode, -⟩ := (bytesQ_append _ _ v).1 $$ Hcode
  imod bytesQ_persist _ v _ $$ Hcode with #Hcode
  ihave Hw := KW $$ [Hos Hss Her HA]
  · iframe
  ihave ⟨Hdf, Hsl, H38⟩ := xjn_dbg_open $$ HS0 Hx Hm HW HX Hgt
  have hpv := xjn_pv (xjcIn fi fb) (by omega)
  iapply xjn_s4 (R := Rj) (pmp := pmp) (fx := fx) (b := b) (s := Jit.compile (xjcIn fi fb)) hc3 hr3 h43
    hSd.symm hal hsl h53 h103 h123 h143 (h153.trans (h152.trans (h151.trans h15))) hpr' rfl hbl
    (by rw [xjn_pcMap_len]; rfl) hwf.2.1 hpv.1 hpv.2
    $$ Ho Ht HC HΦ Hvm Hob HR0 Hcode Hdf Hsl Hlow Hw Hg Hj Hpmb [KR KJ H10 Hlen Hbs Hfl H38] Hra
    [K HR16 HpA]
  · iintro Hp Hdf Hsl
    ihave ⟨HS0, Hx, Hm, HW, HX, Hgt⟩ := xjn_dbg_close $$ Hdf Hsl H38
    ihave Hx := xjn_pa $$ Hx
    isplitl [KR HS0 H10 Hx Hm HW HX]
    · iapply KR $$ HS0 H10 Hx Hm HW HX
    · iapply KJ $$ Hlen Hbs Hp Hfl Hgt
  iintro %f' %⟨hx, h0⟩ Hsl Hlow Hw Hg Hj Hra
  iapply K $$ %f' %hx [Hsl Hlow Hw Hg Hj HR16 HpA] Hra
  simp only [h0]
  have hb := xjf_pcMap_bound (xjcIn fi fb) (by omega)
  rw [← (Jit.xj_compile_facts (xjcIn fi fb)).1] at hb
  isplitl [HR16 HpA]
  · iapply xjn_jit (i := xjcIn fi fb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, hfl0, by omega⟩ hR8 hpA
      (by unfold x86JitFits; have := hmo.2; have := xjn_pageUp_ge (Jit.compile (xjcIn fi fb)).buf.length
          simp only [SafeJIT.X86.Sys.userTop, SafeJIT.Proc.pageSize] at *; omega)
      (fun x hx => (hb x hx).1) $$ HR0 HR16 Hcode HpA
  iframe

end SafeJIT.X86.Sep
