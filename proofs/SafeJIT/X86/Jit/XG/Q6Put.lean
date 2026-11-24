import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! Shared lemmas (group q6) for the inlined `put8(j, v)` sites of the generators (the fast path appends
in place, the grow path calls `xrealloc`): opening the generator state `xgW` for a site (the
19 stack slots `xrealloc` needs and the code buffer), and `xrealloc` on the code buffer. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xq6p_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest
  isplitr
  · ipureintro; exact hr
  iexact Ho

theorem xq6p_open_buf {j : Addr} {bs : List Byte} :
    xjBuf j bs ⊢ ∃ (b : Addr) (cap : Nat), ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs := by
  unfold xjBuf; exact .rfl

theorem xq6p_close_buf {j b : Addr} {bs : List Byte} {cap : Nat}
    (h1 : cap ≤ max 4096 (2 * bs.length)) (h2 : bs.length < 2 ^ 29) :
    ⊢ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗ xjBuf j bs := by
  iintro Hpb Hlen Hcap Bc
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hpb Hlen Hcap Bc

theorem xq6p_byte (code : List Byte) (y : Byte) : code ++ [y] = code ++ bytesOf 1 y := by
  simp only [bytesOf, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]
  apply BitVec.eq_of_toNat_eq; simp

/-- Open `xgW` at a `put8` site: the 19 slots below `c` (for a call to `xrealloc`), the
allocator's world and the code buffer; a longer buffer closes it again. -/
theorem xq6p_open {e : XGEnv} {n : Nat} {c : Addr} {s : Jit.JS} (hn : 19 ≤ n) :
    xgW e n c s ⊢ slots (c - 152) 19 ∗ xjOs e.os ∗ xjBuf e.j s.buf ∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e n c { s with buf := bs }) := by
  iintro H
  ihave ⟨%hn8, H⟩ := xgW_sp $$ H
  ihave ⟨Hs, H⟩ := xgW_push 19 hn $$ H
  ihave ⟨Hs2, Hos, Hb, Hcl⟩ := xgW_buf0 $$ H
  rw [show c - BitVec.ofNat 64 (8 * 19) = c - 152 from rfl]
  iframe Hs Hos Hb
  iintro %bs %hb Hs Hos Hb
  ihave H := Hcl $$ %bs %hb Hs2 Hos Hb
  iapply xgW_pop (e := e) (s := { s with buf := bs }) 19 hn (by omega)
  iframe H; iexact Hs

/-- A buffer reallocated to `n ≥ |bs|` bytes (`xcs_gbuf_xr`). -/
theorem xq6p_gbuf_xr {p p' : Addr} {n : Nat} {bs rest : List Byte} (h1 : bs.length ≤ n) :
    (⌜p' = p ∧ n ≤ (bs ++ rest).length⌝ ∗ oldBlk p (bs ++ rest) ∨
        mblock p' n (bs ++ rest ++ List.replicate (n - (bs ++ rest).length) 0)) -∗ gbuf p' n bs := by
  iintro (⟨%h, Ho⟩ | Hm)
  · unfold gbuf; iexists rest; rw [h.1]
    isplitr
    · ipureintro; simp only [List.length_append] at h; omega
    iexact Ho
  · unfold gbuf; iexists rest ++ List.replicate (n - (bs ++ rest).length) 0
    unfold mblock
    icases Hm with ⟨%hm, H1, H2, Hb⟩
    isplitr
    · ipureintro; simp only [List.length_append] at hm ⊢; omega
    iright; unfold mblock
    rw [← List.append_assoc, hm.2.2.2]
    isplitr
    · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
    iframe H1; iframe H2; iexact Hb

section os
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- `xrealloc(buf, n)` on the code buffer, with the allocator's world as one `xjOs os`. -/
theorem xq6p_xrealloc {f : Regs} {os : OS} {pm : Perm} {cap n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ xjOs os -∗ gbuf (f .GPR)[7]! cap bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 144) 18 ∗ xjOs os ∗ gbuf (f' .GPR)[0]! n bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hg Hb K
  unfold xjOs
  icases Hos with ⟨Ho, HS, He, HA⟩
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #HI, -⟩
  ihave #Hro := roImg_rt $$ HI
  ihave ⟨%rest, %hr, Hg⟩ := (show gbuf (f .GPR)[7]! cap bs ⊢ iprop(∃ rest : List Byte,
    ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk (f .GPR)[7]! (bs ++ rest)) by
      unfold gbuf; exact .rfl) $$ Hg
  iapply xrealloc_spec (f := f) (os := os) (Φ := Φ) (pm := pm) (bs := bs ++ rest) hcfg hrip hpr' hpm
    $$ Ht Hro HΦ Hs Ho HS He HA Hg Hb
  iintro %f' %hc ⟨Hm, HA, Hs, Ho, HS, He⟩ Hr
  have hsz : xmSize (f .GPR)[6]! = n := by
    rw [h6]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  rw [hsz]
  iapply K $$ %f' %hc [Hs Ho HS He HA Hm] Hr
  simp only []
  iframe Hs
  isplitr [Hm]
  · iframe Ho; iframe HS; iframe He; iexact HA
  iapply xq6p_gbuf_xr (n := n) hn $$ Hm

end os

end SafeJIT.X86.Sep

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers after a code segment: configuration, `rip`, `rsp = c` and the callee-saved
registers of `G0`. -/
def xq6Post (G0 : Vector (BitVec 64) 16) (c : Addr) (rip : BitVec 64) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = c ∧ ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!

variable [G : EngineGS]

/-- The continuation of a code segment ending at `rip` in the state `s`. -/
abbrev xq6K (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c : Addr) (G0 : Vector (BitVec 64) 16)
    (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xq6Post G0 c rip f'⌝ -∗ xgW e m c s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The closing half of `xq6p_open`. -/
abbrev xq6Cl (e : XGEnv) (m : Nat) (c : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e m c { s with buf := bs })

end SafeJIT.X86.Sep
