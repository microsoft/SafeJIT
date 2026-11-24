/-
(Copy of `Jit/PutBase` without the stale `AluI8` dependency, for this binary.)
Shared definitions for the proofs of the inlined `put8(j, v)` sites of the x86 JIT emitter
helpers (`src/x86_64/jit.c`): the per-site lemmas keep the callee-saved registers (`xgpK`) and the
stack pointer, and hand the extended code buffer (`xjBuf`) to a continuation (`xgpPost`).
-/
import SafeJIT.X86.Jit.Intf.Emitter
import SafeJIT.X86.Jit.Intf.XJState
import SafeJIT.X86.Sep.CompState

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The callee-saved registers of `f` are those of `Gr`. -/
def xgpK (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop := ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!

/-- The state reached after a `put8` site: configuration, return point (`Np`), stack pointer `s`,
callee-saved registers `Gr`. -/
def xgpPost (Gr : Vector (BitVec 64) 16) (s : Addr) (Np : BitVec 64 → Prop) (f : Regs) : Prop :=
  Cfg f ∧ Np (f .RIP) ∧ (f .GPR)[4]! = s ∧ xgpK Gr f

variable [G : EngineGS]

theorem xgp_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest
  isplitr
  · ipureintro; exact hr
  iexact Ho

/-- Re-close `xjBuf` after a grow path (`cap = nc`). -/
theorem xgp_close_grow {P : Regs → Prop} {Ψ : Regs → IP} {A B : IP} {j : Addr} {bs : List Byte}
    {y : Byte} {nc : Nat} (h2 : nc ≤ max 4096 (2 * (bs.length + 1)))
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ (∀ f', ⌜P f'⌝ -∗ A -∗ B -∗ xjBuf j (bs ++ [y]) -∗ Ψ f') -∗
      ∀ f' (b' : Addr), ⌜P f'⌝ -∗ A -∗ B -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (bs ++ [y]) -∗ Ψ f' := by
  iintro K %f' %b' %hp HA HB Hpb Hlen Hcap Bc
  iapply K $$ %f' %hp HA HB
  unfold xjBuf
  iexists b', nc
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

/-- Re-close `xjBuf` after an in-place append (`len < cap`). -/
theorem xgp_close_room {P : Regs → Prop} {Ψ : Regs → IP} {A B : IP} {j b : Addr} {bs : List Byte}
    {y : Byte} {cap : Nat} (h2 : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ A -∗ B -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      (∀ f', ⌜P f'⌝ -∗ A -∗ B -∗ xjBuf j (bs ++ [y]) -∗ Ψ f') -∗
      ∀ f', ⌜P f'⌝ -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        gbuf b cap (bs ++ [y]) -∗ Ψ f' := by
  iintro HA HB Hpb Hcap K %f' %hp Hlen Bc
  iapply K $$ %f' %hp HA HB
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

theorem xgp_open {j : Addr} {bs : List Byte} :
    xjBuf j bs ⊢ ∃ (b : Addr) (cap : Nat), ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs := by
  unfold xjBuf; exact .rfl

theorem xgp_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    SafeJIT.X86.Jit.le32] <;> (repeat' split) <;> omega

theorem xgp_byte (code : List Byte) (y : Byte) : code ++ [y] = code ++ bytesOf 1 y := by
  simp only [bytesOf, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]; bv_decide

section os
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- A buffer reallocated to `n ≥ |bs|` bytes (`xcs_gbuf_xr` without the heap context). -/
theorem xgp_gbuf_xr {p p' : Addr} {n : Nat} {bs rest : List Byte} (h1 : bs.length ≤ n) :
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

/-- `xrealloc_spec` on the components of the allocator world. -/
theorem xgp_xrealloc_raw [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {f : Regs} {os : OS} {pm : Perm} {cap n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ gbuf (f .GPR)[7]! cap bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 144) 18 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
        gbuf (f' .GPR)[0]! n bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos HS He HA Hg Hb K
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #HI, -⟩
  ihave #Hro := roImg_rt $$ HI
  ihave ⟨%rest, %hr, Ho⟩ := (show gbuf (f .GPR)[7]! cap bs ⊢ iprop(∃ rest : List Byte,
    ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk (f .GPR)[7]! (bs ++ rest)) by
      unfold gbuf; exact .rfl) $$ Hg
  iapply xrealloc_spec (f := f) (os := os) (Φ := Φ) (pm := pm) (bs := bs ++ rest) hcfg hrip hpr' hpm
    $$ Ht Hro HΦ Hs Hos HS He HA Ho Hb
  iintro %f' %hc ⟨Hm, HA, Hs, Hos, HS, He⟩ Hr
  have hsz : xmSize (f .GPR)[6]! = n := by
    rw [h6]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  rw [hsz]
  iapply K $$ %f' %hc [Hs Hos HS He HA Hm] Hr
  simp only []
  iframe Hs; iframe Hos; iframe HS; iframe He; iframe HA
  iapply xgp_gbuf_xr (n := n) hn $$ Hm

/-- `xa8_xrealloc_os` with the allocator world as one `xjOs os`. -/
theorem xgp_xrealloc_os [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
    {f : Regs} {os : OS} {pm : Perm} {cap n : Nat} {bs : List Byte}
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
  iapply xgp_xrealloc_raw (os := os) (cap := cap) hcfg hrip hpr' h6 hn hn0 hn1 $$ HR HΦ Hs Ho HS He HA Hg Hb
  iintro %f' %hc ⟨Hs, Ho, HS, He, HA, Hm⟩ Hr
  iapply K $$ %f' %hc [Hs Ho HS He HA Hm] Hr
  simp only []
  iframe Hs; iframe Hm; iframe Ho; iframe HS; iframe He; iframe HA

/-- `emit_os_spec` with the allocator world as one `xjOs os`. -/
theorem xgp_emit_os [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    {f : Regs} {os : OS} {pm : Perm} {dqa : DFrac} {pa : Perm} {va vd : BitVec 64} {j : Addr}
    {bs : List Byte} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64) (hpr' : pm'.r = true) (hpa : pa.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 232 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 224) 28 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗ ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va -∗
      ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 224) 28 ∗ xjOs os ∗ xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) ∗
        ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va ∗ ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hj Hb Ha Hd K
  unfold xjOs
  icases Hos with ⟨Ho, HS, He, HA⟩
  iapply emit_os_spec (os := os) (pm := pm) hcfg hrip hpr' hpa hal hsl h7 h6 h2 h1 h8 h9 hva hvd hpfx hw
    hopc hreg hrm hd1 hd2 hl $$ HR HΦ Hs Ho HS He HA Hj Hb Ha Hd
  iintro %f' %hc ⟨Hs, Ho, HS, He, HA, Hj, Ha, Hd⟩ Hr
  iapply K $$ %f' %hc [Hs Ho HS He HA Hj Ha Hd] Hr
  simp only []
  iframe Hs; iframe Hj; iframe Ha; iframe Hd; iframe Ho; iframe HS; iframe He; iframe HA

end os

end SafeJIT.X86.Sep
