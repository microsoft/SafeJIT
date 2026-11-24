import SafeJIT.X86.Jit.XG.JitCompileB
import SafeJIT.X86.Sep.Intf.Runtime

/-! # `jit_compile`: wrappers for its calls

`compile_pass`, `memset` (on a `malloc`ed block) and `xmalloc` as `jit_compile` calls them:
from the callee's entry with the return address pushed at `S - 48`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjt_rep_words (n : Nat) (b : Byte) (w : BitVec 64) (hw : bytesOf 8 w = List.replicate 8 b) :
    List.replicate (8 * n) b = wordsBytes (List.replicate n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, ← List.replicate_append_replicate, ih, ← hw]
    simp [wordsBytes, List.replicate_succ, List.flatMap_cons]

theorem xjt_xms (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) : xmSize (BitVec.ofNat 64 n) = n := by
  unfold xmSize
  rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  simp; omega

variable [G : EngineGS] [HG : HeapGS]

/-- A `malloc`ed block's bytes, to be overwritten by as many. -/
theorem xjt_mb {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ ⌜bs.length = n⌝ ∗ bytesAt p rwPerm bs ∗
      (∀ bs', ⌜bs'.length = n⌝ -∗ bytesAt p rwPerm bs' -∗ mblock p n bs') := by
  unfold mblock
  iintro ⟨%hm, H1, H2, Hb⟩
  isplitr; · ipureintro; exact hm.2.2.2
  iframe Hb
  iintro %bs' %hl Hb
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, hl⟩
  iframe

section
variable [SafeJIT.Holds memset_spec.Stmt]

/-- `memset` on a `malloc`ed block of `8 * n` bytes. -/
theorem xjt_ms {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {q : Addr} {n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ad30#64) (h4 : (f .GPR)[4]! = S - 48) (h7 : (f .GPR)[7]! = q)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * n)) (hn : 8 * n < 2 ^ 64) :
    ⊢ textCode -∗ mblock q (8 * n) bs -∗ bytesAt (S - 48) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r2 r7 r8 : BitVec 64,
          f' .GPR = (((((((f .GPR).set! 0 q).set! 1 r1).set! 2 r2).set! 7 r7).set! 8 r8).set! 4 (S - 40))⌝ -∗
        mblock q (8 * n) (List.replicate (8 * n) ((f .GPR)[6]!.extractLsb' 0 8)) -∗
        ptsN (S - 48) (.own 1) rwPerm 8 ra -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht Hm H0 K
  ihave ⟨%hl, Hb, Kb⟩ := xjt_mb $$ Hm
  rw [bytesOf_qword]
  have M := memset_spec (E := E) (Φ := Φ) (bs := bs) (ra := ra) (dq' := .own 1) (pd := rwPerm) (pm' := rwPerm)
    hcfg (by rw [hrip]; try rfl) (by rw [h2, hl]; simp; omega) ⟨rfl, rfl⟩ rfl
  unfold memsetK at M
  rw [h7, h4, hl] at M
  iapply M $$ Ht Hb H0
  iintro %f2 %⟨hc2, hr2, r1, r2, r7, r8, hg2⟩ Hb H0
  ihave Hm := Kb $$ %_ %(by simp) Hb
  rw [← bytesOf_qword, ← ptsN_eq_bytes]
  iapply K $$ %f2 %⟨hc2, hr2, r1, r2, r7, r8, by rw [hg2, show S - 48 + 8 = S - 40 by bv_omega]⟩ Hm H0

end

section
variable [SafeJIT.Holds xmalloc_spec.Stmt]

/-- `xmalloc` of `n` bytes, with the allocator's part of the world. -/
theorem xjt_xm {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {os : OS} {pm : Perm} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406160#64) (h4 : (f .GPR)[4]! = S - 48)
    (h7 : (f .GPR)[7]! = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 32) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 176) 16 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      bytesAt (S - 48) rwPerm (bytesOf 8 ra) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = ra ∧ (g .GPR)[4]! = S - 40 ∧ ∀ i ∈ calleeSaved, (g .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        mblock (g .GPR)[0]! n (List.replicate n 0) -∗
        slots (S - 176) 16 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN (S - 48) (.own 1) rwPerm 8 ra -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Hm Hos Hst Her HA HW K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  ihave #Hrt := (@SafeJIT.X86.Sep.rtCtx_rt G pm) $$ HC
  ihave %hpm := (@SafeJIT.X86.Sep.rtCtx_pm G pm) $$ HC
  rw [bytesOf_qword]
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]; try rfl) rfl hpm
  rw [h4, show S - 48 - 128 = S - 176 by bv_omega, h7, xjt_xms n hn1 hn2] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨HR, HA, Hm, Hos, Hst, Her⟩ HW
  rw [← bytesOf_qword, ← ptsN_eq_bytes]
  iapply K $$ %f2 %⟨hc2, hr2, by rw [h42]; bv_omega, hk2⟩ HR Hm Hos Hst Her HA HW

end

variable [SafeJIT.Holds compile_pass_spec.Stmt]

/-- `compile_pass` as `jit_compile` calls it (stack top `S - 40`). -/
theorem xjt_cp {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {nj : Nat} {pm : Perm} {Ee : Addr}
    {ob : List Byte} {p : Addr} {fi : FnInfo} {lfp nfp : Addr} {lf nf : List (BitVec 64)} {inst : Bool}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411660#64) (h4 : (f .GPR)[4]! = S - 48)
    (hal : S.toNat % 16 = 8) (hsl : 8 * jcW ≤ S.toNat)
    (h7 : (f .GPR)[7]! = p) (h6 : (f .GPR)[6]! = lfp) (h2 : (f .GPR)[2]! = nfp)
    (h1 : (f .GPR)[1]!.setWidth 8 = if inst then 1#8 else 0#8)
    (hlf : lf.length = fi.fc.len) (hnf : nf.length = fi.fc.len) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗
      slots (S - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗
      mblock lfp (8 * lf.length) (wordsBytes lf) -∗ mblock nfp (8 * nf.length) (wordsBytes nf) -∗
      bytesAt (S - 48) rwPerm (bytesOf 8 ra) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = ra ∧ (g .GPR)[4]! = S - 40 ∧ ∀ i ∈ calleeSaved, (g .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        jitOk (J := x86Jit) p fi (g .GPR)[0]! -∗ ⌜inst = false → (g .GPR)[0]! = 0⌝ -∗
        slots (S - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗ mblock lfp (8 * lf.length) (wordsBytes lf) -∗
        (∃ nf' : List (BitVec 64), ⌜nf'.length = nf.length⌝ ∗ mblock nfp (8 * nf'.length) (wordsBytes nf')) -∗
        ptsN (S - 48) (.own 1) rwPerm 8 ra -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hvm #Ho Hs HW Hg Hj Hl Hn HR K
  rw [bytesOf_qword]
  have M := compile_pass_spec (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (nj := nj)
    (pm := pm) (Ee := Ee) (ob := ob) (lf := lf) (nf := nf) (inst := inst)
    hcfg (by rw [hrip]; try rfl) rfl (by rw [h4]; bv_omega) (by rw [h4]; unfold jcW at *; bv_omega)
    h7 h6 h2 h1 hlf hnf hnj
  rw [h4] at M
  iapply M $$ HC HΦ Hvm Ho Hs HW Hg Hj Hl Hn HR
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨Hok, %h0, Hs, HW, Hg, Hj, Hl, Hn⟩ HR
  rw [← bytesOf_qword, ← ptsN_eq_bytes]
  iapply K $$ %f2 %⟨hc2, hr2, by rw [h42]; bv_omega, hk2⟩ Hok %h0 Hs HW Hg Hj Hl Hn HR

end SafeJIT.X86.Sep
