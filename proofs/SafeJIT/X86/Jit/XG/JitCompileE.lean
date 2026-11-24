import SafeJIT.X86.Jit.XG.JitCompileD
import SafeJIT.X86.Sep.LeafPtsN

/-! # `jit_compile` (`0x411bc0`)

The two-pass wrapper: allocate the loop-fact arrays `lf` (zeroed) and `nf` (all ones), run
pass 1 (`install = 0`), derive `lf` from `nf` (the outer loop, `xjt_outer`), run pass 2
(`install = 1`) and, if it failed, pass 3 with cleared `lf` (`xjt_p23`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjt_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS] [HG : HeapGS]

theorem xjt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

theorem xjt_fnbnd {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, -⟩, -⟩ := h
  refine ⟨?_, h1⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c

theorem xjt_fnlen {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hp, -⟩
  iexact Hp

/-- The allocator's part of the world. -/
theorem xjt_rtW : rtWorld ⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
    (osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HR⟩
  iexists os
  iframe Hos HS He HA
  iintro Hos HS He HA
  iexists os; iframe

variable [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]
  [SafeJIT.Holds compile_pass_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- **`jit_compile(fn)`** (`0x411bc0`) for the x86 JIT: `jit_compile_spec` with `J := x86Jit`. -/
theorem xjt_main {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411bc0#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[7]! = p) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk (J := x86Jit) p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hvm #Ho Hs HW Hg Hj Hr K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  ihave #Hc := xjt_code $$ Ht
  ihave #Hfn := xjt_fnRo $$ Ho
  ihave %hb := xjt_fnbnd $$ Hfn
  ihave #Hlen := xjt_fnlen $$ Hfn
  generalize hG : f .GPR = Gr0 at *
  generalize hS : Gr0[4]! = S0 at *
  generalize hn : fi.fc.len = n at *
  have hS48 : 48 ≤ S0.toNat := by unfold jcW at hsl; omega
  -- the stack: 10 spare slots, `compile_pass`'s 29984, 6 for the frame
  have hsp1 := slots_split (a := S0 - BitVec.ofNat 64 (8 * jcW)) (b := S0 - 48 - BitVec.ofNat 64 (8 * (jcW - 16)))
    10 (jcW - 10) (by unfold jcW at *; bv_omega)
  have hsp2 := slots_split (a := S0 - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (b := S0 - 48)
    (jcW - 16) 6 (by unfold jcW at *; bv_omega)
  ihave Hs := slots_mvk rfl (show jcW = 10 + (jcW - 10) by unfold jcW; rfl) $$ Hs
  ihave ⟨Hlo, Hs⟩ := hsp1.1 $$ Hs
  ihave Hs := slots_mvk rfl (show jcW - 10 = (jcW - 16) + 6 by unfold jcW; rfl) $$ Hs
  ihave ⟨Hs, Hf⟩ := hsp2.1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P12⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P13⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P14⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show S0 - 48 + 8 = S0 - 40 by bv_omega, show S0 - 40 + 8 = S0 - 32 by bv_omega,
    show S0 - 32 + 8 = S0 - 24 by bv_omega, show S0 - 24 + 8 = S0 - 16 by bv_omega,
    show S0 - 16 + 8 = S0 - 8 by bv_omega]
  -- push %r14; push %r13; push %r12; push %rbp; push %rbx
  rw [ptsN_eq_bytes 8 (S0 - 8) w6]
  xstep Hc with P14 writes (bytesOf 8 Gr0[14]!)
  all_goals try (rw [hS])
  all_goals try mside
  rw [hS] at hgpr
  rw [ptsN_eq_bytes 8 (S0 - 16) w5, show S0 - 16 = S0 - 8 - 8 by bv_omega]
  xstep Hc with P13 writes (bytesOf 8 Gr0[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (S0 - 24) w4, show S0 - 24 = S0 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P12 writes (bytesOf 8 Gr0[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (S0 - 32) w3, show S0 - 32 = S0 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr0[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (S0 - 40) w2, show S0 - 40 = S0 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr0[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [show S0 - 8 - 8 = S0 - 16 by bv_omega, show S0 - 16 - 8 = S0 - 24 by bv_omega,
    show S0 - 24 - 8 = S0 - 32 by bv_omega, show S0 - 32 - 8 = S0 - 40 by bv_omega] at *
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hb7 : G1[7]! + 40#64 = p + 40#64 := by rw [e1]; xjts; rw [hp]
  -- movslq 0x28(%rdi),%r13; mov %rdi,%rbx; mov %r13,%r14; shl $3,%r13; mov %r13,%rdi; call xmalloc
  rw [ptsN_eq_bytes 4 (p + 40#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 n)
  all_goals try (rw [hb7])
  all_goals try pside
  rw [xjt_sx n (by omega)] at hgpr
  clear hb7
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hsh : BitVec.ofNat 64 n <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * n) := by
    rw [show (3#8 &&& 63#8) = 3#8 by decide]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsh] at e2
  have c3 : G2[3]! = p := by rw [e2, e1]; xjts; exact hp
  have c4 : G2[4]! = S0 - 40 := by rw [e2, e1]; xjts; try bv_omega
  have c5 : G2[5]! = Gr0[5]! := by rw [e2, e1]; xjts
  have c12 : G2[12]! = Gr0[12]! := by rw [e2, e1]; xjts
  have c13 : G2[13]! = BitVec.ofNat 64 (8 * n) := by rw [e2]; xjts
  have c14 : G2[14]! = BitVec.ofNat 64 n := by rw [e2]; xjts
  have c15 : G2[15]! = Gr0[15]! := by rw [e2, e1]; xjts
  have c7 : G2[7]! = BitVec.ofNat 64 (8 * n) := by rw [e2]; xjts
  clear e1 e2 hG1 hgpr
  -- split off `xmalloc`'s stack
  have hsp3 := slots_split (a := S0 - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (b := S0 - 176)
    (jcW - 32) 16 (by unfold jcW at *; bv_omega)
  ihave Hs := slots_mvk rfl (show jcW - 16 = (jcW - 32) + 16 by unfold jcW; rfl) $$ Hs
  ihave ⟨Hs, Hm⟩ := hsp3.1 $$ Hs
  ihave ⟨%os, Hos, HS, He, HA, KW⟩ := xjt_rtW $$ HW
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x411bde#64 := ⟨_, rfl⟩
  have hs1 : G2[4]! - 8 = S0 - 48 := by rw [c4]; bv_omega
  rw [ptsN_eq_bytes 8 _ w1]
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs1])
  all_goals try (subst hra1; mside)
  iapply (xjt_xm (S := S0) (ra := ra1) (n := 8 * n) hcfg hrip (by rw [hgpr]; xjts; exact hs1)
    (by rw [hgpr]; xjts; exact c7) (by omega) (by omega)) $$ HC HΦ Hm Hos HS He HA H0
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hlf Hm Hos HS He HA H0
  rw [hra1] at hr1
  have d : ∀ i ∈ calleeSaved, (g1 .GPR)[i]! = G2[i]! := by
    intro i hi; rw [hk1 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjts
  clear hk1 hgpr hs1 hra1
  generalize hlfp : (g1 .GPR)[0]! = lfp at *
  generalize hG3 : g1 .GPR = G3 at *
  -- mov %r13,%rdi; mov %rax,%rbp; call xmalloc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG4 : g1 .GPR = G4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x411be9#64 := ⟨_, rfl⟩
  have hs1 : G4[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [h41]; bv_omega
  rw [ptsN_eq_bytes 8 _ ra1]
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs1])
  all_goals try (subst hra2; mside)
  iapply (xjt_xm (S := S0) (ra := ra2) (n := 8 * n) hcfg hrip (by rw [hgpr]; xjts; exact hs1)
    (by rw [hgpr, e1]; xjts; rw [d 13 (by decide)]; exact c13) (by omega) (by omega)) $$ HC HΦ Hm Hos HS He HA H0
  iintro %g2 %⟨hc2, hr2, h42, hk2⟩ Hnf Hm Hos HS He HA H0
  rw [hra2] at hr2
  have k3 : (g2 .GPR)[3]! = p := by rw [hk2 3 (by decide), hgpr, e1]; xjts; rw [d 3 (by decide)]; exact c3
  have k5 : (g2 .GPR)[5]! = lfp := by rw [hk2 5 (by decide), hgpr, e1]; xjts; exact hlfp
  have k13 : (g2 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by
    rw [hk2 13 (by decide), hgpr, e1]; xjts; rw [d 13 (by decide)]; exact c13
  have k14 : (g2 .GPR)[14]! = BitVec.ofNat 64 n := by
    rw [hk2 14 (by decide), hgpr, e1]; xjts; rw [d 14 (by decide)]; exact c14
  have k15 : (g2 .GPR)[15]! = Gr0[15]! := by
    rw [hk2 15 (by decide), hgpr, e1]; xjts; rw [d 15 (by decide)]; exact c15
  have k4 : (g2 .GPR)[4]! = S0 - 40 := h42
  clear hk2 h42 hgpr e1 hs1 hra2 d c3 c4 c5 c12 c13 c14 c15 c7 h41 hlfp
  generalize hnfp : (g2 .GPR)[0]! = nfp at *
  generalize hG5 : g2 .GPR = G5 at *
  -- xor %esi,%esi; mov %r13,%rdx; mov %rbp,%rdi; mov %rax,%r12; call memset
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG6 : g2 .GPR = G6 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x411bf9#64 := ⟨_, rfl⟩
  have hs1 : G6[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [k4]; bv_omega
  rw [ptsN_eq_bytes 8 _ ra2]
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs1])
  all_goals try (subst hra3; mside)
  iapply (xjt_ms (S := S0) (ra := ra3) (q := lfp) (n := n) hcfg hrip (by rw [hgpr]; xjts; exact hs1)
    (by rw [hgpr, e1]; xjts; exact k5) (by rw [hgpr, e1]; xjts; exact k13) (by omega)) $$ Ht Hlf H0
  iintro %g3 %⟨hc3, hr3, r1, r2, r7, r8, hg3⟩ Hlf H0
  rw [hra3] at hr3
  have hfill : (g2 .GPR)[6]!.extractLsb' 0 8 = (0 : Byte) := by rw [hgpr, e1]; xjts; rfl
  rw [hfill, xjt_rep_words n 0 0 (by decide)]
  have l3 : (g3 .GPR)[3]! = p := by rw [hg3, hgpr, e1]; xjts; exact k3
  have l4 : (g3 .GPR)[4]! = S0 - 40 := by rw [hg3]; xjts
  have l5 : (g3 .GPR)[5]! = lfp := by rw [hg3, hgpr, e1]; xjts; exact k5
  have l12 : (g3 .GPR)[12]! = nfp := by rw [hg3, hgpr, e1]; xjts; exact hnfp
  have l13 : (g3 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by rw [hg3, hgpr, e1]; xjts; exact k13
  have l14 : (g3 .GPR)[14]! = BitVec.ofNat 64 n := by rw [hg3, hgpr, e1]; xjts; exact k14
  have l15 : (g3 .GPR)[15]! = Gr0[15]! := by rw [hg3, hgpr, e1]; xjts; exact k15
  clear hg3 hgpr e1 hs1 hfill hra3 hzf hsf hpf hcf hof k3 k4 k5 k13 k14 k15 hnfp
  generalize hG7 : g3 .GPR = G7 at *
  -- mov %r13,%rdx; mov $0xff,%esi; mov %r12,%rdi; call memset
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG8 : g3 .GPR = G8 at *
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x411c09#64 := ⟨_, rfl⟩
  have hs1 : G8[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [l4]; bv_omega
  rw [ptsN_eq_bytes 8 _ ra3]
  xstep Hc with H0 writes (bytesOf 8 ra4)
  all_goals try (rw [hs1])
  all_goals try (subst hra4; mside)
  iapply (xjt_ms (S := S0) (ra := ra4) (q := nfp) (n := n) hcfg hrip (by rw [hgpr]; xjts; exact hs1)
    (by rw [hgpr, e1]; xjts; exact l12) (by rw [hgpr, e1]; xjts; exact l13) (by omega)) $$ Ht Hnf H0
  iintro %g4 %⟨hc4, hr4, r1, r2, r7, r8, hg4⟩ Hnf H0
  rw [hra4] at hr4
  have hfill : (g3 .GPR)[6]!.extractLsb' 0 8 = (0xff : Byte) := by rw [hgpr, e1]; xjts; rfl
  rw [hfill, xjt_rep_words n 0xff (-1) (by decide)]
  have m3 : (g4 .GPR)[3]! = p := by rw [hg4, hgpr, e1]; xjts; exact l3
  have m4 : (g4 .GPR)[4]! = S0 - 40 := by rw [hg4]; xjts
  have m5 : (g4 .GPR)[5]! = lfp := by rw [hg4, hgpr, e1]; xjts; exact l5
  have m12 : (g4 .GPR)[12]! = nfp := by rw [hg4, hgpr, e1]; xjts; exact l12
  have m13 : (g4 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by rw [hg4, hgpr, e1]; xjts; exact l13
  have m14 : (g4 .GPR)[14]! = BitVec.ofNat 64 n := by rw [hg4, hgpr, e1]; xjts; exact l14
  have m15 : (g4 .GPR)[15]! = Gr0[15]! := by rw [hg4, hgpr, e1]; xjts; exact l15
  clear hg4 hgpr e1 hs1 hfill hra4 l3 l4 l5 l12 l13 l14 l15
  generalize hG9 : g4 .GPR = G9 at *
  ihave HW := KW $$ Hos HS He HA
  ihave Hs := hsp3.2 $$ [Hs Hm]
  · iframe
  ihave Hs := slots_mvk rfl (show (jcW - 32) + 16 = jcW - 16 by unfold jcW; rfl) $$ Hs
  have hmv : ∀ {q : Addr} {a b : Nat} {bs : List Byte}, a = b → mblock q a bs ⊢ mblock q b bs :=
    fun h => h ▸ .rfl
  ihave Hlf := (hmv (b := 8 * (List.replicate n (0 : BitVec 64)).length) (by simp)) $$ Hlf
  ihave Hnf := (hmv (b := 8 * (List.replicate n (-1 : BitVec 64)).length) (by simp)) $$ Hnf
  -- xor %ecx,%ecx; mov %r12,%rdx; mov %rbp,%rsi; mov %rbx,%rdi; call compile_pass
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG10 : g4 .GPR = G10 at *
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x411c19#64 := ⟨_, rfl⟩
  have hs1 : G10[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [m4]; bv_omega
  rw [ptsN_eq_bytes 8 _ ra4]
  xstep Hc with H0 writes (bytesOf 8 ra5)
  all_goals try (rw [hs1])
  all_goals try (subst hra5; mside)
  iapply (xjt_cp (S := S0) (ra := ra5) (lf := List.replicate n 0) (nf := List.replicate n (-1))
    (inst := false) (pm := pm) hcfg hrip
    (by rw [hgpr]; xjts; exact hs1) hal hsl (by rw [hgpr, e1]; xjts; exact m3)
    (by rw [hgpr, e1]; xjts; exact m5) (by rw [hgpr, e1]; xjts; exact m12)
    (by rw [hgpr, e1]; xjts; rfl) (by simp; omega) (by simp; omega) hnj) $$ HC HΦ Hvm Ho Hs HW Hg Hj Hlf Hnf H0
  iintro %g5 %⟨hc5, hr5, h45, hk5⟩ Hok %- Hs HW Hg Hj Hlf ⟨%nf', %hnf', Hnf⟩ H0
  iclear Hok
  rw [hra5] at hr5
  simp only [List.length_replicate] at hnf' ⊢
  have q3 : (g5 .GPR)[3]! = p := by rw [hk5 3 (by decide), hgpr, e1]; xjts; exact m3
  have q5 : (g5 .GPR)[5]! = lfp := by rw [hk5 5 (by decide), hgpr, e1]; xjts; exact m5
  have q12 : (g5 .GPR)[12]! = nfp := by rw [hk5 12 (by decide), hgpr, e1]; xjts; exact m12
  have q13 : (g5 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by rw [hk5 13 (by decide), hgpr, e1]; xjts; exact m13
  have q14 : (g5 .GPR)[14]! = BitVec.ofNat 64 n := by rw [hk5 14 (by decide), hgpr, e1]; xjts; exact m14
  have q15 : (g5 .GPR)[15]! = Gr0[15]! := by rw [hk5 15 (by decide), hgpr, e1]; xjts; exact m15
  clear hk5 hgpr e1 hs1 hra5 m3 m4 m5 m12 m13 m14 m15
  generalize hG11 : g5 .GPR = G11 at *
  -- test %r14d,%r14d; jle
  xstep Hc
  xstep Hc
  split at hrip
  · -- (no instructions: `len ≥ 1`, but the jump is harmless)
    have H3 : (g5 .GPR)[3]! = p := by rw [hgpr]; exact q3
    have H4 : (g5 .GPR)[4]! = S0 - 40 := by rw [hgpr]; exact h45
    have H5 : (g5 .GPR)[5]! = lfp := by rw [hgpr]; exact q5
    have H12 : (g5 .GPR)[12]! = nfp := by rw [hgpr]; exact q12
    have H13 : (g5 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by rw [hgpr]; exact q13
    have H15 : (g5 .GPR)[15]! = Gr0[15]! := by rw [hgpr]; exact q15
    rw [show 8 * n = 8 * (List.replicate n (0 : BitVec 64)).length by simp]
    iapply (xjt_p23 (L := List.replicate n 0) (nf := nf') (pmr := pm) hpr' hcfg hrip H3 H4 H5 H12 H13 H15 hS hal hsl
      (by simp) hnf' hn (by omega) hnj) $$ HC HΦ Hvm Ho Hc Hs [H0] P3 P5 P12 P13 P14 HW Hg Hj Hlf Hnf Hr
    · iapply slots_of_ptsN $$ H0
    iintro %f' %hx Hok Hs H6 HW Hg Hj Hr
    iapply K $$ %f' %hx [Hok Hs H6 HW Hg Hj Hlo] Hr
    dsimp only
    iframe Hok HW Hg Hj
    ihave H := hsp2.2 $$ [Hs H6]
    · iframe
    ihave H := (slots_mvk rfl (show jcW - 16 + 6 = jcW - 10 by unfold jcW; rfl)) $$ H
    ihave H := hsp1.2 $$ [Hlo H]
    · iframe
    iapply (slots_mvk rfl (show 10 + (jcW - 10) = jcW by unfold jcW; rfl)) $$ H
  · -- xor %edi,%edi; the outer loop
    xstep Hc
    ihave ⟨%hl1, Bl, Kl⟩ := xjt_mb $$ Hlf
    ihave ⟨%hl2, Bn, Kn⟩ := xjt_mb $$ Hnf
    iapply (xjt_outer n (by omega) lfp nfp nf' hnf' n 0 (List.replicate n 0) g5 (by omega) (by omega) (by simp)
      hcfg hrip (by rw [hgpr]; xjts; try rfl) (by rw [hgpr]; xjts; exact q13) (by rw [hgpr]; xjts; exact q12)
      (by rw [hgpr]; xjts; exact q5)) $$ Hc Bn Bl
    iintro %g6 %L' %⟨hc6, hr6, hL', hk6⟩ Bn Bl
    ihave Hnf := Kn $$ %_ %hl2 Bn
    ihave Hlf := Kl $$ %(wordsBytes L') %(by rw [wordsBytes_length]; omega) Bl
    have H3 : (g6 .GPR)[3]! = p := by rw [hk6 3 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact q3
    have H4 : (g6 .GPR)[4]! = S0 - 40 := by rw [hk6 4 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact h45
    have H5 : (g6 .GPR)[5]! = lfp := by rw [hk6 5 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact q5
    have H12 : (g6 .GPR)[12]! = nfp := by rw [hk6 12 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact q12
    have H13 : (g6 .GPR)[13]! = BitVec.ofNat 64 (8 * n) := by rw [hk6 13 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact q13
    have H15 : (g6 .GPR)[15]! = Gr0[15]! := by rw [hk6 15 (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]; xjts; exact q15
    clear hk6
    rw [show 8 * n = 8 * L'.length by omega]
    iapply (xjt_p23 (L := L') (nf := nf') (pmr := pm) hpr' hc6 hr6 H3 H4 H5 H12 H13 H15 hS hal hsl
      hL' hnf' hn (by omega) hnj) $$ HC HΦ Hvm Ho Hc Hs [H0] P3 P5 P12 P13 P14 HW Hg Hj Hlf Hnf Hr
    · iapply slots_of_ptsN $$ H0
    iintro %f' %hx Hok Hs H6 HW Hg Hj Hr
    iapply K $$ %f' %hx [Hok Hs H6 HW Hg Hj Hlo] Hr
    dsimp only
    iframe Hok HW Hg Hj
    ihave H := hsp2.2 $$ [Hs H6]
    · iframe
    ihave H := (slots_mvk rfl (show jcW - 16 + 6 = jcW - 10 by unfold jcW; rfl)) $$ H
    ihave H := hsp1.2 $$ [Hlo H]
    · iframe
    iapply (slots_mvk rfl (show 10 + (jcW - 10) = jcW by unfold jcW; rfl)) $$ H

end SafeJIT.X86.Sep
