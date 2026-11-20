import SafeJITX86.Jit.XJcIterStub3

/-! # One iteration of `jit_compile`'s main loop: the deopt stub

`0x40f1e0` → `0x40ec2d`: `genStub pc`, composed from its three parts. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xji_liB_eq (d : Nat) (v : Int) : liB d v = xjLiB d v := rfl

/-- The stub's code, in the order the machine code writes it. -/
theorem xji_stub_buf (pc : Nat) (i : JIn) (s : JS) (hg : s.guards ≠ [])
    (hb : ∀ g ∈ s.guards, g + 4 ≤ s.buf.length) :
    (jexec (genStub pc) i s).2 = xjSB s (xjSet4 (xjSet4
      (xjPatchAllB (s.buf ++ branchFwdB none) (s.buf.length + 5) s.guards ++ liB 0 pc ++
        liB 1 (i.fc.depthAt pc) ++ branchFwdB none)
      ((xjPatchAllB (s.buf ++ branchFwdB none) (s.buf.length + 5) s.guards ++ liB 0 pc ++
        liB 1 (i.fc.depthAt pc)).length + 1)
      (relTo ((xjPatchAllB (s.buf ++ branchFwdB none) (s.buf.length + 5) s.guards ++ liB 0 pc ++
        liB 1 (i.fc.depthAt pc)).length + 1) s.deoptExit))
      (s.buf.length + 1)
      (relTo (s.buf.length + 1) ((xjPatchAllB (s.buf ++ branchFwdB none) (s.buf.length + 5) s.guards ++
        liB 0 pc ++ liB 1 (i.fc.depthAt pc)).length + 5))) := by
  rw [xjexec_genStub pc i s hg hb]
  congr 1
  rw [xjPatchAllB_app _ _ _ _ hb]
  simp only [xjStubB, xjStubN, xji_liB_eq, RAX, RCX]
  have hPl := xjPatchAllB_length s.buf (s.buf.length + 5) s.guards
  generalize xjPatchAllB s.buf (s.buf.length + 5) s.guards = P at hPl ⊢
  generalize xjLiB 0 pc = l0
  generalize xjLiB 1 (i.fc.depthAt pc) = l1
  have e0 : branchFwdB none = [0xe9, 0, 0, 0, 0] := rfl
  simp only [e0]
  rw [show P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1 ++ [233, 0, 0, 0, 0] =
      (P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1) ++ (233 :: [0, 0, 0, 0] ++ []) by simp, xjSet4_mid]
  generalize hv : relTo ((P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1).length + 1) s.deoptExit = v1
  have hX : (P ++ ([233, 0, 0, 0, 0] : List (BitVec 8)) ++ l0 ++ l1).length =
      s.buf.length + 5 + l0.length + l1.length := by simp; omega
  rw [hX] at hv ⊢
  rw [show P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1 ++ (233 :: le32 v1 ++ []) =
      P ++ (233 :: [0, 0, 0, 0] ++ (l0 ++ l1 ++ 233 :: le32 v1)) by simp,
    show s.buf.length + 1 = P.length + 1 by omega, xjSet4_mid, ← hv, hPl]
  simp only [List.append_assoc, List.cons_append]
  rw [show s.buf.length + 5 + l0.length + l1.length + 5 - 4 = s.buf.length + 5 + l0.length + l1.length + 1 by omega]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xji_st_SB (j pmp : Addr) (s : Jit.JS) (b : List Byte) :
    xjSt j pmp (Jit.xjSB s b) = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf j b ∗
      xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

/-- **The deopt stub** (`0x40f1e0` → `0x40ec2d`): `genStub pc` with pending guards. -/
theorem xji_stub {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f1e0#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h14 : (g .GPR)[14]! = p)
    (hpc : pc < fi.fc.len) (hgs : s.guards ≠ []) (hb : ∀ x ∈ s.guards, x + 4 ≤ s.buf.length)
    (hl : s.buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ codeAt 0x40f1e0#64 xjiStCode -∗ slots (S - 312#64) 39 -∗
      xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ec2d#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[1]! = pmp ∧
          ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 13 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [Jit.xji_stub_buf pc (xjcIn fi fb) s hgs hb, xji_st_SB, show (xjcIn fi fb).fc = fi.fc from rfl]
  iintro #HR #HΦ #Hfn #Hc Hs Hos Hst K
  unfold xjSt
  icases Hst with ⟨%hfx, Hb, Hpm, Hfx, Hde, Hg, Ht, Hf⟩
  iapply xji_st1 (bs := s.buf) (gs := s.guards) (tot := s.nguardsTotal) hcfg hrip h4 hS hsl hgs hb
    (by omega) $$ HR HΦ Hc Hs Hos Hb Hg
  iintro %g1 %⟨c1, r1, s1, q5, k1⟩ Hs Hos Hb Hg
  have hB1 : (Jit.xjPatchAllB (s.buf ++ Jit.branchFwdB none) (s.buf.length + 5) s.guards).length =
      s.buf.length + 5 := by simp [xji_bfB_length]
  iapply xji_st2 (fi := fi) (pc := pc) c1 r1 s1 hS hsl
    (by rw [k1 13 (by decide) (by decide)]; exact h13) (by rw [k1 14 (by decide) (by decide)]; exact h14)
    hpc (by rw [hB1]; omega) $$ HR HΦ Hfn Hc Hs Hos Hb
  iintro %g2 %⟨c2, r2, s2, k2⟩ Hs Hos Hb
  have l0 := xji_liB_len 0 pc
  have l1 := xji_liB_len 1 (fi.fc.depthAt pc)
  iapply xji_st3 (pmp := pmp) (L := s.buf.length) (de := s.deoptExit) (ep := s.epilogue) c2 r2 s2 hS hsl
    (by rw [k2 5 (by decide)]; exact q5) (by simp only [List.length_append, hB1]; omega)
    (by simp only [List.length_append, hB1]; omega) $$ HR HΦ Hc Hs Hos Hb Hde Hpm
  iintro %g3 %⟨c3, r3, s3, q1, k3⟩ Hs Hos Hb Hde Hpm
  iapply K $$ %g3 %⟨c3, r3, s3, q1, fun i hi h5 h13 =>
      (k3 i hi h5 h13).trans ((k2 i hi).trans (k1 i hi h5))⟩ [Hs] [Hos] [Hb Hpm Hfx Hde Hg Ht Hf]
  · iexact Hs
  · iexact Hos
  · isplitr
    · ipureintro; exact hfx
    iframe

end

end SafeJIT.X86.Sep
