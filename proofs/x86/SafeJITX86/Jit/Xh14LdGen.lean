import SafeJITX86.Jit.Xh14LdG1
import SafeJITX86.Jit.Xh14LdG3
import SafeJITX86.Jit.Xh14LdG4

/-! `load_double` (`0x409f90`): the whole generic path from `0x409ff1` to the return. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xld_patch_len (l : List Byte) (a : Nat) : (xldPatch l a).length = l.length := by
  simp [xldPatch]

theorem xld_de_len (s : Jit.JS) :
    s.buf.length ≤ (xldDe s).buf.length ∧ (xldDe s).buf.length ≤ s.buf.length + 6 := by
  unfold xldDe; split <;> simp [Jit.branchFwdB, Jit.le32]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xld_xjB {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1
  iintro %bs H1
  iframe
  ipureintro; exact h

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable {os : OS} {pm : Perm} {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 16000000 in
theorem xld_gen {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra j pmp : Addr} {x : Nat}
    {s1 : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409ff1#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) (hx : x < 16)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat) (hl : s1.buf.length + 512 < 2 ^ 29) :
    ⊢ codeAt 0x409f90#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗ xjSt j pmp s1 -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗
        xjSt j pmp (xldGen x s1) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S3 S5 S12 S13 S14 Hra HW HS K
  have hT := xld_tagOfB_len 10
  have hE0 := xp_emitB_len 0 0 0x81 7 false 11 0
  have hE1 := xp_emitB_len 0xf2 0 0xf2a x false 10 0
  have hE2 := xp_emitB_len 0x66 1 0xf6e x false 10 0
  have hbf5 : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  have hbfn : (Jit.branchFwdB none).length = 5 := by simp [Jit.branchFwdB, Jit.le32]
  have hB1 : (xldB1 s1.buf).length ≤ s1.buf.length + 35 := by
    simp only [xldB1, List.length_append, Jit.le32, List.length_cons, List.length_nil]; omega
  have hB3 : (xldB3 x s1.buf).length = (xldB1 s1.buf).length + 6 + (Jit.emitB 0xf2 0 0xf2a x false 10 0).length := by
    simp only [xldB3, List.length_append, hbf5]
  have hB4 : (xldB4 x s1.buf).length = (xldB3 x s1.buf).length + 5 := by
    simp only [xldB4, xld_patch_len, List.length_append, hbfn]
  ihave ⟨HB, Hback⟩ := xld_xjB $$ HS
  ihave Hs := slots_mv (b := sp - 40 - 296) (by bv_omega) $$ Hs
  iapply xld_g1 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) (B := s1.buf) hcfg hrip h4 h3
    (by bv_omega) (by bv_omega) (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hc1, hr1, hk1⟩ Hs HW HB
  iapply xld_g2 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) (B := xldB1 s1.buf) (r15 := Gr[15]!)
    hc1 hr1 (by rw [hk1 4 (by simp), h4]) (by rw [hk1 3 (by simp), h3]) (by rw [hk1 5 (by simp), h5])
    (by rw [hk1 15 (by simp), h15]) hx (by bv_omega) (by bv_omega) (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f2 %⟨hc2, hr2, h42, h32, h52, h152, h132⟩ Hs HW HB
  have e4 : xldPatch (xldB1 s1.buf ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0xf2 0 0xf2a x false 10 0 ++
      Jit.branchFwdB none) ((xldB1 s1.buf).length + 2) = xldB4 x s1.buf := by
    simp only [xldB4, xldB3]
  rw [e4]
  ihave HS := Hback $$ %(xldB4 x s1.buf) HB
  iapply xld_g3 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) (pmp := pmp)
    (st := { s1 with buf := xldB4 x s1.buf }) hc2 hr2 h42 h32 (by bv_omega) (by bv_omega)
    (by simp only; omega) $$ Hc HR HΦ Hs HW HS
  iintro %f3 %⟨hc3, hr3, hk3⟩ Hs HW HS
  have hD := xld_de_len { s1 with buf := xldB4 x s1.buf }
  simp only at hD
  ihave ⟨HB, Hback⟩ := xld_xjB $$ HS
  ihave Hs := slots_mv (b := sp - 336) (by bv_omega) $$ Hs
  iapply xld_g4 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) (a := (xldB3 x s1.buf).length + 1) hc3 hr3
    (by rw [hk3 4 (by simp), h42]) (by rw [hk3 3 (by simp), h32]) (by rw [hk3 5 (by simp), h52])
    (by rw [hk3 13 (by simp), h132]; congr 1; simp only [xldB3, List.length_append, hbfn] at *; omega)
    (by rw [hk3 15 (by simp), h152]) hpr' hx (by omega) hal hsl (by omega)
    $$ Hc HR HΦ Hs S3 S5 S12 S13 S14 Hra HW HB
  iintro %f' %hret Hs Hra HW HB
  have hG : xldGen x s1 = { (xldDe { s1 with buf := xldB4 x s1.buf }) with
      buf := xldPatch ((xldDe { s1 with buf := xldB4 x s1.buf }).buf ++ Jit.emitB 0x66 1 0xf6e x false 10 0)
        ((xldB3 x s1.buf).length + 1) } := rfl
  rw [hG]
  iapply K $$ %f' %hret Hs Hra HW
  ihave HS := Hback $$ %_ HB
  iexact HS

end SafeJIT.X86.Sep
