/-
`var_declaration` (`0x4038d0`): the declarator loop head (`0x4038f0`), by Löb induction:
`expect_ident`, then the name check.
-/
import SafeJIT.X86.Sep.CompVarDeclK
import SafeJIT.X86.Sep.Intf.CompIdent

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls0 : List Loc} {n : Nat} {tb : BitVec 8} {G0 : Vector (BitVec 64) 16}
  {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4038f0`: the declarator loop head. -/
theorem xvd_loop (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hn : n ≤ 1000)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 := by
  iintro #Hc #PP #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e %ls %⟨hcfg, hrip, hG, h4, hok, hls⟩ HF Lo HW HGl HV HP HN HTl
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨Hb, Hs, S1⟩ := xvd_lo_open 248 (by omega) hsl (a := G0[4]! - 96 - 1984) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4038f8#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! := by xvdreg; exact h3
  have M := expect_ident_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs hsrc
  rw [c4, c7] at M
  iapply M $$ HC HΦ Hsrc Hs HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HQ S0
  subst hra1
  clear M
  have hG2 : VdG G0 (f2 .GPR) := hG1.ret hk2
  have k4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG1 hs96
  icases HQ with ⟨%nm, %⟨hnm, -⟩, #Hnm, Hs, HW, HV, HT⟩
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 248 (by omega) hsl (a := G0[4]! - 96 - 1984) (by bv_omega) $$ Hb Hs S0
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  obtain ⟨p, hp⟩ : ∃ p, (f2 .GPR)[0]! = p := ⟨_, rfl⟩
  rw [hp]
  generalize hG2' : f2 .GPR = G2 at *
  xstep Hc
  have hG3 : VdG G0 (f2 .GPR) := by xvdg
  have d4 : (f2 .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact k4
  have d5 : (f2 .GPR)[5]! = p := by xvdreg; exact hp
  iapply xvd_chk hpr' hal hsl hbs hn hsrc (nm := nm) (by omega) hok hls hcfg hrip d4 hG3 d5
    $$ Hc PP HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
