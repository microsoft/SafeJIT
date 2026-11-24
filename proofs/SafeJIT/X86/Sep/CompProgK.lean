/-
`compile_program` (`0x404c90`): from `0x404cb2` (after the prologue): initialise the compiler
struct `c` (`c.src = c.p = src`, `c.filename`, `c.line = 1`, the rest cleared) and
`cur_filename`, then on to the `FnState`.
-/
import SafeJIT.X86.Sep.CompProgJ
import SafeJIT.X86.Sep.CompProgS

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
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404cb2` (RDI = `src`, RSI = `fname`): initialise `c` and `cur_filename`. -/
theorem xcp_setup (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404cb2#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (h7 : (f .GPR)[7]! = src)
    (h6 : (f .GPR)[6]! = fa) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpB E Φ ra dq' pm' G0 -∗ xcpLo G0 -∗
      slots (G0[4]! - 24936) 6 -∗ slots (xcpC G0) 18 -∗ slots (xcpS G0) 3089 -∗ cpVars -∗
      rtWorld -∗ globalsInv -∗ joinSt 0 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc HB Lo H6 Cs Z HV HW HGl HJ0
  have hc : cpW = 2000000 := rfl
  have hc16 : (xcpC G0).toNat % 16 = 0 := by
    rw [hc] at hsl; unfold xcpC; generalize G0[4]! = x at hsl hal ⊢
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; simp; omega
  generalize hG0 : f .GPR = Gr at *
  ihave ⟨%w0, %w16, %w24, %w28, %M, %w136, %hM, C0, C16, C24, C28, CM, C136⟩ :=
    xcp_c_open _ $$ Cs
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have a0 : (f .GPR)[0]! = 0 := by xfdreg; first | rfl | bv_decide
  have a1 : ((f .GPR)[1]!).toNat = 14 := by xfdreg; first | rfl | (simp only [gpr32]; rfl)
  have a2 : (f .GPR)[2]! = src := by xfdreg; exact h7
  have a7 : (f .GPR)[7]! = xcpC G0 + 32#64 := by xfdreg; rw [h4]; unfold xcpC; bv_omega
  have a5 : (f .GPR)[5]! = 0 := by xfdreg; first | rfl | bv_decide
  have a6 : (f .GPR)[6]! = fa := by xfdreg; exact h6
  have a4 : (f .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact h4
  have aG : XcpG G0 (f .GPR) := by xcpg2 hG
  clear hgpr h4 h6 h7 hG
  generalize hG1 : f .GPR = G1 at *
  -- `movq $0, 0x4c(%rsp)`
  rw [ptsN_eq_bytes 8 (xcpC G0 + 28#64) w28]
  xstep Hc with C28 writes (bytesOf 8 0)
  all_goals try (rw [a4, show G0[4]! - (24936 : BitVec 64) + 76#64 = xcpC G0 + 28#64 by bv_omega])
  all_goals try mside
  ihave C28 := ptsN_of_bytes $$ C28
  xstep Hc
  -- `movq $0, 0xb8(%rsp)`
  rw [ptsN_eq_bytes 8 (xcpC G0 + 136#64) w136]
  xstep Hc with C136 writes (bytesOf 8 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [a4, show G0[4]! - (24936 : BitVec 64) + 184#64 = xcpC G0 + 136#64 by bv_omega])
  all_goals try mside
  ihave C136 := ptsN_of_bytes $$ C136
  xstep Hc
  xstep Hc
  have hz : (f .ZMM)[0]!.extractLsb' 0 128 = src.setWidth 128 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
    try rw [hgpr]
    try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rw [a2]
  have b0 : (f .GPR)[0]! = 0 := by xfdreg; exact a0
  have b1 : ((f .GPR)[1]!).toNat = 14 := by xfdreg; exact a1
  have b2 : ((f .GPR)[2]!).toNat = 24712 := by xfdreg; first | rfl | (simp only [gpr32]; rfl)
  have b7 : (f .GPR)[7]! = xcpC G0 + 32#64 := by xfdreg; exact a7
  have b5 : (f .GPR)[5]! = 0 := by xfdreg; exact a5
  have b6 : (f .GPR)[6]! = fa := by xfdreg; exact a6
  have b4 : (f .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact a4
  have b3 : (f .GPR)[3]! = xcpS G0 := by xfdreg; rw [a4]; unfold xcpS; bv_omega
  have bG : XcpG G0 (f .GPR) := by xcpg2 aG
  clear hgpr hzmm a0 a1 a2 a4 a5 a6 a7 aG
  -- `rep stosq` over `c + 32 .. c + 144`
  ihave ⟨W28, B⟩ := xcp_c_mid _ hM $$ [C28 CM C136]
  · iframe
  iapply (wp_stosq_any (a := 0x404c90#64) (bs := xcpCode) (d := xcpC G0 + 32#64) (N := 14)
    (pd := rwPerm) (by simp [hM]) hcfg hrip (by decide) b7 b0 b1 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide +kernel) rfl rfl)
    $$ Hc B
  inext
  iintro B %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -, -, -, -, -, hz3⟩ := hm3
  simp only [vectorUpdate, Functions.RDI, Functions.RCX] at hg3
  have hz' : (f3 .ZMM)[0]!.extractLsb' 0 128 = src.setWidth 128 := by rw [hz3]; exact hz
  have s2 : ((f3 .GPR)[2]!).toNat = 24712 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b2
  have s5 : (f3 .GPR)[5]! = 0 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b5
  have s6 : (f3 .GPR)[6]! = fa := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b6
  have s4 : (f3 .GPR)[4]! = G0[4]! - 24936 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b4
  have s3 : (f3 .GPR)[3]! = xcpS G0 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b3
  have sG : XcpG G0 (f3 .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hg3] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
    · exact bG.1
    · exact bG.2.1
    · exact bG.2.2.1
    · exact bG.2.2.2
  replace hrip3 : f3 .RIP = 0x404cee#64 := by rw [hrip3]; rfl
  clear hg3 hz3 hz b0 b1 b2 b3 b4 b5 b6 b7 bG hrip hcfg
  generalize hG3 : f3 .GPR = G3 at *
  generalize hZ3 : f3 .ZMM = Z3 at *
  ihave ⟨T1, T2, W128, HN, W140⟩ := xcp_c_z _ $$ B
  -- `punpcklqdq %xmm0, %xmm0`
  xstep Hc
  -- `mov %rsi, 0x40(%rsp)`
  rw [ptsN_eq_bytes 8 (xcpC G0 + 16#64) w16]
  xstep Hc with C16 writes (bytesOf 8 fa)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 64#64 = xcpC G0 + 16#64 by bv_omega])
  all_goals try mside
  ihave C16 := ptsN_of_bytes $$ C16
  xstep Hc
  -- `mov %rsi, cur_filename(%rip)`
  unfold cpVars
  icases HV with ⟨⟨%wf, Hfn⟩, Hcl⟩
  rw [ptsN_eq_bytes 8 (&cur_filename#64) wf]
  xstep Hc with Hfn writes (bytesOf 8 fa)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [s6])
  all_goals try (simp only [xcp_curf] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 8) (by simp [bytesOf]) (by decide) _
    | mside
    | skip
  ihave Hfn := ptsN_of_bytes $$ Hfn
  xstep Hc
  -- `movaps %xmm0, 0x30(%rsp)`
  xstep Hc with C0 writes (bytesOf 16 ((src.setWidth 128).extractLsb' 0 64 ++
    (src.setWidth 128).extractLsb' 0 64))
  all_goals try (simp only [tk_setXmm_lo, hz'])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 48#64 = xcpC G0 by bv_omega])
  all_goals try (apply BitVec.eq_of_toNat_eq; have := hc16; simp at this ⊢; omega)
  all_goals try qside s4
  -- `movl $1, 0x48(%rsp)`
  rw [ptsN_eq_bytes 4 (xcpC G0 + 24#64) w24]
  xstep Hc with C24 writes (bytesOf 4 1#32)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 72#64 = xcpC G0 + 24#64 by bv_omega])
  all_goals try (pside)
  ihave C24 := ptsN_of_bytes $$ C24
  have d7 : (f3 .GPR)[7]! = xcpS G0 := by xfdreg; exact s3
  have d6 : (f3 .GPR)[6]! = 0 := by xfdreg; first | rfl | bv_decide
  have d2 : ((f3 .GPR)[2]!).toNat = 24712 := by xfdreg; exact s2
  have d3 : (f3 .GPR)[3]! = xcpS G0 := by xfdreg; exact s3
  have d5 : (f3 .GPR)[5]! = 0 := by xfdreg; exact s5
  have d4 : (f3 .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact s4
  have dG : XcpG G0 (f3 .GPR) := by xcpg2 sG
  ihave ⟨HX, HL⟩ := xcp_c_fin (bs := bs) _ (xcp_dup src).1 (xcp_dup src).2 $$ [C0 C16 C24]
  · iframe
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · unfold cpVarsF; iframe
  iapply (xcp_alloc hpr' hal hsl hbs hsrc hcfg hrip d4 d7 d6 d2 d3 d5 dG) $$ Hc HS HC HΦ Hsrc
    [HB Lo H6 W28 W140 HX HL T1 T2 HN W128 HW HGl HV] Z
  unfold xcpI; iframe

end

end SafeJIT.X86.Sep
