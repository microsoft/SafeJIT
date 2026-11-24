/-
`compile_program` (`0x404c90`): from `0x404d1f` (after `xmalloc`): set up the top-level
`Function` and `FnState`, then run to the end.
-/
import SafeJIT.X86.Sep.CompProgR
import SafeJIT.X86.Sep.LeafPtsN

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

set_option hygiene false in
/-- `XcpG` after steps writing only scratch registers, component by component (`xcpg`'s
`assumption` can get lost in the register values). -/
macro "xcpg2 " h:term : tactic => `(tactic| exact ⟨by xfdreg; exact ($h).1, by xfdreg; exact ($h).2.1,
  by xfdreg; exact ($h).2.2.1, by xfdreg; exact ($h).2.2.2⟩)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

/-- What `compile_program` carries from `xmalloc` to the first `lex`. -/
abbrev xcpI (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa : Addr)
    (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(xcpB E Φ ra dq' pm' G0 ∗ xcpLo G0 ∗ slots (G0[4]! - 24936) 6 ∗
    word4 (xcpC G0 + 28#64) ∗ word4 (xcpC G0 + 140#64) ∗ cxX (xcpC G0) ∗
    lxAt (xcpC G0) src bs 0 1#32 ∗ tokW (xcpC G0 + 32#64) ∗ tokW (xcpC G0 + 80#64) ∗
    nestAt (xcpC G0) 0 ∗ word8 (xcpC G0 + 128#64) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404d1f` (RAX = the new `Function` `p`, zeroed): set up the function and the `FnState`. -/
theorem xcp_pinit (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {p : Addr}
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + 136 < 2 ^ 64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404d1f#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (h0 : (f .GPR)[0]! = p)
    (h3 : (f .GPR)[3]! = xcpS G0) (h5 : (f .GPR)[5]! = 0) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpI E Φ ra dq' pm' fa src bs G0 -∗
      ptsN (xcpS G0) (.own 1) rwPerm 8 0 -∗
      bytesAt (xcpS G0 + 8#64) rwPerm (List.replicate 24704 0) -∗
      bytesAt p rwPerm (List.replicate 136 0) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc HI HS0 Z Hblk
  icases HI with ⟨HB, Lo, H6, W28, W140, HX, HL, T1, T2, HN, ⟨%wc, Hcs⟩, HW, HGl, HV⟩
  have hc : cpW = 2000000 := rfl
  rw [hc] at hsl
  generalize hG0 : f .GPR = Gr at *
  ihave ⟨HS8, Z⟩ := zcut (a := xcpS G0 + 8#64) (b := xcpS G0 + 16#64) 8 24696 (by bv_omega) $$ Z
  ihave ⟨P0, Q⟩ := zcut (a := p) (b := p + 8#64) 8 128 (by bv_omega) $$ Hblk
  ihave ⟨Q, P128⟩ := (zeros_split (a := p + 8#64) (b := p + 128#64) 128 120 (by omega)
    (by bv_omega)).1 $$ Q
  ihave P128 := zeros_ptsN 8 $$ P128
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (xcpS G0 + 8#64) 0]
  xstep Hc with HS8 writes (bytesOf 8 p)
  all_goals try (rw [h4, show G0[4]! - (24936 : BitVec 64) + 200#64 = xcpS G0 + 8#64 by bv_omega])
  all_goals try (rw [h0])
  all_goals try mside
  ihave HS8 := ptsN_of_bytes $$ HS8
  xstep Hc
  rw [ptsN_eq_bytes 8 p 0]
  xstep Hc with P0 writes (bytesOf 8 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (p + 128#64) 0]
  xstep Hc with P128 writes (bytesOf 8 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0])
  all_goals try mside
  have hand : p + 8#64 &&& 18446744073709551608#64 = p + 8#64 := by
    have hq : p &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and]
      rw [show (BitVec.toNat 15#64) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp; omega
    bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have r1 : ((f .GPR)[1]!).toNat = 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp only [gpr32]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0, hand, show p - (p + 8#64) + 136#64 = 128#64 by bv_omega]; rfl
  have r7 : (f .GPR)[7]! = p + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0, hand]
  have r0 : (f .GPR)[0]! = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h5
  have r3 : (f .GPR)[3]! = xcpS G0 := by xfdreg; exact h3
  have r4 : (f .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact h4
  have r6 : (f .GPR)[6]! = xcpC G0 := by xfdreg; rw [h4]; bv_omega
  have hG1 : XcpG G0 (f .GPR) := by xcpg2 hG
  clear e1 hgpr
  ihave Q : bytesAt (p + 8#64) rwPerm (List.replicate (8 * 16) 0) $$ [Q P128]
  · rw [show 8 * 16 = 128 from rfl]
    iapply (zeros_split (a := p + 8#64) (b := p + 128#64) 128 120 (by omega) (by bv_omega)).2
    isplitl [Q]
    · iexact Q
    rw [show 128 - 120 = 8 from rfl, ← bytesOf_zero]; iexact P128
  iapply (wp_stosq0 (a := 0x404c90#64) (bs := xcpCode) (d := p + 8#64) (N := 16) (pd := rwPerm)
    hcfg hrip (by decide) r7 r0 r1 (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) rfl rfl) $$ Hc Q
  inext
  iintro Q %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  simp only [vectorUpdate, Functions.RDI, Functions.RCX] at hg3
  have hG2 : XcpG G0 (f3 .GPR) := by
    rw [hg3]; repeat (first | assumption | refine XcpG.set ?_ (by decide) _)
  have s4 : (f3 .GPR)[4]! = G0[4]! - 24936 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r4
  have s3 : (f3 .GPR)[3]! = xcpS G0 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r3
  have s6 : (f3 .GPR)[6]! = xcpC G0 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r6
  replace hrip3 : f3 .RIP = 0x404d58#64 := by rw [hrip3]; rfl
  clear hg3 hG1 r0 r1 r3 r4 r6 r7 hrip hcfg hG h4 h0 h3 h5
  generalize hG3 : f3 .GPR = G3 at *
  have hS200 : G3[4]! + 200#64 = xcpS G0 + 8#64 := by rw [s4]; bv_omega
  xstep Hc
  rw [ptsN_eq_bytes 8 (xcpS G0 + 8#64) p]
  xstep Hc with HS8 (v := p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hS200])
  all_goals try mside
  ihave HS8 := ptsN_of_bytes $$ HS8
  ihave Hb : bytesAt p rwPerm (List.replicate 136 0) $$ [P0 Q]
  · iapply (zeros_split (a := p) (b := p + 8#64) 136 8 (by omega) (by bv_omega)).2
    rw [show 136 - 8 = 8 * 16 from rfl, ← bytesOf_zero 8]
    isplitl [P0]
    · iexact P0
    iexact Q
  ihave ⟨F8, F16, Fz⟩ := fn_zero p $$ Hb
  rw [ptsN_eq_bytes 8 (p + 8#64) 0]
  xstep Hc with F8 writes (bytesOf 8 0x4181e6#64)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  ihave F8 := ptsN_of_bytes $$ F8
  -- the `FnState`'s tail: `top_level = 1`, `last_op = prev_op = -1`
  ihave ⟨ZA, Z⟩ := (zeros_split (a := xcpS G0 + 16#64) (b := xcpS G0 + 24668#64) 24696 24652
    (by omega) (by bv_omega)).1 $$ Z
  rw [show 24696 - 24652 = 1 + 43 from rfl]
  ihave ⟨ZT, Z⟩ := zcut (a := xcpS G0 + 24668#64) (b := xcpS G0 + 24669#64) 1 43 (by bv_omega) $$ Z
  ihave ⟨ZC, Z⟩ := (zeros_split (a := xcpS G0 + 24669#64) (b := xcpS G0 + 24680#64) 43 11
    (by omega) (by bv_omega)).1 $$ Z
  rw [show 43 - 11 = 8 + 24 from rfl]
  ihave ⟨ZM, ZB⟩ := zcut (a := xcpS G0 + 24680#64) (b := xcpS G0 + 24688#64) 8 24 (by bv_omega) $$ Z
  rw [ptsN_eq_bytes 1 (xcpS G0 + 24668#64) 0]
  xstep Hc with ZT writes (bytesOf 1 1#8)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 24860#64 = xcpS G0 + 24668#64 by bv_omega])
  all_goals try (pside)
  ihave ZT := ptsN_of_bytes $$ ZT
  rw [ptsN_eq_bytes 8 (xcpS G0 + 24680#64) 0]
  xstep Hc with ZM writes (bytesOf 8 18446744073709551615#64)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 24872#64 = xcpS G0 + 24680#64 by bv_omega])
  all_goals try mside
  ihave ZM := ptsN_of_bytes $$ ZM
  rw [ptsN_eq_bytes 8 (xcpC G0 + 128#64) wc]
  xstep Hc with Hcs writes (bytesOf 8 (xcpS G0))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [s4, show G0[4]! - (24936 : BitVec 64) + 176#64 = xcpC G0 + 128#64 by bv_omega])
  all_goals try (rw [s3])
  all_goals try mside
  ihave Hcs := ptsN_of_bytes $$ Hcs
  have k4 : (f3 .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact s4
  have k7 : (f3 .GPR)[7]! = G0[4]! - 24936 := by xfdreg; exact s4
  have k6 : (f3 .GPR)[6]! = xcpC G0 := by xfdreg; exact s6
  have kG : XcpG G0 (f3 .GPR) := by xcpg2 hG2
  ihave ⟨HE0, HC0, HL0, HT0, HP0, Hpad⟩ := xcp_fs_init_b (xcpS G0) 0 1#8 $$ [ZA ZT ZC ZM ZB]
  · iframe
  ihave #Hmain : cstrQ 0x4181e6#64 .discard pm (cMsg "<main>") $$ []
  · unfold cstrQ
    isplitr
    · ipureintro; decide +kernel
    iapply (lx_ro xcp_main_ro) $$ HC
  ihave %hpm := (cCtx_rt.trans rtCtx_pm) $$ HC
  ihave Hfn := fn_fresh (nm := 0x4181e6#64) (np := 0) (pn := pm) (sn := cMsg "<main>") ⟨hp.1, hp.2.1⟩
    ⟨hpm, by decide, by decide⟩ $$ [F8 F16 Fz]
  · iframe; imodintro; iexact Hmain
  ihave HCs : lvCs (xcpS G0) (e0 0) $$ [HC0]
  · unfold lvCs
    rw [show (e0 0).nics = 0 from rfl]
    iexists []; isplitr
    · ipureintro; rfl
    iexact HC0
  ihave HR : xcpR E Φ ra dq' pm' fa G0 p $$ [HB Lo H6 W28 W140 HS0 HS8 Hfn HT0 HP0 Hpad HW HGl HV
    HN HX]
  · unfold xcpR; iframe
  ihave HL0 : lcAt (xcpS G0) [] (e0 0).nlocals $$ [HL0]
  · rw [show (e0 0).nlocals = 0 from rfl]; iexact HL0
  iapply (xcp_run (ls := []) hpr' hal (by rw [hc]; exact hsl) hbs hsrc (e0_inv 0) hcfg hrip k4 k7
    k6 kG) $$ Hc HS HC HΦ Hsrc HR HL T1 T2 Hcs HE0 HCs HL0

end

end SafeJIT.X86.Sep
