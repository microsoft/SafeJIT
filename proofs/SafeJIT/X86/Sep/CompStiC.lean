/-
`statement_inner` (`0x404080`): the calls from the body (with the return-address slot at
`G0[4] - 368` and the callees' stack below it).
-/
import SafeJIT.X86.Sep.CompStiA
import SafeJIT.X86.Sep.CompPPrec
import SafeJIT.X86.Sep.Intf.CompVarDecl
import SafeJIT.X86.Sep.Intf.CompStmtE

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

/-- `XsG` after returning from a call made from the body. -/
theorem XsG.of_ret {G0 Gr : Vector (BitVec 64) 16} {ra : Addr} {f2 : Regs}
    (h13 : Gr[13]! = G0[7]!) (hX : XRet Gr (G0[4]! - 368) ra f2) : XsG G0 (f2 .GPR) :=
  ⟨by rw [hX.2.2.1]; bv_omega, (hX.2.2.2 13 (by decide)).trans h13⟩

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16} {f : Regs} {ra1 : Addr}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The continuation of a call from the body. -/
abbrev xscK (E : CoPset) (Φ : Byte → IP) (G0 : Vector (BitVec 64) 16) (n : Nat) (tb : BitVec 8)
    (Gr : Vector (BitVec 64) 16) (ra1 : Addr) (P : Regs → Prop) (R : IP) : IP :=
  iprop(∀ f2, ⌜XRet Gr (G0[4]! - 368) ra1 f2 ∧ P f2⌝ -∗ xstLo G0 n tb -∗ slots (G0[4]! - 368) 1 -∗
    R -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `accept(c, str)`. -/
theorem xsc_acc (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &accept#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {a : Addr} {str : List Byte}
    (hro : RoHas a (str ++ [0])) (h0 : 0 ∉ str) (h6 : (f .GPR)[6]! = a) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True) iprop(rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc Lo S0 HW HV HT K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave %hpm := lx_pm' $$ HC
  ihave #Hs := ol_lit hro h0 $$ HC
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 246 (by omega) hsl (a := G0[4]! - 368 - 1968) (by bv_omega) $$ Lo
  have M := accept_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := str) hcfg hrip rfl hpm
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) hbs
  rw [h4, h7, h6] at M
  iapply M $$ HC HΦ Hsrc Hs Hsp HW HV HT S0
  iintro %f2 %hX ⟨Hsp, HW, HV, HT⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 246 (by omega) hsl (a := G0[4]! - 368 - 1968) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HV HT]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `expect(c, str)`. -/
theorem xsc_exp (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &expect#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {a : Addr} {str : List Byte}
    (hro : RoHas a (str ++ [0])) (h0 : 0 ∉ str) (h6 : (f .GPR)[6]! = a) (ha0 : a ≠ 0)
    (hs32 : str.length < 2 ^ 32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True) iprop(rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc Lo S0 HW HV HT K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave %hpm := lx_pm' $$ HC
  ihave #Hs := ol_lit hro h0 $$ HC
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 246 (by omega) hsl (a := G0[4]! - 368 - 1968) (by bv_omega) $$ Lo
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := str) hcfg hrip rfl hpm
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) hbs (by rw [h6]; exact ha0) hs32 hsrc
  rw [h4, h7, h6] at M
  iapply M $$ HC HΦ Hsrc Hs Hsp HW HV HT S0
  iintro %f2 %hX ⟨Hsp, HW, HV, HT⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 246 (by omega) hsl (a := G0[4]! - 368 - 1968) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HV HT]
  iframe


variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op_effect(c, op, pops, pushes)`. -/
theorem xsc_eoe (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_op_effect#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {op pops pushes : Nat}
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => e.sp - pops + pushes ≤ 30000)
        iprop(rtWorld ∗ cpVarsF fa ∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗
          emAt s (e.emitOpEffect op pops pushes)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV Hfs HE K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 232 (by omega) hsl (a := G0[4]! - 368 - 1856) (by bv_omega) $$ Lo
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h6 h2 h1 hop hpo hpu
  rw [h4, h7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %hX ⟨%hp, Hsp, HW, HV, Hfs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 232 (by omega) hsl (a := G0[4]! - 368 - 1856) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, hp⟩ Lo S0 [HW HV Hfs HE]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_jump(c, op)`. -/
theorem xsc_ej (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_jump#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {op : Nat}
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      xscK E Φ G0 n tb (f .GPR) ra1
        (fun f2 => (f2 .GPR)[0]! = BitVec.ofNat 64 (e.len + 1) ∧ e.sp - cPops op + cPushes op ≤ 30000)
        iprop(rtWorld ∗ cpVarsF fa ∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗
          emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV Hfs HE K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 235 (by omega) hsl (a := G0[4]! - 368 - 1880) (by bv_omega) $$ Lo
  have M := emit_jump_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h6 hop hpo
  rw [h4, h7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %hX ⟨%hp, Hsp, HW, HV, Hfs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 235 (by omega) hsl (a := G0[4]! - 368 - 1880) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, hp⟩ Lo S0 [HW HV Hfs HE]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_jump_back(c, tg)`. -/
theorem xsc_ejb (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_jump_back#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {tg : Nat}
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 tg) (ht : tg < e.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => e.sp ≤ 30000)
        iprop(rtWorld ∗ cpVarsF fa ∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗
          emAt s (e.jumpBack tg)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV Hfs HE K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 236 (by omega) hsl (a := G0[4]! - 368 - 1888) (by bv_omega) $$ Lo
  have M := emit_jump_back_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h6 ht
  rw [h4, h7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %hX ⟨%hp, Hsp, HW, HV, Hfs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 236 (by omega) hsl (a := G0[4]! - 368 - 1888) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, hp⟩ Lo S0 [HW HV Hfs HE]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_pop(c)`. -/
theorem xsc_pop (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_pop#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {opn : List (Nat × Nat)}
    (hI : e.Inv opn) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(rtWorld ∗ cpVarsF fa ∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗
          emAt s e.emitPop) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV Hfs HE K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 234 (by omega) hsl (a := G0[4]! - 368 - 1872) (by bv_omega) $$ Lo
  have M := emit_pop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) hI hs1
  rw [h4, h7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %hX ⟨Hsp, HW, HV, Hfs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 234 (by omega) hsl (a := G0[4]! - 368 - 1872) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HV Hfs HE]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_const(c, v)`. -/
theorem xsc_ec (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_const#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {cs : List (BitVec 64)} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ csAt s cs e.nics -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => e.sp + 1 ≤ 30000)
        iprop(rtWorld ∗ cpVarsF fa ∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗
          csAt s (addC cs (f .GPR)[6]!) e.nics ∗
          emAt s ({ e with nconsts := (addC cs (f .GPR)[6]!).length }.emitIns Op.CONST 0 1
            (Em.u16b (cs.idxOf (f .GPR)[6]!)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv Lo S0 HW HV Hfs HE Hcs K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 238 (by omega) hsl (a := G0[4]! - 368 - 1904) (by bv_omega) $$ Lo
  have M := emit_const_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (cs := cs) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
  rw [h4, h7] at M
  iapply M $$ HC HΦ Hv Hcs HV Hsp HW Hfs HE S0
  iintro %f2 %hX ⟨%hp, Hsp, HW, HV, Hfs, Hcs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 238 (by omega) hsl (a := G0[4]! - 368 - 1904) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, hp⟩ Lo S0 [HW HV Hfs HE Hcs]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_byte(fs, b)`. -/
theorem xsc_eb (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &emit_byte#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) {code tgt : List Byte} {depth : List (BitVec 16)} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗
      bufAt (f .GPR)[7]! code depth tgt -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(rtWorld ∗ cpVarsF fa ∗
          bufAt (f .GPR)[7]! (code ++ [(f .GPR)[6]!.setWidth 8]) (depth ++ [-1]) (tgt ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV HB K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 228 (by omega) hsl (a := G0[4]! - 368 - 1824) (by bv_omega) $$ Lo
  have M := emit_byte_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (code := code) (tgt := tgt) (depth := depth) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
  rw [h4] at M
  iapply M $$ HC HΦ HV Hsp HW HB S0
  iintro %f2 %hX ⟨Hsp, HW, HV, HB⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 228 (by omega) hsl (a := G0[4]! - 368 - 1824) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HV HB]
  iframe


variable [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `parse_prec(c, prec)` at the statement's nesting. -/
theorem xsc_pp (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &parse_prec#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {prec : Nat}
    {opn : List (Nat × Nat)} (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec) (hp : prec ≤ 13)
    (hI : e.Inv opn) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True) (ppiPost fa G0[7]! src bs s e opn ls n) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc Lo S0 HW HGl HV HP HN K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have h1 := ppS_succ (n := n) hn
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open (ppS (n + 1) + 2) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * (ppS (n + 1) + 2))) rfl $$ Lo
  have M := parse_prec_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn)
    (ls := ls) (n := n) (prec := prec) (wd := ppS (n + 1) + 2) hcfg hrip rfl
    (by rw [h4]; bv_omega) (Nat.le_refl _) (by rw [h4]; bv_omega) h6 hp hn hI hbs hsrc
  rw [h4, h7] at M
  iapply M $$ PP HC HΦ Hsrc Hsp HW HGl HV HP HN S0
  iintro %f2 %hX ⟨Hsp, HQ⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close (ppS (n + 1) + 2) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * (ppS (n + 1) + 2))) rfl $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 HQ

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `parse_prec_inner(c, prec)` at nesting `n + 1` (after the statement's own increment). -/
theorem xsc_ppi (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = 0x402e50#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {prec : Nat}
    {opn : List (Nat × Nat)} (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec) (hp : prec ≤ 13)
    (hI : e.Inv opn) (hn1 : n + 1 ≤ 1000) :
    ⊢ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! (n + 1) -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        (ppiPost fa G0[7]! src bs s e opn ls (n + 1)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro PP #HC #HΦ #Hsrc Lo S0 HW HGl HV HP HN K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have h1 := ppS_succ (n := n) hn
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open (ppS (n + 1)) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * ppS (n + 1))) rfl $$ Lo
  have M := ppix_use (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn) (ls := ls)
    (n := n + 1) (prec := prec) hcfg hrip rfl h4 h7 (by bv_omega) (by bv_omega) h6 hp hn1
    hI hbs hsrc
  iapply M $$ PP HC HΦ Hsrc Hsp HW HGl HV HP HN S0
  iintro %f2 %hX ⟨Hsp, HQ⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close (ppS (n + 1)) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * ppS (n + 1))) rfl $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 HQ

variable [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `var_declaration(c, is_var)`. -/
theorem xsc_vd (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &var_declaration#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {opn : List (Nat × Nat)}
    (hI : e.Inv opn) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(∃ e' ls', ⌜StOk e e' opn ∧ ls <+: ls'⌝ ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
          pStX G0[7]! src bs s e' ls' ∗ nestAt G0[7]! n ∗ tlAt s tb) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc Lo S0 HW HGl HV HP HN HTl K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have h1 := ppS_succ (n := n) hn
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open (vdS n) (by unfold vdS; omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * vdS n)) rfl $$ Lo
  have M := vd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn)
    (ls := ls) (n := n) (tb := tb) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; unfold vdS; bv_omega) hn hI hbs hsrc
  rw [h4, h7] at M
  iapply M $$ PP HC HΦ Hsrc Hsp HW HGl HV HP HN HTl S0
  iintro %f2 %hX ⟨Hsp, HQ⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close (vdS n) (by unfold vdS; omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * vdS n)) rfl $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 HQ

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A nested `statement_inner(c)` at nesting `n + 1`. -/
theorem xsc_sti (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &statement_inner#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) (hn1 : n + 1 ≤ 1000)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ xstSt fa G0[7]! src bs s e ls L (n + 1) tb -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        (stPost fa G0[7]! src bs s e B L (n + 1) tb) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #HC #HΦ #Hsrc Lo S0 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩ K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have h1 := stS_succ (n := n) tb hn
  ihave ⟨Hb, Hsp⟩ := xst_lo_open (stS (n + 1) tb) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * stS (n + 1) tb)) rfl $$ Lo
  unfold STIX STAt
  iapply HS $$ %E %Φ %ra1 %(DFrac.own 1) %rwPerm %f %pm %fa %fn %src %bs %s %e %B %L %ls %(n + 1)
    %tb %⟨hrip, rfl, hcfg, by rw [h4]; bv_omega, by rw [h4]; bv_omega, hn1, hI, hC, hbs, hsrc.1,
      hsrc.2⟩ [HW HGl HV HP HN HTl HLp HX] [Hsp] [S0]
  · unfold stPre; rw [h7]; iframe
    isplitl []; · iexact HC
    isplitl []; · iexact HΦ
    iexact Hsrc
  · rw [h4]; iexact Hsp
  · rw [h4]; iexact S0
  rw [h4, h7]
  iintro %f2 %hX ⟨Hsp, HQ⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close (stS (n + 1) tb) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * stS (n + 1) tb)) rfl $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 HQ

variable [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `loop_body(c, lp)`. -/
theorem xsc_lb (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &loop_body#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) (h7 : (f .GPR)[7]! = G0[7]!) {lp : Addr} {ct : Option Nat}
    (h6 : (f .GPR)[6]! = lp) (hp0 : lp ≠ 0) (hp8 : lp.toNat % 8 = 0)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e (⟨lp, ct, [], []⟩ :: L)) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ xstSt fa G0[7]! src bs s e ls L n tb -∗
      lpS lp ⟨lp, ct, [], []⟩ -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(∃ e' ls' l' L', ⌜StE e e' B (⟨lp, ct, [], []⟩ :: L) (l' :: L') ∧
            (l'.ct.isSome → l'.co = [])⌝ ∗
          rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ pStX G0[7]! src bs s e' ls' ∗
          nestAt G0[7]! n ∗ tlAt s tb ∗ lpAt s L' ∗ cxX G0[7]! ∗ lpS lp l') -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #HC #HΦ #Hsrc Lo S0 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩ HL K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have h1 := stS_succ (n := n) tb hn
  ihave ⟨Hb, Hsp⟩ := xst_lo_open (stS (n + 1) tb + 4) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * (stS (n + 1) tb + 4))) rfl $$ Lo
  have M := lb_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (B := B) (L := L)
    (ls := ls) (n := n) (tb := tb) (lp := lp) (ct := ct) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) hn h6 hp0 hp8 hI hC hbs hsrc
  rw [h4, h7] at M
  iapply M $$ HS [HW HGl HV HP HN HTl HLp HX] HL Hsp S0
  · unfold stPre; iframe
    isplitl []; · iexact HC
    isplitl []; · iexact HΦ
    iexact Hsrc
  iintro %f2 %hX ⟨Hsp, HQ⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close (stS (n + 1) tb + 4) (by omega) hsl
    (a := G0[4]! - 368 - BitVec.ofNat 64 (8 * (stS (n + 1) tb + 4))) rfl $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 HQ

end

end SafeJIT.X86.Sep
