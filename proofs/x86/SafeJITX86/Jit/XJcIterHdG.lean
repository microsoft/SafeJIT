import SafeJITX86.Jit.XJcIterStub1
import SafeJITX86.Jit.XJcIterCase
import SafeJITX86.Jit.XJcIterClr

/-! # One iteration of `jit_compile`'s main loop: an instruction without type feedback

`0x40b6ef` → `0x40b718`: `deopt_if(j, CC_ALWAYS)` inline (`guards[nguards++] = jump_fwd(j)`,
`nguards_total++`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xji_bfB : Jit.branchFwdB none = [0xe9, 0, 0, 0, 0] := rfl

/-- The state after an unconditional guard. -/
def xjiNfS (s : Jit.JS) : Jit.JS :=
  ⟨s.buf ++ [0xe9, 0, 0, 0, 0], s.pcMap, s.fix, s.deoptExit, s.epilogue, s.guards ++ [s.buf.length + 1],
    s.nguardsTotal + 1, s.stype, s.ssrc, s.ltype, s.failed⟩

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- An instruction without type feedback (`0x40b6ef` → `0x40b718`): an unconditional guard. -/
theorem xji_hdg {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {s : Jit.JS} {pc nx : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b6ef#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hg : s.guards = []) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJiT g' S p pmp pc nx (xjiNfS s)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (xjiNfS s) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := (xji_hd_code (G := G)) $$ Ht
  unfold xjSt
  icases Hst with ⟨%hfx, Hbuf, Hpm, Hfix, Hde, Hgd, Hty, Hfl⟩
  unfold xjGuards
  icases Hgd with ⟨%vs, %⟨hgl, hvl, hvs⟩, Hv, Hn, Htot⟩
  ihave ⟨Hs232, Hs25⟩ := (slots_split (b := S - 200#64) 232 25 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs24, Hs1⟩ := (slots_split (b := S - 8#64) 24 1 (by bv_omega)).1 $$ Hs25
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [hg] at hgl hvs ⊢
  rw [ptsN_eq_bytes 8 (S - 8#64) w0, show S + 0x60#64 + 312#64 = S + 408#64 by bv_omega,
    show S + 0x60#64 + 316#64 = S + 412#64 by bv_omega, ptsN_eq_bytes 4 (S + 408#64) (BitVec.ofNat 32 [].length),
    ptsN_eq_bytes 4 (S + 412#64) (BitVec.ofNat 32 s.nguardsTotal)]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  have hs4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hn writes (bytesOf 4 (1#32))
  all_goals try rw [hs4]
  all_goals try pside
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40b709#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = 0xffffffff#32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := s.buf) (cc := none) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by simp) (by omega)
  rw [h4c, show S - 8#64 - 192 = S - 200#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos Hbuf H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs24, Hos, Hbuf⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  rw [List.length_append, xji_bfB_length] at hax
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Htot writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
  all_goals try rw [h4']
  all_goals try pside
  have hv0 : 0 < vs.length := by omega
  ihave ⟨Hx, Kx⟩ := xji_ints_set (p := S + 96#64 + 56#64) 0 hv0 $$ Hv
  rw [show S + 96#64 + 56#64 + BitVec.ofNat 64 (4 * 0) = S + 152#64 by bv_omega]
  have a0 : gpr32 f 0 = BitVec.ofNat 32 (s.buf.length + 1) := by
    simp only [gpr32]; rw [hgpr]; rw [hax]; congr 1
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 1)))
  all_goals try rw [h4']
  all_goals try rw [a0]
  all_goals try pside
  ihave Hv := Kx $$ Hx
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hgpr]; exact hk2' i hi
  iapply K $$ %f %⟨hcfg, ?_, ?_, ?_, ?_, ?_, Or.inl hrip⟩ [Hs232 Hs24 H0] Hos [Hbuf Hpm Hfix Hde Hty Hfl Hv Hn Htot]
  rotate_right 2
  · iapply (slots_split (b := S - 200#64) 232 25 (by bv_omega)).2
    isplitl [Hs232]
    · iexact Hs232
    iapply (slots_split (b := S - 8#64) 24 1 (by bv_omega)).2
    iframe
  · simp only [xjiNfS]
    rw [← xji_bfB]
    isplitr
    · ipureintro; exact hfx
    iframe
    rw [hg]
    have e : BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) := by
      rw [BitVec.ofNat_add]
    have e1 : BitVec.ofNat 32 ([] ++ [s.buf.length + 1]).length = 1#32 := rfl
    rw [e1, ptsN_eq_bytes, ptsN_eq_bytes, ← e]
    isplitr
    · ipureintro
      refine ⟨by simp, by simp [hvl], ?_⟩
      match vs, hvl with
      | _ :: _, _ => simp
    iframe
  · rw [hgpr, h4']
  · rw [hk 14 (by decide), h14]
  · rw [hk 13 (by decide), h13]
  · rw [hk 3 (by decide), h3]
  · rw [hk 12 (by decide), h12]

end

end SafeJIT.X86.Sep
