import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XCall
import SafeJITX86.Jit.XCallBridge
import SafeJITX86.Sep.StepTac

/-! # Helper calls in x86 JIT code

`callHelper h` emits `call [r13 + 8h]` (`xjCallB h`); it reads `helpers[h]` off `.rodata`
(`rtCtx`) and pushes the return address on the native stack below the JIT code's frame. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem jexec_callHelper (h : Nat) (hh : h < 11) (i : JIn) (s : JS) :
    jexec (callHelper h) i s = ((), { s with buf := s.buf ++ xjCallB h }) := by
  rw [callHelper, CALL_M, jexec_emit]
  congr
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | (simp [emitB, memB, rexOf, modOf, xjCallB, R_HELPERS, RSP]; try decide)

/-- `helpers[h]` in `.rodata`. -/
theorem xj_helper_ro (h : Nat) (hh : h < 11) :
    RoHas (helpersAddr + BitVec.ofNat 64 (8 * h)) (qword (xjHelperFn h)) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide +kernel

/-- The registers after `call [r13 + 8h]` jumped to `v`. -/
def xjCallPost (f f' : Regs) (v : BitVec 64) : Prop :=
  Cfg f' ∧ f' .RIP = v ∧ f' .GPR = (f .GPR).set! 4 ((f .GPR)[4]! - 8) ∧ f' .ZF = f .ZF ∧
    f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧ f' .ZMM = f .ZMM

/-- **An emitted `callHelper h`**, as a cycle obligation. -/
theorem xjcall_stepS {μ : Mem} {os : OS} {B : Addr} {C : List Byte} {n h : Nat} {f : Regs}
    {v : BitVec 64} {pt p : Perm} {ds : List Byte} (hh : h < 16)
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n (xjCallB h))
    (hcfg : Cfg f) (hrip : f .RIP = jpc B n)
    (ht : Sep.Holds μ ((f .GPR)[13]! + BitVec.ofNat 64 (8 * h)) pt (qword v))
    (htf : ((f .GPR)[13]! + BitVec.ofNat 64 (8 * h)).toNat + (qword v).length < 2 ^ 64)
    (htu : UserAddr ((f .GPR)[13]! + BitVec.ofNat 64 (8 * h))) (hpt : pt.r = true)
    (hd : Sep.Holds μ ((f .GPR)[4]! - 8) p ds) (hdl : ds.length = 8)
    (hfd : ((f .GPR)[4]! - 8).toNat + ds.length < 2 ^ 64) (hpr : p.r = true) (hpw : p.w = true) :
    StepS f μ os fun f' μ' => Writes ((f .GPR)[4]! - 8) ds.length μ μ' ∧
      Sep.Holds μ' ((f .GPR)[4]! - 8) p (qword (jpc B (n + 4))) ∧ xjCallPost f f' v := by
  have hld : μ.load _ 8 = some v := ht.load8 htf
  have hrd : μ.readable ((f .GPR)[13]! + BitVec.ofNat 64 (8 * h)) 8 := by
    simpa using ht.readable htf hpt (n := 8) (off := 0) (by simp [Sep.qword])
  have hwr : μ.writable ((f .GPR)[4]! - 8) 8 := by
    simpa using hd.writable hfd hpw (n := 8) (off := 0) (by omega)
  have hrd' : μ.readable ((f .GPR)[4]! - 8) 8 := by
    simpa using hd.readable hfd hpr (n := 8) (off := 0) (by omega)
  have hst := hd.store hdl (by decide) (jpc B (n + 4))
  rw [bytesOf_qword] at hst
  have F := fun k (hk : k < 4) => jseg_fetch1 hc hfit hs (k := k) (by simp [xjCallB]; omega)
  have htx : TextPC (jpc B n) := jpc_textPC hfit (by have := hs.le; simp [xjCallB] at this; omega)
  have hsx : (BitVec.ofNat 8 (8 * h)).signExtend 64 = BitVec.ofNat 64 (8 * h) := by
    rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
    all_goals first | omega | decide
  refine stepS_cycle (not_atSyscall_of hrip (by simpa [xjCallB] using (F 0 (by omega)).1) (by decide))
    (fun orc => cycle_xjcall_m_d8_rex f _ orc hcfg hrip htx 0x41 (by decide) 0x55 (by decide) (by decide)
      (by decide) (BitVec.ofNat 8 (8 * h)) v (by rw [hsx]; exact htu.canonical)) ?_
  rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨_, ?_, by rw [hdl]; exact writes_store _, hst, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [h10, hsx]
  simp only [show (BitVec.extractLsb' 0 1 (0x41 : BitVec 8) ++ BitVec.extractLsb' 0 3 (0x55 : BitVec 8)).toNat = 13
    by decide, jpc_one, jpc_2, jpc_3]
  exact serves_cons_ifetch (by simpa [xjCallB] using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
    serves_cons_ifetch (by simpa [xjCallB] using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
    serves_cons_ifetch (by simpa [xjCallB] using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
    serves_cons_ifetch (by simpa [xjCallB] using (F 3 (by omega)).1) (by simpa using (F 3 (by omega)).2) <|
    serves_cons_data hld hrd <| serves_cons_write hrd' hwr (by rw [serves_nil]; congr 1; simp only [jpc]; bv_omega)

section
variable [G : EngineGS]

/-- **An emitted `callHelper h`** in JIT code at `B`: it reads `v` at `r13 + 8h` and pushes the
return address. -/
theorem wp_jcall {E : CoPset} {B : Addr} {C : List Byte} {n h : Nat} {f : Regs} {v w : BitVec 64}
    {dq : DFrac} {pt : Perm} {Φ : Byte → IP} (hh : h < 16) (hs : JSeg C n (xjCallB h))
    (hfit : x86JitFits B C.length) (hcfg : Cfg f) (hrip : f .RIP = jpc B n) (hpt : pt.r = true) :
    ⊢ codeAt B C -∗ bytesQ ((f .GPR)[13]! + BitVec.ofNat 64 (8 * h)) dq pt (qword v) -∗
      bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) -∗
      ▷ (bytesAt ((f .GPR)[4]! - 8) rwPerm (qword (jpc B (n + 4))) -∗ ∀ f', ⌜xjCallPost f f' v⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ht Hd H
  iapply (wp_cycle_w [⟨B, .discard, ⟨true, false, true⟩, C⟩,
      ⟨(f .GPR)[13]! + BitVec.ofNat 64 (8 * h), dq, pt, qword v⟩] _ rwPerm (qword w)
      (qword (jpc B (n + 4))) (by simp [Sep.qword])
    fun μ os hk hd hfd hud => by
      have k0 := hk _ (.head _)
      have k1 := hk _ (.tail _ (.head _))
      have hl : (qword w).length = 8 := by simp [Sep.qword]
      exact xjcall_stepS hh k0.1 hfit hs hcfg hrip k1.1 k1.2.1 (by simpa using k1.2.2 0 (by simp [Sep.qword]))
        hpt hd hl hfd rfl rfl) $$ [Hc Ht] Hd
  · simp only [chunks]; isplitl []
    · iexact Hc
    · isplitl [Ht]
      · iexact Ht
      · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- Borrow `W` words of native stack below the slot of a helper's return address (at
`sp - 64`), that slot, the runtime's world and the join state. -/
theorem xjRes_rt {W : Nat} (hW : W + 8 ≤ xjW ε) :
    xjRes ε Φ ls st ⊢ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjRes0 xjStk
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, F24⟩
  generalize xjW ε = M at hW ⊢
  have e : M - 7 = (M - 8 - W) + (W + 1) := by omega
  have hsp := ε.sp.isLt
  have a1 : ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) =
      ε.sp - BitVec.ofNat 64 (8 * M) + BitVec.ofNat 64 (8 * (M - 8 - W)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a2 : ε.sp - 64#64 = ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * W) := by
    bv_omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (M - 8 - W) (W + 1) a1).1 $$ Hs
  ihave ⟨Hs2, Hs3⟩ := (slots_split W 1 a2).1 $$ Hs2
  isplitl [Hs2]; · iexact Hs2
  isplitl [Hs3]; · iexact Hs3
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iintro Hs2 Hs3 HW HJ
  ihave Hs2 := (slots_split W 1 a2).2 $$ [Hs2 Hs3]
  · isplitl [Hs2]; · iexact Hs2
    iexact Hs3
  ihave Hs := (slots_split (M - 8 - W) (W + 1) a1).2 $$ [Hs1 Hs2]
  · isplitl [Hs1]; · iexact Hs1
    iexact Hs2
  isplitr [F24]
  · isplitl []; · ipureintro; exact hN
    iframe Hra Hsv Hpad Hs F0 F8 F16 Hv Hsl HK
    simp only [vmWorld]
    iframe HW HG HJ HD
  · iexact F24

theorem xj_pts_qword {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} :
    ptsN a dq p 8 w ⊣⊢ bytesQ a dq p (qword w) := by
  rw [ptsN_eq_bytes, bytesOf_qword]; exact .rfl

/-- `helpers[h]`, read off `.rodata`. -/
theorem xj_rtCtx_helper {pm : Perm} (h : Nat) (hh : h < 11) :
    rtCtx pm ⊢ ⌜pm.r = true⌝ ∗ bytesQ (helpersAddr + BitVec.ofNat 64 (8 * h)) .discard pm (qword (xjHelperFn h)) := by
  unfold rtCtx
  iintro ⟨%hp, -, #HI, -⟩
  isplitl []
  · ipureintro; exact hp
  · iapply (roImg_bytes (xj_helper_ro h hh)) $$ HI

spec_holds xwp_rtCall := by
  unfold xjCtx
  iintro ⟨%hc, #Hc, -, #HC, #HΦ, -⟩ HQ R K
  obtain ⟨hin, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  ihave ⟨Hl, Hra, HW, HJ, Hb⟩ := xjRes_rt hW $$ R
  have h13 : (f .GPR)[13]! = helpersAddr := hr.2.2.2.2.2.1.trans hin.2.2.2.1
  have h4 : (f .GPR)[4]! = ε.sp - 56#64 := hr.2.1
  have e64 : (f .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) (by omega) hs hfit hr.1 hrip hpm) $$ Hc [Ht] Hra
  · rw [h13]; iexact Ht
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  have hW8 : 8 * (W + 8) ≤ 8 * xjW ε := by omega
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl] HW HJ [Hra]
  · rw [hg4]; iexact Hl
  · rw [hg4, ← e64]; iexact Hra
  iintro %f' %hret ⟨#Hv, %hP, Hl, HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XRegsOk ε f' := by
    obtain ⟨-, -, h3, h5, h12, h13, h14, h15⟩ := hr
    refine ⟨hc', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
    · rw [← h12]; exact hcs' 12 (by decide)
    · rw [← h13]; exact hcs' 13 (by decide)
    · rw [← h14]; exact hcs' 14 (by decide)
    · rw [← h15]; exact hcs' 15 (by decide)
  iapply K $$ %f' %⟨hr', hrip', hP⟩ Hv
  iapply Hb $$ [Hl] [Hra] HW HJ
  · rw [hg4]; iexact Hl
  · iapply (slots_of_ptsN (w := jpc ε.B (n + 4)))
    rw [← hg4]; iapply xj_pts_qword.2 $$ Hra

end

end SafeJIT.X86.Jit
