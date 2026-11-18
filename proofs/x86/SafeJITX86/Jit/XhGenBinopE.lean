/-
`gen_binop`: the 49 `call emit` sites.
-/
import SafeJITX86.Jit.XhGenBinopBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- `call emit` with the two stacked arguments `va` (`rm`) and `vd` (`disp`) on top. -/
theorem xgbo_ec {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {a : BitVec 64}
    {va vd : BitVec 64} {l : List (BitVec 64)} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (ha : a ∈ xgboES) (hR : xgboR sp j (l.length + 2) f) (hrip : f .RIP = a) (hn : l.length = 0 ∨ l.length = 2)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os (va :: vd :: l) s -∗
      (∀ f', ⌜xgboR sp j (l.length + 2) f' ∧ f' .RIP = a + 5#64 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os (va :: vd :: l) { s with buf := s.buf ++ Jit.emitB pfx w opc reg mem rm disp } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 2)) = R at h4
  have hRv : R.toNat = sp.toNat - 56 - 8 * (l.length + 2) := by
    subst hR0; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  ihave ⟨Hp, Ha, Hd, Hk⟩ := (xgbo_top2 (by omega)).1 $$ Hp
  rw [hR0]
  ihave Hp := slots_mvk (b := sp - 432) rfl (show 45 - l.length = (16 - l.length) + 29 by omega) $$ Hp
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := R - 232) (16 - l.length) 29
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)).1 $$ Hp
  ihave ⟨Hs, S1⟩ := (slots_split (b := R - 8) 28 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (R - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  simp only [xgboES, List.mem_cons, List.mem_nil_iff, _root_.or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
  simp only [BitVec.reduceAdd] at hra1
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = R - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (j := j) (bs := s.buf) (pfx := pfx) (w := w)
    (opc := opc) (reg := reg) (rm := rm) (mem := mem) (disp := disp) hcfg hrip rfl rfl
    (by rw [h4c]; rcases hn with hn | hn <;> (rw [hn] at hRv; bv_omega)) (by rw [h4c]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h9)
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
  rw [h4c, show R - 8 - 224 = R - 232 by bv_omega, show R - 8 + 8#64 = R by bv_omega,
    show R - 8 + 16#64 = R + 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos HB H0 Ha Hd
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HB, Ha, Hd⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 28 1 (by bv_omega) $$ Hs H0
  ihave Hp := slots_cat (16 - l.length) 29 (by apply BitVec.eq_of_toNat_eq; simp; bv_omega) $$ Hs0 Hs
  ihave Hp := slots_mvk (b := sp - 432) rfl (show (16 - l.length) + 29 = 45 - l.length by omega) $$ Hp
  ihave HS := Kb $$ %(s.buf ++ Jit.emitB pfx w opc reg mem rm disp) HB
  have hk3 := hk2 3 (by decide)
  rw [hgpr] at hk3
  simp (disch := decide) only [vector_set!_getElem!_ne] at hk3
  iapply K $$ %f2 %⟨⟨hcfg2, by rw [h42, hR0]; bv_omega, by rw [hk3, h3]⟩, by rw [hrip2]; rfl, fun i hi => by
      rw [hk2 i hi, hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩
  iframe Pj Hos HS
  iapply (xgbo_top2 (by omega)).2
  rw [hR0]
  iframe)

end SafeJIT.X86.Sep
