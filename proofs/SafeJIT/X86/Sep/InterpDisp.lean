/-
The interpreter loop's dispatch (`0x405570`) and advance (`0x4056a0`).
-/
import SafeJIT.X86.Sep.InterpBase
import SafeJIT.Sep.Model.Natives
import SafeJIT.Sep.Model.Object

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem vb_sx32 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 64 n).setWidth 32) = BitVec.ofNat 64 n := by
  have key : ∀ x : BitVec 64, x < 0x80000000#64 → BitVec.signExtend 64 (x.setWidth 32) = x := by
    intro x hx; bv_decide
  exact key _ (by apply BitVec.lt_def.2; simp; omega)

theorem vb_jt_addr (b : BitVec 8) : BitVec.setWidth 64 b <<< 3#2 + 4297136#64 =
    BitVec.ofNat 64 (0x4191b0 + 8 * b.toNat) := by
  have key : ∀ b : BitVec 8, BitVec.setWidth 64 b <<< 3#2 + 4297136#64 =
      4297136#64 + BitVec.setWidth 64 b * 8#64 := by intro b; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem vb_ab_addr {k : Nat} (hk : k < 45) :
    BitVec.signExtend 64 ((BitVec.ofNat 64 k).setWidth 32) <<< 2#2 + 4296864#64 =
      BitVec.ofNat 64 (0x4190a0 + 4 * k) := by
  rw [vb_sx32 (by omega)]
  have key : ∀ x : BitVec 64, x <<< 2#2 + 4296864#64 = 4296864#64 + x * 4#64 := by
    intro x; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem vb_adv_r13 {pc k : Nat} (h : pc + (1 + k) < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 pc +
      BitVec.setWidth 64 (BitVec.ofNat 32 k) + 1#64)) = BitVec.ofNat 64 (pc + (1 + k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem vb_u16_bytes (b1 b2 : Byte) :
    bytesOf 2 (BitVec.ofNat 16 (b1.toNat + 256 * b2.toNat)) = [b1, b2] := by
  have h1 := b1.isLt; have h2 := b2.isLt
  simp only [bytesOf, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

section
variable [HG : HeapGS]

/-- The 16-bit operand at `i` of a live function's code. -/
theorem vb_code_u16 {p : Addr} {fi : FnInfo} {i : Nat} (h : i + 1 < fi.fc.len) :
    objAt p (.fn fi) ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 2 (BitVec.ofNat 16 (fi.fc.u16 i))) := by
  iintro #Ho
  ihave #H1 := code_cell (i := i) (by omega) $$ Ho
  ihave #H2 := code_cell (i := i + 1) h $$ Ho
  unfold FnCode.u16 FnCode.byte
  rw [vb_u16_bytes, bytesQ_cons, bytesQ_cons, show fi.codeP + BitVec.ofNat 64 i + 1 =
    fi.codeP + BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
  iframe H1 H2
  simp only [bytesQ]; iempintro

theorem vbCx_C {Φ : Byte → IP} {A : VbAct} : vbCx Φ A ⊢ □ rtCtx A.pm := by
  unfold vbCx; iintro #⟨H, -⟩; iexact H

theorem vbCx_Φ {Φ : Byte → IP} {A : VbAct} : vbCx Φ A ⊢ □ Φ 1 := by
  unfold vbCx; iintro #⟨-, H, -⟩; iexact H

theorem vbCx_Ro {Φ : Byte → IP} {A : VbAct} : vbCx Φ A ⊢ □ vmRo A.Ee A.ob := by
  unfold vbCx; iintro #⟨-, -, H, -⟩; iexact H

theorem vbCx_V {Φ : Byte → IP} {A : VbAct} : vbCx Φ A ⊢ □ ▷ VC (G := G) (J := J) := by
  unfold vbCx; iintro #⟨-, -, -, H⟩; iexact H

theorem vbFr_a {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗
      (ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a -∗ vbFr (HG := HG) HG0 E Φ A p fi) := by
  unfold vbFr
  iintro ⟨Ht, Hv, #Ho, #Hcs, Ha, Hr⟩
  iframe Ha; iintro Ha; iframe; iframe Ho; iexact Hcs

theorem vbFr_gl {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ globalsInv (HG := HG) ∗
      (globalsInv (HG := HG) -∗ vbFr (HG := HG) HG0 E Φ A p fi) := by
  unfold vbFr
  iintro ⟨Ht, Hv, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hr⟩
  iframe HGl; iintro HGl; iframe; iframe Ho; iframe Hcs; unfold vmWorld; iframe

theorem vbFr_cs {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
      vbFr (HG := HG) HG0 E Φ A p fi := by
  unfold vbFr
  iintro ⟨Ht, Hv, #Ho, #Hcs, Hr⟩
  iframe Hcs; iframe; iframe Ho

/-- Read global `i`. -/
theorem vb_globals_get {i : Nat} (h : i < 4096) :
    globalsInv (HG := HG) ⊢ ∃ v, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v ∗
      □ valOk (HG := HG) v ∗
      (ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v -∗ globalsInv (HG := HG)) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have hi : i < vals.length := by omega
  ihave ⟨Hp, Hcl⟩ := args_elem vals i gVals hi $$ Hv
  ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  iexists vals[i]
  iframe Hp; isplitr; · iexact Hvi
  iintro Hp
  ihave Hv := Hcl $$ Hp
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact hl
  isplit <;> iassumption

/-- A constant of a live function. -/
theorem vb_const_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    objAt (HG := HG) p (.fn fi) ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 fi.consts[i] := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, Hp, -, -, -, -, -, Hc, -⟩, -⟩
  iframe Hp
  have e := arr_elem (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hc
  iexact Hb

theorem vbFr_obj {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢
      □ objAt (HG := HG) p (.fn fi) ∗ vbFr (HG := HG) HG0 E Φ A p fi := by
  unfold vbFr
  iintro ⟨Ht, Hv, #Ho, Hr⟩
  iframe Ho; iframe

end

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem vb_disp {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ ▷ (∀ op, ⌜op < 45⌝ -∗ vbH HG0 E Φ A p fi op) -∗ vbLoop HG0 E Φ A p fi := by
  unfold vbCx
  iintro #⟨HC, HΦ, HRo, HV⟩ #IH
  unfold vbLoop
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hrip⟩ Hs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.fx.wf hd
  have hop : fi.fc.byte pc < 45 := hw.1
  have hlen : fi.fc.len ≤ 65535 := hfx.fx.wf.2.1
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave #Hb := code_cell (HG := HG1) (i := pc) hpc $$ Ho
  ihave #Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  have ea : (f .GPR)[14]! + BitVec.signExtend 64 (gpr32 f 13) = fi.codeP + BitVec.ofNat 64 pc := by
    simp only [gpr32, h13, h14, vb_sx32 (show pc < 2 ^ 31 by omega)]
  have e5 : BitVec.signExtend 64 (gpr32 f 13) = BitVec.ofNat 64 pc := by
    simp only [gpr32, h13, vb_sx32 (show pc < 2 ^ 31 by omega)]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc with Hb (v := fi.fc.code.getD pc 0)
  all_goals vc_side (try (rw [ea]))
  all_goals vc_side (try pside)
  have e03 : (f .GPR)[3]! = BitVec.setWidth 64 (fi.fc.code.getD pc 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  have hbn : (fi.fc.code.getD pc 0).toNat = fi.fc.byte pc := rfl
  generalize fi.fc.code.getD pc 0 = b at *
  have hb45 : b.toNat < 45 := by omega
  have e3 : BitVec.setWidth 64 b = BitVec.ofNat 64 (fi.fc.byte pc) := by
    rw [← hbn]; apply BitVec.eq_of_toNat_eq; simp
  unfold vbH
  split at hrip
  · rename_i hc
    have hgt : ¬ fi.fc.byte pc < 42 := by
      rw [← hbn]; intro hl
      have : b ≤ 41#8 := by rw [BitVec.le_def]; simp; omega
      revert hc this; bv_decide
    ihave H := IH $$ %(fi.fc.byte pc) %hop
    have hR : VbRS A p fi f pc (ls.length + st.length) ∧ fi.fc.byte pc = fi.fc.byte pc ∧
        (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧ (f .GPR)[5]! = BitVec.ofNat 64 pc ∧
        (f .GPR)[0]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧ f .RIP = vbEntry (fi.fc.byte pc) := by
      refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h4, h12, h13, h14, h15, e5, e3]; done)
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, e03]; rw [← e3]; bv_decide)
      simp only [vbEntry, hgt, hrip, if_false]
    iapply H $$ %HG1 %f %pc %ls %st %n %hR
    unfold vbResE vbRes
    iframe Hv Hsl Hfr; ipureintro; exact ⟨hls, hd, hsm, hm⟩
  rename_i hc
  have hlt : fi.fc.byte pc < 42 := by
    rw [← hbn]
    have : b ≤ 41#8 := by revert hc; bv_decide
    rw [BitVec.le_def] at this; simp at this; omega
  have eaddr : BitVec.setWidth 64 b <<< 3#2 + 4297136#64 =
      BitVec.ofNat 64 (0x4191b0 + 8 * fi.fc.byte pc) := by
    rw [← hbn]; exact vb_jt_addr b
  ihave #T := vb_jt (pm := A.pm) hlt $$ HC
  xstep Hc
  xstep Hc with T (v := BitVec.ofNat 64 (vbJt.getD (fi.fc.byte pc) 0))
  all_goals vc_side (try rw [eaddr])
  all_goals vc_side (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals vc_side (try (simpa using hdat.readable hfit hfx.pr (n := 8) (off := 0) (by simp [qword])))
  all_goals vc_side (try (exact hdat.load8 hfit))
  ihave H := IH $$ %(fi.fc.byte pc) %hop
  have hR : VbRS A p fi f pc (ls.length + st.length) ∧ fi.fc.byte pc = fi.fc.byte pc ∧
      (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧ (f .GPR)[5]! = BitVec.ofNat 64 pc ∧
      (f .GPR)[0]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧ f .RIP = vbEntry (fi.fc.byte pc) := by
    refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h4, h12, h13, h14, h15, e5, e3]; done)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      gpr32, e03]; rw [← e3]; bv_decide)
    simp only [vbEntry, hlt, hrip, if_true]
  iapply H $$ %HG1 %f %pc %ls %st %n %hR
  unfold vbResE vbRes
  iframe Hv Hsl Hfr; ipureintro; exact ⟨hls, hd, hsm, hm⟩

set_option maxHeartbeats 8000000 in
/-- The advance `0x4056a0` to the next instruction, with RBX = `op`, its opcode. -/
theorem vb_adv {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 op)
    (hop : op < 45) (hpc : pc + opSize op ≤ 65535) (hrip : f .RIP = 0x4056a0#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbResE HG1 HG0 E Φ A p fi (pc + opSize op) ls st n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold vbCx
  iintro #⟨HC, HΦ, HRo, HV⟩ #IH Hs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave #T := vb_ab (pm := A.pm) hop $$ HC
  have ea : BitVec.signExtend 64 (gpr32 f 3) <<< 2#2 + 4296864#64 = BitVec.ofNat 64 (0x4190a0 + 4 * op) := by
    simp only [gpr32, h3]; exact vb_ab_addr hop
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc with T (v := BitVec.ofNat 32 (opArgBytes op))
  all_goals vc_side (try rw [ea])
  all_goals vc_side (try (simpa using (huser 0 (by simp [bytesOf])).canonical))
  all_goals vc_side (try (simpa using hdat.readable hfit hfx.pr (n := 4) (off := 0) (by simp [bytesOf])))
  all_goals vc_side (try (exact hdat.load4 hfit))
  xstep Hc
  xstep Hc
  have hR : VbRS A p fi f (pc + opSize op) (ls.length + st.length) ∧ f .RIP = 0x405570#64 := by
    refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, hrip⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h4, h12, h13, h14, h15]
    unfold opSize; exact vb_adv_r13 (by unfold opSize at hpc; omega)
  unfold vbLoop
  iapply IH $$ %HG1 %f %(pc + opSize op) %ls %st %n %hR
  iexact Hs

end SafeJIT.X86.Sep
