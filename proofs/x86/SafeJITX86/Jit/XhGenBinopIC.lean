/-
`gen_binop`, `S_INT` compare operators (`0x40a68c` onwards): `xgbi_cmp_spec`. `CMP rax, rcx`, then
either the fused branch (`jump_to_pc_if`) or `set_bool` and the `AT_BOOL` result store.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIC2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The emitted `CMP rax, rcx`. -/
abbrev xgbic14CmpB : List Byte := Jit.emitB 0 1 0x39 1 false 0 0

theorem xgbic14_jx_u {op d : Nat} {i : Jit.JIn} {s : Jit.JS} (hd : 2 ≤ d) :
    (Jit.jexec (xgbiCmpP op (d : Int) none) i s).2 =
      { s with buf := s.buf ++ xgbic14CmpB ++ Jit.setBoolB (Jit.compareCc op) ++ xgboStB i.fc.nlocals (d - 2),
               stype := s.stype.set (d - 2) 3, ssrc := s.ssrc.set (d - 2) (-1) } := by
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e3 : ((d : Int) - 2).toNat = d - 2 := by omega
  have hm : ∀ (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS), Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) :=
    fun _ _ _ => rfl
  simp only [xgbiCmpP, Jit.jexec_bind, Jit.ALU, Jit.ALU_CMP, Jit.jexec_emit, Jit.jexec_setBool, Jit.storeStack,
    Jit.STORE, Jit.stackOff, Jit.jexec_read, Jit.jexec_pure, e1, e3, xgboStB, List.append_assoc, hm]
  rfl

theorem xgbic14_jx_f {op d o t : Nat} {i : Jit.JIn} {s : Jit.JS} :
    (Jit.jexec (xgbiCmpP op (d : Int) (some (o, t))) i s).2 =
      (Jit.jexec (Jit.jumpToPcIf (some (if o = 35 then Jit.compareCc op else Jit.compareCc op ^^^ 1)) t) i
        { s with buf := s.buf ++ xgbic14CmpB }).2 := by
  simp only [xgbiCmpP, Jit.jexec_bind, Jit.ALU, Jit.ALU_CMP, Jit.jexec_emit, Option.map_some, Option.some.injEq,
    Sep.Op.JMP_IF_TRUE]
  rfl

theorem xgbic14_xl : ∀ c, c < 16 → c ^^^ 1 < 16 := by decide

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
variable [SafeJIT.Holds set_bool_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds xgbi_cmp_spec := by
  have Lc := xp_emitB_len 0 1 0x39 1 false 0 0
  have Lb : (Jit.setBoolB (Jit.compareCc op)).length ≤ 64 := by
    unfold Jit.setBoolB
    have := xp_emitB_len 0 0 (0x0f90 ||| Jit.compareCc op) 0 false Jit.RAX 0
    have := xp_emitB_len 0 0 0x0fb6 Jit.RAX false Jit.RAX 0
    have := xp_emitB_len 0 1 (Jit.ALU_OR <<< 3 ||| 1) Jit.R_FALSE false Jit.RAX 0
    simp only [List.length_append]; omega
  have hcl := xgbic14_cc_lt op
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbic14_a hR hrip h5 hcmp hal hsl $$ Hc HR Hp
  iintro %f1 %⟨hR1, hrip1, hk1, r5, r7, r6, r2, r1, r8, r9⟩ Hp
  iapply xgbo_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x39) (reg := 1)
    (mem := false) (rm := 0) (disp := 0) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  iapply xgbic14_pop hR2 (by rw [hrip2]; rfl) hal hsl $$ Hc HF
  iintro %f3 %⟨hR3, hrip3, hc3⟩ HF
  have hk3 : ∀ i ∈ [3, 12, 13, 14, 15], (f3 .GPR)[i]! = (f .GPR)[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by simp [calleeSaved] at hi ⊢; omega
    rw [hc3 i hi', hc2 i hi', hk1 i hi]
  have r53 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc op) := by
    rw [hc3 5 (by decide), hc2 5 (by decide)]; exact r5
  rcases br with _ | ⟨o, t⟩
  · rw [xgbic14_jx_u hd]
    iapply xgbic14_sb (c := Jit.compareCc op) hR3 hrip3 (by rw [hk3 13 (by simp)]; exact h13) r53 hcl hal hsl
      (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
    iintro %f4 %⟨hR4, hrip4, hc4⟩ HF
    iapply xgbic14_sa (nl := i.fc.nlocals) (k := d - 2) hR4 hrip4
      (by rw [hc4 12 (by decide), hk3 12 (by simp)]; exact h12) (by omega) hal hsl $$ Hc Pnl HF
    iintro %f5 %w %⟨hR5, hrip5, hk5, r7, r6, r2, r1, r8, r9, hw, r12⟩ HF
    iapply xgbo_ec (l := []) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (mem := true) (rm := 3)
      (disp := (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) (by simp [xgboES]) hR5 hrip5 (Or.inl rfl) hal hsl
      r7 r6 r2 r1 r8 r9 rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
    iintro %f6 %⟨hR6, hrip6, hc6⟩ HF
    unfold xgboF
    icases HF with ⟨Hp, Pj, Hos, HS⟩
    obtain ⟨hcfg6, h46, h36⟩ := hR6
    iapply xgbo_ty (a := 0x40aebb#64) (T := 3) (dl := 0) (k := d - 2) hcfg6 (by rw [hrip6]; rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) h36
      (by rw [hc6 12 (by decide)]; exact r12) (by simp only; omega) (by decide) $$ Hc HS
    iintro %f7 %⟨hcfg7, hrip7, h47, hc7⟩ HS
    iapply xgbic14_pc (j := j) ⟨hcfg7, by rw [h47, h46]; simp, by rw [hc7 3 (by decide) (by decide), h36]⟩
      hrip7 hal hsl $$ Hc Hp
    iintro %f8 %⟨hR8, hrip8⟩ Hp
    iapply xgbo_end hR8 (Or.inl hrip8) hpr' $$ Hc [Hp Pj Hos HS] Fr [K]
    · unfold xgboF; iframe
    simp only [List.append_assoc]
    iexact K
  · obtain ⟨ho, ht, ht'⟩ := hbr o t rfl
    simp only at h13
    rw [xgbic14_jx_f]
    unfold xgboF
    icases HF with ⟨Hp, Pj, Hos, HS⟩
    iapply xgbic14_fb (o := o) (t := t) (c := Jit.compareCc op) hR3 hrip3
      (by rw [hk3 13 (by simp)]; exact h13.1) ho (by rw [hk3 14 (by simp)]; exact h13.2) r53 hcl $$ Hc
    iintro %f4 %⟨hcfg4, hrip4, h44, r74, r64, r24⟩
    iapply xgbo_jt (c := if o = 35 then Jit.compareCc op else Jit.compareCc op ^^^ 1) (t := t) (i := i)
      (s := { s with buf := s.buf ++ xgbic14CmpB }) hcfg4 hrip4 h44 r74 r64 r24 hal hsl hpr'
      (by split; exact hcl; exact xgbic14_xl _ hcl) ht ht' hF (by simp only [List.length_append, xgbic14CmpB]; omega)
      $$ Hc HR HΦ [Hp Pj Hos HS] Fr K
    unfold xgboF; iframe

end main

end SafeJIT.X86.Sep
