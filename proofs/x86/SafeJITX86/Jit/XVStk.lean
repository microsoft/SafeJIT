import SafeJITX86.Jit.XOpRes
import SafeJITX86.Jit.XFlushB

/-! # x86 JIT: the virtual operand stack

Steps of register moves and constants into any register, and the code of the pending stack
slots: loading a local or a stack slot into a register, materializing pending slots into the
frame (`materialize`, `flushN`, `flushBelow`) and giving pending copies of a local their own
register (`convLocal`). As on RV64 (`SafeJIT.Jit.Ops`: `wp_lLoc`, `wp_fetch`, `wp_mat`,
`wp_flushW`, `wp_convLocal`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Register moves and constants into any register -/

theorem xv_movrr_facts : ∀ rs rd : Fin 16,
    let x := BitVec.ofNat 8 (rexOf 1 rs rd)
    let b := BitVec.ofNat 8 (0xc0 ||| (rs.val % 8) <<< 3 ||| rd.val % 8)
    x.extractLsb' 3 5 = 0b01001#5 ∧ b.extractLsb' 6 2 = 3#2 ∧
      (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat = rd.val ∧
      (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat = rs.val ∧ x ≠ 0x0f#8 ∧ rexOf 1 rs rd ≠ 0x40 := by
  decide

theorem xv_emitB_mov (rs rd : Nat) (hrs : rs < 16) (hrd : rd < 16) :
    emitB 0 1 0x89 rs false rd 0 =
      [BitVec.ofNat 8 (rexOf 1 rs rd), 0x89#8, BitVec.ofNat 8 (0xc0 ||| (rs % 8) <<< 3 ||| rd % 8)] := by
  have := (xv_movrr_facts ⟨rs, hrs⟩ ⟨rd, hrd⟩).2.2.2.2.2
  simp [emitB, this]

theorem xv_li_facts1 : ∀ d : Fin 8,
    let o := BitVec.ofNat 8 (0xb8 ||| d.val % 8)
    o.extractLsb' 3 5 = 0b10111#5 ∧ (o.extractLsb' 0 3).toNat = d.val ∧ o ≠ 0x0f#8 := by decide

theorem xv_li_facts2 : ∀ d : Fin 8,
    let o := BitVec.ofNat 8 (0xb8 ||| (d.val + 8) % 8)
    (0x41#8 : BitVec 8).extractLsb' 3 5 = 0b01000#5 ∧ o.extractLsb' 3 5 = 0b10111#5 ∧
      ((0x41#8 : BitVec 8).extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat = d.val + 8 := by decide

theorem xv_li_facts3 : ∀ d : Fin 16,
    let x := BitVec.ofNat 8 (rexOf 1 0 d)
    let b := BitVec.ofNat 8 (0xc0 ||| (0 % 8) <<< 3 ||| d.val % 8)
    x.extractLsb' 3 5 = 0b01001#5 ∧ b.extractLsb' 3 5 = 0b11000#5 ∧
      (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat = d.val ∧ x ≠ 0x0f#8 ∧ rexOf 1 0 d ≠ 0x40 := by decide

theorem xv_li_facts4 : ∀ d : Fin 16,
    let x := BitVec.ofNat 8 (0x48 ||| d.val / 8 % 2)
    let o := BitVec.ofNat 8 (0xb8 ||| d.val % 8)
    x.extractLsb' 3 5 = 0b01001#5 ∧ o.extractLsb' 3 5 = 0b10111#5 ∧
      (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat = d.val ∧ x ≠ 0x0f#8 := by decide

section
variable [G : EngineGS]

/-- **`mov rd, rs`** (any registers) in JIT code. -/
theorem xv_wp_mov {E : CoPset} {B : Addr} {C : List Byte} {n rd rs : Nat} {f : Regs} {Φ : Byte → IP}
    (hrd : rd < 16) (hrs : rs < 16) (hj : JSeg C n (emitB 0 1 0x89 rs false rd 0))
    (hfit : x86JitFits B C.length) (hcfg : Cfg f) (hrip : f .RIP = jpc B n) :
    ⊢ codeAt B C -∗ ▷ (∀ g, ⌜Cfg g ∧ g .RIP = jpc B (n + 3) ∧ g .GPR = (f .GPR).set! rd (f .GPR)[rs]!⌝ -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := xv_movrr_facts ⟨rs, hrs⟩ ⟨rd, hrd⟩
  rw [xv_emitB_mov rs rd hrs hrd] at hj
  iintro #Hc HK
  iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc B n + 3 ∧
    g .GPR = (f .GPR).set! rd (f .GPR)[rs]!) ?hS) $$ Hc
  case hS =>
    intro μ os hcode
    refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (by simp) ((xj_leBytes1 _).trans rfl)) h5)
      (fun orc => cycle_mov_rr64 f _ orc hcfg hrip (xj_textPC hfit hj) _ _ h1 h2) ?_
    rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
    refine ⟨μ, ?_, rfl, hc', hrip', by simp only at h3 h4; rw [hg', h3, h4]⟩
    refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
      (xj_ex0 hcode hfit hj 1 (by simp)) ?_
    refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
      (xj_exk hcode hfit hj 1 1 (by simp)) ?_
    refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 1 (by simp) (xj_leBytes1 _))
      (xj_exk hcode hfit hj 2 1 (by simp)) ?_
    exact serves_nil_self _
  iintro !> %g %⟨hcfg', hrip', hgpr⟩
  iapply HK $$ %g %⟨hcfg', by rw [hrip']; exact jpc_3 B n, hgpr⟩

/-- **`LI rd, v`** (any register) in JIT code. -/
theorem xv_wp_li {E : CoPset} {B : Addr} {C : List Byte} {n rd : Nat} {v : Int} {f : Regs} {Φ : Byte → IP}
    (hrd : rd < 16) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) (hj : JSeg C n (xjLiB rd v))
    (hfit : x86JitFits B C.length) (hcfg : Cfg f) (hrip : f .RIP = jpc B n) :
    ⊢ codeAt B C -∗ ▷ (∀ g, ⌜Cfg g ∧ g .RIP = jpc B (n + (xjLiB rd v).length) ∧
        g .GPR = (f .GPR).set! rd (BitVec.ofInt 64 v)⌝ -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HK
  unfold xjLiB at hj ⊢
  by_cases c1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · rw [if_pos c1] at hj ⊢
    have ev : (BitVec.ofInt 32 v).setWidth 64 = BitVec.ofInt 64 v := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      omega
    by_cases c2 : rd ≥ 8
    · rw [if_pos c2] at hj ⊢
      obtain ⟨h1, h2, h3⟩ := xv_li_facts2 ⟨rd - 8, by omega⟩
      simp only [show rd - 8 + 8 = rd by omega] at h2 h3
      simp only [List.cons_append, List.nil_append] at hj
      iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc B n + 6 ∧
        g .GPR = (f .GPR).set! rd ((BitVec.ofInt 32 v).setWidth 64)) ?hS) $$ Hc
      case hS =>
        intro μ os hcode
        refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (w := 0x41#8) (by simp) ((xj_leBytes1 _).trans rfl))
            (by decide))
          (fun orc => cycle_mov_r32_imm_rex f _ orc hcfg hrip (xj_textPC hfit hj) _ h1 _ h2 (BitVec.ofInt 32 v)) ?_
        rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
        refine ⟨μ, ?_, rfl, hc', hrip', by (try simp only at h3); rw [hg', h3]⟩
        refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
          (xj_ex0 hcode hfit hj 1 (by simp)) ?_
        refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
          (xj_exk hcode hfit hj 1 1 (by simp)) ?_
        refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 4 (by simp [le32])
          (xj_leBytes4 _ _ rfl rfl rfl rfl)) (xj_exk hcode hfit hj 2 4 (by simp [le32])) ?_
        exact serves_nil_self _
      iintro !> %g %⟨hcfg', hrip', hgpr⟩
      iapply HK $$ %g %⟨hcfg', by rw [hrip']; simp [le32], by rw [hgpr, ev]⟩
    · rw [if_neg c2] at hj ⊢
      obtain ⟨h1, h2, h3⟩ := xv_li_facts1 ⟨rd, by omega⟩
      simp only [List.cons_append, List.nil_append] at hj
      iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc B n + 5 ∧
        g .GPR = (f .GPR).set! rd ((BitVec.ofInt 32 v).setWidth 64)) ?hS) $$ Hc
      case hS =>
        intro μ os hcode
        refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (by simp) ((xj_leBytes1 _).trans rfl)) h3)
          (fun orc => cycle_mov_r32_imm f _ orc hcfg hrip (xj_textPC hfit hj) _ h1 (BitVec.ofInt 32 v)) ?_
        rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
        refine ⟨μ, ?_, rfl, hc', hrip', by (try simp only at h2); rw [hg', h2]⟩
        refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
          (xj_ex0 hcode hfit hj 1 (by simp)) ?_
        refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 4 (by simp [le32])
          (xj_leBytes4 _ _ rfl rfl rfl rfl)) (xj_exk hcode hfit hj 1 4 (by simp [le32])) ?_
        exact serves_nil_self _
      iintro !> %g %⟨hcfg', hrip', hgpr⟩
      iapply HK $$ %g %⟨hcfg', by rw [hrip']; simp [le32], by rw [hgpr, ev]⟩
  rw [if_neg c1] at hj ⊢
  by_cases c3 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · rw [if_pos c3] at hj ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := xv_li_facts3 ⟨rd, hrd⟩
    have e : emitB 0 1 0xc7 0 false rd 0 =
        [BitVec.ofNat 8 (rexOf 1 0 rd), 0xc7#8, BitVec.ofNat 8 (0xc0 ||| (0 % 8) <<< 3 ||| rd % 8)] := by
      simp [emitB, h5]
    rw [e] at hj ⊢
    simp only [List.cons_append, List.nil_append] at hj
    iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc B n + 7 ∧
      g .GPR = (f .GPR).set! rd ((BitVec.ofInt 32 v).signExtend 64)) ?hS) $$ Hc
    case hS =>
      intro μ os hcode
      refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (by simp) ((xj_leBytes1 _).trans rfl)) h4)
        (fun orc => cycle_mov_r64_simm32 f _ orc hcfg hrip (xj_textPC hfit hj) _ h1 _ h2 (BitVec.ofInt 32 v)) ?_
      rintro f' evs ⟨hc', hrip', hg', -, rfl⟩
      refine ⟨μ, ?_, rfl, hc', hrip', by (try simp only at h3); rw [hg', h3]⟩
      refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
        (xj_ex0 hcode hfit hj 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
        (xj_exk hcode hfit hj 1 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 1 (by simp) (xj_leBytes1 _))
        (xj_exk hcode hfit hj 2 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 3 4 (by simp [le32])
        (xj_leBytes4 _ _ rfl rfl rfl rfl)) (xj_exk hcode hfit hj 3 4 (by simp [le32])) ?_
      exact serves_nil_self _
    iintro !> %g %⟨hcfg', hrip', hgpr⟩
    iapply HK $$ %g %⟨hcfg', by rw [hrip']; simp [le32], by rw [hgpr, sext32_ofInt v c3.1 c3.2]⟩
  · rw [if_neg c3] at hj ⊢
    obtain ⟨h1, h2, h3, h4⟩ := xv_li_facts4 ⟨rd, hrd⟩
    simp only [List.cons_append, List.nil_append, le32] at hj
    iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc B n + 10 ∧
      g .GPR = (f .GPR).set! rd (BitVec.ofInt 64 v)) ?hS) $$ Hc
    case hS =>
      intro μ os hcode
      refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (by simp) ((xj_leBytes1 _).trans rfl)) h4)
        (fun orc => cycle_mov_r64_imm f _ orc hcfg hrip (xj_textPC hfit hj) _ h1 _ h2 (BitVec.ofInt 64 v)) ?_
      rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
      refine ⟨μ, ?_, rfl, hc', hrip', by (try simp only at h3); rw [hg', h3]⟩
      refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
        (xj_ex0 hcode hfit hj 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
        (xj_exk hcode hfit hj 1 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 8 (by simp)
        (xb_leBytes8 _ _ (by simp [xb_ext32_8]) (by simp [xb_ext32_8]) (by simp [xb_ext32_8])
          (by simp [xb_ext32_8]) (by simp [xb_ext32_8]) (by simp [xb_ext32_8]) (by simp [xb_ext32_8])
          (by simp [xb_ext32_8]))) (xj_exk hcode hfit hj 2 8 (by simp)) ?_
      exact serves_nil_self _
    iintro !> %g %⟨hcfg', hrip', hgpr⟩
    iapply HK $$ %g %⟨hcfg', by rw [hrip', xj_jpc_10]; simp [le32], hgpr⟩

end
end SafeJIT.X86.Jit
