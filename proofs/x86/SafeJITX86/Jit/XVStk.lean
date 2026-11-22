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

section
variable [G : EngineGS] [HG : HeapGS]

/-! ## Register frames -/

theorem XPin.agree {ε : XJEnv} {f g : Regs} (h : XPin ε f) (hc : Cfg g)
    (hg : ∀ r, (r = 3 ∨ r = 4 ∨ r = 5) → (g .GPR)[r]! = (f .GPR)[r]!) : XPin ε g := by
  obtain ⟨-, h1, h2, h3⟩ := h
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [show RSP = 4 from rfl, hg 4 (by omega)]; exact h1
  · rw [show R_SLOTS = 3 from rfl, hg 3 (by omega)]; exact h2
  · rw [show R_FRAME = 5 from rfl, hg 5 (by omega)]; exact h3

theorem XPendAt.agree {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {f g : Regs}
    {ls st : List (BitVec 64)} (h : XPendAt pk pa pb f ls st)
    (hg : ∀ k, pb ≤ k → k < st.length → pk.getD k 0 = P_REG → (g .GPR)[preg k]! = (f .GPR)[preg k]!) :
    XPendAt pk pa pb g ls st := by
  refine ⟨h.1, fun k h1 h2 => ?_⟩
  obtain ⟨e1, e2⟩ := h.2 k h1 h2
  refine ⟨?_, e2⟩
  rw [e1]; unfold xpval
  by_cases hk : pk.getD k 0 = P_REG
  · rw [if_pos hk, if_pos hk, hg k h1 h2 hk]
  · rw [if_neg hk, if_neg hk]

theorem XPendAt.mono {pk : List Nat} {pa : List (BitVec 64)} {pb pb' : Nat} {f : Regs}
    {ls st : List (BitVec 64)} (h : XPendAt pk pa pb f ls st) (hle : pb ≤ pb') : XPendAt pk pa pb' f ls st :=
  ⟨by have := h.1; omega, fun k h1 h2 => h.2 k (by omega) h2⟩

theorem xpreg_lt (k : Nat) : preg k < 16 := by
  rcases xpreg_cases k with h | h | h | h <;> rw [h] <;> decide

theorem xpreg_ne_of {a b : Nat} (h1 : a < b) (h2 : b < a + NPOOL) : preg a ≠ preg b := fun h => by
  have := xpreg_mod h; unfold NPOOL at h2; omega

theorem xpreg_ne_loc {k j : Nat} (hj : j < NLREG) : preg k ≠ locReg j := fun h => by
  have := xlocReg_ge hj; rw [← h] at this
  rcases xpreg_cases k with e | e | e | e <;> rw [e] at this <;> omega

/-- Pushing the pending slot `v` (of kind `K`, argument `a`): `setPending` at the top. -/
theorem XPendAt.push {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {f g : Regs}
    {ls st : List (BitVec 64)} {K : Nat} {a v : BitVec 64} (h : XPendAt pk pa pb f ls st)
    (hlen : st.length + 1 ≤ pb + NPOOL) (hpk : st.length < pk.length) (hpa : st.length < pa.length)
    (hv : xpval g ls st.length K a = v) (hloc : K = P_LOCAL → a.toNat < ls.length)
    (hg : ∀ k, pb ≤ k → k < st.length → pk.getD k 0 = P_REG → (g .GPR)[preg k]! = (f .GPR)[preg k]!) :
    XPendAt (pk.set st.length K) (pa.set st.length a) (if st.length < pb then st.length else pb) g ls
      (st ++ [v]) := by
  have h' := h.agree hg
  refine ⟨by simp only [List.length_append, List.length_singleton]; unfold NPOOL at hlen ⊢; split <;> omega, fun k h1 h2 => ?_⟩
  simp only [List.length_append, List.length_singleton] at h2
  rcases Nat.lt_or_ge k st.length with hk | hk
  · have hpb : pb ≤ k := by split at h1 <;> omega
    obtain ⟨e1, e2⟩ := h'.2 k hpb hk
    have q1 : (pk.set st.length K).getD k 0 = pk.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hk)]
    have q2 : (pa.set st.length a).getD k 0 = pa.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hk)]
    rw [q1, q2, List.getElem?_append_left hk]
    exact ⟨e1, e2⟩
  · have hk' : k = st.length := by omega
    subst hk'
    have q1 : (pk.set st.length K).getD st.length 0 = K := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hpk, Option.getD_some]
    have q2 : (pa.set st.length a).getD st.length 0 = a := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hpa, Option.getD_some]
    rw [q1, q2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact ⟨by rw [← hv]; rfl, hloc⟩

/-- Giving the pending copy `k` of local `l` the register `preg k` (`convLocal`). -/
theorem XPendAt.conv {pk : List Nat} {pa : List (BitVec 64)} {pb k : Nat} {f g : Regs}
    {ls st : List (BitVec 64)} (h : XPendAt pk pa pb f ls st) (hk1 : pb ≤ k) (hk2 : k < st.length)
    (hL : pk.getD k 0 = P_LOCAL)
    (hv : (g .GPR)[preg k]! = ls.getD (pa.getD k 0).toNat 0)
    (hg : ∀ j, pb ≤ j → j < st.length → j ≠ k → pk.getD j 0 = P_REG → (g .GPR)[preg j]! = (f .GPR)[preg j]!) :
    XPendAt (pk.set k P_REG) pa pb g ls st := by
  refine ⟨h.1, fun j h1 h2 => ?_⟩
  obtain ⟨e1, e2⟩ := h.2 j h1 h2
  by_cases hj : j = k
  · subst hj
    have q : (pk.set j P_REG).getD j 0 = P_REG := by
      have : j < pk.length := by
        refine Nat.lt_of_not_ge fun c => ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none c] at hL
        exact absurd hL (by decide)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self this, Option.getD_some]
    rw [q]
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rw [e1]; unfold xpval; rw [hL, if_neg (by decide), if_pos rfl, if_pos rfl, hv]
  · have q : (pk.set k P_REG).getD j 0 = pk.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    rw [q]
    refine ⟨?_, e2⟩
    rw [e1]; unfold xpval
    by_cases hr : pk.getD j 0 = P_REG
    · rw [if_pos hr, if_pos hr, hg j h1 h2 hj hr]
    · rw [if_neg hr, if_neg hr]

/-- Setting local `l` that no pending slot copies. -/
theorem XPendAt.setL {pk : List Nat} {pa : List (BitVec 64)} {pb l : Nat} {f g : Regs}
    {ls st : List (BitVec 64)} {w : BitVec 64} (h : XPendAt pk pa pb f ls st)
    (hn : ∀ j, pb ≤ j → j < st.length → pk.getD j 0 = P_LOCAL → (pa.getD j 0).toNat ≠ l)
    (hg : ∀ j, pb ≤ j → j < st.length → pk.getD j 0 = P_REG → (g .GPR)[preg j]! = (f .GPR)[preg j]!) :
    XPendAt pk pa pb g (ls.set l w) st := by
  refine ⟨h.1, fun j h1 h2 => ?_⟩
  obtain ⟨e1, e2⟩ := h.2 j h1 h2
  refine ⟨?_, fun hL => by rw [List.length_set]; exact e2 hL⟩
  rw [e1]; unfold xpval
  by_cases hr : pk.getD j 0 = P_REG
  · rw [if_pos hr, if_pos hr, hg j h1 h2 hr]
  · rw [if_neg hr, if_neg hr]
    by_cases hL : pk.getD j 0 = P_LOCAL
    · rw [if_pos hL, if_pos hL]
      have := Ne.symm (hn j h1 h2 hL)
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_set_ne this]
    · rw [if_neg hL, if_neg hL]

/-! ## The bytes of `loadStack` -/

/-- The bytes of `loadStack rd k` in the state `s` (with `nl` locals). -/
def xvLsB (nl : Nat) (s : JS) (rd k : Nat) : List Byte :=
  if (k : Int) < s.pb ∨ s.virt = false then ldB rd R_SLOTS ((nl + (k : Int)) * 8)
  else if s.pkind.getD k 0 = P_REG then emitB 0 1 0x89 (preg k) false rd 0
  else if s.pkind.getD k 0 = P_LOCAL then
    (if (s.parg.getD k 0).toNat < NLREG then emitB 0 1 0x89 (locReg (s.parg.getD k 0).toNat) false rd 0
     else ldB rd R_SLOTS (localOff (s.parg.getD k 0).toNat))
  else xjLiB rd (constVal (s.parg.getD k 0)).toInt

theorem xvexec_loadStack (rd k : Nat) (i : JIn) (s : JS) :
    jexec (loadStack rd k) i s = ((), { s with buf := s.buf ++ xvLsB i.fc.nlocals s rd k }) := by
  unfold loadStack xvLsB
  simp only [jexec_bind, jexec_get, Int.toNat_natCast]
  by_cases h1 : (k : Int) < s.pb ∨ s.virt = false
  · rw [if_pos h1, if_pos h1]; simp [stackOff, jexec_bind]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : s.pkind.getD k 0 = P_REG
  · rw [if_pos h2, if_pos h2]; simp [MOV, jexec_emit]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : s.pkind.getD k 0 = P_LOCAL
  · rw [if_pos h3, if_pos h3]; unfold loadLocal
    by_cases h4 : (s.parg.getD k 0).toNat < NLREG
    · rw [if_pos h4, if_pos h4]; simp [MOV, jexec_emit]
    · rw [if_neg h4, if_neg h4]; simp
  · rw [if_neg h3, if_neg h3]; simp [loadConst, xjexec_LI]

theorem xv_slot_addr {ε : XJEnv} {f : Regs} {j : Nat} {off : Int} (hr : XPin ε f) (ho : off = (j : Int) * 8) :
    (f .GPR)[R_SLOTS]! + BitVec.ofInt 64 off = ε.a + BitVec.ofNat 64 (8 * j) := by
  rw [hr.2.2.1, ho, show (j : Int) * 8 = ((8 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]

/-- **A load of the frame slot `j`** into any register. -/
theorem xv_wp_ldSlot {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {rd j n : Nat} {off : Int} {v : BitVec 64} (hrd : rd < 16) (ho : off = (j : Int) * 8)
    (hj : j < ls.length + st.length)
    (hv : ∀ lm : List (BitVec 64), lm.length = ls.length → (∀ j, NLREG ≤ j → lm[j]? = ls[j]?) →
      (lm ++ st)[j]? = some v) (hN : 8 * ε.N ≤ 0x800000)
    (hjs : JSeg (compile ε.i).buf n (ldB rd R_SLOTS off)) (hfit : x86JitFits ε.B (compile ε.i).buf.length)
    (hr : XPin ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = jpc ε.B (n + (ldB rd R_SLOTS off).length) ∧ g .GPR = (f .GPR).set! rd v⌝ -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HR HK
  ihave ⟨%lm, %hlm, Hv, Hcl⟩ := xb_res_vstk $$ HR
  have hi : j < (lm ++ st).length := by simp; omega
  have hlN := hlm.2.2
  have hj8 : off < 2 ^ 31 := by simp at hi; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (lm ++ st) j hi $$ Hv
  have L := wp_jload (E := E) (Φ := Φ) (r := rd) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (w := (lm ++ st)[j]) hrd (by decide) (by decide) (by omega)
    hj8 hjs hfit hr.1 hrip (xv_slot_addr hr ho) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  have hv' : (lm ++ st)[j] = v := by
    have := hv lm hlm.1 hlm.2.1; rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
  rw [hv'] at hg1
  iapply HK $$ %f1 %⟨hcfg1, hrip1, hg1⟩
  iapply Hcl; iapply Hvc; iexact Hp

/-- The value of a slot of the stack with pending slots is valid. -/
theorem xv_resP_val {ε : XJEnv} {Φ0 : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xjResP ε Φ0 pk pa pb f ls st ⊢ □ valOk st[k] ∗ xjResP ε Φ0 pk pa pb f ls st := by
  unfold xjResP
  iintro ⟨%hP, HR, #Hpv⟩
  by_cases hkb : k < pb
  · have hk' : k < (st.take pb).length := by simp; omega
    ihave ⟨#Hv, HR⟩ := xb_res_val hk' $$ HR
    rw [List.getElem_take] at *
    isplitl []; · iexact Hv
    iframe; isplitl []; · ipureintro; exact hP
    iexact Hpv
  · isplitl []
    · imodintro; iapply Hpv; ipureintro; exact ⟨by omega, List.getElem?_eq_getElem hk⟩
    iframe; isplitl []; · ipureintro; exact hP
    iexact Hpv

/-- **`loadStack rd k`** into any register: the slot `k` of the stack `st`, whose slots from
`s.pb` on are pending. -/
theorem xv_wp_loadStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {s : JS} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} {rd n k : Nat} (hrd : rd < 16) (hk : k < st.length) (hr : XRegsOk ε f ls)
    (hP : XPendAt s.pkind s.parg s.pb f ls st) (hvirt : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (hN : 8 * ε.N ≤ 0x800000)
    (hj : JSeg (compile ε.i).buf n (xvLsB ε.i.fc.nlocals s rd k))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls (st.take s.pb) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = jpc ε.B (n + (xvLsB ε.i.fc.nlocals s rd k).length) ∧
          g .GPR = (f .GPR).set! rd st[k]⌝ -∗
        xjRes ε Φ0 ls (st.take s.pb) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xvLsB at hj ⊢
  by_cases hm : (k : Int) < s.pb ∨ s.virt = false
  · rw [if_pos hm] at hj ⊢
    have hk' : k < s.pb := by
      rcases hm with h | h
      · omega
      · have := hvirt h; omega
    exact xv_wp_ldSlot (j := ε.i.fc.nlocals + k) hrd (by push_cast; omega) (by simp; omega)
      (fun lm h1 _ => by
        rw [List.getElem?_append_right (by omega), show ε.i.fc.nlocals + k - lm.length = k by omega,
          List.getElem?_take_of_lt hk', List.getElem?_eq_getElem hk])
      hN hj hfit hr.1 hrip
  rw [if_neg hm] at hj ⊢
  have hpb : s.pb ≤ k := by omega
  have hP1 : st[k] = xpval f ls k (s.pkind.getD k 0) (s.parg.getD k 0) := by
    have := (hP.2 k hpb hk).1; rw [List.getElem?_eq_getElem hk] at this; exact Option.some.inj this
  iintro #Hc HR HK
  by_cases hreg : s.pkind.getD k 0 = P_REG
  · rw [if_pos hreg] at hj ⊢
    iapply (xv_wp_mov hrd (xpreg_lt k) hj hfit hr.1.1 hrip) $$ Hc
    iintro !> %g %⟨hc, hrip', hg⟩
    iapply HK $$ %g %⟨hc, by rw [xv_emitB_mov _ _ (xpreg_lt k) hrd]; exact hrip', by rw [hg, hP1]; unfold xpval; rw [if_pos hreg]⟩ HR
  rw [if_neg hreg] at hj ⊢
  by_cases hloc : s.pkind.getD k 0 = P_LOCAL
  · rw [if_pos hloc] at hj ⊢
    have hl := (hP.2 k hpb hk).2 hloc
    have hv : st[k] = ls[(s.parg.getD k 0).toNat] := by
      rw [hP1]; unfold xpval; rw [if_neg hreg, if_pos hloc, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hl, Option.getD_some]
    by_cases hl4 : (s.parg.getD k 0).toNat < NLREG
    · rw [if_pos hl4] at hj ⊢
      iapply (xv_wp_mov hrd (xlocReg_ge hl4).2 hj hfit hr.1.1 hrip) $$ Hc
      iintro !> %g %⟨hc, hrip', hg⟩
      iapply HK $$ %g %⟨hc, by rw [xv_emitB_mov _ _ (xlocReg_ge hl4).2 hrd]; exact hrip', by rw [hg, hv, hr.2 _ _ hl4 (List.getElem?_eq_getElem hl)]⟩ HR
    · rw [if_neg hl4] at hj ⊢
      iapply (xv_wp_ldSlot (j := (s.parg.getD k 0).toNat) (v := st[k]) hrd (by simp [localOff]) (by omega)
        (fun lm h1 h2 => by
          rw [List.getElem?_append_left (by omega), h2 _ (by omega), hv, List.getElem?_eq_getElem hl])
        hN hj hfit hr.1 hrip) $$ Hc HR HK
  · rw [if_neg hloc] at hj ⊢
    have hv : st[k] = constVal (s.parg.getD k 0) := by rw [hP1]; unfold xpval; rw [if_neg hreg, if_neg hloc]
    iapply (xv_wp_li hrd (xb_toInt_bnd _) hj hfit hr.1.1 hrip) $$ Hc
    iintro !> %g %⟨hc, hrip', hg⟩
    iapply HK $$ %g %⟨hc, hrip', by rw [hg, hv, BitVec.ofInt_toInt]⟩ HR

end
end SafeJIT.X86.Jit
