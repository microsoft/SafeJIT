import SafeJITX86.Jit.XBinRun

/-! Memory and immediate-load helpers for the x86 JIT opcode proofs (chunk 4): `R12`-relative
loads/stores (globals) and `LI T0` for every immediate. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xo_mB12 (opc : Nat) (ho : opc < 256) (off : Int) (h0 : 0 ≤ off) (h1 : off < 2 ^ 31) :
    (off = 0 ∧ emitB 0 1 opc T0 true R_GLOBALS off = [0x4d, BitVec.ofNat 8 opc, 0x1c, 0x24]) ∨
    (0 < off ∧ off < 128 ∧
      emitB 0 1 opc T0 true R_GLOBALS off = [0x4d, BitVec.ofNat 8 opc, 0x5c, 0x24, BitVec.ofInt 8 off]) ∨
    (128 ≤ off ∧ off < 2 ^ 31 ∧ emitB 0 1 opc T0 true R_GLOBALS off = [0x4d, BitVec.ofNat 8 opc, 0x9c, 0x24,
      (BitVec.ofInt 32 off).extractLsb' 0 8, (BitVec.ofInt 32 off).extractLsb' 8 8,
      (BitVec.ofInt 32 off).extractLsb' 16 8, (BitVec.ofInt 32 off).extractLsb' 24 8]) := by
  have ho' : ¬ 255 < opc := by omega
  have ho'' : opc % 256 = opc := by omega
  simp only [emitB, memB, modOf, rexOf, T0, R_GLOBALS, R12, R11, RSP, RBP, ho', ho'', if_false]
  by_cases a : off = 0
  · left; subst a; simp
  by_cases b : off < 128
  · right; left; have c : -128 ≤ off := by omega
    simp [a, b, c]; omega
  · right; right; have c : ¬ (-128 ≤ off ∧ off < 128) := by omega
    simp [a, b, c, le32]; omega

theorem xo_ld8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 64} (hd : Sep.Holds μ a p (bytesOf 8 w))
    (hfd : a.toNat + (bytesOf 8 w).length < 2 ^ 64) : μ.load a 8 = some w := by
  rw [bytesOf_qword] at hd; exact hd.load8 (by simpa [Sep.qword] using hfd)

theorem xo_rd8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 64} (hd : Sep.Holds μ a p (bytesOf 8 w))
    (hfd : a.toNat + (bytesOf 8 w).length < 2 ^ 64) (hpr : p.r = true) : μ.readable a 8 := by
  rw [bytesOf_qword] at hd
  simpa using hd.readable (by simpa [Sep.qword] using hfd) hpr (n := 8) (off := 0) (by simp [Sep.qword])

theorem xo_wr8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 64} (hd : Sep.Holds μ a p (bytesOf 8 w))
    (hfd : a.toNat + (bytesOf 8 w).length < 2 ^ 64) (hpw : p.w = true) : μ.writable a 8 := by
  rw [bytesOf_qword] at hd
  simpa using hd.writable (by simpa [Sep.qword] using hfd) hpw (n := 8) (off := 0) (by simp [Sep.qword])

theorem xo_canon {a : Addr} {n : Nat} (hu : ∀ i < n, UserAddr (a + BitVec.ofNat 64 i)) (hn : 0 < n) :
    Canonical a := by simpa using (hu 0 hn).canonical

theorem xo_wp_ld12 {E : CoPset} {B : Addr} {C : List Byte} {n : Nat} {off : Int} {f : Regs}
    {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (ho1 : 0 ≤ off) (ho2 : off < 2 ^ 31)
    (hs : JSeg C n (ldB T0 R_GLOBALS off)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (ha : (f .GPR)[R_GLOBALS]! + BitVec.ofInt 64 off = a) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p 8 w -∗
      ▷ (ptsN a dq p 8 w -∗ ∀ f', ⌜jldPost f f' (jpc B (n + (ldB T0 R_GLOBALS off).length)) T0 w⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [ptsN_eq_bytes]
  iintro #Hc Hd HK
  have ha0 : (f .GPR)[12]! + BitVec.ofInt 64 off = a := by simpa [R_GLOBALS, R12] using ha
  rcases xo_mB12 0x8b (by decide) off ho1 ho2 with ⟨rfl, e⟩ | ⟨o1, o2, e⟩ | ⟨o1, o2, e⟩ <;>
    simp only [ldB] at hs ⊢ <;> rw [e] at hs ⊢
  · have ha' : (f .GPR)[12]! = a := by simpa using ha0
    xjstep Hc hs with Hd (v := w)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_ld8 hdat hfit'
    case h2 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, by rw [hgpr]; rfl, hzf, hsf, hpf, hcf, hof, hzmm⟩
  · have ha' : (f .GPR)[12]! + (BitVec.ofInt 8 off).signExtend 64 = a := by
      rw [sext8_ofInt off (by omega) o2]; exact ha0
    xjstep Hc hs with Hd (v := w)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_ld8 hdat hfit'
    case h2 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, by rw [hgpr]; rfl, hzf, hsf, hpf, hcf, hof, hzmm⟩
  · have ha' : (f .GPR)[12]! + (BitVec.ofInt 32 off).signExtend 64 = a := by
      rw [sext32_ofInt off (by omega) o2]; exact ha0
    xjstep Hc hs with Hd (v := w)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_ld8 hdat hfit'
    case h2 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, by rw [hgpr]; rfl, hzf, hsf, hpf, hcf, hof, hzmm⟩

theorem xo_wp_st12 {E : CoPset} {B : Addr} {C : List Byte} {n : Nat} {off : Int} {f : Regs}
    {a : Addr} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (ho1 : 0 ≤ off) (ho2 : off < 2 ^ 31)
    (hs : JSeg C n (stB R_GLOBALS off T0)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (ha : (f .GPR)[R_GLOBALS]! + BitVec.ofInt 64 off = a) (hpr : p.r = true)
    (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 8 w -∗
      ▷ (ptsN a (.own 1) p 8 (f .GPR)[T0]! -∗ ∀ f', ⌜jstPost f f' (jpc B (n + (stB R_GLOBALS off T0).length))⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  iintro #Hc Hd HK
  have ha0 : (f .GPR)[12]! + BitVec.ofInt 64 off = a := by simpa [R_GLOBALS, R12] using ha
  rcases xo_mB12 0x89 (by decide) off ho1 ho2 with ⟨rfl, e⟩ | ⟨o1, o2, e⟩ | ⟨o1, o2, e⟩ <;>
    simp only [stB] at hs ⊢ <;> rw [e] at hs ⊢
  · have ha' : (f .GPR)[12]! = a := by simpa using ha0
    xjstep Hc hs with Hd writes (bytesOf 8 (f .GPR)[T0]!)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    case h2 => rw [ha']; exact xo_wr8 hdat hfit' hpw
    case left => rw [ha']; simpa using writes_store _
    case left => rw [ha']; exact hdat.store (n := 8) (by simp) (by decide) _
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, hgpr, hzf, hsf, hpf, hcf, hof, hzmm⟩
  · have ha' : (f .GPR)[12]! + (BitVec.ofInt 8 off).signExtend 64 = a := by
      rw [sext8_ofInt off (by omega) o2]; exact ha0
    xjstep Hc hs with Hd writes (bytesOf 8 (f .GPR)[T0]!)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    case h2 => rw [ha']; exact xo_wr8 hdat hfit' hpw
    case left => rw [ha']; simpa using writes_store _
    case left => rw [ha']; exact hdat.store (n := 8) (by simp) (by decide) _
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, hgpr, hzf, hsf, hpf, hcf, hof, hzmm⟩
  · have ha' : (f .GPR)[12]! + (BitVec.ofInt 32 off).signExtend 64 = a := by
      rw [sext32_ofInt off (by omega) o2]; exact ha0
    xjstep Hc hs with Hd writes (bytesOf 8 (f .GPR)[T0]!)
    case hea => rw [ha']; exact xo_canon huser (by simp)
    case h1 => rw [ha']; exact xo_rd8 hdat hfit' hpr
    case h2 => rw [ha']; exact xo_wr8 hdat hfit' hpw
    case left => rw [ha']; simpa using writes_store _
    case left => rw [ha']; exact hdat.store (n := 8) (by simp) (by decide) _
    iapply HK $$ Hd %f %⟨hcfg, by rw [hrip]; simp, hgpr, hzf, hsf, hpf, hcf, hof, hzmm⟩

omit G in
theorem xo_LIB (v : Int) (i : JIn) (s : JS) :
    (0 ≤ v ∧ v ≤ 0xffffffff ∧ (jexec (LI T0 v) i s).2 = { s with buf := s.buf ++ [0x41, 0xbb,
      (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8] }) ∨
    (-2 ^ 31 ≤ v ∧ v < 0 ∧ (jexec (LI T0 v) i s).2 = { s with buf := s.buf ++ [0x49, 0xc7, 0xc3,
      (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8] }) ∨
    (¬ (-2 ^ 31 ≤ v ∧ v ≤ 0xffffffff) ∧ (jexec (LI T0 v) i s).2 = { s with buf := s.buf ++ [0x49, 0xbb,
      (BitVec.ofInt 64 v).extractLsb' 0 8, (BitVec.ofInt 64 v).extractLsb' 8 8,
      (BitVec.ofInt 64 v).extractLsb' 16 8, (BitVec.ofInt 64 v).extractLsb' 24 8,
      (BitVec.ofInt 64 v).extractLsb' 32 8, (BitVec.ofInt 64 v).extractLsb' 40 8,
      (BitVec.ofInt 64 v).extractLsb' 48 8, (BitVec.ofInt 64 v).extractLsb' 56 8] }) := by
  by_cases h1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · left; refine ⟨h1.1, h1.2, ?_⟩
    simp [LI, h1, T0, R11, jexec_bind, le32]
  by_cases h2 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · right; left; refine ⟨h2.1, by omega, ?_⟩
    simp only [LI]; rw [if_neg h1, if_pos (by omega)]
    simp [T0, R11, jexec_bind, jexec_emit, emitB, rexOf, le32]
  · right; right; refine ⟨by omega, ?_⟩
    simp only [LI]; rw [if_neg h1, if_neg (by omega)]
    simp [T0, R11, jexec_bind, put64, le32]
    and_intros <;> bv_decide

omit G in
theorem xo_leBytes8 (w : BitVec 64) (g : Nat → Byte) (h0 : g 0 = w.extractLsb' 0 8)
    (h1 : g 1 = w.extractLsb' 8 8) (h2 : g 2 = w.extractLsb' 16 8) (h3 : g 3 = w.extractLsb' 24 8)
    (h4 : g 4 = w.extractLsb' 32 8) (h5 : g 5 = w.extractLsb' 40 8) (h6 : g 6 = w.extractLsb' 48 8)
    (h7 : g 7 = w.extractLsb' 56 8) : leBytes 8 g = w := by
  simp [leBytes, h0, h1, h2, h3, h4, h5, h6, h7]
  bv_decide

/-- A plain emitter: it appends the bytes `bs`, and a run of them, from registers satisfying
`XRegsOk ε` and `P`, keeps `R` and ends with `Q` (independently of the deopt stub). -/
def XPTr (ε : XJEnv) (s : JS) {α} (m : JM α) (R : IP) (P Q : Regs → Prop) : Prop :=
  ∃ bs : List Byte, (jexec m ε.i s).2 = { s with buf := s.buf ++ bs } ∧ bs ≠ [] ∧
    ∀ (E : CoPset) (Φ : Byte → IP) (f : Regs) (n : Nat), JSeg (compile ε.i).buf n bs →
      x86JitFits ε.B (compile ε.i).buf.length → XRegsOk ε f → f .RIP = jpc ε.B n → P f →
      ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
        (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + bs.length) ∧ Q g⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem XPTr.tr {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {P Q : Regs → Prop}
    (h : XPTr ε s m R P Q) : XTr ε q s m R P Q :=
  let ⟨_, he, hne, hst⟩ := h; XTr.plain he hne hst

theorem xo_ptr_LI_T0 {ε : XJEnv} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) (hA : XFr [T0] A) :
    XPTr ε s (LI T0 v) R A (fun g => A g ∧ (g .GPR)[T0]! = BitVec.ofInt 64 v) := by
  rcases xo_LIB v ε.i s with ⟨h0, h1, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_signExtend, BitVec.toInt_ofInt, Int.bmod_def]
    repeat' split
    all_goals omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
    iintro #Hc HR HK
    generalize BitVec.ofInt 64 v = w at hj ⊢
    iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc ε.B n + 10 ∧ g .GPR = (f .GPR).set! 11 w) ?hS) $$ Hc
    case hS =>
      intro μ os hcode
      refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (w := 0x49#8) (by simp) ((xj_leBytes1 _).trans rfl))
        (by decide)) (fun orc => cycle_mov_r64_imm f _ orc hcfg hrip (xj_textPC hfit hj) 0x49#8 (by decide)
          0xbb#8 (by decide) w) ?_
      rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
      refine ⟨μ, ?_, rfl, hc', hrip', hg'⟩
      refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
        (xj_ex0 hcode hfit hj 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
        (xj_exk hcode hfit hj 1 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 8 (by simp) (xo_leBytes8 _ _ rfl rfl rfl rfl rfl rfl rfl rfl))
        (xj_exk hcode hfit hj 2 8 (by simp)) ?_
      exact serves_nil_self _
    iintro !> %g %⟨hcfg', hrip', hgpr⟩
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg' hgpr (by xjfr) (by decide)
    iapply HK $$ %g %⟨hr', by rw [hrip', xj_jpc_10]; rfl, hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget

theorem xo_tr_LI_T0 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) (hA : XFr [T0] A) :
    XTr ε q s (LI T0 v) R A (fun g => A g ∧ (g .GPR)[T0]! = BitVec.ofInt 64 v) :=
  (xo_ptr_LI_T0 hv hA).tr

end SafeJIT.X86.Jit
