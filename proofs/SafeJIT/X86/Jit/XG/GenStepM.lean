import SafeJIT.X86.Jit.XG.GenStepD

/-! `gen_step`, part M: `head[pc] = len`, `virt_keep`, `virt`, the clamp of `keep` and
`flush_below(depth - keep)` (`0x41142f` → `0x411478`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after `virt = keep >= 0` and `flush_below(depth - keep)` (from `u`, after `head`). -/
def xgsMidF (e : XGEnv) (pc : Nat) (u : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.flushBelow (e.fi.fc.depthAt pc -
      Jit.xgsKeepC (Jit.jexec (Jit.virtKeep pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i u).1)) e.i
    { u with virt := decide (0 ≤ (Jit.jexec (Jit.virtKeep pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i u).1) }).2

theorem xgs_shl2 (pc : Nat) : BitVec.ofNat 64 pc <<< 2#2 = BitVec.ofNat 64 (4 * pc) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', Nat.shiftLeft_eq]
  omega

theorem xgs_instWF_pops {m : FnCode} {pc d : Nat} (h : m.InstWF pc d) :
    (m.byte pc = Op.JMP_IF_FALSE ∨ m.byte pc = Op.JMP_IF_TRUE → 1 ≤ d) ∧
    (Jit.isBinop (m.byte pc) = true → 2 ≤ d) := by
  obtain ⟨-, -, hp, -⟩ := h
  constructor
  · intro hj; unfold FnCode.effect at hp
    rcases hj with hj | hj <;> simp only [hj, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CONST, Op.GET_LOCAL,
      Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.RETURN] at hp <;> simp at hp <;> omega
  · intro hb; unfold FnCode.effect at hp
    simp only [Jit.isBinop, Op.ADD, Op.SNE, decide_eq_true_eq] at hb
    simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
      Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE] at hp
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hp
    exact hp

/-- `virt_keep`'s result: `-1 ≤ k ≤ d` and `keep ≤ d`. -/
theorem xgs_k_bounds (fc : FnCode) (hcw : fc.CodeWF) {pc : Nat} (hd0 : 0 ≤ fc.depthAt pc)
    (i : Jit.JIn) (u : Jit.JS) :
    -1 ≤ (Jit.jexec (Jit.virtKeep pc (fc.byte pc) (fc.depthAt pc)) i u).1 ∧
    (Jit.jexec (Jit.virtKeep pc (fc.byte pc) (fc.depthAt pc)) i u).1 ≤ max (fc.depthAt pc) 2 ∧
    Jit.xgsKeepC (Jit.jexec (Jit.virtKeep pc (fc.byte pc) (fc.depthAt pc)) i u).1 ≤ fc.depthAt pc := by
  have hP := xgs_instWF_pops (hcw.2.2.2.2.2 pc hd0)
  have hk := (Jit.xgs_virtKeep_eq pc (fc.byte pc) (fc.depthAt pc) i u).2
  generalize (Jit.jexec (Jit.virtKeep pc (fc.byte pc) (fc.depthAt pc)) i u).1 = k at hk ⊢
  have h1 := Jit.xgsKeepC_le' k
  have h2 := Jit.xgsKeepC_neg k
  rcases hk with h | h | ⟨h, hj⟩ | ⟨h, hb⟩
  · subst h; have := h2 (by omega); omega
  · subst h; have := h1 hd0; omega
  · subst h; have := hP.1 hj; have := h1 (by omega); omega
  · subst h; have := hP.2 hb; have := h1 (by omega); omega

theorem xgs_notshr (x : BitVec 32) : (~~~x) >>> (31#8) = if x.msb then 0#32 else 1#32 := by
  by_cases h : x.msb <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> bv_decide

theorem xgs_msb_ofInt (k : Int) (h1 : -2 ^ 31 ≤ k) (h2 : k < 2 ^ 31) :
    (BitVec.ofInt 32 k).msb = decide (k < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

theorem xgs_gt_flags (x y : BitVec 32) :
    (BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔
      y.toInt < x.toInt := by
  have : (BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔
      y.slt x = true := by bv_decide
  rw [this, BitVec.slt_eq_decide]; simp

theorem xgs_toInt_ofInt (k : Int) (h1 : -2 ^ 31 ≤ k) (h2 : k < 2 ^ 31) : (BitVec.ofInt 32 k).toInt = k := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

theorem xgs_ofInt_sub (x y : Int) : BitVec.ofInt 32 (x - y) = BitVec.ofInt 32 x - BitVec.ofInt 32 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem xgs_clamp (k : Int) (h1 : -1 ≤ k) (h2 : k < 2 ^ 31) :
    (if BitVec.ofBool (if 2 < k then 2#32 else BitVec.ofInt 32 k).msb = 1#1 then 0#32
      else if 2 < k then 2#32 else BitVec.ofInt 32 k) = BitVec.ofInt 32 (Jit.xgsKeepC k) := by
  by_cases hn : k < 0
  · have : k = -1 := by omega
    subst this; rw [Jit.xgsKeepC_neg _ (by decide)]; decide
  by_cases h : 2 < k
  · have hc : Jit.xgsKeepC k = 2 := by
      unfold Jit.xgsKeepC; simp only [Jit.NPOOL]; repeat' split
      all_goals omega
    rw [hc, if_pos h]; decide
  · have hc : Jit.xgsKeepC k = k := by
      unfold Jit.xgsKeepC; simp only [Jit.NPOOL]; repeat' split
      all_goals omega
    rw [hc, if_neg h, xgs_msb_ofInt k (by omega) h2, decide_eq_false hn, if_neg (by decide)]

variable [G : EngineGS]

/-- `virt` (written) of `xgW`. -/
theorem xgs_vw {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) ∗
      (∀ b : Bool, ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if b then (1 : BitVec (8 * 1)) else 0) -∗
        xgW e n sp { s with virt := b }) := by
  iintro H
  ihave ⟨-, HV, K⟩ := xgW_virt $$ H
  unfold xjVirt
  ihave ⟨%pk, %pa, %hv, H377, H380, H384, Hpk, H392, Hpa, H400, H404, H408⟩ := HV
  iframe H377
  iintro %b H377
  iapply K $$ %b %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa
  iexists pk, pa
  iframe H377 H380 H384 Hpk H392 Hpa H400 H404 H408
  ipureintro; exact hv


section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds flush_below_spec.Stmt] [SafeJIT.Holds virt_keep_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x41142f`: `head[pc] = len`, `virt_keep`, `flush_below`, then `xgs_snap`. -/
theorem xgs_mid {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41142f#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 pc)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc))
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 16384 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26)
    (ht : t = Jit.xgsSnap e.i (e.fi.fc.depthAt pc)
      (xgsMidF e pc { s with head := s.head.set pc (s.buf.length : Int) }))
    (hR : R = (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1,
      let U := (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).2
      { U with pcMap := (Jit.xgsClr U.pcMap (pc + 1)
          (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1 - 1)) })) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) -∗
      xgW e (n - 11) (sp - 88) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨hcw, hWW, -, -, -⟩ := Hro
  obtain ⟨hd0, hdM⟩ := xgs_dwalk _ hcw hWW hw hpc
  have hal1 : (sp - 88 - 8 : Addr).toNat % 16 = 8 := by bv_omega
  have h8c : 8 ≤ (sp - 88 : Addr).toNat := by bv_omega
  ihave ⟨%⟨htl, hb, hhv⟩, H368, Hhd, H16, Khd⟩ := xgs_hd $$ HW
  have hhl : pc < s.head.length := by rw [htl.2.2.2.2.1, e.hfc]; exact hpc
  generalize hG : f .GPR = G0 at *
  -- mov 0x10(%rbx),%esi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with H16 (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  -- mov 0x170(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 368#64) e.hdp]
  xstep Hc with H368 (v := e.hdp)
  all_goals try (xreg; rw [h3])
  all_goals try (rw [h3])
  all_goals try pside
  have a0 : (f .GPR)[0]! = e.hdp := by xreg
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; exact h2
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have a12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h12
  have a13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact h13
  have a14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h14
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at a0 a2 a3 a4 a5 a6 a12 a13 a14 a15
  -- mov %r14d,%ecx; mov %rbx,%rdi
  xstep Hc
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    xreg; unfold gpr32; rw [hG1, ← a14]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have c0 : (f .GPR)[0]! = e.hdp := by xreg; exact a0
  have c1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    xreg; unfold gpr32; rw [hG1, ← a14]; apply BitVec.eq_of_toNat_eq; simp
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; exact a2
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact a3
  have c4 : (f .GPR)[4]! = sp - 88 := by xreg; exact a4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact a5
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := by xreg; exact a6
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact a3
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact a12
  have c13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact a13
  have c14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact a14
  have c15 : (f .GPR)[15]! = e.fp := by xreg; exact a15
  clear hgpr
  generalize hG2 : f .GPR = G2 at c0 c1 c2 c3 c4 c5 c6 c7 c12 c13 c14 c15
  -- mov %esi,(%rax,%rdx,4)
  ihave ⟨Hx, Kx⟩ := xg_mset32 (k := pc) (by simp; exact hhl) $$ Hhd
  rw [ptsN_eq_bytes 4 (e.hdp + BitVec.ofNat 64 (4 * pc))]
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 s.buf.length))
  all_goals try (rw [c0, c2, xgs_shl2])
  all_goals try (simp only [gpr32, hG2, c6])
  all_goals try xgside4
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hhd := Kx $$ %(BitVec.ofNat 32 s.buf.length) Hx
  have hP : (s.head.set pc (s.buf.length : Int)).length = s.head.length := by simp
  ihave Hhd := xg_cv (P := mblock e.hdp (4 * s.head.length) (xjI32 ((s.head.map (BitVec.ofInt 32)).set pc
      (BitVec.ofNat 32 s.buf.length))))
    (Q := mblock e.hdp (4 * (s.head.set pc (s.buf.length : Int)).length)
      (xjI32 ((s.head.set pc (s.buf.length : Int)).map (BitVec.ofInt 32))))
    (by rw [hP, List.map_set, BitVec.ofInt_natCast]) $$ Hhd
  have hpos := htl.2.2.2.2.2.2.2.2.2
  ihave HW := Khd $$ %(s.head.set pc (s.buf.length : Int))
    %⟨hP, fun v hv => by
      rcases List.mem_or_eq_of_mem_set hv with h | h
      · exact hhv v h
      · subst h; omega,
     fun v hv => by
      rcases List.mem_or_eq_of_mem_set hv with h | h
      · exact hpos v h
      · subst h; omega⟩ H368 Hhd H16
  generalize hu : { s with head := s.head.set pc (s.buf.length : Int) } = u at ht
  have hub : u.buf = s.buf := by rw [← hu]
  have huf : u.fix = s.fix := by rw [← hu]
  -- movzbl %r13b,%edx; mov %ebp,%esi
  xstep Hc
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact c5
  xstep Hc
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact c1
  have b2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by
    xreg; rw [c13]
    have : e.fi.fc.byte pc < 256 := by unfold FnCode.byte; exact (e.fi.fc.code.getD pc 0).isLt
    apply BitVec.eq_of_toNat_eq; simp; omega
  have b3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have b4 : (f .GPR)[4]! = sp - 88 := by xreg; exact c4
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact c5
  have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; unfold gpr32; rw [d5]
    apply BitVec.eq_of_toNat_eq; simp
  have b7 : (f .GPR)[7]! = e.j := by xreg; exact c7
  have b12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact c12
  have b13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact c13
  have b14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact c14
  have b15 : (f .GPR)[15]! = e.fp := by xreg; exact c15
  clear hgpr
  generalize hG3 : f .GPR = G3 at b1 b2 b3 b4 b5 b6 b7 b12 b13 b14 b15
  -- call virt_keep
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41144d#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [b4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [b4]
  have hce : XGC e f &virt_keep#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [b7]⟩
  ihave HS := virt_keep_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f) (s := u)
    (pc := pc) (op := e.fi.fc.byte pc) (d := e.fi.fc.depthAt pc) hce (by omega)
    (by xreg; exact b6) (by xreg; exact b2) (by xreg; exact b1) hpc rfl rfl hd0
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hres⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; rw [b3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; rw [b5]
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 12 (by decide)]; xreg; exact b12
  have g13 : (f2 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by
    rw [hk2 13 (by decide)]; xreg; exact b13
  have g14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    rw [hk2 14 (by decide)]; xreg; exact b14
  have g15 : (f2 .GPR)[15]! = e.fp := by rw [hk2 15 (by decide)]; xreg; rw [b15]
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; bv_omega
  rw [show n - 12 + 1 = n - 11 by omega]
  clear hk2 hcfg hrip hce h4d
  subst hra1
  have hkb := xgs_k_bounds e.fi.fc hcw hd0 e.i u
  have hsnd : (Jit.jexec (Jit.virtKeep pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i u).2 = u := by
    rw [(Jit.xgs_virtKeep_eq pc _ _ e.i u).1]
  rw [hsnd]
  unfold xgsMidF at ht
  generalize hk : (Jit.jexec (Jit.virtKeep pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i u).1 = k at hres hkb ht
  have hdM' := e.hms.2
  replace hres : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 k := hres
  generalize hG4 : f2 .GPR = G4 at g3 g5 g12 g13 g14 g15 h42 hres
  -- mov %r14d,%esi; mov %rbx,%rdi; mov %eax,%edx; not %edx; shr $0x1f,%edx
  xstep Hc
  xstep Hc
  have e0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact hres
  have e3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have e4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact h42
  have e5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact g5
  have e6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    xreg; unfold gpr32; rw [hG4, ← g14]; apply BitVec.eq_of_toNat_eq; simp
  have e7 : (f2 .GPR)[7]! = e.j := by xreg; exact g3
  have e12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact g12
  have e13 : (f2 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact g13
  have e14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact g14
  have e15 : (f2 .GPR)[15]! = e.fp := by xreg; exact g15
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at e0 e3 e4 e5 e6 e7 e12 e13 e14 e15
  xstep Hc
  have ea : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by
    xreg; unfold gpr32; rw [hG5, e0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have eb : (f2 .GPR)[2]!.setWidth 32 = ~~~BitVec.ofInt 32 k := by
    xreg; unfold gpr32; rw [ea]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have ec : (f2 .GPR)[2]!.setWidth 8 = if 0 ≤ k then 1#8 else 0#8 := by
    xreg; unfold gpr32; rw [eb, xgs_notshr, xgs_msb_ofInt k (by omega) (by omega)]
    by_cases h : 0 ≤ k
    · rw [if_pos h, decide_eq_false (by omega)]; decide
    · rw [if_neg h, decide_eq_true (by omega)]; decide
  have f0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact e0
  have f3 : (f2 .GPR)[3]! = e.j := by xreg; exact e3
  have f4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact e4
  have f5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact e5
  have f6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact e6
  have f7 : (f2 .GPR)[7]! = e.j := by xreg; exact e7
  have f12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact e12
  have f13 : (f2 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact e13
  have f14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact e14
  have f15 : (f2 .GPR)[15]! = e.fp := by xreg; exact e15
  clear hgpr
  generalize hG6 : f2 .GPR = G6 at ec f0 f3 f4 f5 f6 f7 f12 f13 f14 f15
  -- mov %dl,0x179(%rbx)
  ihave ⟨H377, Kv⟩ := xgs_vw $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 377#64)]
  xstep Hc with H377 writes (bytesOf 1 (BitVec.setWidth 8 G6[2]!))
  all_goals try (rw [f3])
  all_goals try xgside4
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)
  ihave H377 := ptsN_of_bytes $$ H377
  ihave H377 := xg_cv (Q := ptsN (e.j + 377#64) (.own 1) rwPerm 1
      (if decide (0 ≤ k) then (1 : BitVec (8 * 1)) else 0))
    (by rw [ec]; by_cases h : 0 ≤ k <;> simp [h]) $$ H377
  ihave HW := Kv $$ %(decide (0 ≤ k)) H377
  have hg1 : f2 .GPR = G6 := by first | rw [hgpr] | rw [hgpr, hG6]
  clear hgpr
  -- mov $2,%edx; cmp %edx,%eax; cmovg %edx,%eax
  xstep Hc
  have q0 : gpr32 f2 0 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact f0
  have q2 : gpr32 f2 2 = 2#32 := by unfold gpr32; xreg; rfl
  have q6 : gpr32 f2 6 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by unfold gpr32; xreg; exact f6
  xstep Hc
  have r0 : gpr32 f2 0 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact f0
  have r2 : gpr32 f2 2 = 2#32 := by unfold gpr32; xreg; rfl
  xstep Hc
  have hkI := xgs_toInt_ofInt k (by omega) (by omega)
  have h2I : (2#32 : BitVec 32).toInt = 2 := by decide
  have t0 : gpr32 f2 0 = if 2 < k then 2#32 else BitVec.ofInt 32 k := by
    unfold gpr32; xreg; rw [q0, q2, r0, r2]
    by_cases h : 2 < k
    · rw [if_pos ((xgs_gt_flags _ _).2 (by omega)), if_pos h]; rfl
    · rw [if_neg (mt (xgs_gt_flags _ _).1 (by omega)), if_neg h]
      apply BitVec.eq_of_toNat_eq; simp
  -- xor %edx,%edx; test %eax,%eax; cmovs %edx,%eax
  xstep Hc
  have t0' : gpr32 f2 0 = if 2 < k then 2#32 else BitVec.ofInt 32 k :=  by
    unfold gpr32; xreg; rw [q0, q2, r0, r2]
    by_cases h : 2 < k
    · rw [if_pos ((xgs_gt_flags _ _).2 (by omega)), if_pos h]; rfl
    · rw [if_neg (mt (xgs_gt_flags _ _).1 (by omega)), if_neg h]
      apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have t2 : gpr32 f2 2 = 0#32 := by unfold gpr32; xreg; rfl
  have t0'' : gpr32 f2 0 = if 2 < k then 2#32 else BitVec.ofInt 32 k :=  by
    unfold gpr32; xreg; rw [q0, q2, r0, r2]
    by_cases h : 2 < k
    · rw [if_pos ((xgs_gt_flags _ _).2 (by omega)), if_pos h]; rfl
    · rw [if_neg (mt (xgs_gt_flags _ _).1 (by omega)), if_neg h]
      apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have w0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 (Jit.xgsKeepC k) := by
    xreg; simp only [t2, t0', t0'']; rw [← xgs_clamp k (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  have w3 : (f2 .GPR)[3]! = e.j := by xreg; exact f3
  have w4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact f4
  have w5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact f5
  have w6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact f6
  have w7 : (f2 .GPR)[7]! = e.j := by xreg; exact f7
  have w12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact f12
  have w14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact f14
  have w15 : (f2 .GPR)[15]! = e.fp := by xreg; exact f15
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at w0 w3 w4 w5 w6 w7 w12 w14 w15
  -- sub %eax,%esi
  xstep Hc
  have hkd := hkb.2.2
  have hk0 := Jit.xgsKeepC_nonneg k
  have j6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc - Jit.xgsKeepC k) := by
    xreg; unfold gpr32; rw [hG7, w6, w0, xgs_ofInt_sub]; apply BitVec.eq_of_toNat_eq; simp
  have j3 : (f2 .GPR)[3]! = e.j := by xreg; exact w3
  have j4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact w4
  have j5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact w5
  have j7 : (f2 .GPR)[7]! = e.j := by xreg; exact w7
  have j12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact w12
  have j14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact w14
  have j15 : (f2 .GPR)[15]! = e.fp := by xreg; exact w15
  clear hgpr
  generalize hG8 : f2 .GPR = G8 at j3 j4 j5 j6 j7 j12 j14 j15
  -- call flush_below
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, P1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x411478#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra2)
  all_goals try (rw [j4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 88 - 8 := by xreg; rw [j4]
  have hce : XGC e f2 &flush_below#64 := ⟨hcfg, hrip, by rw [h4d]; exact hal1, by xreg; rw [j7]⟩
  ihave HS := flush_below_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f2)
    (s := { u with virt := decide (0 ≤ k) })
    (d := e.fi.fc.depthAt pc - Jit.xgsKeepC k) hce (by omega) (by xreg; exact j6) (by omega) (by omega)
    (by show ({ u with virt := decide (0 ≤ k) } : Jit.JS).buf.length + 256 < 2 ^ 29; rw [hub]; omega)
  iapply (xgspec_call (ra := ra2) h4d h8c) $$ HS HP HW P1
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have m3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; rw [j3]
  have m5 : (f3 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk3 5 (by decide)]; xreg; rw [j5]
  have m12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk3 12 (by decide)]; xreg; exact j12
  have m14 : (f3 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    rw [hk3 14 (by decide)]; xreg; exact j14
  have m15 : (f3 .GPR)[15]! = e.fp := by rw [hk3 15 (by decide)]; xreg; rw [j15]
  replace h43 : (f3 .GPR)[4]! = sp - 88 := by rw [h43, BitVec.sub_add_cancel]
  rw [show n - 12 + 1 = n - 11 by omega]
  subst hra2
  have hbl : (Jit.jexec (Jit.flushBelow (e.fi.fc.depthAt pc - Jit.xgsKeepC k)) e.i
      { u with virt := decide (0 ≤ k) }).2.buf.length ≤ s.buf.length + 128 := by
    have := (Jit.xg_flushBelow (e.fi.fc.depthAt pc - Jit.xgsKeepC k)).le e.i { u with virt := decide (0 ≤ k) }
    rw [← hub]; exact this
  have hfx : (Jit.jexec (Jit.flushBelow (e.fi.fc.depthAt pc - Jit.xgsKeepC k)) e.i
      { u with virt := decide (0 ≤ k) }).2.fix = s.fix := by
    rw [Jit.xgs_flushBelow_fix]; exact huf
  iapply (xgs_snap (F := (Jit.jexec (Jit.flushBelow (e.fi.fc.depthAt pc - Jit.xgsKeepC k)) e.i
      { u with virt := decide (0 ≤ k) }).2) hn hcfg3 hrip3 h43 hsp hs8 hal hpm m3 m5 m15 m14 m12 hw hpc
    (by omega) (by rw [hfx]; exact hF) ht hR) $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
