import SafeJIT.X86.Jit.XG.GenInsnCases

/-! `gen_insn`: the binary operations fused with a following conditional jump (`0x41131e`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgins_ob0 (b : Bool) : BitVec.ofBool b = 0#1 ↔ b = false := by cases b <;> decide
theorem xgins_subz {w : Nat} (x k : BitVec w) : (x - k == (0 : BitVec w)) = true ↔ x = k := by
  rw [beq_iff_eq]; constructor
  · intro h; have := congrArg (· + k) h; simp only [BitVec.sub_add_cancel] at this; rw [this]; simp
  · intro h; subst h; simp
theorem xgins_ja (x k : BitVec 32) :
    (BitVec.ofBool (x.usubOverflow k) = 0#1 ∧ BitVec.ofBool (x - k == 0) = 0#1) ↔ k.toNat < x.toNat := by
  have h1 : (BitVec.ofBool (x.usubOverflow k) = 0#1) ↔ ¬ x.toNat < k.toNat := by
    rw [xgins_ob0]; simp [BitVec.usubOverflow]
  have h2 : (BitVec.ofBool (x - k == 0) = 0#1) ↔ x.toNat ≠ k.toNat := by
    rw [xgins_ob0, Bool.eq_false_iff, ne_eq, xgins_subz, BitVec.toNat_eq]
  rw [h1, h2]; omega

variable [G : EngineGS]

/-- `pc_map` (and the pointer to it) out of `xgW`. -/
theorem xgW_pcMap {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
        mblock e.pmp (4 * s.pcMap.length) (xjI32 (P.map (BitVec.ofInt 32))) -∗
        xgW e n sp { s with pcMap := P }) := by
  unfold xgW xgR xjSt xjPcMap
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, ⟨Hp, Hm⟩, Hfx, Hde, Hg, HT, Hf⟩, Hfn, HL, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact ht
  iframe Hp Hm
  iintro %P %hP Hp Hm
  rw [hP]
  iframe Hs Hos Hb Hp Hm Hfx Hde Hg HT Hf Hfn HL Hfb HV
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact hfx
  ipureintro; refine ⟨t1, t2, t3, ?_, t5, t6⟩; show P.length = _; rw [hP]; exact t4

theorem xgins_ob_addr {k : Nat} (hk : k < 45) :
    BitVec.ofNat 64 k <<< 2#2 + 4296864#64 = BitVec.ofNat 64 (0x4190a0 + 4 * k) := by
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have : 2 ^ (2 % 2 ^ 2) = 4 := rfl
  rw [this]; omega

set_option maxHeartbeats 32000000 in
/-- The fused case (`0x41131e`): `gen_binop(j, pc, op, d, nop, t)`, `pc_map[next] = -1`, and
the size of the conditional jump in `eax`. -/
theorem xgins_fused {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op next nop : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41131e#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h9 : (f .GPR)[9]! = e.fi.codeP) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 next)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 next) (h14 : (f .GPR)[14]! = BitVec.ofNat 64 nop)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op + 1))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (h7 : (f .GPR)[7]! = e.j)
    (hnext : next = pc + opSize op) (hnop : nop = 34 ∨ nop = 35) (hlen : next + 2 < e.fi.fc.len)
    (hlen' : e.fi.fc.len ≤ 65535)
    (ht : R = (opSize nop,
      let s' := (Jit.jexec (Jit.genBinop pc op d (some (nop, e.fi.fc.u16 (next + 1)))) e.i s).2
      { s' with pcMap := s'.pcMap.set next (-1) }))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_binop#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc → (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op →
      (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d → (f1 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 nop →
      (f1 .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.u16 (next + 1)) →
      ⊢ XGSpec e Φ E (n - 8) f1 s (Jit.genBinop pc op d (some (nop, e.fi.fc.u16 (next + 1)))) noRes) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ht
  unfold xginsFr
  iintro #Hc #HP HW ⟨Hs, P3, P5, P12, P13, P14, Hr, Hk⟩
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_u16 (i := next + 1) (by omega) $$ Hfn
  have hu : e.fi.fc.u16 (next + 1) < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (e.fi.fc.code.getD (next + 1) 0).isLt; have := (e.fi.fc.code.getD (next + 1 + 1) 0).isLt; omega
  ihave ⟨⟨%w0, S0⟩, Hs1⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [show sp - 56 + 8 = sp - 48 by bv_omega]
  generalize hG : f .GPR = G0 at *
  -- movzwl 0x1(%r9,%r13),%r9d
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (next + 1)))
  all_goals try (rw [h9, h13, show e.fi.codeP + BitVec.ofNat 64 next + 1#64 =
    e.fi.codeP + BitVec.ofNat 64 (next + 1) by rw [BitVec.ofNat_add, BitVec.add_assoc]])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  have e14 : gpr32 f 14 = BitVec.ofNat 32 nop := by unfold gpr32; xreg; rw [h14]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e14] at hgpr
  have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h3
  xstep Hc
  rw [e3] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 48) w1]
  have h48 : sp - 56 + 8#64 = sp - 48 := by bv_omega
  xstep Hc with S1 writes (bytesOf 8 e.j)
  all_goals try (rw [h4, h48])
  all_goals try (rw [h7])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h4
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by xreg; exact xgins_w32 _
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op := by xreg; exact h2
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d := by xreg; exact xgins_w32 _
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 nop := by xreg; exact xgins_w32 _
  have a9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.u16 (next + 1)) := by
    xreg; exact (by apply BitVec.eq_of_toNat_eq; simp; omega)
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call gen_binop
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%w2, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) w2]
  have he : sp - 56 - 8 = sp - 64 := by bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = f .RIP + 5 := ⟨_, rfl⟩
  rw [hrip] at hra1
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [a4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [a4]
  have HS := hS f hcfg hrip (by rw [h4d, he]) (by xreg; exact a7) (by xreg; exact a6) (by xreg; exact a2)
    (by xreg; exact a1) (by xreg; exact a8) (by xreg; exact a9)
  ihave HS := HS
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  rw [show n - 8 + 1 = n - 7 by omega]
  have b4 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; bv_omega
  have bk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hk2 i hi, hgpr]
    have : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm this)]; exact ak i hi
  clear hgpr ak
  generalize hm : Jit.jexec (Jit.genBinop pc op d (some (nop, e.fi.fc.u16 (next + 1)))) e.i s = M at *
  obtain ⟨u, s2⟩ := M
  simp only
  generalize hG2 : f2 .GPR = G2 at *
  have hrip3 : f2 .RIP = 0x411335#64 := by rw [hrip2, hra1]; rfl
  clear hrip2 hrip hra1
  have hmx : G2[4]! + 8#64 = sp - 48 := by rw [b4]; bv_omega
  -- mov 0x8(%rsp),%rdi
  xstep Hc with S1 (v := e.j)
  all_goals try (rw [hmx])
  all_goals try mside
  have c7 : (f2 .GPR)[7]! = e.j := by xreg
  ihave ⟨%htl, Pp, Pm, Hcl⟩ := xgW_pcMap $$ HW
  rw [ptsN_eq_bytes 8 (e.j + 24#64) e.pmp]
  -- mov 0x18(%rdi),%rax
  xstep Hc with Pp (v := e.pmp)
  all_goals try (rw [c7])
  all_goals try mside
  have htl4 : s2.pcMap.length = e.fi.fc.len := by rw [htl.2.2.2.1, e.hfc]
  have g13 : G2[13]! = BitVec.ofNat 64 next := (bk 13 (by simp [calleeSaved])).trans h13
  have c0 : (f2 .GPR)[0]! = e.pmp := by xreg
  have c13 : (f2 .GPR)[13]! = BitVec.ofNat 64 next := by xreg; exact g13
  ihave ⟨Pq, Mq⟩ := xg_mset32 (p := e.pmp) (k := next) (by simp; omega) $$ Pm
  rw [ptsN_eq_bytes 4 (e.pmp + BitVec.ofNat 64 (4 * next)) _]
  have hadr : (f2 .GPR)[0]! + (f2 .GPR)[13]! <<< 2#2 = e.pmp + BitVec.ofNat 64 (4 * next) := by
    rw [c0, c13, BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    have : 2 ^ (2 % 2 ^ 2) = 4 := rfl
    rw [this]; omega
  have d14 : (f2 .GPR)[14]! = BitVec.ofNat 64 nop := by
    xreg; exact (bk 14 (by simp [calleeSaved])).trans h14
  have d12 : (f2 .GPR)[12]! = BitVec.ofNat 64 next := by
    xreg; exact (bk 12 (by simp [calleeSaved])).trans h12
  have d3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; rw [bk 3 (by simp [calleeSaved])]; exact h3
  have d5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op + 1) := by
    xreg; rw [bk 5 (by simp [calleeSaved])]; exact h5
  have d15 : (f2 .GPR)[15]! = Gr[15]! := by
    xreg; rw [bk 15 (by simp [calleeSaved])]; exact h15
  have d4 : (f2 .GPR)[4]! = sp - 56 := by xreg; exact b4
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Pq
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0_rex (x := 0x42#8) (b := 0x04#8) (s := 0xa8#8) (i := 4294967295#32))
    all_goals try (rw [hadr])
    all_goals try xgside4
  iintro !> Pq %f3 %hpost
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have hnop45 : nop < 45 := by omega
  ihave #Hob := (gP_ctx.trans (xgins_ob (pm := e.pm) hnop45)) $$ HP
  have c14 : (f3 .GPR)[14]! = BitVec.ofNat 64 nop := by rw [hgpr]; exact d14
  have c12 : (f3 .GPR)[12]! = BitVec.ofNat 64 next := by rw [hgpr]; exact d12
  have c3 : (f3 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc := by rw [hgpr]; exact d3
  have c5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op + 1) := by rw [hgpr]; exact d5
  have c15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact d15
  have c4 : (f3 .GPR)[4]! = sp - 56 := by rw [hgpr]; exact d4
  clear hgpr
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hob (v := BitVec.ofNat 32 (opArgBytes nop))
  all_goals try (rw [c14, xgins_ob_addr hnop45])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  have hob : opArgBytes nop ≤ 2 := by unfold opArgBytes; (repeat' split) <;> omega
  have hob2 : opArgBytes op ≤ 2 := by unfold opArgBytes; (repeat' split) <;> omega
  have hpcn : next = pc + 1 + opArgBytes op := by rw [hnext, opSize]; omega
  xstep Hc
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 (next + opArgBytes nop + 1) := by
    unfold gpr32; xreg; rw [c12]; apply BitVec.eq_of_toNat_eq; simp; omega
  have e3 : gpr32 f3 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact c3
  xstep Hc
  rw [e0, e3] at hgpr
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 (next + opArgBytes nop + 1 - pc) := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have e5 : gpr32 f3 5 = BitVec.ofNat 32 (opArgBytes op + 1) := by unfold gpr32; xreg; exact c5
  xstep Hc
  rw [e0, e5] at hgpr
  xstep Hc
  have h0 : (f3 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (opSize nop) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, opSize]; omega
  have hmap : (s2.pcMap.map (BitVec.ofInt 32)).set next 4294967295#32 =
      (s2.pcMap.set next (-1)).map (BitVec.ofInt 32) := by
    rw [List.map_set, show (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (-1) by decide]
  rw [hmap]
  ihave HW := Hcl $$ %(s2.pcMap.set next (-1)) %(by simp) Pp Mq
  ihave S1 := ptsN_of_bytes $$ S1
  iapply (xgins_epi (n := n) (r := opSize nop) (by omega) hcfg hrip (by xreg; exact c4) hsp hs8
    h0 (by xreg; exact c15) hpm) $$ Hc HW
  unfold xginsFr
  iframe P3 P5 P12 P13 P14 Hr Hk
  iapply slots_succ.2
  isplitl [S0]
  · iexists _; iexact S0
  rw [show sp - 56 + 8 = sp - 48 by bv_omega]
  iapply slots_succ.2
  isplitl [S1]
  · iexists _; iexact S1
  iapply slots_zero

end SafeJIT.X86.Sep
