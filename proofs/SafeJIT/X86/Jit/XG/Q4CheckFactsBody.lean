import SafeJIT.X86.Jit.XG.Q4CheckFactsBool
import SafeJIT.X86.Jit.XG.Q4CheckFactsJoin

/-! `check_facts` (`src/x86_64/jit.c`): the body of the loop over the locals, from the head
`0x40e6c0` to the latch `0x40e794`: the fact's type, the skip, `LOAD T1 R_SLOTS (localOff l)`,
the dispatch to the boolean or tag check, the join. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]
variable [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds tag_of_spec.Stmt]
variable [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds li_spec.Stmt]
variable [SafeJIT.Holds load_local_spec.Stmt]

theorem xcf_fact (fv : BitVec 64) (l : Nat) (hl : l < 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (fv >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (4 * l)) &&& 63#8))
      &&& 15#32) = BitVec.ofNat 64 (Jit.factOf fv l) := by
  unfold Jit.factOf
  generalize hk : 4 * l = k
  have hk64 : k < 64 := by omega
  have h8 : BitVec.setWidth 8 (BitVec.ofNat 64 k) &&& 63#8 = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and]
    have := Nat.and_two_pow_sub_one_eq_mod (k % 256) 6
    simp at this
    omega
  rw [h8, BitVec.ushiftRight_eq', BitVec.ofNat_toNat]
  rw [show (BitVec.ofNat 8 k).toNat = k by simp; omega]
  generalize fv >>> k = x
  bv_decide

theorem xcf_fact_lt (fv : BitVec 64) (l : Nat) : Jit.factOf fv l < 16 := by
  unfold Jit.factOf
  rw [BitVec.toNat_and]
  have := Nat.and_le_right (n := (fv >>> (4 * l)).toNat) (m := (15#64).toNat)
  simp at this ⊢
  omega

theorem vsb_loadLocal_len (rd l : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.loadLocal rd l) i s).2.buf.length ≤ s.buf.length + 10 := by
  unfold Jit.loadLocal
  split
  · exact xg_emit_len ..
  · exact xg_emit_len ..

set_option maxHeartbeats 64000000 in
/-- From `0x40e6e0` (`1 ≤ t ≤ 4`): `load_local(j, T1, l)`, the dispatch on `t = AT_BOOL`, the
check, the join. -/
theorem xcf_disp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hn : 48 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e6e0#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl16 : l < 16) (hlo : l < e.fi.fc.nlocals)
    (hl : s.buf.length + 1400 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfH e sp fv l 0x40e794#64)
        (let S := xcfC e.i t (xcfLd e.i l s); { S with ltype := S.ltype.set l t }) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  -- mov %r14d,%edx
  xstep Hc
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 l := by
    xreg; simp only [gpr32, hG, h13]; apply BitVec.eq_of_toNat_eq; simp; omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have c12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have c13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov $0xa,%esi; mov %rbx,%rdi; call load_local
  xstep Hc
  xstep Hc
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e6f0#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [c4] | (xreg; rw [c4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [c4]
  have hce : XGC e f &load_local#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact c3⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact c5
  have f12 : (f .GPR)[12]! = fv := by xreg; exact c12
  have f13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact c13
  ihave HS := load_local_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (rd := 10)
    (l := l) hce (by omega) (by xreg; rfl) (by xreg; rw [c2]; apply BitVec.eq_of_toNat_eq; first | (simp; done) | (simp; omega))
    (by decide) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have w3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have w5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; exact f5
  have w12 : (f2 .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; exact f12
  have w13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; exact f13
  have w4 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f13 c2 c3 c4 c5 c12 c13 h42
  subst hra1
  rw [show n - 10 + 1 = n - 9 by omega]
  have hl1 : (Jit.jexec (Jit.loadLocal 10 l) e.i s).2.buf.length + 1300 < 2 ^ 29 := by
    have := vsb_loadLocal_len 10 l e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.loadLocal 10 l) e.i s).2 = s1 at *
  generalize hG4 : f2 .GPR = G4 at *
  -- cmp $3,%ebp; je 0x40e800
  have hx : gpr32 f2 5 = BitVec.ofNat 32 t := by
    simp only [gpr32, hG4, w5]; apply BitVec.eq_of_toNat_eq; first | simp | (simp; omega)
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  rw [show xcfLd e.i l s = s1 from hs1]
  by_cases h3t : t = 3
  · subst h3t
    simp at hrip
    rw [show xcfC e.i 3 s1 = xcfB e.i s1 by simp [xcfC]]
    iapply (xcf_bool (s := s1) (t := 3) (fv := fv) (l := l) (sp := sp) hn hcfg hrip (by rw [hgpr]; exact w4) hal hs8 (by rw [hgpr]; exact w3)
      (by rw [hgpr]; exact w12) (by rw [hgpr]; exact w13) (by rw [hgpr]; exact w5) (by omega)) $$ Hc HP HW Sc
    iintro %f' %hP HW Sc
    iapply (xcf_join (s := xcfB e.i s1) hP (by omega) hlo) $$ Hc HW Sc K
  · split at hrip
    · exfalso; apply h3t
      have : BitVec.ofNat 32 t = 3#32 := by
        rename_i h; revert h; generalize BitVec.ofNat 32 t = x; bv_decide
      have := congrArg BitVec.toNat this; simp at this; omega
    iapply (xcf_tag (s := s1) (t := t) (fv := fv) (l := l) (sp := sp) (by omega) (by omega) hcfg hrip (by rw [hgpr]; exact w4) hal hs8
      (by rw [hgpr]; exact w3) (by rw [hgpr]; exact w12) (by rw [hgpr]; exact w13) (by rw [hgpr]; exact w5)
      (by omega)) $$ Hc HP HW Sc
    iintro %f' %hP HW Sc
    iapply (xcf_join (s := xcfC e.i t s1) hP ht4 hlo) $$ Hc HW Sc K

set_option maxHeartbeats 64000000 in
theorem xcf_body {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l : Nat}
    (hn : 48 ≤ n) (hH : xcfH e sp fv l 0x40e6c0#64 f) (hl16 : l < 16) (hlo : l < e.fi.fc.nlocals)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (hl : s.buf.length + 1400 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfH e sp fv l 0x40e794#64)
        (Jit.jexec (if Jit.factOf fv l = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < Jit.factOf fv l then pure ()
          else Jit.checkOne l (Jit.factOf fv l)) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  obtain ⟨hcfg, hrip, h4, h3, h12, h13, h6⟩ := hH
  generalize hG : f .GPR = G0 at *
  -- lea 0x0(,%r14,4),%ecx
  xstep Hc
  have c1 : (f .GPR)[1]! = BitVec.ofNat 64 (4 * l) := by
    xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp; omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have c6 : (f .GPR)[6]! = e.fp := by xreg; exact h6
  have c12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have c13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov %r12,%rbp
  xstep Hc
  have k5 : (f .GPR)[5]! = fv := by xreg; exact c12
  have k1 : (f .GPR)[1]! = BitVec.ofNat 64 (4 * l) := by xreg; exact c1
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have k4 : (f .GPR)[4]! = sp - 72 := by xreg; exact c4
  have k6 : (f .GPR)[6]! = e.fp := by xreg; exact c6
  have k12 : (f .GPR)[12]! = fv := by xreg; exact c12
  have k13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact c13
  clear hgpr c1 c3 c4 c6 c12 c13
  generalize hG2 : f .GPR = G2 at *
  -- shr %cl,%rbp
  xstep Hc
  have d5 : (f .GPR)[5]! = fv >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (4 * l)) &&& 63#8) := by
    xreg; rw [k5, k1]
  have d3 : (f .GPR)[3]! = e.j := by xreg; exact k3
  have d4 : (f .GPR)[4]! = sp - 72 := by xreg; exact k4
  have d6 : (f .GPR)[6]! = e.fp := by xreg; exact k6
  have d12 : (f .GPR)[12]! = fv := by xreg; exact k12
  have d13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact k13
  clear hgpr k1 k3 k4 k5 k6 k12 k13 hpost4
  generalize hG4 : f .GPR = G4 at *
  -- and $0xf,%ebp
  have hz : gpr32 f 5 &&& 15#32 = BitVec.ofNat 32 (Jit.factOf fv l) := by
    have h := xcf_fact fv l hl16
    have := xcf_fact_lt fv l
    simp only [gpr32, hG4, d5]
    generalize BitVec.setWidth 32 _ &&& 15#32 = X at h ⊢
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp at this ⊢; omega
  have htl := xcf_fact_lt fv l
  xstep Hc
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 (Jit.factOf fv l) := by
    xreg; rw [hz]; apply BitVec.eq_of_toNat_eq; simp; omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact d3
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact d4
  have c6 : (f .GPR)[6]! = e.fp := by xreg; exact d6
  have c12 : (f .GPR)[12]! = fv := by xreg; exact d12
  have c13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact d13
  rw [hz] at hzf
  clear hgpr d3 d4 d5 d6 d12 d13 hz
  generalize hG5 : f .GPR = G5 at *
  generalize ht : Jit.factOf fv l = t at *
  -- je 0x40e794
  xstep Hc
  by_cases ht0 : t = 0
  · subst ht0
    simp at hrip
    rw [show (Jit.jexec (if (0 : Nat) = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < 0 then Pure.pure ()
      else Jit.checkOne l 0) e.i s).snd = s from rfl]
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact c4, by rw [hgpr]; exact c3, by rw [hgpr]; exact c12,
      by rw [hgpr]; exact c13, by rw [hgpr]; exact c6⟩ HW Sc
  have hne : BitVec.ofNat 32 t ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  split at hrip
  · exfalso; apply hne; rename_i h; revert h; generalize BitVec.ofNat 32 t = x; bv_decide
  clear hzf hsf hpf hcf hof
  -- cmp $0x4,%ebp; jg 0x40e794
  have hx : gpr32 f 5 = BitVec.ofNat 32 t := by
    simp only [gpr32, hgpr, c5]; apply BitVec.eq_of_toNat_eq; first | simp | (simp; omega)
  xstep Hc
  rw [hx] at hzf hsf hof
  xstep Hc
  have h16 : BitVec.ofNat 32 t < 16#32 := by
    rw [BitVec.lt_def]; simp; omega
  split at hrip
  · rename_i h
    have h4t : 4 < t := by
      have : 4#32 < BitVec.ofNat 32 t := by
        revert h h16; generalize BitVec.ofNat 32 t = x; bv_decide
      rw [BitVec.lt_def] at this; simp at this; omega
    rw [if_pos (show t = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < t by simp only [Jit.AT_ARRAY]; omega)]
    rw [show (Jit.jexec (Pure.pure () : Jit.JM Unit) e.i s).snd = s from rfl]
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact c4, by rw [hgpr]; exact c3, by rw [hgpr]; exact c12,
      by rw [hgpr]; exact c13, by rw [hgpr]; exact c6⟩ HW Sc
  · rename_i h
    have h4t : t ≤ 4 := by
      have : BitVec.ofNat 32 t ≤ 4#32 := by
        revert h h16; generalize BitVec.ofNat 32 t = x; bv_decide
      rw [BitVec.le_def] at this; simp at this; omega
    rw [if_neg (show ¬(t = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < t) by simp only [Jit.AT_UNKNOWN, Jit.AT_ARRAY]; omega),
      xcf_checkOne]
    iapply (xcf_disp (t := t) (fv := fv) (l := l) (sp := sp) (by omega) h4t hn hcfg hrip
      (by rw [hgpr]; exact c4) hal hs8 (by rw [hgpr]; exact c3) (by rw [hgpr]; exact c12)
      (by rw [hgpr]; exact c13) (by rw [hgpr]; exact c5) hl16 hlo (by omega))
      $$ Hc HP HW Sc K
