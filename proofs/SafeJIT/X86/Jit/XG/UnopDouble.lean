import SafeJIT.X86.Jit.XG.UnopDblNeg
import SafeJIT.X86.Jit.XG.UnopDblInc
import SafeJIT.X86.Jit.XG.UnopDblSlow

/-! `gen_unop_double` (`src/x86_64/jit.c`): proof of `gen_unop_double_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xud_put32 (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.put32 (BitVec.ofInt 32 0xFFF9)) i s = ((), { s with buf := s.buf ++ xudlBs 0 }) := by
  simp only [Jit.put32, Jit.jexec_bind, Jit.jexec_put8, List.append_assoc]
  rfl

theorem xud_jx_num (op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) (h : op = 30)
    (ht : s.stype.getD (d - 1).toNat 0 = 1 ∨ s.stype.getD (d - 1).toNat 0 = 2) :
    Jit.jexec (Jit.genUnopDouble op d) i s = ((), s) := by
  subst h
  simp only [Jit.genUnopDouble, Jit.stypeAt, Jit.Op.TONUM, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure,
    if_true, Jit.AT_INT, Jit.AT_DOUBLE]
  rw [if_pos ht]; rfl

theorem xud_jx_slow (op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) (h : op = 30)
    (ht : ¬(s.stype.getD (d - 1).toNat 0 = 1 ∨ s.stype.getD (d - 1).toNat 0 = 2)) :
    Jit.jexec (Jit.genUnopDouble op d) i s =
      ((), (Jit.jexec (Jit.deoptIf (some 7)) i (xudSlowS i (d - 1) s)).2) := by
  subst h
  simp only [Jit.genUnopDouble, Jit.stypeAt, Jit.Op.TONUM, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure,
    if_true, Jit.AT_INT, Jit.AT_DOUBLE]
  rw [if_neg ht]
  simp only [Jit.ALUI, Jit.ALU_CMP, Jit.T0, Jit.TAG_INT, Jit.CC_A, Jit.RAX]
  try delta Jit.TAG_INT
  rw [if_neg (show ¬(-128 ≤ (65529 : Int) ∧ (65529 : Int) < 128) by decide)]
  simp only [Jit.jexec_bind, xud_put32, xudSlowS, Jit.RAX]
  rfl

theorem xud_jx_neg (op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) (h : op = 27) :
    Jit.jexec (Jit.genUnopDouble op d) i s =
      ((), (Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_DOUBLE) i
        (Jit.jexec (Jit.canonNan Jit.RAX) i
          (xudNegS i (Jit.jexec (Jit.loadDouble 0 (d - 1)) i s).2)).2).2) := by
  subst h
  simp only [Jit.genUnopDouble, Jit.Op.TONUM, Sep.Op.NEG, Jit.jexec_bind, Jit.MOVQ_RX, Jit.BTC, Jit.RAX,
    Jit.XMM0, xudNegS]
  rfl

theorem xud_jx_inc (op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) (h1 : op ≠ 30) (h2 : op ≠ 27) :
    Jit.jexec (Jit.genUnopDouble op d) i s =
      ((), (Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_DOUBLE) i
        (Jit.jexec (Jit.canonNan Jit.RAX) i
          (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) i
            (Jit.jexec (Jit.emit 0xf2 0 (if op = 0x1f then 0xf58 else 0xf5c) 0 false 1 0) i
              (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) i
                (Jit.jexec (Jit.LI 11 1) i
                  (Jit.jexec (Jit.loadDouble 0 (d - 1)) i s).2).2).2).2).2).2).2) := by
  simp only [Jit.genUnopDouble, Jit.Op.TONUM, Sep.Op.NEG, Jit.Op.INC, h1, h2, if_false, Jit.jexec_bind,
    Jit.MOVQ_RX, Jit.RAX, Jit.XMM0, Jit.XMM1, Jit.T0, Jit.CVTSI2SD32, Jit.ADDSD, Jit.SUBSD]
  by_cases h3 : op = 31
  · simp only [h3, if_true]; rfl
  · simp only [h3, if_false, show ¬ op = 0x1f from h3]; rfl

theorem xud_ja1 (G : Vector (BitVec 64) 16) (t : Nat) :
    BitVec.setWidth 8 (G.set! 0 (BitVec.setWidth 64 (BitVec.ofNat 32 t - 1#32)))[Functions.RAX]! =
      BitVec.ofNat 8 t - 1#8 := by
  simp [Functions.RAX]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem xud_ja2 : ∀ t : Nat, t < 256 →
    ((BitVec.ofBool ((BitVec.ofNat 8 t - 1#8).usubOverflow 1#8) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 8 t - 1#8 - 1#8 == 0) = 0#1) ↔ ¬(t = 1 ∨ t = 2)) := by
  decide +kernel

theorem xud_b30 (x : Nat) (hx : x < 256) :
    BitVec.ofBool (BitVec.ofNat 32 x - 30#32 == 0) = 1#1 ↔ x = 30 := by
  by_cases h : x = 30
  · subst h; decide
  · have : (BitVec.ofNat 32 x - 30#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, iff_false]; decide

theorem xud_b27 (x : Nat) (hx : x < 256) :
    BitVec.ofBool (BitVec.ofNat 32 x - 27#32 == 0) = 1#1 ↔ x = 27 := by
  by_cases h : x = 27
  · subst h; decide
  · have : (BitVec.ofNat 32 x - 27#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, iff_false]; decide

variable [G : EngineGS]

theorem xud_stype_rd {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {k : Nat}
    (hk : k < e.fi.fc.maxStack) :
    xgW e n sp s ⊢ ∃ ps : Addr, ⌜s.stype.getD k 0 < 256⌝ ∗ ptsN (e.j + 320#64) (.own 1) rwPerm 8 ps ∗
      ptsN (ps + BitVec.ofNat 64 k) (.own 1) rwPerm 1 ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)) ∗
      (ptsN (e.j + 320#64) (.own 1) rwPerm 8 ps -∗
        ptsN (ps + BitVec.ofNat 64 k) (.own 1) rwPerm 1 ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)) -∗
        xgW e n sp s) := by
  iintro H
  ihave ⟨%htl, HT, Hcl⟩ := xgW_types $$ H
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hks : k < s.stype.length := by rw [htl.1, e.hfc]; omega
  have hx : (s.stype.map (BitVec.ofNat 8))[k]'(by simp; omega) = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hks]
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) (by simp; omega) $$ Ms
  rw [hx]
  iexists ps
  isplitr
  · ipureintro
    have := hinv.2.2.2.2.1 _ (List.getElem_mem hks)
    simp [List.getD_eq_getElem?_getD, hks]; exact this
  iframe Pps Pk
  iintro Pps Pk
  ihave Ms := Ms $$ Pk
  rw [← hx, List.set_getElem_self]
  iapply Hcl $$ %s.stype %s.ssrc %s.ltype %⟨rfl, rfl, rfl⟩
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv
  iframe
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]
  [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds tag_of_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds load_double_spec.Stmt]

set_option maxHeartbeats 64000000 in
spec_holds gen_unop_double_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ffc0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xudCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp] at hn8
  rw [hsp]
  rw [show n = n - 5 + 5 by omega]
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 + 5 = n by omega]
  ihave ⟨⟨%w0, Pd⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) w4]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 16) w3, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -0x1(%rdx),%r12d
  xstep Hc
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have e5 : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofInt 32 d →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = (BitVec.ofInt 32 (d - 1)).setWidth 64 := by
    intro x hx; rw [hdm, ← hx]; bv_omega
  rw [e5 _ h2] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 24) w2, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 32) w1, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; sub $8,%rsp
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 40 := by xreg; bv_omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by xreg; exact h6
  have c14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have c15 : (f .GPR)[15]! = Gr[15]! := by xreg
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  clear hgpr e5 hdm
  generalize hG1 : f .GPR = G1 at *
  -- cmp $0x1e,%esi; jne
  have e6 : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; rw [hG1]; exact c6
  xstep Hc
  rw [e6] at hzf
  xstep Hc
  split at hrip
  · rename_i hb
    have hop30 : op ≠ 30 := fun h => by
      have := (xud_b30 op hop).2 h; rw [this] at hb; exact absurd hb (by decide)
    -- mov %esi,%ebp; mov %r12d,%edx; xor %esi,%esi; call load_double
    have e6b : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; rw [hgpr]; exact c6
    xstep Hc
    rw [e6b] at hgpr
    have e12 : gpr32 f 12 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; xreg; exact c12
    xstep Hc
    rw [e12] at hgpr
    xstep Hc
    rw [show n - 5 = n - 6 + 1 by omega]
    ihave ⟨⟨%w5, Q0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w5]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41008c#64 := ⟨_, rfl⟩
    xstep Hc with Q0 writes (bytesOf 8 ra1)
    all_goals try (first | rw [c4] | (xreg; rw [c4]))
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [c4]
    have hce : XGC e f &load_double#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact c7⟩
    have f3 : (f .GPR)[3]! = e.j := by xreg; exact c3
    have f5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by
      xreg; generalize BitVec.ofNat 32 op = x; bv_omega
    have f12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by xreg; exact c12
    have f14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact c14
    have f15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact c15
    ihave HS := load_double_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (x := 0)
      (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
      (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
    have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
    have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk2 5 (by decide)]; exact f5
    have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by rw [hk2 12 (by decide)]; exact f12
    have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; exact f14
    have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact f15
    replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
    clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f14 f15 e12 e6b
    subst hra1
    have hl0 : (Jit.jexec (Jit.loadDouble 0 (d - 1)) e.i s).2.buf.length + 512 < 2 ^ 29 := by
      have := ((Jit.qgr_loadDouble 0 (d - 1)).h e.i s).1; omega
    generalize hs0 : (Jit.jexec (Jit.loadDouble 0 (d - 1)) e.i s).2 = s0 at *
    generalize hG2 : f2 .GPR = G2 at *
    rw [show n - 6 + 1 = n - 5 by omega]
    -- cmp $0x1b,%ebp; je
    have e5 : gpr32 f2 5 = BitVec.ofNat 32 op := by unfold gpr32; rw [hG2]; exact g5
    xstep Hc
    rw [e5] at hzf
    xstep Hc
    have d4 : (f2 .GPR)[4]! = sp - 40 := by rw [hgpr]; exact h42
    have d3 : (f2 .GPR)[3]! = e.j := by rw [hgpr]; exact g3
    have d5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hgpr]; exact g5
    have d12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by rw [hgpr]; exact g12
    have d14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hgpr]; exact g14
    have d15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact g15
    ihave Fr : xudFr Gr sp $$ [P1 P2 P3 P4]
    · unfold xudFr
      iframe P1 P2 P3 P4
    split at hrip
    · rename_i hb2
      have h27 : op = 27 := (xud_b27 op hop).1 (by
        revert hb2; cases (BitVec.ofNat 32 op - 27#32 == 0) <;> decide)
      rw [xud_jx_neg op d e.i s h27, hs0]
      iapply (xud_neg (k := d - 1) (q := 27) (s := s0) hn hcfg hrip d4 hsp hal hn8 d3
        (by rw [d5, h27]; rfl) d12 d14 d15 (by omega) (by omega) hl0 hpm) $$ Hc HP HW Pd Fr Hr Hk
    · rename_i hb2
      have h27 : op ≠ 27 := fun h => by
        have := (xud_b27 op hop).2 h; rw [this] at hb2; exact absurd hb2 (by decide)
      rw [xud_jx_inc op d e.i s hop30 h27, hs0]
      iapply (xud_incdec (k := d - 1) (op := op) (s := s0) hn hcfg hrip d4 hsp hal hn8 d3
        d5 hop d12 d14 d15 (by omega) (by omega) hl0 hpm) $$ Hc HP HW Pd Fr Hr Hk
  · rename_i hb
    have hop30 : op = 30 := (xud_b30 op hop).1 (by
      revert hb; cases (BitVec.ofNat 32 op - 30#32 == 0) <;> decide)
    obtain ⟨kn, hkn⟩ : ∃ kn : Nat, (kn : Int) = d - 1 := ⟨(d - 1).toNat, by omega⟩
    have hkt : (d - 1).toNat = kn := by omega
    have hkm : kn < e.fi.fc.maxStack := by omega
    ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xud_stype_rd (k := kn) hkm $$ HW
    -- mov 0x140(%rdi),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
    xstep Hc with Pps (v := ps)
    all_goals try (first | rw [c7] | (xreg; rw [c7]))
    all_goals try pside
    -- movslq %r12d,%rax
    have e12 : gpr32 f 12 = BitVec.ofNat 32 kn := by
      unfold gpr32; xreg; rw [c12, ← hkn]; rfl
    xstep Hc
    have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 kn) = BitVec.ofNat 64 kn := cs_sext_ofNat (by omega)
    rw [e12, hk32] at hgpr
    -- movzbl (%rdx,%rax,1),%eax
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 kn) _]
    xstep Hc with Pk (v := ((BitVec.ofNat 8 (s.stype.getD kn 0) : BitVec 8) : BitVec (8 * 1)))
    all_goals try (xreg; done)
    all_goals try pside
    have e0 : gpr32 f 0 = BitVec.ofNat 32 (s.stype.getD kn 0) := by
      simp only [gpr32]; xreg; generalize s.stype.getD kn 0 = t at ht8 ⊢
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [e0] at hgpr
    xstep Hc
    xstep Hc
    rw [xud_ja1] at hrip
    have d4 : (f .GPR)[4]! = sp - 40 := by xreg; exact c4
    have d3 : (f .GPR)[3]! = e.j := by xreg; exact c3
    have d7 : (f .GPR)[7]! = e.j := by xreg; exact c7
    have d12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by xreg; exact c12
    have d14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact c14
    have d15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact c15
    ihave HW := Cl $$ Pps Pk
    ihave Fr : xudFr Gr sp $$ [P1 P2 P3 P4]
    · unfold xudFr
      iframe P1 P2 P3 P4
    split at hrip
    · rename_i hb2
      have hnt := (xud_ja2 _ ht8).1 hb2
      rw [xud_jx_slow op d e.i s hop30 (by rw [hkt]; exact hnt)]
      iapply (xud_slow (k := d - 1) (s := s) hn hcfg hrip d4 hsp hal hn8 d3 d7 d12 d14 d15
        (by omega) (by omega) (by omega) hpm) $$ Hc HP HW Pd Fr Hr Hk
    · rename_i hb2
      have hnt : s.stype.getD kn 0 = 1 ∨ s.stype.getD kn 0 = 2 := by
        rcases Classical.em (s.stype.getD kn 0 = 1 ∨ s.stype.getD kn 0 = 2) with h | h
        · exact h
        · exact absurd ((xud_ja2 _ ht8).2 h) hb2
      rw [xud_jx_num op d e.i s hop30 (by rw [hkt]; exact hnt)]
      iapply (xud_ret (sF := s) (by omega) hcfg hrip d4 hsp hn8 d14 d15 hpm) $$ Hc HW Pd Fr Hr Hk

end SafeJIT.X86.Sep
