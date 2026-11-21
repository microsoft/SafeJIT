import SafeJITX86.Jit.XG.StubB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xst_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    SafeJIT.X86.Jit.le32] <;> (repeat' split) <;> omega


theorem xst_halfs_get {a : Addr} {pm : Perm} (hs : List (BitVec 16)) (i : Nat) (h : i < hs.length) :
    bytesQ a .discard pm (halfsBytes hs) ⊢
      bytesQ (a + BitVec.ofNat 64 (2 * i)) .discard pm (bytesOf 2 hs[i]) := by
  have hsp : halfsBytes hs = halfsBytes (hs.take i) ++ bytesOf 2 hs[i] ++ halfsBytes (hs.drop (i + 1)) := by
    have e : hs = hs.take i ++ hs[i] :: hs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    calc halfsBytes hs = halfsBytes (hs.take i ++ hs[i] :: hs.drop (i + 1)) := congrArg _ e
      _ = _ := by simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hA : (halfsBytes (hs.take i)).length = 2 * i := by
    rw [hB_length]; simp; omega
  rw [hsp]
  iintro H
  ihave ⟨HA, -⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨-, HB⟩ := (bytesQ_append _ _ a).1 $$ HA
  rw [hA]
  iexact HB

theorem xst_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB
  split
  · split <;> simp [SafeJIT.X86.Jit.le32]
  split
  · have := xst_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]
    simp [SafeJIT.X86.Jit.le32]; omega
  · simp [SafeJIT.X86.Jit.le32]

omit G in
theorem xst_sext16 (w : BitVec 16) : BitVec.signExtend 64 w = BitVec.ofInt 64 w.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have := BitVec.toInt_lt (x := w); have := BitVec.le_toInt (x := w)
  rw [Int.bmod_eq_of_le] <;> simp at * <;> omega

section
variable [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xst_mid {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s1 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40c9c4#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pc)
    (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (s1.buf.length - 4))
    (hb4 : 4 ≤ s1.buf.length) (hg : s1.guards ≠ []) (hpc : pc < e.fi.fc.len)
    (hl : s1.buf.length + 64 < 2 ^ 29)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s1 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        { s1 with buf := xstFin (xstPA s1.buf s1.buf.length s1.guards ++ Jit.liB 0 pc ++
            Jit.liB 1 (e.i.fc.depthAt pc)) s1.deoptExit (s1.buf.length - 4) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  have h0' : gpr32 f 0 = BitVec.ofNat 32 (s1.buf.length - 4) := h0
  generalize hG : f .GPR = G0 at *
  ihave ⟨%b, %cap, %vs, %⟨hc1, hc2, hg1, hv1, hv2, ht⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  have hgn : 0 < s1.guards.length := List.length_pos_iff.2 hg
  xstep Hc
  rw [h0'] at hgpr
  have m5 : (f .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega)
  rw [ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc with Hng (v := BitVec.ofNat 32 s1.guards.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h3])
  all_goals try rw [h3]
  all_goals try pside
  have n0 : gpr32 f 0 = BitVec.ofNat 32 s1.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  xstep Hc
  xstep Hc
  rw [n0, if_neg (xaf_pos (by omega) hgn)] at hrip
  rw [← ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc
  xstep Hc
  have k3 : (f .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have k8 : (f .GPR)[8]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try simp
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have k4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have kk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi a b c
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  iapply (xst_gloop (gs := s1.guards) (vs := vs) (M := s1.buf.length) (L := s1.buf.length) (cap := cap)
    (b := b) (j := e.j) hg1 hv1 hv2 ht.2.2.2.2.2.1 (by omega) (by omega) hc1 (s1.guards.length - 1) 0 s1.buf f
    (by omega) rfl hcfg hrip (by rw [hG1]; exact k3) (by rw [hG1]; exact k8)) $$ Hc Hb8 Hl Hv Hng Hb
  iintro %g %⟨gc, gr, gk⟩ Hb8 Hl Hv Hng Hb
  rw [List.drop_zero]
  ihave HW := Kc $$ %(xstPA s1.buf s1.buf.length s1.guards) %(xstPA_length _ _ _) Hb8 Hl Hb Hv Hng Hde
  have q3 : (g .GPR)[3]! = e.j := by rw [gk 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG1, k3]
  have q4 : (g .GPR)[4]! = sp - 24 := by rw [gk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG1, k4]
  have q5 : (g .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by
    rw [gk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG1, k5]
  have q12 : (g .GPR)[12]! = BitVec.ofNat 64 pc := by
    rw [gk 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG1, k12]
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [gk i this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2, hG1]; exact kk i hi a b c
  clear gk hG1 k3 k4 k5 k8 k12 kk
  rename_i f0
  generalize hG2 : g .GPR = G2 at *
  -- LI(j, 0, pc)
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ca19#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q4])
  all_goals try (rw [q4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (g .GPR)[4]! = sp - 24 - 8 := by xreg; rw [q4]
  have hce : XGC e g &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  ihave #Hfr := gP_fn $$ HP
  unfold fnRo
  icases Hfr with ⟨%hwf, -, -, -, -, -, -, -, #Hdp, -, -, -, -, #Hdep, -, -⟩
  have hdl : e.fi.fc.depth.length = e.fi.fc.len := hwf.1.2.2.2.2.1
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  have hlb1 := xst_liB_len 0 pc
  have hlb2 := xst_liB_len 1 (e.i.fc.depthAt pc)
  have hpl := xstPA_length s1.buf.length s1.guards s1.buf
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := g)
    (s := { s1 with buf := xstPA s1.buf s1.buf.length s1.guards }) (d := 0) (v := (pc : Int))
    hce (by omega) (by xreg; rfl) (by xreg; rw [q12, BitVec.ofInt_natCast]) (by decide) (by omega) (by omega)
    (by dsimp only; omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  rw [Jit.jexec_LI]
  dsimp only
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have u3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact q3
  have u5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by rw [hk2 5 (by decide)]; xreg; exact q5
  have u12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk2 12 (by decide)]; xreg; exact q12
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi a b c
  clear hgpr hk2 hcfg hrip hce h4d q3 q4 q5 q12 qk
  subst hra1
  generalize hG3 : f2 .GPR = G3 at *
  -- depth read
  ihave ⟨Hfn, Kfn⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try rw [u3]
  all_goals try pside
  rw [← ptsN_eq_bytes 8 e.j e.fp]
  ihave HW := Kfn $$ Hfn
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (e.fp + 64#64) e.fi.depthP]
  xstep Hc with Hdp (v := e.fi.depthP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hpc2 : pc < e.fi.fc.depth.length := by omega
  ihave #Hd := xst_halfs_get (a := e.fi.depthP) (pm := rwPerm) e.fi.fc.depth pc hpc2 $$ Hdep
  have ha : e.fi.depthP + BitVec.ofNat 64 (2 * pc) = e.fi.depthP + BitVec.ofNat 64 pc <<< 1#2 := by
    rw [BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [ha]
  xstep Hc with Hd (v := e.fi.fc.depth[pc])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [u12])
  all_goals try rw [u12]
  all_goals try (have := (huser 0 (by simp [bytesOf])).canonical
                 rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  all_goals try (exact hdat.loadW hfit)
  all_goals try (have := hdat.readable hfit rfl (n := 2) (off := 0) (by simp [bytesOf])
                 rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have hd : e.i.fc.depthAt pc = e.fi.fc.depth[pc].toInt := by
    rw [e.hfc]; unfold FnCode.depthAt; rw [if_pos hpc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc2]
  have r4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have r3 : (f2 .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u3
  have r5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u5
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact uk i hi a b c
  ihave ⟨⟨%w1, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ca32#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [r4])
  all_goals try (rw [r4])
  all_goals try (rw [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact u3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f2)
    (s := { s1 with buf := xstPA s1.buf s1.buf.length s1.guards ++ Jit.liB 0 (pc : Int) }) (d := 1)
    (v := e.i.fc.depthAt pc)
    hce (by omega) (by xreg; rfl) (by xreg; rw [hd, xst_sext16]) (by decide)
    (by rw [hd]; have := BitVec.le_toInt (x := e.fi.fc.depth[pc]); simp at this; omega)
    (by rw [hd]; have := BitVec.toInt_lt (x := e.fi.fc.depth[pc]); simp at this; omega)
    (by simp only [List.length_append]; omega)
  iapply (xgspec_call (ra := ra2) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  rw [Jit.jexec_LI]
  dsimp only
  replace h43 : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  have v3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact u3
  have v5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (s1.buf.length - 4) := by rw [hk3 5 (by decide)]; xreg; exact u5
  have vk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact uk i hi a b c
  subst hra2
  rw [show n - 4 + 1 = n - 3 by omega]
  iapply (xst_tail (o := s1.buf.length - 4) (s4 := { s1 with buf := (xstPA s1.buf s1.buf.length s1.guards ++
                                  Jit.liB 0 (pc : Int) ++ Jit.liB 1 (e.i.fc.depthAt pc)) }) hn hcfg3 hrip3 h43 hsp hal hs8 v3 v5
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) vk hpm)
    $$ Hc HP HW P1 P2 P3 Hr Hk
theorem xst_buf_eq (i : Jit.JIn) (s : Jit.JS) (pc : Nat) :
    xstBuf i s pc = xstFin (xstPA (s.buf ++ Jit.branchFwdB none) (s.buf ++ Jit.branchFwdB none).length s.guards ++
      Jit.liB 0 (pc : Int) ++ Jit.liB 1 (i.fc.depthAt pc)) s.deoptExit ((s.buf ++ Jit.branchFwdB none).length - 4) := by
  simp only [xstBuf, xstFin, List.append_assoc]

set_option maxHeartbeats 16000000 in
spec_holds gen_stub_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40c9a0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  try rw [hsp]
  ihave #Hc := (gP_text.trans xstCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨%b, %cap, %vs, %⟨hc1, hc2, hg1, hv1, hv2, ht⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc with Hng (v := BitVec.ofNat 32 s.guards.length)
  all_goals try rw [h7]
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 312#64)]
  ihave HW := Kc $$ %s.buf %rfl Hb8 Hl Hb Hv Hng Hde
  have n2 : gpr32 f 2 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  xstep Hc
  xstep Hc
  rw [n2] at hrip
  have a4 : (f .GPR)[4]! = sp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hsp
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have a3 : (f .GPR)[3]! = Gr[3]! := ak 3 (by decide)
  have a5 : (f .GPR)[5]! = Gr[5]! := ak 5 (by decide)
  have a12 : (f .GPR)[12]! = Gr[12]! := ak 12 (by decide)
  have a7 : (f .GPR)[7]! = e.j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  by_cases hg : s.guards = []
  · rw [hg] at hrip
    simp at hrip
    have hm : Jit.jexec (Jit.genStub pc) e.i s = ((), s) := by
      simp [Jit.genStub, Jit.jexec_bind, Jit.jexec_get, hg]
    rw [hm]
    xstep Hc with Hr (v := ra)
    all_goals try (rw [a4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
    iapply Hk $$ %f %hret [HW] Hr
    isplitr
    · ipureintro; trivial
    iexact HW
  have hgn : 0 < s.guards.length := List.length_pos_iff.2 hg
  have hz : (BitVec.ofNat 32 s.guards.length == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_pos (by rw [hz]; rfl)] at hrip
  rw [xst_model e.i s pc hg, xst_buf_eq]
  ihave #Hfr := gP_fn $$ HP
  unfold fnRo
  icases Hfr with ⟨%hwf, -⟩
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [a4])
  all_goals try (rw [a12])
  all_goals try mside
  -- movslq %esi,%r12
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact a6
  xstep Hc
  rw [e6] at hgpr
  -- mov $-1,%esi
  xstep Hc
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a4])
  all_goals try (rw [a5])
  all_goals try mside
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a4])
  all_goals try (rw [a3])
  all_goals try mside
  -- mov rdi,rbx
  xstep Hc
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 pc) = BitVec.ofNat 64 pc := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have hf4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [a4]; bv_omega
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact a7
  have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact hsx
  have hf6 : (f .GPR)[6]!.setWidth 32 = 0xffffffff#32 := by xreg; rfl
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hx : i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact a7
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  rw [show n - 3 = n - 4 + 1 by omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c9c4#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hf4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [hf4]
  have hcl : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact hf7⟩
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (cc := none)
    hcl (by omega) (by xreg; exact hf6) (by simp) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hx⟩ HW
  rw [Jit.jexec_branchFwdB] at hx ⊢
  dsimp only at hx ⊢
  have u3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact hf3
  have u12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk2 12 (by decide)]; xreg; exact hf12
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 => by
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hfk i hi h3 h5 h12
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  subst hra1
  rw [show n - 4 + 1 = n - 3 by omega]
  unfold bytesAt
  rw [← ptsN_eq_bytes 8 (sp - 8) Gr[12]!, ← ptsN_eq_bytes 8 (sp - 8 - 8) Gr[5]!,
    ← ptsN_eq_bytes 8 (sp - 24) Gr[3]!, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xst_mid (s1 := {s with buf := s.buf ++ Jit.branchFwdB none}) hn hcfg2 hrip2 h42 hsp hal hn8 u3 u12 hx
    (by simp [xst_bfl]) hg hpc (by simp [xst_bfl]; omega) uk hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

end

end SafeJIT.X86.Sep
