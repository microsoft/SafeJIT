import SafeJIT.X86.Jit.XG.StubB

/-! `gen_stub` (`src/x86_64/jit.c`), part 3: the two `LI`s (from `0x40d0e0`) before the tail. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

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

omit G in
theorem xst_sext16 (w : BitVec 16) : BitVec.signExtend 64 w = BitVec.ofInt 64 w.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have := BitVec.toInt_lt (x := w); have := BitVec.le_toInt (x := w)
  rw [Int.bmod_eq_of_le] <;> simp at * <;> omega

section
variable [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x40d0e0` (after the materialize loop): `LI(j, 0, pc)`, `LI(j, 1, depth[pc])` and the
tail. -/
theorem xst_mid {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s1 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc o : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d0e0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 o) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (ho : o + 4 ≤ s1.buf.length) (hpc : pc < e.fi.fc.len) (hl : s1.buf.length + 64 < 2 ^ 29)
    (hk : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s1 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        { s1 with buf := xstFin (s1.buf ++ Jit.liB 0 pc ++ Jit.liB 1 (e.i.fc.depthAt pc)) s1.deoptExit o })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  have q3 := h3
  have q4 := h4
  have q5 := h5
  have q12 := h13
  have qk := hk
  clear h3 h4 h5 h13 hk
  generalize hG2 : f .GPR = G2 at *
  -- LI(j, 0, pc)
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d0ed#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q4])
  all_goals try (rw [q4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [q4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  ihave #Hfr := gP_fn $$ HP
  unfold fnRo
  icases Hfr with ⟨%hwf, -, -, -, -, -, -, -, #Hdp, -, -, -, -, #Hdep, -, -⟩
  have hdl : e.fi.fc.depth.length = e.fi.fc.len := hwf.1.2.2.2.2.1
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  have hlb1 := vsarith_liB_len 0 pc
  have hlb2 := vsarith_liB_len 1 (e.i.fc.depthAt pc)
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f)
    (s := s1) (d := 0) (v := (pc : Int))
    hce (by omega) (by xreg; rfl) (by xreg; rw [q12, BitVec.ofInt_natCast]) (by decide) (by omega) (by omega)
    (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  rw [Jit.jexec_LI]
  dsimp only
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have u3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact q3
  have u5 : (f2 .GPR)[5]! = BitVec.ofNat 64 o := by rw [hk2 5 (by decide)]; xreg; exact q5
  have u12 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk2 13 (by decide)]; xreg; exact q12
  have uk : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact qk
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
  have r4 : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have r3 : (f2 .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u3
  have r5 : (f2 .GPR)[5]! = BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u5
  have rk : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact uk
  ihave ⟨⟨%w1, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d106#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [r4])
  all_goals try (rw [r4])
  all_goals try (rw [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact u3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2)
    (s := { s1 with buf := s1.buf ++ Jit.liB 0 (pc : Int) }) (d := 1)
    (v := e.i.fc.depthAt pc)
    hce (by omega) (by xreg; rfl) (by xreg; rw [hd, xst_sext16]) (by decide)
    (by rw [hd]; have := BitVec.le_toInt (x := e.fi.fc.depth[pc]); simp at this; omega)
    (by rw [hd]; have := BitVec.toInt_lt (x := e.fi.fc.depth[pc]); simp at this; omega)
    (by simp only [List.length_append]; omega)
  iapply (xgspec_call (ra := ra2) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  rw [Jit.jexec_LI]
  dsimp only
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  have v3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact u3
  have v5 : (f3 .GPR)[5]! = BitVec.ofNat 64 o := by rw [hk3 5 (by decide)]; xreg; exact u5
  have vk : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; xreg; exact uk
  subst hra2
  rw [show n - 6 + 1 = n - 5 by omega]
  iapply (xst_tail (o := o) (s4 := { s1 with buf := (s1.buf ++
      Jit.liB 0 (pc : Int) ++ Jit.liB 1 (e.i.fc.depthAt pc)) }) hn hcfg3 hrip3 h43 hsp hal hs8 v3 v5
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) vk hpm)
    $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

end

end SafeJIT.X86.Sep
