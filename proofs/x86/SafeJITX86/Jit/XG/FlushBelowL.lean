import SafeJITX86.Jit.XG.FlushBelowU
import SafeJITX86.Jit.XG.LeafBase
import SafeJITX86.Jit.XG.SpillLocals

/-! `flush_below`: the loop `0x40cfbe` (`materialize(j, pb + i, pkind[pb + i], parg[pb + i])` for
`i < min(d - pb, 4)`, `pb` re-read after every call). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xfb_sext (m : Nat) (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xfb_zext8 (m : Nat) (h : m < 256) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 m))) = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_const_spec.Stmt]
variable [SafeJIT.Holds materialize_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xfb_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {Gr : Vector (BitVec 64) 16}
    {sp ra : Addr} {dq : DFrac} {pm : Perm} {s T : Jit.JS} {d : Int} {B : List Byte} {c : Nat}
    (hpm : pm.r = true) (hn : 50 ≤ n) (hal : sp.toNat % 16 = 8) (hn8 : 8 * n ≤ sp.toNat)
    (hd0 : 0 ≤ d) (hd : d ≤ e.fi.fc.maxStack) (hc : c = min (d - s.pb).toNat 4)
    (htg : (if (s.pb : Int) < d then { s with buf := B, pb := d.toNat } else { s with buf := B }) = T)
    (hsl : s.buf.length + 256 < 2 ^ 29) :
    ∀ c' i (b : List Byte) (f : Regs), i + (c' + 1) = c →
      (Jit.jexec (Jit.flushN (s.pb + i) (c' + 1)) e.i { s with buf := b }).2 = { s with buf := B } →
      b.length ≤ s.buf.length + 20 * i →
      Cfg f → f .RIP = 0x40cfbe#64 → (f .GPR)[4]! = sp - 40 → (f .GPR)[3]! = e.j →
      (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i → (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.pb →
      (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 c → (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat →
      (∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!) →
      ⊢ gP e Φ -∗ xgW e (n - 5) (sp - 40) { s with buf := b } -∗
        (∃ w : BitVec (8 * 8), ptsN (sp - 40) (.own 1) rwPerm 8 w) -∗
        ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
        bytesQ sp dq pm (qword ra) -∗
        retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp T)) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro c'
  induction c' using Nat.strongRecOn with
  | ind c' ih =>
  intro i b f hic htg' hbl hcfg hrip h4 h3 h5 h6 h12 h13 hk
  have hms := e.hms
  have hidx : (s.pb : Int) + i < d := by omega
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hs1 P3 P5 P12 P13 Hr Hk
  ihave #Hc := (gP_text.trans xfbCode_code) $$ HP
  ihave ⟨%hv, %pk, %pa, Hpb, Hpk, Mk, Hpa, Ma, HC⟩ := xfb_open $$ HW
  obtain ⟨hpb, -, hkl, hal', -, -, hkx, -, hka, -⟩ := hv
  rw [e.hfc] at hkl hal'
  have hix : s.pb + i < s.pkind.length := by rw [hkl]; omega
  have hia : s.pb + i < s.parg.length := by rw [hal']; omega
  have k5 : gpr32 f 5 = BitVec.ofNat 32 i := by unfold gpr32; rw [hG]; exact h5
  have k6 : gpr32 f 6 = BitVec.ofNat 32 s.pb := by unfold gpr32; rw [hG]; exact h6
  -- add %ebp,%esi
  xstep Hc
  have u6 : gpr32 f 6 = BitVec.ofNat 32 (s.pb + i) := by unfold gpr32; xreg; rw [k6, k5, ← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq; simp
  -- mov 0x188(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Hpa (v := pa)
  all_goals try (rw [h3])
  all_goals try pside
  -- mov %rbx,%rdi; add $1,%ebp; movslq %esi,%rax
  xstep Hc
  have c5 : gpr32 f 5 = BitVec.ofNat 32 i := by unfold gpr32; xreg; exact h5
  xstep Hc
  have d6 : gpr32 f 6 = BitVec.ofNat 32 (s.pb + i) := by unfold gpr32; xreg; rw [k6, k5, ← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (s.pb + i) := by xreg; rw [d6]; exact xfb_sext _ (by omega)
  have q2 : (f .GPR)[2]! = pa := by xreg
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have q5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (i + 1) := by
    xreg; rw [c5]; apply BitVec.eq_of_toNat_eq; simp
  have q7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have q6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (s.pb + i) := by
    xreg; rw [k6, k5, ← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq; simp
  have q12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 c := by xreg; exact h12
  have q13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; exact h13
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d
    have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi a b c d
  clear hgpr c5 d6
  generalize hG1 : f .GPR = G1 at *
  -- mov (%rdx,%rax,8),%rcx
  ihave ⟨Pa, Ka⟩ := xgl_mset64 (k := s.pb + i) hia $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * (s.pb + i))) s.parg[s.pb + i]]
  xstep Hc with Pa (v := s.parg[s.pb + i])
  all_goals try (rw [q2, q0, xfb_sh3 _ (by omega)])
  all_goals try pside
  -- mov 0x180(%rbx),%rdx; movzbl (%rdx,%rax,1),%edx
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Hpk (v := pk)
  all_goals try (rw [q3])
  all_goals try pside
  have hix' : s.pb + i < (s.pkind.map (BitVec.ofNat 8)).length := by simpa using hix
  ihave ⟨Pk, Kk⟩ := xg_mset8 (k := s.pb + i) hix' $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 (s.pb + i)) _]
  xstep Hc with Pk (v := (s.pkind.map (BitVec.ofNat 8))[s.pb + i])
  all_goals try (rw [q0])
  all_goals try pside
  have g1 : (f .GPR)[1]! = s.parg[s.pb + i] := by xreg
  have g2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (s.pkind[s.pb + i]) := by
    xreg; rw [List.getElem_map]; have := hkx _ (List.getElem_mem hix)
    apply BitVec.eq_of_toNat_eq; simp; omega
  -- close the resource
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Kk $$ %((s.pkind.map (BitVec.ofNat 8))[s.pb + i]) Pk
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ka $$ %(s.parg[s.pb + i]) Pa
  rw [List.set_getElem_self, List.set_getElem_self]
  ihave HW := HC $$ %s.pb %hpb Hpb Hpk Mk Hpa Ma
  -- call materialize
  have hkk : s.pkind.getD (s.pb + i) 0 = s.pkind[s.pb + i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
  have haa : s.parg.getD (s.pb + i) 0 = s.parg[s.pb + i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia]
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cfe4#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 40 - 8 from by rw [q4]])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [q4]
  have hce : XGC e f &materialize#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q7⟩
  have hk8 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 8 s.pkind[s.pb + i])) =
      BitVec.ofNat 32 s.pkind[s.pb + i] := by
    have := hkx _ (List.getElem_mem hix); apply BitVec.eq_of_toNat_eq; simp; omega
  have M := materialize_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := { s with buf := b })
    (k := ((s.pb + i : Nat) : Int)) (kind := s.pkind.getD (s.pb + i) 0) (a := s.parg.getD (s.pb + i) 0)
    hce (by omega) (by xreg; rw [BitVec.ofInt_natCast]; exact q6) (by xreg; rw [hkk, List.getElem_map]; exact hk8)
    (by xreg; exact haa.symm) (by omega) (by omega)
    (by rw [hkk]; exact hkx _ (List.getElem_mem hix))
    (by intro h; have := hka _ h; rwa [e.hfc] at this) (by show b.length + 128 < 2 ^ 29; omega)
  ihave HM := M
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  clear hgpr hcfg hrip M hce
  subst hra1
  obtain ⟨bm, hm, hbm⟩ := xfb_mat ((s.pb + i : Nat) : Int) (s.pkind.getD (s.pb + i) 0)
    (s.parg.getD (s.pb + i) 0) e.i { s with buf := b }
  have hm' : (Jit.jexec (Jit.materialize ((s.pb + i : Nat) : Int) (s.pkind.getD (s.pb + i) 0)
      (s.parg.getD (s.pb + i) 0)) e.i { s with buf := b }).2 = { s with buf := b ++ bm } := hm
  clear hm
  rw [hm', show n - 6 + 1 = n - 5 by omega]
  rw [xfb_step, hm', Nat.add_assoc] at htg'
  have r3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hfk 3 (by decide), q3]
  have r5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (i + 1) := by
    rw [hk2 5 (by decide), hfk 5 (by decide)]; exact q5
  have r12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 c := by
    rw [hk2 12 (by decide), hfk 12 (by decide)]; exact q12
  have r13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by
    rw [hk2 13 (by decide), hfk 13 (by decide)]; exact q13
  have r4 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d; rw [hk2 i hi, hfk i hi, qk i hi a b c d]
  clear hk2 hfk qk q0 q2 q3 q4 q5 q6 q7 q12 q13 g1 g2 h42
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%hv2, %pk2, %pa2, Hpb, Hpk, Mk, Hpa, Ma, HC⟩ := xfb_open (b := b ++ bm) $$ HW
  -- mov 0x17c(%rbx),%esi; cmp %ebp,%r12d; jg
  rw [ptsN_eq_bytes 4 (e.j + 380#64) (BitVec.ofNat 32 s.pb)]
  xstep Hc with Hpb (v := BitVec.ofNat 32 s.pb)
  all_goals try (rw [r3])
  all_goals try pside
  have t6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.pb := by xreg; simp
  have t5 : gpr32 f2 5 = BitVec.ofNat 32 (i + 1) := by unfold gpr32; xreg; exact r5
  have t12 : gpr32 f2 12 = BitVec.ofNat 32 c := by unfold gpr32; xreg; exact r12
  xstep Hc
  rw [t5, t12] at hzf hsf hof
  xstep Hc
  have hcnd := vscore_jg c (i + 1) (by omega) (by omega)
  have t3 : (f2 .GPR)[3]! = e.j := by xreg; exact r3
  have t4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact r4
  have t5' : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (i + 1) := by xreg; exact r5
  have t6' : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.pb := by xreg; simp
  have t12' : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 c := by xreg; exact r12
  have t13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; exact r13
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d
    have hx : i ≠ 6 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact rk i hi a b c d
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave HW := HC $$ %s.pb %hpb Hpb Hpk Mk Hpa Ma
  split at hrip <;> rename_i hz
  · have hlt := hcnd.1 hz
    obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 1 := ⟨c' - 1, by omega⟩
    iapply (ih c'' (by omega) (i + 1) (b ++ bm) f2 (by omega) htg'
      (by simp only [List.length_append]; omega) hcfg hrip t4 t3 t5' t6' t12' t13 tk) $$
      HP HW Hs1 P3 P5 P12 P13 Hr Hk
  · have h1 : ¬ (i + 1 < c) := fun h => hz (hcnd.2 h)
    have hc0 : c' = 0 := by omega
    subst hc0
    have hB : b ++ bm = B := congrArg Jit.JS.buf htg'
    subst hB
    iapply (xfb_tail (s := s) (d := d) (B := b ++ bm) hpm hn hn8 hd0 hd htg f2 hcfg hrip t4 t3 t6' t13 tk) $$
      HP HW Hs1 P3 P5 P12 P13 Hr Hk
  all_goals sorry

end SafeJIT.X86.Sep
