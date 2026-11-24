/-
The end of `finish_function` (`0x403d9a`): clear the feedback buffer, publish the function
object with `gc_add_fn`, and return it.
-/
import SafeJIT.X86.Sep.CompFinLemmas
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.BridgeMemAlu7

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.gc_add_fn_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.disasm_function_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x403d9a` (`rbx = p`, `rax = fb` the fresh feedback buffer of `L` bytes): store and clear
`fb`, add `p` to the heap, print its bytecode if `opt.dump_bytecode` is set, and return it. -/
theorem ff_end {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp p fb : Addr} {L : Nat} {fi : Addr → FnInfo} {R : IP}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403d9a#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = p) (h0 : (f .GPR)[0]! = fb)
    (hk : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 226104 ≤ sp.toNat) (hL : L < 2 ^ 31)
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47) :
    ⊢ codeAt 0x403d00#64 ffCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ slots (sp - 1968) 242 -∗
      slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ rtWorld -∗
      slots (sp - 226096) 28016 -∗ globalsInv -∗ joinSt 0 -∗
      bytesAt fb rwPerm (List.replicate L 0) -∗
      ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 L) -∗
      (∃ w : BitVec 64, ptsN (p + 80#64) (.own 1) rwPerm 8 w) -∗
      ptsN p (.own 1) rwPerm 4 2#32 -∗
      (∀ b, ptsN (p + 80#64) .discard rwPerm 8 b -∗ objRest p (.fn (fi b))) -∗
      (∀ b, bytesQ b (.own 1) rwPerm (List.replicate L 0) -∗ objBody p (.fn (fi b))) -∗
      R -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜(f' .GPR)[0]! = p⌝ ∗ □ valOk (objTag ||| p) ∗
        slots (sp - 1968) 246 ∗ rtWorld ∗ slots (sp - 226096) 28016 ∗ globalsInv ∗ joinSt 0 ∗ R)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ Hs S32 S24 S16 S8 HW Hx HG HJ HB P40 ⟨%w80, P80⟩ P0 HR HBd HRf Hra K
  ihave #Ht := (cCtx_rt.trans rtCtx_text) $$ HC
  ihave #HRo := (cCtx_rt.trans rtCtx_rt) $$ HC
  ihave %hpm := (cCtx_rt.trans rtCtx_pm) $$ HC
  rw [ptsN_eq_bytes 4 (p + 40#64)]
  xstep Hc with P40 (v := BitVec.ofNat 32 L)
  iterate 3 (rw [h3]; pside)
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g3 : G1[3]! = p := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have g0 : G1[0]! = fb := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
  have g2 : G1[2]! = BitVec.ofNat 64 L := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ei_sx hL
  have g6 : G1[6]! = 0 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  have g4 : G1[4]! = sp - 24 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have gk : ∀ i ∈ [12, 13, 14, 15], G1[i]! = Gr[i]! := by
    intro i hi; rw [e1, ← hk i hi]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e1 hk h0 h3 h4
  rw [ptsN_eq_bytes 8 (p + 80#64)]
  xstep Hc with P80 writes (bytesOf 8 fb)
  iterate 5 (first | (rw [g0]; pside g3) | pside g3)
  xstep Hc
  have e2 := hgpr
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S32
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403dac#64 := ⟨_, rfl⟩
  have hs32 : G2[4]! - 8 = sp - 32 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  iterate 5 (try rw [hs32]; try (subst hra1); mside)
  rw [bytesOf_qword ra1]
  have m4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have m7 : (f .GPR)[7]! = fb := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g0]
  have m6 : (f .GPR)[6]! = 0 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g6]
  have m3 : (f .GPR)[3]! = p := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  have mk : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr, e2, ← gk i hi]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := memset_spec (E := E) (Φ := Φ) (bs := List.replicate L (0 : Byte)) (ra := ra1) (dq' := .own 1)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip (by
      rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g2]; simp; omega)
    ⟨rfl, rfl⟩ rfl
  rw [m7, m4] at M
  iapply M $$ Ht HB S0
  iintro %f2 %⟨hcfg2, hrip2, r1, r2, r7, r8, hg2⟩ HB H0
  rw [m7, m6, List.length_replicate, show (0 : BitVec 64).extractLsb' 0 8 = 0 from rfl] at *
  subst hra1
  ihave S0 := xoe_slot $$ H0
  have n4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; (try rw [m4]); bv_omega
  have n3 : (f2 .GPR)[3]! = p := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, m3]
  have nk : ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hg2, ← mk i hi]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg2 m4 m3 m6 m7 mk M hgpr e2 hs32 g0 g2 g3 g4 g6 gk
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (sp - 32) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403db4#64 := ⟨_, rfl⟩
  have hs32 : G4[4]! - 8 = sp - 32 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, n4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra2)
  iterate 5 (try rw [hs32]; try (subst hra2); mside)
  rw [bytesOf_qword ra2]
  have q4 : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have q7 : (f2 .GPR)[7]! = p := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, n3]
  have qk : ∀ i ∈ [3, 12, 13, 14, 15], (f2 .GPR)[i]! = G3[i]! := by
    intro i hi; rw [hgpr, e3]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  simp only [← ptsN_eq_bytes 8 (p + 80#64) fb]
  imod ptsN_persist 8 _ _ _ $$ P80 with #P80
  ihave HR := HR $$ P80
  ihave HBd := HBd $$ HB
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HH, HW⟩
  ihave ⟨Hs, Hg⟩ := (slots_split (b := sp - 176) 224 18 (by bv_omega)).1 $$ Hs
  have M := gc_add_fn_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (fi := fi fb) hcfg hrip rfl hpm (by rw [q7]; exact hp)
  rw [q7, q4, show sp - 32 - 144 = sp - 176 by bv_omega,
    show (Kind.fn (fi fb)).code = 2#32 from rfl] at M
  iapply M $$ Ht HRo HΦ Hg Hos HSt Herr HA HH P0 HR HBd S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hg, Hos, HSt, Herr, HA, HH, #Ho⟩ H0
  subst hra2
  ihave S0 := xoe_slot $$ H0
  have r4 : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  have r3 : (f3 .GPR)[3]! = p := by
    rw [hk3 3 (by decide), qk 3 (by simp), n3]
  have rk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    rw [hk3 i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide),
      qk i (by rcases hi' with rfl | rfl | rfl | rfl <;> simp), nk i hi]
  clear hk3 qk nk n3 n4 h43 e3 hgpr q4 q7 hs32 M
  ihave #HRt := cCtx_rt $$ HC
  unfold cCtx
  icases HC with ⟨-, -, -, %b, #Hopt⟩
  rw [ptsN_eq_bytes 1 (4333950#64)]
  xstep Hc with Hopt (v := b)
  · simpa [bytesOf] using (hdat.load1 (i := 0) (by simp [bytesOf]))
  · simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf])
  rw [← hgpr] at r4 r3 rk
  clear hgpr
  xstep Hc
  rw [← hgpr] at r4 r3 rk
  clear hgpr
  by_cases hb : b = 0
  · subst hb
    replace hrip : f3 .RIP = 4210109#64 := by rw [hrip]; decide
    xstep Hc
    have a4 : (f3 .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; (try rw [r4]); bv_omega
    have a3 : (f3 .GPR)[3]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r3]
    have ak : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← rk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr r4 r3 rk
    xstep Hc
    have b0 : (f3 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a3]
    have b4 : (f3 .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a4]
    have bk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← ak i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr a4 ak a3
    simp only [ptsN_eq_bytes]
    xstep Hc with S16 (v := Gr[3]!)
    iterate 2 (rw [b4]; mside)
    have c4 : (f3 .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b4]; bv_omega
    have c0 : (f3 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b0]
    have c3 : (f3 .GPR)[3]! = Gr[3]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have ck : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← bk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr b4 b0 bk
    xstep Hc with S8 (v := Gr[5]!)
    iterate 2 (rw [c4]; mside)
    have d4 : (f3 .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4]; bv_omega
    have d0 : (f3 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c0]
    have dk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c3] <;>
        first | rfl | exact ck _ (by decide)
    clear hgpr c4 c0 c3 ck
    xstep Hc with Hra (v := ra)
    · rw [d4]; exact hdat.load8 hfit
    · rw [d4]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : XRet Gr sp ra f3 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, d4]
      · intro i hi
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact dk _ (by decide)
    have e0 : (f3 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, d0]
    ihave S16 := ptsN_of_bytes $$ S16
    ihave S16 := slots_of_ptsN $$ S16
    ihave S8 := ptsN_of_bytes $$ S8
    ihave S8 := slots_of_ptsN $$ S8
    ihave Hs := slots_cat 224 18 (by bv_omega) $$ Hs Hg
    ihave Hs := slots_cat 242 1 (by bv_omega) $$ Hs S0
    ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs S24
    ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs S16
    ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs S8
    ihave #Hv := objAt_valOk $$ Ho
    iapply K $$ %f3 %hret [-Hra] Hra
    isplitl []
    · ipureintro; exact e0
    isplitl []
    · iexact Hv
    isplitl [Hs]
    · iexact Hs
    isplitl [Hos HSt Herr HA HH HW]
    · iexists os
      icases HW with ⟨Hb, Ha, Hsd⟩
      iframe
    iframe
  · -- `opt.dump_bytecode`: `disasm_function(stderr, p)`
    replace hrip : f3 .RIP = 0x403dd0#64 := by
      have hb' : (b == 0#8) = false := beq_false_of_ne hb
      rw [hrip]; simp [hb']
    ihave HW : rtWorld $$ [Hos HSt Herr HA HH HW]
    · unfold rtWorld; iexists os
      icases HW with ⟨Hb, Ha, Hsd⟩
      iframe
    ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
    rw [ptsN_eq_bytes 8 &stderr#64 pe]
    xstep Hc with Hpe (v := pe)
    all_goals try mside
    have t4 : (f3 .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r4]
    have t3 : (f3 .GPR)[3]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r3]
    have t7 : (f3 .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have tk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← rk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr r4 r3 rk
    rw [← ptsN_eq_bytes 8 &stderr#64 pe]
    xstep Hc
    have u4 : (f3 .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, t4]
    have u3 : (f3 .GPR)[3]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, t3]
    have u6 : (f3 .GPR)[6]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t3]
    have u7 : (f3 .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, t7]
    have uk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← tk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr t4 t3 t7 tk
    generalize hG5 : f3 .GPR = G5 at *
    ihave ⟨⟨%w2, S0⟩, -⟩ := slots_succ.1 $$ S0
    rw [ptsN_eq_bytes 8 (sp - 32) w2]
    obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x403ddf#64 := ⟨_, rfl⟩
    have hs32 : G5[4]! - 8 = sp - 32 := by rw [u4]; bv_omega
    xstep Hc with S0 writes (bytesOf 8 ra3)
    iterate 5 (try rw [hs32]; try (subst hra3); mside)
    rw [bytesOf_qword ra3]
    have v4 : (f3 .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
    have v6 : (f3 .GPR)[6]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u6]
    have v7 : (f3 .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u7]
    have vk : ∀ i ∈ [3, 12, 13, 14, 15], (f3 .GPR)[i]! = G5[i]! := by
      intro i hi; rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    ihave Hs := slots_cat 224 18 (by bv_omega) $$ Hs Hg
    ihave ⟨Hx4, Hx⟩ := (slots_split (b := sp - 226064) 4 28012 (by bv_omega)).1 $$ Hx
    ihave Hdf := slots_cat (a := sp - 226064) (b := sp - 1968) 28012 242 (by bv_omega) $$ Hx Hs
    ihave Hdf := slots_mvk (b := sp - 32 - BitVec.ofNat 64 (8 * dfWx 0)) (k' := dfWx 0)
      (by unfold dfWx tsWx; bv_omega) (by unfold dfWx tsWx; rfl) $$ Hdf
    have M := disasm_function_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm)
      (pm := pm) (nj := 0) (p := p) (fi := fi fb) hcfg hrip rfl
      (by rw [v4]; bv_omega) (by rw [v4]; unfold dfWx tsWx; bv_omega) v6
    rw [v4, v7] at M
    ihave #Hpe' : ptsN &stderr#64 .discard rwPerm 8 pe $$ [Hpe]
    · iexact Hpe
    iapply M $$ HRt HΦ Hpe' Ho Hdf HW HG HJ S0
    iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hdf, HW, HG, HJ⟩ H0
    subst hra3
    clear M
    ihave S0 := xoe_slot $$ H0
    ihave Hdf := slots_mvk (a := sp - 32 - BitVec.ofNat 64 (8 * dfWx 0)) (b := sp - 226064)
      (k := dfWx 0) (k' := 28012 + 242) (by unfold dfWx tsWx; bv_omega) (by unfold dfWx tsWx; rfl) $$ Hdf
    ihave ⟨Hx, Hs⟩ := (slots_split (a := sp - 226064) (b := sp - 1968) 28012 242 (by bv_omega)).1 $$ Hdf
    ihave Hx := slots_cat (a := sp - 226096) (b := sp - 226064) 4 28012 (by bv_omega) $$ Hx4 Hx
    have w4 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; bv_omega
    have w3 : (f4 .GPR)[3]! = p := by rw [hk4 3 (by decide), vk 3 (by simp), u3]
    have wk : ∀ i ∈ [12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hi' := hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rw [hk4 i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide),
        vk i (by rcases hi' with rfl | rfl | rfl | rfl <;> simp), uk i hi]
    clear hk4 vk uk u3 u4 u6 u7 h44 hgpr v4 v6 v7 hs32
    xstep Hc
    have a4 : (f4 .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; (try rw [w4]); bv_omega
    have a3 : (f4 .GPR)[3]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, w3]
    have ak : ∀ i ∈ [12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← wk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr w4 w3 wk
    xstep Hc
    have b0 : (f4 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a3]
    have b4 : (f4 .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a4]
    have bk : ∀ i ∈ [12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← ak i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr a4 ak a3
    simp only [ptsN_eq_bytes]
    xstep Hc with S16 (v := Gr[3]!)
    iterate 2 (rw [b4]; mside)
    have c4 : (f4 .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b4]; bv_omega
    have c0 : (f4 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b0]
    have c3 : (f4 .GPR)[3]! = Gr[3]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have ck : ∀ i ∈ [12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← bk i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr b4 b0 bk
    xstep Hc with S8 (v := Gr[5]!)
    iterate 2 (rw [c4]; mside)
    have d4 : (f4 .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4]; bv_omega
    have d0 : (f4 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c0]
    have dk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c3] <;>
        first | rfl | exact ck _ (by decide)
    clear hgpr c4 c0 c3 ck
    xstep Hc with Hra (v := ra)
    · rw [d4]; exact hdat.load8 hfit
    · rw [d4]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : XRet Gr sp ra f4 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, d4]
      · intro i hi
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact dk _ (by decide)
    have e0 : (f4 .GPR)[0]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, d0]
    ihave S16 := ptsN_of_bytes $$ S16
    ihave S16 := slots_of_ptsN $$ S16
    ihave S8 := ptsN_of_bytes $$ S8
    ihave S8 := slots_of_ptsN $$ S8
    ihave Hs := slots_cat 242 1 (by bv_omega) $$ Hs S0
    ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs S24
    ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs S16
    ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs S8
    ihave #Hv := objAt_valOk $$ Ho
    iapply K $$ %f4 %hret [-Hra] Hra
    isplitl []
    · ipureintro; exact e0
    isplitl []
    · iexact Hv
    isplitl [Hs]
    · iexact Hs
    isplitl [HW]
    · iunfold rtWorld at HW; iexact HW
    iframe

end main

end SafeJIT.X86.Sep
