/-
`main`'s option loop head `0x401068` (`--no-jit`, `--jit-threshold=`, `--max-deopts=`) and the
whole loop from the latch `0x40105f`, by induction on the remaining arguments.
-/
import SafeJIT.X86.Sep.MainLat

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem mn_eax1 {r0 : BitVec 64} (h : BitVec.ofBool (BitVec.setWidth 32 r0 == 0) = 1#1) :
    r0.setWidth 32 = 0 := by
  refine Classical.byContradiction fun hc => ?_
  have : (BitVec.setWidth 32 r0 == 0) = false := by simpa using hc
  rw [this] at h; exact absurd h (by decide)

theorem mn_take_len {s p : List Byte} {n : Nat} (hp : p.length = n) (h : s.take n = p.take n) :
    n ≤ s.length := by
  have := congrArg List.length h
  simp only [List.length_take, hp, Nat.min_self] at this
  omega

section hd
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]
  [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds strncmp_spec.Stmt] [SafeJIT.Holds atoi_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401097`: `--max-deopts=`? -/
theorem mn_it1b {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401097#64)
    (hg : mnRg (f .GPR) S e1 c (mnHi c t.length) r av Gr[15]!)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64)
    (he : e1 ≠ 0 ∧ s.length < 2 ^ 47)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ □ cstrQ e1 .discard pa s -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF #He HO HR HW Hs HFr
  ihave #Htx := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have hm := mn_mW
  unfold cstrQ
  icases He with ⟨%h0s, #Hes⟩
  ihave #Hl := mn_lit (pm := pm) mn_ro_md mn_ne_md $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4010a9#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  have k6 : (f .GPR)[6]! = 0x4183b4#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]!.toNat = 13 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := mnMd) hcfg hrip h0s mn_ne_md k2 hpa hpm rfl
  rw [k4, k7, k6] at M
  iapply M $$ Htx Hes Hl H0
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r2, hgpr2, hr0⟩ - - H0
  rw [hra1] at hrip2
  have hg2 : mnRg (f2 .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    refine mnRg_of hg ?_ ?_
    · rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    · intro i hi
      rw [hgpr2, hgpr, e1']
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have h20 : (f2 .GPR)[0]! = r0 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear M hgpr2 k4 k6 k7 k2 a5 hgpr e1' hrip hG1 hG hg hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  have e20 : gpr32 f2 0 = r0.setWidth 32 := by simp only [gpr32, h20]
  ihave #He2 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [e20] at hrip
  split at hrip
  · rename_i hz
    have hk := mn_take_len (by decide) (hr0 (mn_eax1 hz))
    iapply mn_md hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc hk IH
      $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr
  iapply mn_it2 hpr' hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x40107d`: `--jit-threshold=`? -/
theorem mn_it1a {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40107d#64)
    (hg : mnRg (f .GPR) S e1 c (mnHi c t.length) r av Gr[15]!)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64)
    (he : e1 ≠ 0 ∧ s.length < 2 ^ 47)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ □ cstrQ e1 .discard pa s -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF #He HO HR HW Hs HFr
  ihave #Htx := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have hm := mn_mW
  unfold cstrQ
  icases He with ⟨%h0s, #Hes⟩
  ihave #Hl := mn_lit (pm := pm) mn_ro_thr mn_ne_thr $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40108f#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  have k6 : (f .GPR)[6]! = 0x4183a3#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]!.toNat = 16 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := mnThr) hcfg hrip h0s mn_ne_thr k2 hpa hpm rfl
  rw [k4, k7, k6] at M
  iapply M $$ Htx Hes Hl H0
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r2, hgpr2, hr0⟩ - - H0
  rw [hra1] at hrip2
  have hg2 : mnRg (f2 .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    refine mnRg_of hg ?_ ?_
    · rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    · intro i hi
      rw [hgpr2, hgpr, e1']
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have h20 : (f2 .GPR)[0]! = r0 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear M hgpr2 k4 k6 k7 k2 a5 hgpr e1' hrip hG1 hG hg hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  have e20 : gpr32 f2 0 = r0.setWidth 32 := by simp only [gpr32, h20]
  ihave #He2 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [e20] at hrip
  split at hrip
  · rename_i hz
    have hk := mn_take_len (by decide) (hr0 (mn_eax1 hz))
    iapply mn_thr hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc hk IH
      $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr
  iapply mn_it1b hpr' hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401068`: the loop head, `argv[i]` loaded into RBX and compared with `--no-jit`. -/
theorem mn_it {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401068#64)
    (hg : mnRg (f .GPR) S (f .GPR)[3]! c (mnHi c t.length) r av Gr[15]!)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa c ((e1, s) :: t) -∗ □ mnFA pa r -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  simp only [mnArgv]
  iintro #Hc #HV #HP #HC #HΦ #HA ⟨#Hq, %he, #He, #HT⟩ #HF HO HR HW Hs HFr
  ihave #Htx := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have hm := mn_mW
  unfold cstrQ
  icases He with ⟨%h0s, #Hes⟩
  ihave #Hl := mn_lit (pm := pm) mn_ro_nojit mn_ne_nojit $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hq (v := e1)
  all_goals (try (rw [hg.2.2.1]))
  all_goals (try (simp only [BitVec.add_zero]))
  all_goals (try (exact hdat.load8 hfit))
  all_goals (try (simpa using hdat.readable hfit hpa (n := 8) (off := 0) (by simp [qword])))
  all_goals (try (simpa using (huser 0 (by simp [qword])).canonical))
  have hg1 : mnRg (f .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    obtain ⟨g4, -, g5, g12, g13, g14, g15⟩ := hg
    rw [hgpr]
    simp (disch := decide) only [mnRg, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ⟨g4, trivial, g5, g12, g13, g14, g15⟩
  clear hgpr hG hg
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg1.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401079#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg1.2.1]
  have k6 : (f .GPR)[6]! = 0x41839a#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword ra1]; iexact Hr
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := mnNoJit) hcfg hrip h0s mn_ne_nojit hpa hpm rfl
  rw [k4, k7, k6] at M
  iapply M $$ Htx Hes Hl H0
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r2, hgpr2, -⟩ - - H0
  rw [hra1] at hrip2
  have hg2 : mnRg (f2 .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    refine mnRg_of hg1 ?_ ?_
    · rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    · intro i hi
      rw [hgpr2, hgpr, e1']
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  clear M hgpr2 k4 k6 k7 a5 hgpr e1' hrip hG1 hG hg1 hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  ihave #He0 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply mn_nj hcfg hrip (by rw [hgpr]; have h := hg2; rw [← hg2.2.1] at h; exact h) hc IH
      $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr
  iapply mn_it1a hpr' hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He0 HO HR HW Hs HFr

theorem mn_lat_nil {c : Addr} : c + 8#64 - mnHi c ([] : List (Addr × List Byte)).length = 0 := by
  simp only [mnHi, List.length_nil]; bv_omega

theorem mn_lat_ne {c : Addr} {n : Nat} (h : c.toNat + 8 * (n + 1 + 1) < 2 ^ 64) :
    c + 8#64 - mnHi c (n + 1) ≠ 0 := by
  simp only [mnHi]
  have h1 : (BitVec.ofNat 64 (8 * (n + 1 + 1))).toNat = 8 * (n + 1 + 1) := by
    simp only [BitVec.toNat_ofNat]; omega
  bv_omega

theorem mn_lat_hi {c : Addr} {n : Nat} (h : c.toNat + 8 * (n + 1 + 1) < 2 ^ 64) :
    mnHi c (n + 1) = mnHi (c + 8) n := by
  simp only [mnHi]
  have h1 : (BitVec.ofNat 64 (8 * (n + 1 + 1))).toNat = 8 * (n + 1 + 1) := by
    simp only [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 (8 * (n + 1))).toNat = 8 * (n + 1) := by
    simp only [BitVec.toNat_ofNat]; omega
  bv_omega

theorem mn_lat_c {c : Addr} {n : Nat} (h : c.toNat + 8 * (n + 1 + 1) < 2 ^ 64) :
    (c + 8).toNat + 8 * (n + 1) < 2 ^ 64 := by
  have : (c + 8).toNat = c.toNat + 8 := by bv_omega
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- The loop latch `0x40105f`, for every list of remaining arguments. -/
theorem mn_lat {E : CoPset} {Φ : Byte → IP} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av : Addr} {args : List (Addr × List Byte)}
    {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hpa : pa.r = true) :
    ∀ t, mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t := by
  intro t
  induction t with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro f c r hcfg hrip hg hc
      iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF HO HR HW Hs HFr
      generalize hG : f .GPR = G0 at *
      xstep Hc
      xstep Hc
      xstep Hc
      rw [hg.2.2.1, hg.2.2.2.1, mn_lat_nil, if_pos (by decide)] at hrip
      obtain ⟨g4, -, -, -, g13, g14, g15⟩ := hg
      iapply mn_exit hpr' hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g15)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g14) hal hsl hpa
        $$ Hc HV HP HC HΦ HA HF HO HR HW Hs HFr
    · intro f c r hcfg hrip hg hc
      iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF HO HR HW Hs HFr
      generalize hG : f .GPR = G0 at *
      xstep Hc
      xstep Hc
      have h0 : c + 8 - mnHi c ([] : List (Addr × List Byte)).length = 0 := mn_lat_nil
      rw [hg.2.2.1, hg.2.2.2.1, h0, if_neg (by decide)] at hrip
      xstep Hc
      obtain ⟨g4, -, -, -, g13, g14, g15⟩ := hg
      iapply mn_exit hpr' hcfg hrip
        (by rw [hgpr]; exact g4)
        (by rw [hgpr]; exact g15)
        (by rw [hgpr]; exact g13)
        (by rw [hgpr]; exact g14) hal hsl hpa
        $$ Hc HV HP HC HΦ HA HF HO HR HW Hs HFr
  | cons e t ih =>
    obtain ⟨e1, s⟩ := e
    refine ⟨?_, ?_⟩
    · intro f c r hcfg hrip hg hc
      simp only [List.length_cons] at hg hc
      iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF HO HR HW Hs HFr
      generalize hG : f .GPR = G0 at *
      xstep Hc
      xstep Hc
      xstep Hc
      rw [hg.2.2.1, hg.2.2.2.1, if_neg (mn_nz (mn_lat_ne hc))] at hrip
      obtain ⟨g4, -, g5, g12, g13, g14, g15⟩ := hg
      have hg' : mnRg (f .GPR) S (f .GPR)[3]! (c + 8) (mnHi (c + 8) t.length) r av Gr[15]! := by
        rw [hgpr]
        simp (disch := decide) only [mnRg, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact ⟨g4, trivial, by rw [g5]; rfl, by rw [g12, mn_lat_hi hc], g13, g14, g15⟩
      iapply mn_it hpr' hcfg hrip hg' hal hsl hpa (mn_lat_c hc) ih
        $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr
    · intro f c r hcfg hrip hg hc
      simp only [List.length_cons] at hg hc
      iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF HO HR HW Hs HFr
      generalize hG : f .GPR = G0 at *
      xstep Hc
      xstep Hc
      have h0 : c + 8 - mnHi c (t.length + 1) ≠ 0 := mn_lat_ne hc
      rw [hg.2.2.1, hg.2.2.2.1, if_pos (mn_z h0)] at hrip
      obtain ⟨g4, g3, g5, g12, g13, g14, g15⟩ := hg
      have hg' : mnRg (f .GPR) S (f .GPR)[3]! (c + 8) (mnHi (c + 8) t.length) r av Gr[15]! := by
        rw [hgpr]
        simp (disch := decide) only [mnRg, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact ⟨g4, trivial, g5, by rw [g12, mn_lat_hi hc], g13, g14, g15⟩
      iapply mn_it hpr' hcfg hrip hg' hal hsl hpa (mn_lat_c hc) ih
        $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr

end hd

end SafeJIT.X86.Sep
