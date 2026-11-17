/-
`main`'s option loop: the `--jit-threshold=`/`--max-deopts=` (`atoi`) and `--no-jit` arms, the
loop head `0x401068` and the latch `0x40105f`, by induction on the remaining arguments.
-/
import SafeJITX86.Sep.MainIter

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option hygiene false in
macro "mnside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

set_option hygiene false in
macro "mnside1" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)

section lat
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]
  [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds strncmp_spec.Stmt] [SafeJIT.Holds atoi_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x4011d0`: `--jit-threshold=N`, `opt.jit_threshold = atoi(arg + 16)`. -/
theorem mn_thr {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4011d0#64)
    (hg : mnRg (f .GPR) S e1 c (mnHi c t.length) r av Gr[15]!)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64) (hnd : ∀ x ∈ t, ¬ Dbg x.2)
    (hk : 16 ≤ s.length)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ □ cstrQ e1 .discard pa s -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF #He HO HR HW Hs HFr
  ihave #Htx := rtCtx_text $$ HC
  have hm := mn_mW
  ihave #Hd := cstr_drop 16 hk $$ He
  unfold optSt
  icases HO with ⟨%b, %thr, %md, Hb, Ht, Hm⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Her, HAl, HH, Hbn, Hed, Hsd⟩
  ihave ⟨HL, H6, Hr⟩ := (mn_take 6 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 6) = S - 48 - 48 from rfl]
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4011d9#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 + BitVec.ofNat 64 16 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := atoi_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (ps := pa) (str := s.drop 16) hcfg hrip rfl hpa
  rw [k4, k7] at M
  iapply M $$ Htx H6 Her Hd H0
  iintro %f2 %hx ⟨H6, Her, -⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have hg2 : mnRg (f2 .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    refine mnRg_of hg (by rw [h41]; bv_omega) ?_
    intro i hi
    have hcs' := hcs i (by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved])
    rw [hcs', hgpr, e1']
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear M hgpr k4 k7 a5 e1' hG1 hG hg hcs h41
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 6 (by omega) hsl).2 $$ [HL H6 H0]
  · iframe HL H6 H0
  ihave Ht : bytesQ &opt+0x4#64 (.own 1) rwPerm (bytesOf 4 thr) $$ [Ht]
  · rw [← ptsN_eq_bytes]; iexact Ht
  generalize hG : f2 .GPR = G0 at *
  have e0 : gpr32 f2 0 = G0[0]!.setWidth 32 := by simp only [gpr32, hG]
  xstep Hc with Ht writes (bytesOf 4 (G0[0]!.setWidth 32))
  all_goals (try rw [e0])
  all_goals (try mnside4)
  xstep Hc
  ihave Ht : ptsN &opt+0x4#64 (.own 1) rwPerm 4 (G0[0]!.setWidth 32) $$ [Ht]
  · rw [ptsN_eq_bytes]; iexact Ht
  ihave HO : optSt $$ [Hb Ht Hm]
  · unfold optSt; iexists b, _, md; iframe
  ihave HW := mnW_mk $$ Hos HSt Her HAl HH Hbn Hed Hsd
  have hg3 : mnRg (f2 .GPR) S (f2 .GPR)[3]! c (mnHi c t.length) r av Gr[15]! := by
    rw [hgpr]; have h := hg2; rw [← hg2.2.1] at h; exact h
  iapply IH f2 c r hcfg hrip hg3 hc hnd $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401208`: `--max-deopts=N`, `opt.max_deopts = atoi(arg + 13)`. -/
theorem mn_md {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401208#64)
    (hg : mnRg (f .GPR) S e1 c (mnHi c t.length) r av Gr[15]!)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64) (hnd : ∀ x ∈ t, ¬ Dbg x.2)
    (hk : 13 ≤ s.length)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ □ cstrQ e1 .discard pa s -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF #He HO HR HW Hs HFr
  ihave #Htx := rtCtx_text $$ HC
  have hm := mn_mW
  ihave #Hd := cstr_drop 13 hk $$ He
  unfold optSt
  icases HO with ⟨%b, %thr, %md, Hb, Ht, Hm⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Her, HAl, HH, Hbn, Hed, Hsd⟩
  ihave ⟨HL, H6, Hr⟩ := (mn_take 6 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 6) = S - 48 - 48 from rfl]
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401211#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 + BitVec.ofNat 64 13 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := atoi_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (ps := pa) (str := s.drop 13) hcfg hrip rfl hpa
  rw [k4, k7] at M
  iapply M $$ Htx H6 Her Hd H0
  iintro %f2 %hx ⟨H6, Her, -⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have hg2 : mnRg (f2 .GPR) S e1 c (mnHi c t.length) r av Gr[15]! := by
    refine mnRg_of hg (by rw [h41]; bv_omega) ?_
    intro i hi
    have hcs' := hcs i (by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved])
    rw [hcs', hgpr, e1']
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear M hgpr k4 k7 a5 e1' hG1 hG hg hcs h41
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 6 (by omega) hsl).2 $$ [HL H6 H0]
  · iframe HL H6 H0
  ihave Hm : bytesQ &opt+0x8#64 (.own 1) rwPerm (bytesOf 4 md) $$ [Hm]
  · rw [← ptsN_eq_bytes]; iexact Hm
  generalize hG : f2 .GPR = G0 at *
  have e0 : gpr32 f2 0 = G0[0]!.setWidth 32 := by simp only [gpr32, hG]
  xstep Hc with Hm writes (bytesOf 4 (G0[0]!.setWidth 32))
  all_goals (try rw [e0])
  all_goals (try mnside4)
  xstep Hc
  ihave Hm : ptsN &opt+0x8#64 (.own 1) rwPerm 4 (G0[0]!.setWidth 32) $$ [Hm]
  · rw [ptsN_eq_bytes]; iexact Hm
  ihave HO : optSt $$ [Hb Ht Hm]
  · unfold optSt; iexists b, thr, _; iframe
  ihave HW := mnW_mk $$ Hos HSt Her HAl HH Hbn Hed Hsd
  have hg3 : mnRg (f2 .GPR) S (f2 .GPR)[3]! c (mnHi c t.length) r av Gr[15]! := by
    rw [hgpr]; have h := hg2; rw [← hg2.2.1] at h; exact h
  iapply IH f2 c r hcfg hrip hg3 hc hnd $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr

/-- `0x401058`: `--no-jit`, `opt.no_jit = 0`. -/
theorem mn_nj {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r : Addr} {args t : List (Addr × List Byte)}
    {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401058#64)
    (hg : mnRg (f .GPR) S (f .GPR)[3]! c (mnHi c t.length) r av Gr[15]!)
    (hc : c.toNat + 8 * (t.length + 1) < 2 ^ 64) (hnd : ∀ x ∈ t, ¬ Dbg x.2)
    (IH : mnLatP E Φ S ra dq' pm' Gr pm pa av args fd0 af0 pos0 t) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗
      optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HA #HT #HF HO HR HW Hs HFr
  unfold optSt
  icases HO with ⟨%b, %thr, %md, Hb, Ht, Hm⟩
  ihave Hb : bytesQ &opt#64 (.own 1) rwPerm (bytesOf 1 b) $$ [Hb]
  · rw [← ptsN_eq_bytes]; iexact Hb
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hb writes (bytesOf 1 0#8)
  all_goals (try mnside1)
  ihave Hb : ptsN &opt#64 (.own 1) rwPerm 1 0#8 $$ [Hb]
  · rw [ptsN_eq_bytes]; iexact Hb
  ihave HO : optSt $$ [Hb Ht Hm]
  · unfold optSt; iexists _, thr, md; iframe
  iapply IH f c r hcfg hrip (by rw [hgpr]; exact hg) hc hnd $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr

end lat

end SafeJIT.X86.Sep
