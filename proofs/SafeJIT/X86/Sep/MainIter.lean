/-
One step of `main`'s option loop (`0x401068`): compare `argv[i]` with the options and either
record it (`--no-jit`, `--jit-threshold=N`, `--max-deopts=N`, the script) or call `usage`.
-/
import SafeJIT.X86.Sep.MainLoop
import SafeJIT.X86.Sep.Intf.Strcmp
import SafeJIT.X86.Sep.Intf.Strncmp
import SafeJIT.X86.Sep.Intf.Strtol

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The registers the option loop keeps: RSP, RBX (`argv[i]`), RBP (`&argv[i]`), R12 (the end
of `argv`), R13 (the script so far), R14 (`argv`) and R15. -/
def mnRg (Gv : Vector (BitVec 64) 16) (S e1 c hi r av g15 : BitVec 64) : Prop :=
  Gv[4]! = S - 40 ∧ Gv[3]! = e1 ∧ Gv[5]! = c ∧ Gv[12]! = hi ∧ Gv[13]! = r ∧ Gv[14]! = av ∧
    Gv[15]! = g15

theorem mnRg_of {Gv Gv' : Vector (BitVec 64) 16} {S e1 c hi r av g15 : BitVec 64}
    (h : mnRg Gv S e1 c hi r av g15) (h4 : Gv'[4]! = S - 40)
    (h' : ∀ i ∈ [3, 5, 12, 13, 14, 15], Gv'[i]! = Gv[i]!) : mnRg Gv' S e1 c hi r av g15 := by
  obtain ⟨_, h3, h5, h12, h13, h14, h15⟩ := h
  refine ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h' 3 (by decide), h3]
  · rw [h' 5 (by decide), h5]
  · rw [h' 12 (by decide), h12]
  · rw [h' 13 (by decide), h13]
  · rw [h' 14 (by decide), h14]
  · rw [h' 15 (by decide), h15]

/-- `argv`'s end, `8 * (n + 1)` bytes past `c`. -/
abbrev mnHi (c : Addr) (n : Nat) : Addr := c + BitVec.ofNat 64 (8 * (n + 1))

/-- The loop latch `0x40105f` (`RBP` at the current argument, `t` the arguments after it), and
`--trace-jit`'s copy of it at `0x4010d1` (`RBP` already advanced). -/
def mnLatP (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (pm pa : Perm) (av : Addr) (args : List (Addr × List Byte))
    (fd0 af0 : BitVec 32) (pos0 : Nat) (t : List (Addr × List Byte)) : Prop :=
  (∀ (f : Regs) (c r : Addr), Cfg f → f .RIP = 0x40105f#64 →
    mnRg (f .GPR) S (f .GPR)[3]! c (mnHi c t.length) r av Gr[15]! →
    c.toNat + 8 * (t.length + 1) < 2 ^ 64 →
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) ∧
  (∀ (f : Regs) (c r : Addr), Cfg f → f .RIP = 0x4010d1#64 →
    mnRg (f .GPR) S (f .GPR)[3]! (c + 8) (mnHi c t.length) r av Gr[15]! →
    c.toNat + 8 * (t.length + 1) < 2 ^ 64 →
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnArgv pa (c + 8) t -∗ □ mnFA pa r -∗ optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

omit HG J in
theorem mn_lit {pm : Perm} {a : Addr} {s : List Byte} (h : RoHas a (s ++ [0])) (h0 : 0 ∉ s) :
    roImg pm ⊢ cstrQ a .discard pm s := by
  iintro #H; unfold cstrQ; isplitl []; · ipureintro; exact h0
  iapply roImg_bytes h $$ H

theorem mn_ne_tr : (0 : Byte) ∉ sTr := by decide
theorem mn_ne_dj : (0 : Byte) ∉ sDj := by decide
theorem mn_ne_db : (0 : Byte) ∉ sDb := by decide
theorem mn_ne_nojit : (0 : Byte) ∉ mnNoJit := by decide
theorem mn_ne_thr : (0 : Byte) ∉ mnThr := by decide
theorem mn_ne_md : (0 : Byte) ∉ mnMd := by decide

theorem mn_eax {r0 : BitVec 64} (h : ¬ BitVec.ofBool (BitVec.setWidth 32 r0 == 0) = 0#1) :
    r0.setWidth 32 = 0 := by
  refine Classical.byContradiction fun hc => h ?_
  have : (BitVec.setWidth 32 r0 == 0) = false := by simpa using hc
  rw [this]; rfl

set_option hygiene false in
macro "mnside1" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)

section it
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]
  [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds strncmp_spec.Stmt] [SafeJIT.Holds atoi_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401240`: the script, unless it starts with `-` or a script was already given. -/
theorem mn_it5 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401240#64)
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
  have hm := mn_mW
  unfold cstrQ
  icases He with ⟨%h0s, #Hes⟩
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hes (v := (s ++ [0]).getD 0 0)
  all_goals try rw [hg.2.1]
  all_goals try simp only [BitVec.add_zero]
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load1 (i := 0) (by simp)
  · simpa using hdat.readable hfit hpa (n := 1) (off := 0) (by simp)
  generalize hv : (s ++ [0]).getD 0 0 = b0 at *
  xstep Hc
  split at hrip
  · unfold optSt
    icases HO with ⟨%b, %thr, %md, %tj, %dj, %db, -, Ht, Hm, -, -, -⟩
    ihave #HΦ2 := HΦ $$ %(2 : Byte)
    iapply mn_usage hcfg hrip (by rw [hgpr]; exact hg.1) (by rw [hgpr]; exact hg.2.2.2.2.2.1)
      hal hsl hpa $$ Hc HC HA Hs Ht Hm HW HΦ2
  xstep Hc
  xstep Hc
  rw [hg.2.2.2.2.1] at hrip
  unfold mnFA
  icases HF with (%hr0 | ⟨%s', %hs', #Hn⟩)
  · subst hr0
    rw [if_neg (by decide)] at hrip
    ihave #HF2 : mnFA pa e1 $$ []
    · unfold mnFA; iright; iexists s; isplitl []; · ipureintro; exact ⟨he.1, he.2⟩
      unfold cstrQ; isplitl []; · ipureintro; exact h0s
      iexact Hes
    xstep Hc
    xstep Hc
    have hg' : mnRg (f .GPR) S (f .GPR)[3]! c (mnHi c t.length) e1 av Gr[15]! := by
      obtain ⟨g4, g3, g5, g12, -, g14, g15⟩ := hg
      rw [hgpr]
      simp (disch := decide) only [mnRg, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact ⟨g4, trivial, g5, g12, g3, g14, g15⟩
    iapply IH.1 f c e1 hcfg hrip hg' hc $$ Hc HV HP HC HΦ HA HT HF2 HO HR HW Hs HFr
  · obtain ⟨hr, -⟩ := hs'
    rw [if_pos (mn_z hr)] at hrip
    unfold optSt
    icases HO with ⟨%b, %thr, %md, %tj, %dj, %db, -, Ht, Hm, -, -, -⟩
    ihave #HΦ2 := HΦ $$ %(2 : Byte)
    iapply mn_usage hcfg hrip (by rw [hgpr]; exact hg.1) (by rw [hgpr]; exact hg.2.2.2.2.2.1)
      hal hsl hpa $$ Hc HC HA Hs Ht Hm HW HΦ2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401220`: not `--dump-bytecode`. -/
theorem mn_it4 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401220#64)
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
  ihave #Hl := mn_lit (pm := pm) mn_ro_db mn_ne_db $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40122d#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  have k6 : (f .GPR)[6]! = 0x4183d9#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := sDb) hcfg hrip h0s mn_ne_db hpa hpm rfl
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
  clear M hgpr2 k4 k6 k7 a5 hgpr e1' hrip hG1 hG hg hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  have e20 : gpr32 f2 0 = r0.setWidth 32 := by simp only [gpr32, h20]
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [e20] at hrip
  split at hrip
  rotate_left
  · rename_i hz
    clear hr0
    unfold optSt
    icases HO with ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩
    ihave Hdb : bytesQ &opt+0xe#64 (.own 1) rwPerm (bytesOf 1 db) $$ [Hdb]
    · rw [← ptsN_eq_bytes]; iexact Hdb
    xstep Hc with Hdb writes (bytesOf 1 1#8)
    all_goals (try mnside1)
    xstep Hc
    ihave Hdb : ptsN &opt+0xe#64 (.own 1) rwPerm 1 1#8 $$ [Hdb]
    · rw [ptsN_eq_bytes]; iexact Hdb
    ihave HO : optSt $$ [Hb Ht Hm Htj Hdj Hdb]
    · unfold optSt; iexists _, _, _, _, _, _; iframe
    have hg3 : mnRg (f2 .GPR) S (f2 .GPR)[3]! c (mnHi c t.length) r av Gr[15]! := by
      rw [hgpr]; have h := hg2; rw [← hg2.2.1] at h; exact h
    iapply IH.1 f2 c r hcfg hrip hg3 hc $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr
  ihave #He2 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  iapply mn_it5 hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x4011e8`: not `--dump-jit`. -/
theorem mn_it3 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4011e8#64)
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
  ihave #Hl := mn_lit (pm := pm) mn_ro_dj mn_ne_dj $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4011f5#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  have k6 : (f .GPR)[6]! = 0x4183ce#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := sDj) hcfg hrip h0s mn_ne_dj hpa hpm rfl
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
  clear M hgpr2 k4 k6 k7 a5 hgpr e1' hrip hG1 hG hg hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  have e20 : gpr32 f2 0 = r0.setWidth 32 := by simp only [gpr32, h20]
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [e20] at hrip
  split at hrip
  rotate_left
  · rename_i hz
    clear hr0
    unfold optSt
    icases HO with ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩
    ihave Hdj : bytesQ &opt+0xd#64 (.own 1) rwPerm (bytesOf 1 dj) $$ [Hdj]
    · rw [← ptsN_eq_bytes]; iexact Hdj
    xstep Hc with Hdj writes (bytesOf 1 1#8)
    all_goals (try mnside1)
    xstep Hc
    ihave Hdj : ptsN &opt+0xd#64 (.own 1) rwPerm 1 1#8 $$ [Hdj]
    · rw [ptsN_eq_bytes]; iexact Hdj
    ihave HO : optSt $$ [Hb Ht Hm Htj Hdj Hdb]
    · unfold optSt; iexists _, _, _, _, _, _; iframe
    have hg3 : mnRg (f2 .GPR) S (f2 .GPR)[3]! c (mnHi c t.length) r av Gr[15]! := by
      rw [hgpr]; have h := hg2; rw [← hg2.2.1] at h; exact h
    iapply IH.1 f2 c r hcfg hrip hg3 hc $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr
  ihave #He2 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  iapply mn_it4 hpr' hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x4010b1`: not `--trace-jit`, `--dump-jit` or `--dump-bytecode`, so the script (or
`usage`). -/
theorem mn_it2 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av c r e1 : Addr} {args t : List (Addr × List Byte)}
    {s : List Byte} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4010b1#64)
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
  ihave #Hl := mn_lit (pm := pm) mn_ro_tr mn_ne_tr $$ HI
  unfold cstrQ
  icases Hl with ⟨-, #Hl⟩
  ihave ⟨HL, Hk, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1' := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1']; simp (disch := decide) only [vector_set!_getElem!_ne, hg.1]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4010be#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = e1 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hg.2.1]
  have k6 : (f .GPR)[6]! = 0x4183c2#64 := by
    rw [hgpr, e1']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := s) (sb := sTr) hcfg hrip h0s mn_ne_tr hpa hpm rfl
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
  clear M hgpr2 k4 k6 k7 a5 hgpr e1' hrip hG1 hG hg hcfg
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL Hk H0]
  · iframe HL Hk H0
  have e20 : gpr32 f2 0 = r0.setWidth 32 := by simp only [gpr32, h20]
  generalize hG : f2 .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [e20] at hrip
  split at hrip
  rotate_left
  · rename_i hz
    clear hr0
    unfold optSt
    icases HO with ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩
    xstep Hc
    obtain ⟨g4, -, g5, g12, g13, g14, g15⟩ := hg2
    have hg3 : mnRg (f2 .GPR) S (f2 .GPR)[3]! (c + 8) (mnHi c t.length) r av Gr[15]! := by
      rw [hgpr]
      simp (disch := decide) only [mnRg, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact ⟨g4, trivial, by rw [g5]; rfl, g12, g13, g14, g15⟩
    clear hgpr hG
    generalize hG : f2 .GPR = G0 at *
    ihave Htj : bytesQ &opt+0xc#64 (.own 1) rwPerm (bytesOf 1 tj) $$ [Htj]
    · rw [← ptsN_eq_bytes]; iexact Htj
    xstep Hc with Htj writes (bytesOf 1 1#8)
    all_goals (try mnside1)
    ihave Htj : ptsN &opt+0xc#64 (.own 1) rwPerm 1 1#8 $$ [Htj]
    · rw [ptsN_eq_bytes]; iexact Htj
    ihave HO : optSt $$ [Hb Ht Hm Htj Hdj Hdb]
    · unfold optSt; iexists _, _, _, _, _, _; iframe
    iapply IH.2 f2 c r hcfg hrip (by rw [hgpr]; exact hg3) hc $$ Hc HV HP HC HΦ HA HT HF HO HR HW Hs HFr
  ihave #He2 : cstrQ e1 .discard pa s $$ []
  · unfold cstrQ; isplitl []; · ipureintro; exact h0s
    iexact Hes
  iapply mn_it3 hpr' hcfg hrip (by rw [hgpr]; exact hg2) hal hsl hpa hc he IH
    $$ Hc HV HP HC HΦ HA HT HF He2 HO HR HW Hs HFr

end it

end SafeJIT.X86.Sep
