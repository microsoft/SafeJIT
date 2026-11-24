/-
The end of `main`'s option loop (`0x4010e0`): no script means `usage`; with `opt.jit` set,
`jit_supported()` (which is `return 1` on x86); then `mn_open`.
-/
import SafeJIT.X86.Sep.MainOpen

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The script argument found so far (R13): none, or a C string. -/
def mnFA (pa : Perm) (r : Addr) : IP :=
  iprop(⌜r = 0⌝ ∨ ∃ s : List Byte, ⌜r ≠ 0 ∧ s.length < 2 ^ 47⌝ ∗ cstrQ r .discard pa s)

instance {pa r} : Persistent (mnFA (G := G) pa r) := by unfold mnFA cstrQ; infer_instance

/-- What `main`'s option loop leaves alone. -/
abbrev mnFr (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (fd0 af0 : BitVec 32) (pos0 : Nat) : IP :=
  iprop(fileAt fopenSlot fd0 0 af0 pos0 ∗ vmVars ∗ globalsInv ∗ cpVars ∗ joinSt 0 ∗ cdIs 0 ∗
    mnSaved S Gr ∗ mnK E Φ S ra dq' pm' Gr)

theorem mn_nz {r : BitVec 64} (h : r ≠ 0) : ¬ BitVec.ofBool (r == 0) = 1#1 := by
  cases hb : (r == 0) <;> simp_all

theorem mn_z {w : Nat} {b : BitVec w} (h : b ≠ 0) : BitVec.ofBool (b == 0) = 0#1 := by
  cases hb : (b == 0) <;> simp_all

omit G HG J in
theorem mn_optOb_ok (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)) :
    (optOb b thr md tj dj db).length = 16 := by
  simp [optOb, bytesOf]

omit HG J in
theorem mn_opt_bytes {b tj dj db : BitVec (8 * 1)} {thr md : BitVec (8 * 4)} :
    ⊢ ptsN &opt#64 (.own 1) rwPerm 1 b -∗ ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr -∗
      ptsN &opt+0x8#64 (.own 1) rwPerm 4 md -∗ ptsN &opt+0xc#64 (.own 1) rwPerm 1 tj -∗
      ptsN &opt+0xd#64 (.own 1) rwPerm 1 dj -∗ ptsN &opt+0xe#64 (.own 1) rwPerm 1 db -∗ optRest -∗
      bytesAt &opt#64 rwPerm (optOb b thr md tj dj db) := by
  unfold optRest optOb
  simp only [ptsN_eq_bytes]
  iintro Hb Ht Hm Htj Hdj Hdb ⟨H1, H2⟩
  iapply (bytesQ_append _ _ _).2; isplitl [Hb]; · iexact Hb
  rw [show (&opt#64 : Addr) + BitVec.ofNat 64 (bytesOf 1 b).length = &opt+0x1#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [H1]; · iexact H1
  rw [show (&opt+0x1#64 : Addr) + BitVec.ofNat 64 [(0 : Byte), 0, 0].length = &opt+0x4#64 by rfl]
  iapply (bytesQ_append _ _ _).2; isplitl [Ht]; · iexact Ht
  rw [show (&opt+0x4#64 : Addr) + BitVec.ofNat 64 (bytesOf 4 thr).length = &opt+0x8#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [Hm]; · iexact Hm
  rw [show (&opt+0x8#64 : Addr) + BitVec.ofNat 64 (bytesOf 4 md).length = &opt+0xc#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [Htj]; · iexact Htj
  rw [show (&opt+0xc#64 : Addr) + BitVec.ofNat 64 (bytesOf 1 tj).length = &opt+0xd#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [Hdj]; · iexact Hdj
  rw [show (&opt+0xd#64 : Addr) + BitVec.ofNat 64 (bytesOf 1 dj).length = &opt+0xe#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [Hdb]; · iexact Hdb
  rw [show (&opt+0xe#64 : Addr) + BitVec.ofNat 64 (bytesOf 1 db).length = &opt+0xf#64 by simp]
  iexact H2

section ex
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]

/-- `0x4010f6`: make `opt` read-only, then `mn_open`. -/
theorem mn_tail {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {r : Addr} {s : List Byte}
    {b tj dj db : BitVec (8 * 1)} {thr md : BitVec (8 * 4)} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4010f6#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!) (h13 : (f .GPR)[13]! = r)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hpa : pa.r = true) (hr : r ≠ 0) (hsn : s.length < 2 ^ 47) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ cstrQ r .discard pa s -∗ ptsN &opt#64 (.own 1) rwPerm 1 b -∗
      ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr -∗ ptsN &opt+0x8#64 (.own 1) rwPerm 4 md -∗
      ptsN &opt+0xc#64 (.own 1) rwPerm 1 tj -∗ ptsN &opt+0xd#64 (.own 1) rwPerm 1 dj -∗
      ptsN &opt+0xe#64 (.own 1) rwPerm 1 db -∗ optRest -∗ rtWorld -∗ slots (mnLo S) (mW + 1) -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ vmVars -∗ globalsInv -∗ cpVars -∗ joinSt 0 -∗ cdIs 0 -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #Hn Hb Ht Hm Htj Hdj Hdb HR HW Hs HFo Hvv HGl Hcv HJ HD HS K
  ihave HO := mn_opt_bytes $$ Hb Ht Hm Htj Hdj Hdb HR
  imod bytesQ_persist _ _ _ $$ HO with #HO
  iapply mn_open hpr' hcfg hrip h4 h15 h13 hal hsl (mn_optOb_ok b thr md tj dj db) hpa hsn hr $$
    Hc HV HP HC HΦ HO Hn HFo Hvv HW HGl Hcv HJ HD Hs HS K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x4010e0`: the end of the option loop. -/
theorem mn_exit {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pa : Perm} {av r : Addr} {args : List (Addr × List Byte)}
    {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4010e0#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!) (h13 : (f .GPR)[13]! = r)
    (h14 : (f .GPR)[14]! = av) (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hpa : pa.r = true) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ mnArgv pa av args -∗ □ mnFA pa r -∗ optSt -∗ optRest -∗ rtWorld -∗
      slots (mnLo S) (mW + 1) -∗ mnFr E Φ S ra dq' pm' Gr fd0 af0 pos0 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold optSt
  iintro #Hc #HV #HP #HC #HΦ #HA #HF ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ HR HW Hs
    ⟨HFo, Hvv, HGl, Hcv, HJ, HD, HS, K⟩
  ihave #Htx := rtCtx_text $$ HC
  ihave #HΦ2 := HΦ $$ %(2 : Byte)
  have hm := mn_mW
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  rw [h13] at hrip
  have l4 : (f .GPR)[4]! = S - 40 := by rw [hgpr]; exact h4
  have l13 : (f .GPR)[13]! = r := by rw [hgpr]; exact h13
  have l14 : (f .GPR)[14]! = av := by rw [hgpr]; exact h14
  have l15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact h15
  unfold mnFA
  icases HF with (%hr0 | ⟨%s, %hs, #Hn⟩)
  · subst hr0; rw [if_pos (by decide)] at hrip
    iapply mn_usage hcfg hrip l4 l14 hal hsl hpa $$ Hc HC HA Hs Ht Hm HW HΦ2
  obtain ⟨hr, hsn⟩ := hs
  rw [if_neg (mn_nz hr)] at hrip
  clear hzf hsf hpf hcf hof hgpr hG
  generalize hG : f .GPR = Gr0 at *
  ihave Hb : bytesQ &opt#64 (.own 1) rwPerm (bytesOf 1 b) $$ [Hb]
  · rw [← ptsN_eq_bytes]; iexact Hb
  xstep Hc with Hb (v := b)
  all_goals (try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf])))
  all_goals (try (have := hdat.load1 (i := 0) (by simp [bytesOf]); simp [bytesOf] at this; simpa using this))
  xstep Hc
  have l4 : (f .GPR)[4]! = S - 40 := by rw [hgpr]; exact l4
  have l13 : (f .GPR)[13]! = r := by rw [hgpr]; exact l13
  have l14 : (f .GPR)[14]! = av := by rw [hgpr]; exact l14
  have l15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact l15
  ihave Hb : ptsN &opt#64 (.own 1) rwPerm 1 b $$ [Hb]
  · rw [ptsN_eq_bytes]; iexact Hb
  by_cases hb : b = 0
  · subst hb
    rw [if_neg (by decide)] at hrip
    clear hzf hsf hpf hcf hof hgpr hG
    iapply mn_tail hpr' hcfg hrip l4 l15 l13 hal hsl hpa hr hsn $$ Hc HV HP HC HΦ Hn Hb Ht Hm
      Htj Hdj Hdb HR HW Hs HFo Hvv HGl Hcv HJ HD HS K
  rw [if_pos (mn_z hb)] at hrip
  clear hzf hsf hpf hcf hof hgpr hG
  -- jit_supported()
  ihave #Hj := mn_js_code $$ Htx
  ihave ⟨HL, H0, Hr⟩ := (mn_take 0 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by rw [l4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401257#64 := ⟨_, rfl⟩
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  ihave Hr : bytesAt (S - 48) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have e2 := hgpr
  clear_stale
  generalize hG2 : f .GPR = G2 at *
  xstep Hj
  xstep Hj with Hr (v := ra1)
  all_goals (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, k4]))
  all_goals (try (exact hdat.load8 hfit))
  all_goals (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  rw [hra1] at hrip
  have q : ∀ i, i ≠ 0 → i ≠ 4 → i < 16 → (f .GPR)[i]! = G1[i]! := by
    intro i h0 h4 hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), e2,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
  have j4 : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k4]; bv_omega
  have j13 : (f .GPR)[13]! = r := (q 13 (by decide) (by decide) (by decide)).trans l13
  have j15 : (f .GPR)[15]! = Gr[15]! := (q 15 (by decide) (by decide) (by decide)).trans l15
  have j0 : (f .GPR)[0]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear q
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  rw [j0, if_pos (by decide)] at hrip
  ihave Hr := mn_slot $$ Hr
  ihave Hs := (mn_take 0 (by omega) hsl).2 $$ [HL H0 Hr]
  · iframe HL H0 Hr
  iapply mn_tail hpr' hcfg hrip (by rw [hgpr]; exact j4) (by rw [hgpr]; exact j15) (by rw [hgpr]; exact j13)
    hal hsl hpa hr hsn $$ Hc HV HP HC HΦ Hn Hb Ht Hm Htj Hdj Hdb HR HW Hs HFo Hvv HGl Hcv HJ HD HS K

end ex

end SafeJIT.X86.Sep
