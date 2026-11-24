import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.PropIndex
import SafeJIT.X86.Sep.Globals
import SafeJIT.Sep.Model.SetElem
import SafeJIT.X86.Sep.Intf.Runtime

set_option linter.unusedSectionVars false
/-! `prop_index` and `vm_init` in separation logic. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def piCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x31, 0xdb, 0x48, 0x83, 0xec, 0x08, 0x44,
   0x8b, 0x2d, 0xba, 0xd3, 0x03, 0x00, 0x4d, 0x63, 0xe5, 0x45, 0x85, 0xed, 0x7f, 0x0b, 0xeb, 0x39,
   0x48, 0x83, 0xc3, 0x01, 0x4c, 0x39, 0xe3, 0x74, 0x27, 0x48, 0x8b, 0x3c, 0xdd, 0x40, 0xd3, 0x43,
   0x00, 0x48, 0x89, 0xee, 0xe8, 0x27, 0x2e, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xe3, 0x48, 0x83, 0xc4,
   0x08, 0x41, 0x89, 0xdd, 0x44, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x66, 0x90,
   0x41, 0x81, 0xfd, 0x00, 0x10, 0x00, 0x00, 0x74, 0x20, 0x41, 0x8d, 0x45, 0x01, 0x4a, 0x89, 0x2c,
   0xe5, 0x40, 0xd3, 0x43, 0x00, 0x89, 0x05, 0x65, 0xd3, 0x03, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x44,
   0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0xbf, 0xb8, 0x84, 0x41, 0x00, 0x31, 0xc0,
   0xe8, 0xdb, 0xdf, 0xff, 0xff]

variable [G : EngineGS]

theorem npropsA_x86 : (npropsA : Addr) = 0x445360#64 := rfl
theorem propNamesA_x86 : (propNamesA : Addr) = 0x43d340#64 := rfl

theorem pi_code : textCode ⊢ codeAt 0x407f90#64 piCode := textCode_code (by decide +kernel)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]

/-- `propsInv` with `N` names. -/
def piAt (N : Nat) : IP := iprop(⌜N ≤ 4096⌝ ∗ ptsN npropsA (.own 1) rwPerm 4 (BitVec.ofNat 32 N) ∗
  (□ ∀ i, ⌜i < N⌝ → propName i) ∗ anyBytes (propNamesA + BitVec.ofNat 64 (8 * N)) (8 * (4096 - N)))

theorem pi_inv : propsInv ⊣⊢ ∃ N, piAt N := .rfl

/-- `prop_index`'s continuation. -/
abbrev piK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(∃ i : Nat,
    ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i⌝ ∗ □ propName i ∗ slots (sp - 1616) 202 ∗ propsInv ∗ rtWorld))

set_option maxHeartbeats 8000000 in
/-- The epilogues at `0x407fd7` and `0x408002`: return property `i` in RAX. -/
theorem pi_exit {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {i : Nat} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hrip : f .RIP = 0x407fd7#64 ∨ f .RIP = 0x408002#64) (h4 : (f .GPR)[4]! = sp - 32)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 i) :
    ⊢ codeAt 0x407f90#64 piCode -∗ □ propName i -∗ slots (sp - 1616) 198 -∗ giSaved sp Gr -∗ propsInv -∗
      rtWorld -∗ bytesQ sp dq' pm' (qword ra) -∗ piK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hi Hs ⟨H3, H2, H1, H0⟩ HG HW Hra K
  have e0 := h0
  have e14 := h14
  have e15 := h15
  generalize hF : f .GPR = F0 at *
  rcases hrip with hrip | hrip
  all_goals
    gpop H0 Gr[3]!
    gpop H1 Gr[5]!
    gpop H2 Gr[12]!
    gpop H3 Gr[13]!
    gpop Hra ra
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
        bv_omega
      · intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e14, e15]
    have hr0 : (f .GPR)[0]! = BitVec.ofNat 64 i := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0]
    iapply K $$ %f %hret [Hs H0 H1 H2 H3 HG HW] Hra
    iexists i
    isplitr; · ipureintro; exact hr0
    isplitr; · imodintro; iexact Hi
    iframe HG HW
    ihave H0 := gi_slot $$ H0
    ihave H1 := gi_slot $$ H1
    ihave H2 := gi_slot $$ H2
    ihave H3 := gi_slot $$ H3
    ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 199 1 (by bv_omega) $$ Hs H1
    ihave Hs := slots_cat 200 1 (by bv_omega) $$ Hs H2
    iapply (slots_cat 201 1 (by bv_omega)) $$ Hs H3

set_option maxHeartbeats 8000000 in
/-- `0x407fe9`: intern the name as property number `N`. -/
theorem pi_add {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {N : Nat} (hpr' : pm'.r = true)
    (hcfg : Cfg f) (hrip : f .RIP = 0x407fe9#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[7]!) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 N)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 N)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hn : N < 4096) :
    ⊢ codeAt 0x407f90#64 piCode -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗ giSaved sp Gr -∗
      piAt N -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ piK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hn Hs HS HG HW Hra K
  unfold piAt
  icases HG with ⟨%hN, Hcnt, #Hps, Hfr⟩
  rw [show 8 * (4096 - N) = 8 * ((4096 - N - 1) + 1) by omega]
  ihave ⟨⟨%w, Hw⟩, Hfr⟩ := anyBytes_succ8 _ $$ Hfr
  rw [ptsN_eq_bytes 8 (propNamesA + _), ptsN_eq_bytes 4 npropsA]
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have hsh : ∀ c : BitVec 64, F0[12]! <<< 3#2 + c = c + BitVec.ofNat 64 (8 * N) := by
    intro c; rw [h12, gi_shl3 _ (by omega), BitVec.add_comm]
  xstep Hc with Hw writes (bytesOf 8 Gr[7]!)
  all_goals unless_iris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] at hdat hfit huser ⊢))
  all_goals unless_iris (try (rw [hsh]; rw [← propNamesA_x86]))
  all_goals unless_iris (try (rw [h5]))
  all_goals unless_iris (try mside)
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (N + 1) := ⟨_, rfl⟩
  have hg0 : gpr32 f 0 = c1 := by
    subst hc1
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h13]
    apply BitVec.eq_of_toNat_eq
    simp
  xstep Hc with Hcnt writes (bytesOf 4 c1)
  all_goals unless_iris (try (simp only [npropsA_x86, hg0] at hdat hfit huser ⊢))
  all_goals unless_iris gside4
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  have e4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have e14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 N := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h13]
    apply BitVec.eq_of_toNat_eq; simp; omega
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hcnt := ptsN_of_bytes $$ Hcnt
  imod ptsN_persist 8 _ _ _ $$ Hw with #Hw
  ihave #HpN : propName N $$ []
  · unfold propName; iexists Gr[7]!; isplitl []; · ipureintro; exact hn
    isplit
    · iexact Hw
    · iexact Hn
  iapply pi_exit hpr' hcfg (.inr hrip) e4 e14 e15 e0 $$ Hc HpN Hs HS [Hcnt Hfr] HW Hra K
  unfold propsInv
  iexists N + 1
  isplitl []; · ipureintro; omega
  subst hc1
  iframe Hcnt
  isplit
  · imodintro; iintro %i %hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · iapply Hps $$ %i %hi
    · iexact HpN
  · rw [show propNamesA + BitVec.ofNat 64 (8 * (N + 1)) = propNamesA + BitVec.ofNat 64 (8 * N) + 8#64 by
      apply BitVec.eq_of_toNat_eq; simp; omega, show 8 * (4096 - (N + 1)) = 8 * (4096 - N - 1) by omega]
    iexact Hfr

theorem pi_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x4184b8#64 .discard pm (sb "too many property names" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxHeartbeats 8000000 in
/-- `0x407fe0`: the name is new; fail if the table is full. -/
theorem pi_miss {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {N : Nat} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x407fe0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[7]!) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 N)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 N)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407f90#64 piCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗
      giSaved sp Gr -∗ piAt N -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ piK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hn Hs HS HG HW Hra K
  unfold piAt
  icases HG with ⟨%hle, HG⟩
  generalize hF : f .GPR = F0 at *
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf
  xstep Hc
  by_cases hN : N = 4096
  · have hz : BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 N) - 4096#32 == 0) = 1#1 := by
      rw [hN]; decide
    rw [hz, if_pos rfl] at hrip
    clear hzf hsf hpf hcf hof
    ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 48) 196 2 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    xstep Hc; xstep Hc
    have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408015#64 := ⟨_, rfl⟩
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals unless_iris (try (rw [hs48]))
    all_goals unless_iris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    have h7c : (f .GPR)[7]! = 0x4184b8#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    ihave #Hm := pi_msg $$ HC
    unfold rtWorld
    icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
    have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (dqf := .discard) (fs := sb "too many property names") hcfg hrip rfl
    rw [h4c, h7c, show sp - 48 - 1568 = sp - 1616 by bv_omega] at M
    ihave %hpm := rtCtx_pm $$ HC
    iapply M (by bv_omega) (by bv_omega) hpm (by decide) (by decide) (by decide)
      $$ HC Hs Hos HSt Hm Hb Hd HΦ H0
  · have hz : BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 N) - 4096#32 == 0) = 0#1 := by
      have hne : (BitVec.setWidth 32 (BitVec.ofNat 64 N) - 4096#32 == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hN
        have := congrArg BitVec.toNat h
        simp at this; omega
      rw [hne]; rfl
    rw [hz, if_neg (by decide)] at hrip
    rw [← hgpr] at h4 h5 h12 h13 h14 h15
    iapply pi_add hpr' hcfg hrip h4 h5 h12 h13 h14 h15 (by omega) $$ Hc Hn Hs HS [HG] HW Hra K
    unfold piAt
    isplitr
    · ipureintro; exact hle
    · iexact HG

/-- The search loop at `0x407fb9`, at name `i`. -/
abbrev piLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm)
    (Gr : Vector (BitVec 64) 16) (N : Nat) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x407fb9#64 → (f .GPR)[4]! = sp - 40 →
    (f .GPR)[3]! = BitVec.ofNat 64 i → (f .GPR)[5]! = Gr[7]! →
    (f .GPR)[12]! = BitVec.ofNat 64 N → (f .GPR)[13]! = BitVec.ofNat 64 N →
    (f .GPR)[14]! = Gr[14]! → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x407f90#64 piCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗
      giSaved sp Gr -∗ piAt N -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ piK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem pi_read {N i : Nat} (h : i < N) : piAt N ⊢ ⌜N ≤ 4096⌝ ∗ □ propName i ∗ □ propName i ∗ piAt N := by
  unfold piAt
  iintro ⟨%hN, Hcnt, #Hps, Hfr⟩
  isplitr; · ipureintro; exact hN
  isplitr
  · imodintro; iapply Hps $$ %i %h
  isplitr
  · imodintro; iapply Hps $$ %i %h
  isplitr; · ipureintro; exact hN
  iframe Hcnt Hfr
  imodintro; iexact Hps

set_option maxHeartbeats 8000000 in
theorem pi_iter {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {N : Nat} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat) (i : Nat) (hi : i < N)
    (hnext : i + 1 < N → piLoop E Φ sp ra dq' pm' pm Gr N (i + 1)) :
    piLoop E Φ sp ra dq' pm' pm Gr N i := by
  intro f hcfg hrip h4 h3 h5 h12 h13 h14 h15
  iintro #Hc #HC #HΦ #Hn Hs HS HG HW Hra K
  ihave ⟨%hlen, #Hpi, #Hpi2, HG⟩ := pi_read hi $$ HG
  unfold propName
  icases Hpi with ⟨%a, %-, #Hp, #Hg⟩
  rw [ptsN_eq_bytes 8 (propNamesA + _), bytesOf_qword]
  generalize hF : f .GPR = F0 at *
  have hsh : ∀ c : BitVec 64, F0[3]! <<< 3#2 + c = c + BitVec.ofNat 64 (8 * i) := by
    intro c; rw [h3, gi_shl3 _ (by omega), BitVec.add_comm]
  xstep Hc with Hp (v := a)
  all_goals unless_iris (try (rw [hsh]; rw [← propNamesA_x86]))
  all_goals unless_iris (try (exact hdat.load8 hfit))
  all_goals unless_iris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals unless_iris (try (simpa using (huser 0 (by simp [qword])).canonical))
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 48) 196 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407fc9#64 := ⟨_, rfl⟩
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals unless_iris (try (rw [hs48]))
  all_goals unless_iris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = Gr[7]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have hk : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = F0[j]! := by
    intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rw [hgpr, e1]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  unfold gName cstrQ
  icases Hn with ⟨%pn, %sn, %hpn, %h0n, #Hsn⟩
  icases Hg with ⟨%pg, %sg, %hpg, %h0g, #Hsg⟩
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := sg) (sb := sn) hcfg hrip h0g h0n hpg hpn rfl
  rw [h4c, h7c, h6c] at M
  iapply M $$ [] Hsg Hsn H0
  · unfold rtCtx; icases HC with ⟨-, #Ht, -⟩; iexact Ht
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r2, hgpr2, -⟩ - - H0
  have h42 : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hk2 : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = F0[j]! := by
    intro j hj
    rw [hgpr2, ← hk j hj]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  subst hra1
  clear M hk h4c h7c h6c hs48 hgpr e1 hrip hG1
  generalize hF2 : f2 .GPR = F2 at *
  have g3 : F2[3]! = BitVec.ofNat 64 i := (hk2 3 (by decide)).trans h3
  have g5 : F2[5]! = Gr[7]! := (hk2 5 (by decide)).trans h5
  have g12 : F2[12]! = BitVec.ofNat 64 N := (hk2 12 (by decide)).trans h12
  have g13 : F2[13]! = BitVec.ofNat 64 N := (hk2 13 (by decide)).trans h13
  have g14 : F2[14]! = Gr[14]! := (hk2 14 (by decide)).trans h14
  have g15 : F2[15]! = Gr[15]! := (hk2 15 (by decide)).trans h15
  clear hk2 h3 h5 h12 h13 h14 h15 h4 hgpr2
  ihave Hs := gi_reslot $$ Hs H0 Hs3
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g3]
      rw [BitVec.ofNat_add]
    have ek : ∀ j ∈ [4, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = F2[j]! := by
      intro j hj
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [g3, g12, ← BitVec.ofNat_add] at hrip
    by_cases hl : i + 1 = N
    · rw [hl] at hrip
      rw [if_pos (by simp)] at hrip
      iapply pi_miss hpr' hal hsl hcfg hrip ((ek 4 (by decide)).trans h42) ((ek 5 (by decide)).trans g5)
        ((ek 12 (by decide)).trans g12) ((ek 13 (by decide)).trans g13)
        ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
        $$ Hc HC HΦ [] Hs HS HG HW Hra K
      unfold gName cstrQ
      iexists pn, sn
      isplitr; · ipureintro; exact hpn
      isplitr; · ipureintro; exact h0n
      iexact Hsn
    · have hne : (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 N == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hl
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub] at this; omega
      rw [hne, if_neg (by decide)] at hrip
      iapply hnext (by omega) f2 hcfg hrip ((ek 4 (by decide)).trans h42) e3 ((ek 5 (by decide)).trans g5)
        ((ek 12 (by decide)).trans g12) ((ek 13 (by decide)).trans g13)
        ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
        $$ Hc HC HΦ [] Hs HS HG HW Hra K
      unfold gName cstrQ
      iexists pn, sn
      isplitr; · ipureintro; exact hpn
      isplitr; · ipureintro; exact h0n
      iexact Hsn
  · xstep Hc
    xstep Hc
    xstep Hc
    simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
    have e4 : (f2 .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]
      bv_omega
    have e14 : (f2 .GPR)[14]! = Gr[14]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g14]
    have e15 : (f2 .GPR)[15]! = Gr[15]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g15]
    have e0 : (f2 .GPR)[0]! = BitVec.ofNat 64 i := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    iapply pi_exit hpr' hcfg (.inl hrip) e4 e14 e15 e0 $$ Hc [] Hs HS [HG] HW Hra K
    · imodintro; unfold propName gName cstrQ; iexact Hpi2
    unfold propsInv; iexists N; unfold piAt; iexact HG

theorem pi_loop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {N : Nat} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat) :
    ∀ k i, i + k + 1 = N → piLoop E Φ sp ra dq' pm' pm Gr N i := by
  intro k
  induction k with
  | zero => intro i hi; exact pi_iter hpr' hal hsl i (by omega) fun h => absurd h (by omega)
  | succ k ih => intro i hi; exact pi_iter hpr' hal hsl i (by omega) fun _ => ih (i + 1) (by omega)


set_option maxHeartbeats 8000000 in
spec_holds prop_index_spec := by
  replace hrip : f .RIP = 0x407f90#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hn Hs HG HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, #Hdb⟩
  ihave #Hc := pi_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 32) 198 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w1, H1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w2, H2⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 32) w0, show sp - 32 + 8 = sp - 24 by bv_omega, ptsN_eq_bytes 8 (sp - 24) w1,
    show sp - 24 + 8 = sp - 16 by bv_omega, ptsN_eq_bytes 8 (sp - 16) w2,
    show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w3]
  obtain ⟨b13, hb13⟩ : ∃ v : BitVec 64, v = Gr[13]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 b13)
  all_goals try (rw [hs8])
  all_goals try (subst hb13; mside)
  rw [bytesOf_qword b13]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  xstep Hc with H2 writes (bytesOf 8 b12)
  all_goals try (rw [show Gr[4]! - 8 - 8 = sp - 16 by rw [hsp]; bv_omega])
  all_goals try (subst hb12; mside)
  rw [bytesOf_qword b12]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 b5)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 = sp - 24 by rw [hsp]; bv_omega])
  all_goals try (subst hb5; mside)
  rw [bytesOf_qword b5]
  xstep Hc
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 b3)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 = sp - 32 by rw [hsp]; bv_omega])
  all_goals try (subst hb3; mside)
  rw [bytesOf_qword b3]
  xstep Hc
  xstep Hc
  ihave ⟨%N, HG⟩ := pi_inv.1 $$ HG
  unfold piAt
  icases HG with ⟨%hlen, Hcnt, HG⟩
  rw [ptsN_eq_bytes 4 npropsA]
  xstep Hc with Hcnt (v := BitVec.ofNat 32 N)
  · rw [npropsA_x86] at hdat hfit
    have := hdat.load hfit (n := 4) (off := 0) (by simp [bytesOf])
    simp only [Nat.zero_add] at this
    rw [leBytes_bytesOf4'] at this
    simpa using this
  · rw [npropsA_x86] at hdat hfit
    simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hrip hgpr
  have hN : N ≤ 4096 := by omega
  have e4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hm : (BitVec.ofNat 32 N).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; try omega
  have hx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 N)) = BitVec.ofNat 32 N := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e5 : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 N := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hx, BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 N := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  subst hb13 hb12 hb5 hb3
  ihave Hcnt := ptsN_of_bytes $$ Hcnt
  ihave HG : piAt N $$ [HG Hcnt]
  · unfold piAt; isplitr; · ipureintro; exact hlen
    iframe
  have hal' : sp.toNat % 16 = 8 := hal
  have hsl' : 1616 ≤ sp.toNat := hsl
  ihave #HC : □ rtCtx pm $$ []
  · imodintro; unfold rtCtx; isplitr
    · ipureintro; exact hpm
    isplit
    · iexact Ht
    isplit
    · iexact Hro
    · iexact Hdb
  have hne : N ≠ 0 → (BitVec.ofNat 32 N == 0) = false := by
    intro h0; rw [beq_eq_false_iff_ne]; intro h; apply h0
    have := congrArg BitVec.toNat h; simp at this; omega
  rw [hx] at hrip
  by_cases h0 : N = 0
  · rw [if_neg (by rw [h0]; decide)] at hrip
    xstep Hc
    rw [← hgpr] at e4 e5 e12 e13 e14 e15
    iapply pi_add hpr' hcfg hrip e4 e5 e12 e13 e14 e15 (by omega) $$ Hc Hn Hs [H0 H1 H2 H3] HG HW Hra K
    unfold giSaved
    iframe
  · rw [if_pos (by rw [hne h0, hm]; decide)] at hrip
    iapply pi_loop hpr' hal' hsl' (N - 1) 0 (by omega) f hcfg hrip e4 e3 e5 e12 e13 e14 e15
      $$ Hc HC HΦ Hn Hs [H0 H1 H2 H3] HG HW Hra K
    unfold giSaved
    iframe
end heap

def viCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0xbf, 0x00, 0x00, 0x80, 0x00, 0xe8, 0x22, 0x0e, 0x00, 0x00, 0x48, 0x89,
   0x05, 0xc3, 0x7f, 0x02, 0x00, 0x48, 0x05, 0x00, 0x00, 0x80, 0x00, 0x48, 0x89, 0x05, 0xae, 0x7f,
   0x02, 0x00, 0xe8, 0x59, 0x30, 0x00, 0x00, 0xbf, 0x77, 0x83, 0x41, 0x00, 0x48, 0x83, 0xc4, 0x08,
   0xe9, 0x2b, 0x2c, 0x00, 0x00]

theorem vi_code : textCode ⊢ codeAt 0x405330#64 viCode := textCode_code (by decide +kernel)

theorem vi_len {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418377#64 .discard pm (sb "length" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

section vi
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds xmalloc_spec.Stmt] [SafeJIT.Holds install_natives_spec.Stmt]
variable [SafeJIT.Holds prop_index_spec.Stmt]

theorem vi_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem vi_world : rtWorld ⊣⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
    bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld) := .rfl

theorem vi_props : globalsInv ⊢ propsInv ∗ (propsInv -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HP, HR⟩
  iframe HP
  iintro HP
  iexists ns, rest, vals
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv HP HR
  isplit <;> imodintro <;> iassumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds vm_init_spec := by
  replace hrip : f .RIP = 0x405330#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ Hs HV HG HW Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hc := vi_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1664) (b := sp - 16) 206 2 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, H1⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  xstep Hc
  xstep Hc
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40533e#64 := ⟨_, rfl⟩
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals unless_iris (try (rw [hs16]))
  all_goals unless_iris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = 0x800000#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave ⟨%os, Hos, HSt, He, HA, HH, Hb, Hd, Hsd⟩ := vi_world.1 $$ HW
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1664) (b := sp - 144) 190 16 (by bv_omega)).1 $$ Hs
  ihave #HR := rtCtx_rt $$ HC
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg hrip rfl hpm
  rw [h4c, h7c, show sp - 16 - 128 = sp - 144 by bv_omega] at M
  iapply M $$ Ht HR HΦ Hs4 Hos HSt He HA H0
  iintro %f2 %hret ⟨Hm, HA, Hs4, Hos, HSt, He⟩ H0
  obtain ⟨hcfg2, hrip2, h42, hk2⟩ := hret
  subst hra1
  clear M hgpr e1 hrip h4c h7c hs16 hG1
  generalize hp : (f2 .GPR)[0]! = p at *
  have hk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := fun i hi => (hk2 i hi).trans (hk i hi)
  clear hk hk2
  generalize hF2 : f2 .GPR = F2 at *
  rw [show xmSize 0x800000#64 = 0x800000 from rfl]
  unfold vmVars
  icases HV with ⟨%a0, %b0, Hv0, Hv1⟩
  rw [ptsN_eq_bytes 8 (&vm_stack#64), ptsN_eq_bytes 8 (&vm_stack_end#64)]
  xstep Hc with Hv0 writes (bytesOf 8 p)
  all_goals unless_iris (try (simp only [hp] at hdat hfit huser ⊢))
  all_goals unless_iris (try mside)
  xstep Hc
  have hrax : (f2 .GPR)[0]! = p + 0x800000#64 := by
    rw [hgpr]; first
      | (simp (disch := decide) only [vector_set!_getElem!_self]; rw [← hp]; rfl)
      | (rw [← hp]; exact vector_set!_getElem!_self _ _ _ (by decide))
  have h4d : (f2 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega
  have hk3 : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← hk' i (by simp [calleeSaved]; omega)]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr hzf hsf hpf hcf hof
  generalize hF3 : f2 .GPR = F3 at *
  xstep Hc with Hv1 writes (bytesOf 8 F3[0]!)
  all_goals unless_iris (try mside)
  ihave H0 := vi_slot $$ H0
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  have hs16 : (f2 .GPR)[4]! - 8 = sp - 16 := by rw [hgpr, h4d]; bv_omega
  have e2 := hgpr
  generalize hG5 : f2 .GPR = G5 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x405357#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals unless_iris (try (rw [hs16]))
  all_goals unless_iris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have hk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk3 i hi, ← e2]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := install_natives_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, show sp - 16 - 1648 = sp - 1664 by bv_omega] at M
  ihave Hs : slots (sp - 1664) 206 $$ [Hs Hs4]
  · iapply (slots_split (a := sp - 1664) (b := sp - 144) 190 16 (by bv_omega)).2; iframe
  iapply M $$ HC HΦ Hs HG [Hos HSt He HA HH Hb Hd Hsd] H0
  · iapply vi_world.2; iexists os; iframe
  iintro %f3 %⟨hcfg3, hrip3, h43, hk4⟩ ⟨Hs, HG, HW⟩ H0
  subst hra2
  have hk5 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk4 i hi).trans (hk i hi)
  clear M hk4 hk hgpr hrip h4c hs16 e2 hk3
  generalize hF5 : f3 .GPR = F5 at *
  ihave H0 := vi_slot $$ H0
  xstep Hc
  xstep Hc
  xstep Hc
  have h4e : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]
    bv_omega
  have h7e : (f3 .GPR)[7]! = 0x418377#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have hk6 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk5 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := prop_index_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    hcfg hrip hpr' (by rw [h4e]; exact hal) (by rw [h4e]; omega)
  rw [h4e, h7e] at M
  ihave ⟨Hs6, Hs⟩ := (slots_split (a := sp - 1664) (b := sp - 1616) 6 200 (by bv_omega)).1 $$ Hs
  ihave Hs : slots (sp - 1616) 202 $$ [Hs H0 H1]
  · iapply (slots_split (a := sp - 1616) (b := sp - 8) 201 1 (by bv_omega)).2; iframe H1
    iapply (slots_split (a := sp - 1616) (b := sp - 16) 200 1 (by bv_omega)).2; iframe
  ihave ⟨HP, HGc⟩ := vi_props $$ HG
  iapply M $$ HC HΦ [] Hs HP HW Hra
  · imodintro; unfold gName; iexists pm, sb "length"
    isplitr; · ipureintro; exact hpm
    unfold cstrQ
    isplitr; · ipureintro; decide
    iapply vi_len $$ HC
  iintro %f4 %hx ⟨%i, -, -, Hs, HP, HW⟩ Hra
  iapply K $$ %f4 %(hx.mono hk6) [Hs6 Hs HP HGc HW Hv0 Hv1 Hm] Hra
  iexists p
  isplitl [Hs6 Hs]
  · iapply (slots_split (a := sp - 1664) (b := sp - 1616) 6 202 (by bv_omega)).2; iframe
  ihave HG := HGc $$ HP
  iframe HG HW
  unfold vmStackIs
  rw [hrax]
  ihave Hv0 := ptsN_of_bytes $$ Hv0
  ihave Hv1 := ptsN_of_bytes $$ Hv1
  iframe

end vi
end SafeJIT.X86.Sep
