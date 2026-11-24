import SafeJIT.X86.Sep.ToStrArr2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: helpers, and appending one element's text (`0x406a1c`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem tsa_leB_congr : ∀ (n : Nat) (f g : Nat → Byte), (∀ j < n, f j = g j) → leBytes n f = leBytes n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [leBytes]
    rw [tsa_leB_congr n (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j hj => h _ (by omega)),
      h 0 (by omega)]

omit G in
/-- The low half of a word index. -/
theorem tsa_ld4 {i : Nat} (hi : i < 2 ^ 32) :
    leBytes 4 (fun j => (qword (BitVec.ofNat 64 i)).getD j 0) = BitVec.ofNat 32 i := by
  rw [← bytesOf_qword]
  rw [tsa_leB_congr 4 _ (fun j => (bytesOf 4 (BitVec.ofNat 32 i)).getD j 0), leBytes_bytesOf]
  intro j hj
  rw [bytesOf_getD 8 _ j (by omega), bytesOf_getD 4 _ j hj]
  apply BitVec.eq_of_toNat_eq
  simp
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hi]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- A window of `n` bytes at offset `k` of a block, whose contents may be replaced. -/
theorem tsa_mwin {b : Addr} {cap k n : Nat} {bs : List Byte} (h : k + n ≤ cap) :
    mblock b cap bs ⊢ ∃ ds, ⌜ds.length = n⌝ ∗ bytesAt (b + BitVec.ofNat 64 k) rwPerm ds ∗
      (∀ ds', ⌜ds'.length = n⌝ -∗ bytesAt (b + BitVec.ofNat 64 k) rwPerm ds' -∗ ∃ bs', mblock b cap bs') := by
  iintro Hm
  ihave ⟨%hm, H1, H2, Hb⟩ := mblock_eq.1 $$ Hm
  have hl := hm.2.2.2
  ihave ⟨Ha, Hb⟩ := (bytesQ_split bs k b).1 $$ Hb
  ihave ⟨Hw, Hc⟩ := (bytesQ_split (bs.drop k) n _).1 $$ Hb
  rw [Nat.min_eq_left (by omega)]
  iexists (bs.drop k).take n
  isplitr
  · ipureintro; simp; omega
  iframe Hw
  iintro %ds' %hd Hw
  iexists bs.take k ++ (ds' ++ (bs.drop k).drop n)
  iapply mblock_eq.2
  isplitr
  · ipureintro; refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    simp only [List.length_append, List.length_take, List.length_drop, hd]
    have := List.length_drop (l := bs) (i := k); omega
  iframe H1 H2
  iapply (bytesQ_append _ _ b).2
  rw [List.length_take, Nat.min_eq_left (show k ≤ bs.length by omega)]
  iframe Ha
  iapply (bytesQ_append _ _ _).2
  rw [hd]
  iframe Hw
  rw [Nat.min_eq_left (show n ≤ (bs.drop k).length by simp; omega)]
  iexact Hc

/-- The loop head at `0x4069a0` for element `i`, with the array open. -/
def tsaHdAt (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (p : Addr) (i : Nat) : Prop :=
  ∀ {f : Regs} {b : Addr} {cap pos : Nat} {bs : List Byte}, Cfg f → f .RIP = 0x4069a0#64 →
    (f .GPR)[4]! = sp - 216 → (f .GPR)[12]! = BitVec.ofNat 64 pos →
    (f .GPR)[13]! = BitVec.ofNat 64 cap → (f .GPR)[14]! = b → (f .GPR)[15]! = p →
    pos ≤ cap → 0 < cap → cap < 2 ^ 31 → pos ≤ 0x3fffffe7 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗
      bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) -∗
      (∃ vs, ⌜i < vs.length⌝ ∗ arrRaw p vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody p -∗ rtWorld)) -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

variable [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt]

/-- Open an array in the runtime's world (as `rtWorld_arrX` of `GetElemBase`). -/
theorem tsa_arrX {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody a -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists vs; iframe Hr Hvs
  iintro Hb
  ihave Hb := (show arrBody a ⊢ objBody a .arr from .rfl) $$ Hb
  iapply Hwc; iapply Hcl $$ Hb

private theorem tsa_cf32 {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 n)) = 1#1) ↔ a < n := by
  simp [BitVec.usubOverflow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn]
  by_cases h : a < n <;> simp [h]

private theorem tsa_dec32 {n : Nat} (h0 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n) +
      18446744073709551615#64))).setWidth 32 = BitVec.ofNat 32 (n - 1) := by
  bv_omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406a56`: the loop is done; `EBX = njoining - 1`, then the join's end. -/
theorem tsa_out {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {b : Addr} {pos cap : Nat} {bs : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406a56#64) (h4 : (f .GPR)[4]! = sp - 216) (h14 : (f .GPR)[14]! = b)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pos) (hpos : pos ≤ cap) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗ slots (sp - 216) 1 -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  iintro #HΦ Fr Hi HW HJ Hm
  ihave #Hc := ts_code $$ Ht
  unfold joinSt
  icases HJ with ⟨%hnj1, Hn, HJ⟩
  rw [ptsN_eq_bytes 4 &njoining#64]
  xstep Hc with Hn (v := BitVec.ofNat 32 (nj + 1))
  all_goals try nside
  all_goals try pside
  xstep Hc
  rw [← ptsN_eq_bytes 4 &njoining#64]
  have g3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact tsa_dec32 (n := nj + 1) (by omega) (by omega)
  have g4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  have g14 : (f .GPR)[14]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  iapply (tsa_fin (ra := ra) (dq' := dq') (Gr := Gr) hpr' hsl hal hcfg hrip g4 g14 g12 g3 (by omega) hpos)
    $$ HC HΦ Fr Hi HW Hn HJ Hm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406a30`: copy the element's text `cs` (borrowed at `s`) to offset `q` of the buffer. -/
theorem tsa_cpy {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p s b : Addr} {q cap i : Nat} {bs cs : List Byte}
    {dq : DFrac}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406a30#64) (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = s)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 q) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap)
    (h14 : (f .GPR)[14]! = b) (h15 : (f .GPR)[15]! = p)
    (hcap : cs.length + q + 1 ≤ cap) (hc1 : cap < 2 ^ 31) (hlp : q + cs.length ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28)
    (NEXT : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗
      bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) -∗
      rtWorldL [s] -∗ ptsN s dq rwPerm 4 0 -∗ ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) -∗
      (ptsN s dq rwPerm 4 0 -∗ ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [s] -∗ rtWorld) -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  iintro #HΦ #Ha ⟨Hs, Hr, H20, Fr⟩ Hi HW H0 Hl Hb Hcl HJ Hm
  ihave #Hc := ts_code $$ Ht
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  have hs8 : (f .GPR)[4]! - 8 = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406a3d#64 := ⟨_, rfl⟩
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h2c : (f .GPR)[2]!.toNat = cs.length := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]; simp; omega
  have h6c : (f .GPR)[6]! = s + 8#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h7c : (f .GPR)[7]! = b + BitVec.ofNat 64 q := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, h14]
  ihave ⟨%ds, %hds, Hw, Hwc⟩ := tsa_mwin (k := q) (n := cs.length) (by omega) $$ Hm
  ihave ⟨Hb1, Hb0⟩ := (bytesQ_append cs [0] (s + 8#64)).1 $$ Hb
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := cs) (ds := ds) (ra := ra1)
    (dq := dq) (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2c hds rfl
    ⟨rfl, rfl⟩ rfl
  rw [h4c, h6c, h7c] at M
  iapply M $$ Ht Hb1 Hw Hr
  iintro %f2 %⟨hcfg2, hrip2, r1, r8, hg2⟩ Hb1 Hw Hr
  rw [hra1] at hrip2
  rw [h6c, h7c]
  have hk : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 6 → j ≠ 7 → j ≠ 8 → (f2 .GPR)[j]! = G0[j]! := by
    intro j a0 a1 a4 a6 a7 a8
    rw [hg2, hgpr, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have k3 := hk 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k12 := hk 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k13 := hk 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k14 := hk 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k15 := hk 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4 : (f2 .GPR)[4]! = sp - 216 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  rw [h3] at k3; rw [h12] at k12; rw [h13] at k13; rw [h14] at k14; rw [h15] at k15
  clear hk hg2 hgpr e1 h4c h2c h6c h7c hs8 M
  ihave ⟨%bs', Hm⟩ := Hwc $$ %cs %rfl Hw
  ihave Hb := (bytesQ_append cs [0] (s + 8#64)).2 $$ [Hb1 Hb0]
  · iframe
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (s + 4#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 cs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, k3, hG2])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (s + 4#64)]
  ihave HW := Hcl $$ H0 Hl Hb HW
  rw [← bytesOf_qword (BitVec.ofNat 64 i)]
  xstep Hc with Hi writes (bytesOf 8 (BitVec.ofNat 64 i + 1#64)) (v := BitVec.ofNat 64 i)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, k4, hgpr] at hdat hfit huser ⊢)
  · simpa using (huser 0 (by simp)).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using writes_store (a := sp - 216) (μ := μ) _
  · rw [show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 by rw [BitVec.ofNat_add]]
    exact hdat.store (n := 8) (by simp) (by decide) _
  xstep Hc
  xstep Hc with Hi (v := BitVec.ofNat 64 i + 1#64)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, k4, hgpr] at hdat hfit huser ⊢)
  · simpa using (huser 0 (by simp)).canonical
  · rw [bytesOf_qword] at hdat hfit; simpa using hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  have e0 : gpr32 f2 0 = BitVec.ofNat 32 (i + 1) := by
    simp only [gpr32, hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  ihave ⟨%vs, Hraw, #Hvs, Hcl⟩ := tsa_arrX $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, k15])
  all_goals try pside
  xstep Hc
  rw [← ptsN_eq_bytes 4 (p + 4#64)]
  rw [e0] at hrip
  have e12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (q + cs.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k12]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e4 : (f2 .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k4]
  have e13 : (f2 .GPR)[13]! = BitVec.ofNat 64 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k13]
  have e14 : (f2 .GPR)[14]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k14]
  have e15 : (f2 .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k15]
  rw [← bytesOf_qword ra1]
  ihave Hr := ptsN_of_bytes $$ Hr
  ihave Hr := slots_of_ptsN $$ Hr
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  rw [hi1]
  by_cases hlt : i + 1 < vs.length
  · rw [if_pos ((tsa_cf32 (by omega) (by omega)).2 hlt)] at hrip
    rw [bytesOf_qword]
    iapply (NEXT hcfg hrip e4 e12 e13 e14 e15 (by omega) (by omega) hc1 (by omega))
      $$ HC HΦ Ha [Hs Hr H20 Fr] Hi [Hal Hacap Hpad Hd Hdm Hcl] HJ Hm
    · simp only [tsaF]; iframe
    iexists vs
    isplitr; · ipureintro; exact hlt
    iframe Hvs Hcl
    unfold arrRaw
    iexists acap, d, rest
    isplitr; · ipureintro; exact hac
    iframe
  · rw [if_neg (fun h => hlt ((tsa_cf32 (by omega) (by omega)).1 h))] at hrip
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
      isplitr; · ipureintro; exact hac
      iframe
    ihave Hi := ptsN_of_bytes $$ Hi
    ihave Hi := slots_of_ptsN $$ Hi
    iapply (tsa_out (ra := ra) (dq' := dq') (Gr := Gr) hpr' hsl hal hcfg hrip e4 e14 e12 (by omega)) $$
      HC HΦ [Hs Hr H20 Fr] Hi HW HJ Hm
    simp only [tsaF]; iframe

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406a1c`: append the comma and the element's text `cs` (borrowed at `s`), then go to the
next element or finish. -/
theorem tsa_cat {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p s b : Addr} {pos cap i : Nat} {bs cs : List Byte}
    {dq : DFrac}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406a1c#64) (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = s)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pos) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap)
    (h14 : (f .GPR)[14]! = b) (h15 : (f .GPR)[15]! = p)
    (hcap : cs.length + pos + 2 ≤ cap) (hc1 : cap < 2 ^ 31) (hlp : pos + 1 + cs.length ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28)
    (NEXT : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗
      bytesAt (sp - 208) rwPerm (qword (BitVec.ofNat 64 (pos + 1))) -∗ slots (sp - 200) 19 -∗
      tsFr E Φ sp ra dq' pm' Gr nj -∗ bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) -∗
      rtWorldL [s] -∗ ptsN s dq rwPerm 4 0 -∗ ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) -∗
      (ptsN s dq rwPerm 4 0 -∗ ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [s] -∗ rtWorld) -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  iintro #HΦ #Ha Hs Hr H8 H19 Fr Hi HW H0 Hl Hb Hcl HJ Hm
  ihave #Hc := ts_code $$ Ht
  xstep Hc with Hi (v := BitVec.ofNat 32 i)
  all_goals try (rw [h4])
  all_goals try (have := hdat.load hfit (n := 4) (off := 0) (by simp [qword]); simp only [BitVec.add_zero, Nat.zero_add] at this; rw [this, tsa_ld4 (by omega)])
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [qword]))
  all_goals try mside
  have e0 : gpr32 f 0 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  xstep Hc
  xstep Hc
  rw [e0] at hrip
  have q4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have q3 : (f .GPR)[3]! = s := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have q12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  have q13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have q14 : (f .GPR)[14]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have q15 : (f .GPR)[15]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  clear hgpr
  by_cases hi0 : i = 0
  · subst hi0
    rw [if_pos (by decide)] at hrip
    ihave H8 := ts_slot1 $$ H8
    ihave H20 := slots_cat 1 19 (by bv_omega) $$ H8 H19
    iapply (tsa_cpy (q := pos) hpr' hsl hal hcfg hrip q4 q3 q2 q12 q13 q14 q15 (by omega) hc1 (by omega)
      hi NEXT) $$ HC HΦ Ha [Hs Hr H20 Fr] Hi HW H0 Hl Hb Hcl HJ Hm
    simp only [tsaF]; iframe
  · have hne : BitVec.ofNat 32 i ≠ 0 := by
      intro h; apply hi0; have := congrArg BitVec.toNat h; simp at this; omega
    have hb : (BitVec.ofNat 32 i == 0) = false := by simpa using hne
    rw [if_neg (by rw [hb]; decide)] at hrip
    ihave ⟨%ds, %hds, Hw, Hwc⟩ := tsa_mwin (k := pos) (n := 1) (by omega) $$ Hm
    obtain ⟨d, rfl⟩ : ∃ d, ds = [d] := by match ds, hds with | [d], _ => exact ⟨d, rfl⟩
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with Hw writes [0x2c#8]
    all_goals try (rw [q14, q12])
    · simpa using (huser 0 (by simp)).canonical
    · simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp)
    · simpa using writes_store1 (a := b + BitVec.ofNat 64 pos) (μ := μ) (i := 0) (n := 1) (by omega) 44#8
    · simpa using hdat.store1 (i := 0) (by simp) (by simp) 44#8
    ihave ⟨%bs', Hm⟩ := Hwc $$ %([0x2c#8] : List Byte) %rfl Hw
    have h208 : sp - 216 + 8#64 = sp - 208 := by bv_omega
    xstep Hc with H8 (v := BitVec.ofNat 64 (pos + 1))
    all_goals try (rw [q4, h208])
    · simpa using (huser 0 (by simp [qword])).canonical
    · simpa using hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    rw [ptsN_eq_bytes 4 (s + 4#64)]
    xstep Hc with Hl (v := BitVec.ofNat 32 cs.length)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, q3, hgpr])
    all_goals try pside
    rw [← ptsN_eq_bytes 4 (s + 4#64)]
    have r4 : (f .GPR)[4]! = sp - 216 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
    have r3 : (f .GPR)[3]! = s := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3]
    have r2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; all_goals omega
    have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pos + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have r13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q13]
    have r14 : (f .GPR)[14]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q14]
    have r15 : (f .GPR)[15]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q15]
    ihave H8 := ts_slot1 $$ H8
    ihave H20 := slots_cat 1 19 (by bv_omega) $$ H8 H19
    iapply (tsa_cpy (q := pos + 1) hpr' hsl hal hcfg hrip r4 r3 r2 r12 r13 r14 r15 (by omega) hc1
      (by omega) hi NEXT) $$ HC HΦ Ha [Hs Hr H20 Fr] Hi HW H0 Hl Hb Hcl HJ Hm
    simp only [tsaF]; iframe

end heap

end SafeJIT.X86.Sep
