import SafeJIT.X86.Sep.SetElemFill

set_option linter.unusedSectionVars false
/-! `rt_set_elem`'s append path: the length update at `0x407dd0` and the fill at `0x407d83`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem se_fa (len : Nat) (h : len < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 len)) <<< 3#2 = BitVec.ofNat 64 (8 * len) := by
  have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
  rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

theorem se_m1 (i : Nat) (h : 1 ≤ i) :
    BitVec.ofNat 64 i + 18446744073709551615#64 = BitVec.ofNat 64 (i - 1) := by
  have e : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [e]; generalize BitVec.ofNat 64 (i - 1) = y; bv_decide

theorem se_zx (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem se_sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a) - BitVec.setWidth 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem se_fc (len i : Nat) (h : len < i) (hi : i < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 i + 18446744073709551615#64))) - BitVec.setWidth 32 (BitVec.ofNat 64 len)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 len))) <<< 3#2 =
      BitVec.ofNat 64 (8 * (i - 1)) := by
  have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
  rw [se_m1 i (by omega), se_zx _ (by omega), se_sub32 _ _ (by omega) (by omega), se_zx _ (by omega),
    ← BitVec.ofNat_add, key]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

theorem se_fd (d : BitVec 64) (len i : Nat) (h : len < i) (hi : i < 2 ^ 32) :
    d + BitVec.ofNat 64 (8 * (i - 1)) + 8#64 = d + BitVec.ofNat 64 (8 * len) + BitVec.ofNat 64 (8 * (i - len)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem se_cf (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b)) = 0#1 ↔ b ≤ a := by
  have e : ∀ c : Bool, BitVec.ofBool c = 0#1 ↔ c = false := by decide
  rw [e]; simp [BitVec.usubOverflow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem se_p6 (b y : BitVec 64) :
    BitVec.setWidth 32 (b + y - b) = BitVec.setWidth 32 y := by
  bv_decide

theorem se_hn (d : BitVec 64) (L n cap : Nat) (h : d.toNat + 8 * cap < 2 ^ 64) (h2 : L + n ≤ cap) :
    (d + BitVec.ofNat 64 (8 * L)).toNat + 8 * n < 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem se_par_even (k : Nat) : (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k))) &&& 8#32) = 0 := by
  have e : BitVec.ofNat 64 (8 * (2 * k)) = 16#64 * BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]; omega
  rw [e]; generalize BitVec.ofNat 64 k = x; bv_decide

theorem se_par_odd (k : Nat) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k + 1))) &&& 8#32) = 8#32 := by
  have e : BitVec.ofNat 64 (8 * (2 * k + 1)) = 16#64 * BitVec.ofNat 64 k + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mul_mod, Nat.add_mod]; omega
  rw [e]; generalize BitVec.ofNat 64 k = x; bv_decide

theorem se_vset {G : Vector (BitVec 64) 16} {i : Nat} {x : BitVec 64} (h : G[i]! = x) (hi : i < 16) :
    G.set! i x = G := by
  subst h
  ext j hj; by_cases e : i = j
  · subst e; simp [hi]
  · simp [e]

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x407dd0`: set the length to `i + 1`, then store at `0x407d1b`. -/
theorem seEl_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p d : Addr} {i : Nat} {x : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407dd0#64)
    (hi : i + 1 < 2 ^ 32) (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[2]!) (h7 : (f .GPR)[7]! = d) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 x -∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (i + 1)) -∗ ∃ w,
        ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w ∗
        (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 Gr[2]! -∗ rtWorld)) -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hal Q Fr Hs HJ Hra K
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc
  have e1 := hgpr
  have hv : gpr32 f 0 = BitVec.ofNat 32 (i + 1) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, h12]
    apply BitVec.eq_of_toNat_eq
    simp
  xstep Hc with Hal writes (bytesOf 4 (gpr32 f 0))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h3, gpr32, e1]))
  all_goals pl_noniris (try mside4)
  xstep Hc
  ihave Hal : ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (i + 1)) $$ [Hal]
  · rw [← hv, ptsN_eq_bytes]; iexact Hal
  ihave ⟨%w, He, Hcl⟩ := Q $$ Hal
  iapply (se_store hpr' hcfg hsl hrip (by omega) ?_ ?_ ?_ ?_ ?_ ?_) $$ Hc He Hcl Fr Hs HJ Hra K
  all_goals (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
    e1, h4, h5, h7, h12, h14, h15])

set_option maxHeartbeats 4000000 in
/-- `0x407dd0` with the opened array: reassemble it around the stored slot. -/
theorem seEl_tail' {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p d : Addr} {vs : List (BitVec 64)} {rest : List Byte}
    {cap i : Nat} {x : BitVec 32} {w : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407dd0#64)
    (hli : vs.length ≤ i) (hic : i < cap) (hcap : cap < 2 ^ 28)
    (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[2]!) (h7 : (f .GPR)[7]! = d) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 x -∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (p + 12#64) 4 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      mpad d (8 * cap) -∗ bytesAt d rwPerm (wordsBytes vs) -∗
      bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm
        (wordsBytes (List.replicate (i - vs.length) undefV)) -∗
      ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗
      bytesAt (d + BitVec.ofNat 64 (8 * i) + 8#64) rwPerm (rest.drop (8 * (i - vs.length) + 8)) -∗
      ([∗list] v ∈ vs, valOk v) -∗ □ valOk Gr[2]! -∗ (arrBody p -∗ rtWorld) -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hal Hacap Hpad Hd Hdh Hdp Hb1 Hfill He Hb4 Hvs #Hv Hcl Fr Hs HJ Hra K
  iapply (seEl_tail hpr' hcfg hsl hrip (by omega) h3 h4 h5 h7 h12 h14 h15) $$ Hc Hal [Hacap Hpad Hd Hdh Hdp
    Hb1 Hfill He Hb4 Hvs Hcl] Fr Hs HJ Hra K
  iintro Hal
  iexists w
  iframe He
  iintro He
  iapply Hcl
  iapply (arr_ext_body (w := Gr[2]!) hli hic hcap hr hdm)
  iframe
  iexact Hv

set_option maxHeartbeats 8000000 in
/-- `0x407d83`: append `undefined`s up to index `i` (`len ≤ i < cap`), then store at `i`. -/
theorem se_fill {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p d : Addr} {vs : List (BitVec 64)} {rest : List Byte}
    {cap i : Nat} {x : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407d83#64)
    (hli : vs.length ≤ i) (hic : i < cap) (hcap : cap < 2 ^ 28)
    (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 vs.length) (h3 : (f .GPR)[3]! = p)
    (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!) (h7 : (f .GPR)[7]! = d)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i) (h14 : (f .GPR)[14]! = Gr[14]!)
    (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 x -∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (p + 12#64) 4 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      mpad d (8 * cap) -∗ bytesAt d rwPerm (wordsBytes vs ++ rest) -∗
      ([∗list] v ∈ vs, valOk v) -∗ □ valOk Gr[2]! -∗ (arrBody p -∗ rtWorld) -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hal Hacap Hpad Hd Hdh Hdp Hdat Hvs #Hv Hcl Fr Hs HJ Hra K
  have hr' : 8 * (i + 1 - vs.length) ≤ rest.length := by
    simp only [List.length_append, wordsBytes_length] at hr; omega
  ihave ⟨Hb1, Hany, ⟨%w, He⟩, Hb4⟩ := arr_ext_open vs rest d i hli hr' $$ Hdat
  have q2 : gpr32 f 2 = BitVec.ofNat 32 vs.length := by
    rw [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp
  have q12 : gpr32 f 12 = BitVec.ofNat 32 i := by
    rw [gpr32, h12]; apply BitVec.eq_of_toNat_eq; simp
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  simp only [q2, q12] at hrip
  split at hrip
  · rename_i hc
    have hL : vs.length = i := by
      have := (se_cf vs.length i (by omega) (by omega)).1 hc; omega
    ihave Hfill : bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm
        (wordsBytes (List.replicate (i - vs.length) undefV)) $$ []
    · rw [show i - vs.length = 0 by omega]
      simp only [List.replicate_zero, wordsBytes, List.flatMap_nil, bytesQ_nil]
      iempintro
    iclear Hany
    iapply (seEl_tail' hpr' hcfg hsl hrip hli hic hcap hr hdm (by rw [hgpr]; exact h3)
      (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h5) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h12)
      (by rw [hgpr]; exact h14) (by rw [hgpr]; exact h15)) $$ Hc Hal Hacap Hpad Hd Hdh Hdp Hb1 Hfill He Hb4
      Hvs Hv Hcl Fr Hs HJ Hra K
  rename_i hc
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e2 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e3 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e4 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e5 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e6 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e6, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e7 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e8 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e8, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have e9 := hgpr
  xstep Hc
  try simp (disch := decide) only [gpr32, e9, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr hzf
  try simp (disch := decide) only [h2, h3, h7, h12] at hgpr hzf
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hlt : vs.length < i := by
    have := mt (se_cf vs.length i (by omega) (by omega)).2 hc; omega
  rw [se_fc _ _ hlt (by omega), se_fd d _ _ hlt (by omega), se_fa _ (by omega)] at hgpr hzf
  rw [se_p6] at hzf
  have g0 : (f .GPR)[0]! = d + BitVec.ofNat 64 (8 * vs.length) := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g1 : (f .GPR)[1]! = d + BitVec.ofNat 64 (8 * vs.length) + BitVec.ofNat 64 (8 * (i - vs.length)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g2 : (f .GPR)[2]! = undefV := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have g3 : (f .GPR)[3]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have g4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h4
  have g5 : (f .GPR)[5]! = Gr[2]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
  have g7 : (f .GPR)[7]! = d := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h7
  have g12 : (f .GPR)[12]! = BitVec.ofNat 64 i := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h12
  have g14 : (f .GPR)[14]! = Gr[14]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h14
  have g15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h15
  have hn := se_hn d vs.length (i - vs.length) cap hdm.2.2 (by omega)
  have z0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 (8 * 0) = b := fun b => by simp
  clear hgpr
  generalize hQ : f .GPR = Gq at g0 g1 g2 g3 g4 g5 g7 g12 g14 g15
  have hg0 : f .GPR = fillG Gq (d + BitVec.ofNat 64 (8 * vs.length)) 0 := by
    rw [fillG, z0, se_vset g0 (by decide)]; exact hQ
  ihave K' : seLoopK E Φ Gq (d + BitVec.ofNat 64 (8 * vs.length)) (i - vs.length) $$ [Hal Hacap Hpad Hd Hdh
      Hdp Hb1 He Hb4 Hvs Hcl Fr Hs HJ Hra K]
  · unfold seLoopK
    iintro %f' %⟨hc', hrp, hg'⟩ Hfill
    iapply (seEl_tail' hpr' hc' hsl hrp hli hic hcap hr hdm
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g3)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g4)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g5)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g7)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g12)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g14)
      (by rw [hg']; simp (disch := decide) only [fillG, vector_set!_getElem!_ne]; exact g15))
      $$ Hc Hal Hacap Hpad Hd Hdh Hdp Hb1 Hfill He Hb4 Hvs Hv Hcl Fr Hs HJ Hra K
  obtain ⟨k, hk | hk⟩ : ∃ k, i - vs.length = 2 * k ∨ i - vs.length = 2 * k + 1 :=
    ⟨(i - vs.length) / 2, by omega⟩
  · rw [hk, se_par_even] at hzf
    have hgpr := hg0
    clear hQ hg0
    xstep Hc
    rw [if_pos (by decide)] at hrip
    iapply (se_loop (E := E) (Φ := Φ) hn g1 g2 (k - 1) 0 (by omega) f hcfg hrip hgpr) $$ Hc [] [Hany] K'
    · simp only [List.replicate_zero, wordsBytes, List.flatMap_nil, bytesQ_nil]
      iempintro
    · rw [z0, Nat.sub_zero]
      iexact Hany
  · rw [hk, se_par_odd] at hzf
    have hgpr : f .GPR = Gq.set! 0 (d + BitVec.ofNat 64 (8 * vs.length)) := by
      rw [se_vset g0 (by decide)]; exact hQ
    clear hQ hg0
    xstep Hc
    rw [if_neg (by decide)] at hrip
    rw [show 8 * (i - vs.length) = 8 * (2 * k + 1) by omega]
    ihave ⟨⟨%w0, H0⟩, Hz⟩ := anyBytes_succ8 _ $$ Hany
    rw [ptsN_eq_bytes 8 _ w0]
    xstep Hc with H0 writes (bytesOf 8 Gq[2]!)
    all_goals try mside
    xstep Hc
    xstep Hc
    have e8 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
    have hd : Gq[1]! - (d + BitVec.ofNat 64 (8 * vs.length) + 8#64) =
        BitVec.ofNat 64 (8 * (2 * k + 1)) - BitVec.ofNat 64 (8 * 1) := by
      rw [g1, ← hk, e8]
      generalize BitVec.ofNat 64 (8 * (i - vs.length)) = y
      generalize d + BitVec.ofNat 64 (8 * vs.length) = b
      bv_omega
    rw [hd] at hzf
    rw [g2]
    have hw1 : wordsBytes (List.replicate 1 undefV) = bytesOf 8 undefV := by simp [wordsBytes]
    by_cases hk0 : k = 0
    · subst hk0
      xstep Hc
      rw [if_pos (by decide)] at hrip
      ihave Hw : bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm
          (wordsBytes (List.replicate (i - vs.length) undefV)) $$ [H0]
      · rw [hk, hw1]; iexact H0
      iclear Hz
      unfold seLoopK
      iapply K' $$ %f %⟨hcfg, hrip, by rw [hgpr, fillG, hk, e8]⟩ Hw
    · xstep Hc
      have h0 := (ofBool_sub_eq_zero (a := 8 * (2 * k + 1)) (b := 8 * 1) (by omega) (by omega)).2
        (by omega)
      rw [h0, if_neg (by decide)] at hrip
      xstep Hc
      have hg : f .GPR = fillG Gq (d + BitVec.ofNat 64 (8 * vs.length)) 1 := by rw [hgpr, fillG, e8]
      ihave Hw : bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm
          (wordsBytes (List.replicate 1 undefV)) $$ [H0]
      · rw [hw1]; iexact H0
      iapply (se_loop (E := E) (Φ := Φ) hn g1 g2 (k - 1) 1 (by omega) f hcfg hrip hg) $$ Hc Hw [Hz] K'
      rw [show 8 * (i - vs.length - 1) = 8 * (2 * k) by omega, e8]
      iexact Hz

end heap
end SafeJIT.X86.Sep
