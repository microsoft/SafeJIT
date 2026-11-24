import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Array
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Runtime

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def arrayNewCode : List Byte :=
  [0x55, 0x53, 0x89, 0xfb, 0xbf, 0x18, 0x00, 0x00, 0x00, 0x48, 0x83, 0xec, 0x08, 0xe8, 0x1e, 0x3f,
   0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x7f, 0xc7, 0x00, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc5,
   0x89, 0x58, 0x04, 0x85, 0xdb, 0x74, 0x59, 0x89, 0x58, 0x08, 0x48, 0xc1, 0xe3, 0x03, 0x48, 0x89,
   0xdf, 0xe8, 0xfa, 0x3e, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x5b, 0x48, 0x8d, 0x0c, 0x18, 0x83,
   0xe3, 0x08, 0x48, 0x89, 0x45, 0x10, 0x48, 0xba, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff,
   0x74, 0x0e, 0x48, 0x89, 0x10, 0x48, 0x83, 0xc0, 0x08, 0x48, 0x39, 0xc8, 0x74, 0x12, 0x66, 0x90,
   0x48, 0x89, 0x10, 0x48, 0x83, 0xc0, 0x10, 0x48, 0x89, 0x50, 0xf8, 0x48, 0x39, 0xc8, 0x75, 0xf0,
   0x48, 0x83, 0xc4, 0x08, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xc7, 0x40, 0x08, 0x04, 0x00, 0x00, 0x00, 0xbf, 0x20, 0x00, 0x00, 0x00, 0xe8, 0x9f, 0x3e, 0x00,
   0x00, 0x48, 0x85, 0xc0, 0x75, 0x2a, 0xbf, 0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00,
   0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0xb4, 0xc1, 0x01, 0x00, 0xe8, 0xaf, 0x48, 0x00,
   0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x55, 0x58, 0x00, 0x00, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x89, 0x45, 0x10, 0x48, 0x83, 0xc4, 0x08, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem array_new_code : textCode ⊢ codeAt 0x405f20#64 arrayNewCode := textCode_code (by decide +kernel)

theorem zeros_split8 {a : Addr} (k : Nat) :
    bytesAt a rwPerm (List.replicate (8 * (k + 1)) 0) ⊢
      bytesAt a rwPerm (bytesOf 8 0) ∗ bytesAt (a + 8#64) rwPerm (List.replicate (8 * k) 0) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← List.replicate_append_replicate]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · exact .rfl
  · simp only [List.length_replicate]; exact .rfl

theorem words_snoc {a : Addr} {v : BitVec 64} (i : Nat) :
    bytesAt a rwPerm (wordsBytes (List.replicate i v)) ∗
      bytesAt (a + BitVec.ofNat 64 (8 * i)) rwPerm (bytesOf 8 v) ⊢
      bytesAt a rwPerm (wordsBytes (List.replicate (i + 1) v)) := by
  rw [List.replicate_succ', show wordsBytes (List.replicate i v ++ [v]) =
    wordsBytes (List.replicate i v) ++ bytesOf 8 v by simp [wordsBytes]]
  refine .trans ?_ (bytesQ_append _ _ _).2
  rw [wordsBytes_length, List.length_replicate]

/-- The register file in `array_new`'s fill loop at `0x405f80`, at word `i`. -/
abbrev fillG (Gr : Vector (BitVec 64) 16) (a : Addr) (i : Nat) : Vector (BitVec 64) 16 :=
  Gr.set! 0 (a + BitVec.ofNat 64 (8 * i))

/-- The fill loop's continuation. -/
def fillK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (a : Addr) (n : Nat) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x405f90#64 ∧ f' .GPR = fillG Gr a n⌝ -∗
    bytesAt a rwPerm (wordsBytes (List.replicate n undefV)) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The fill loop at `0x405f80`, at word `i` of `n`. -/
abbrev fillLoop (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (a : Addr) (n i : Nat) :
    Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x405f80#64 → f .GPR = fillG Gr a i →
    ⊢ codeAt 0x405f20#64 arrayNewCode -∗
      bytesAt a rwPerm (wordsBytes (List.replicate i undefV)) -∗
      bytesAt (a + BitVec.ofNat 64 (8 * i)) rwPerm (List.replicate (8 * (n - i)) 0) -∗
      fillK E Φ Gr a n -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

section
variable {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {a : Addr} {n : Nat}

set_option maxHeartbeats 4000000 in
theorem fill_iter (hn : a.toNat + 8 * n < 2 ^ 64) (h1 : Gr[1]! = a + BitVec.ofNat 64 (8 * n))
    (h2 : Gr[2]! = undefV) (i : Nat) (hi : i + 2 ≤ n)
    (hnext : i + 2 < n → fillLoop E Φ Gr a n (i + 2)) : fillLoop E Φ Gr a n i := by
  intro f hcfg hrip hgpr
  iintro #Hc Hw Hz K
  rw [show 8 * (n - i) = 8 * ((n - i - 2) + 1 + 1) by omega]
  ihave ⟨H0, Hz⟩ := zeros_split8 _ $$ Hz
  ihave ⟨H1, Hz⟩ := zeros_split8 _ $$ Hz
  xstep Hc with H0 writes (bytesOf 8 undefV)
  all_goals try mside
  all_goals try (rw [h2]; mside)
  xstep Hc
  have ha : a + BitVec.ofNat 64 (8 * i) + 16#64 + 18446744073709551608#64 =
      a + BitVec.ofNat 64 (8 * i) + 8#64 := by bv_decide
  xstep Hc with H1 writes (bytesOf 8 undefV)
  all_goals try rw [ha]
  all_goals try mside
  all_goals try (rw [h2]; mside)
  xstep Hc
  xstep Hc
  have hc : a + BitVec.ofNat 64 (8 * i) + 16#64 = a + BitVec.ofNat 64 (8 * (i + 2)) := by
    rw [show 8 * (i + 2) = 8 * i + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have hd : a + BitVec.ofNat 64 (8 * (i + 2)) - Gr[1]! =
      BitVec.ofNat 64 (8 * (i + 2)) - BitVec.ofNat 64 (8 * n) := by
    rw [h1]
    generalize BitVec.ofNat 64 (8 * (i + 2)) = x
    generalize BitVec.ofNat 64 (8 * n) = y
    bv_omega
  rw [hc, hd] at hrip
  rw [hc] at hgpr
  ihave Hw := words_snoc i $$ [Hw H0]
  · rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * i) from rfl]; iframe
  ihave Hw := words_snoc (i + 1) $$ [Hw H1]
  · rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; iframe
  by_cases hl : i + 2 = n
  · rw [if_neg fun h => (ofBool_sub_eq_zero (a := 8 * (i + 2)) (b := 8 * n) (by omega) (by omega)).1 h
      (by omega)] at hrip
    subst hl
    unfold fillK
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]⟩ Hw
  · rw [if_pos ((ofBool_sub_eq_zero (a := 8 * (i + 2)) (b := 8 * n) (by omega) (by omega)).2
      (by omega))] at hrip
    iapply (hnext (by omega) f hcfg hrip hgpr) $$ Hc Hw [Hz] K
    rw [show 8 * (n - (i + 2)) = 8 * (n - i - 2) by omega,
      show 8 * (i + 2) = 8 * i + 8 + 8 by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    simp only [← BitVec.add_assoc]
    iexact Hz

theorem fill_loop (hn : a.toNat + 8 * n < 2 ^ 64) (h1 : Gr[1]! = a + BitVec.ofNat 64 (8 * n))
    (h2 : Gr[2]! = undefV) : ∀ k i, i + 2 * k + 2 = n → fillLoop E Φ Gr a n i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact fill_iter hn h1 h2 i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact fill_iter hn h1 h2 i (by omega) fun _ => ih (i + 2) (by omega)

end

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `array_new`'s out-of-memory exit at `0x405fb6`, with RSP 8 below `sp`. -/
theorem arr_oom {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip0 : f .RIP = 0x405fb6#64) (h40 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG0 : f .GPR = Gr0 at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  ihave #Hc := array_new_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc
  have h7 : (f .GPR)[7]! = 0x4183ec#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2 : (f .GPR)[2]! = 14#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6 : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have h4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h40]
  clear hgpr
  generalize hG : f .GPR = Gr at *
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  oomtail 0x405fd1#64 0x405fdb#64

set_option hygiene false in
/-- The side conditions of a 4-byte store to owned bytes. -/
macro "mside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

theorem arr_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 24 0) ⊢
      ptsN p (.own 1) rwPerm 4 0 ∗ ptsN (p + 4#64) (.own 1) rwPerm 4 0 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 0 ∗ anyBytes (p + 12#64) 4 ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 24 (0 : Byte) =
      bytesOf 4 0 ++ (bytesOf 4 0 ++ (bytesOf 4 0 ++ (List.replicate 4 0 ++ bytesOf 8 0))) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]; rw [show p + 4#64 + 4#64 = p + 8#64 by bv_omega]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp only [bytesOf_length, BitVec.ofNat_eq_ofNat]
    rw [show p + 4#64 + 4#64 + 4#64 = p + 12#64 by bv_omega]
    unfold anyBytes; iintro H; iexists _; iframe; ipureintro; rfl
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + 4#64 + 4#64 + BitVec.ofNat 64 4 = p + 16#64 by bv_omega]

theorem si_eq' {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

/-- Owning bytes at `a` shows `a` is a user address. -/
theorem wp_bytes_user {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {bs : List Byte} (hbs : 0 < bs.length) :
    ⊢ bytesQ a dq p bs -∗ (⌜UserAddr a⌝ -∗ bytesQ a dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, si_eq']
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup bs a $$ Hauth Hb
  have hu : UserAddr a := by simpa using hok.user _ _ (hh 0 hbs)
  ispecialize H $$ %hu Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

theorem ofNat_mul16 (k : Nat) : BitVec.ofNat 64 (16 * k) = 16#64 * BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem par_even (k : Nat) : (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k))) &&& 8#32) = 0 := by
  rw [show 8 * (2 * k) = 16 * k by omega, ofNat_mul16]
  generalize BitVec.ofNat 64 k = x
  bv_decide

theorem par_odd (k : Nat) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k + 1))) &&& 8#32) = 8#32 := by
  rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega, BitVec.ofNat_add, ofNat_mul16]
  generalize BitVec.ofNat 64 k = x
  bv_decide

theorem vset_same {G : Vector (BitVec 64) 16} {i : Nat} {x : BitVec 64} (h : G[i]! = x) (hi : i < 16) :
    G.set! i x = G := by
  subst h
  ext j hj; by_cases e : i = j
  · subst e; simp [hi]
  · simp [e]

/-- `array_new`'s epilogue continuation. -/
def epiK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra b r : Addr) (dq : DFrac)
    (pm : Perm) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ (f' .GPR)[0]! = Gr[5]! ∧
      (f' .GPR)[3]! = b ∧ (f' .GPR)[5]! = r ∧ ∀ i ∈ [12, 13, 14, 15], (f' .GPR)[i]! = Gr[i]!⌝ -∗
    bytesAt (sp - 16) rwPerm (qword b) -∗ bytesAt (sp - 8) rwPerm (qword r) -∗
    bytesQ sp dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- `array_new`'s epilogue (at `0x405f90` and `0x405fe4`). -/
theorem arr_epi {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp ra b r : Addr} {dq : DFrac} {pm : Perm}
    (hcfg : Cfg f) (he : f .RIP = 0x405f90#64 ∨ f .RIP = 0x405fe4#64)
    (h4 : (f .GPR)[4]! = sp - 24) (hpr : pm.r = true) :
    ⊢ codeAt 0x405f20#64 arrayNewCode -∗ bytesAt (sp - 16) rwPerm (qword b) -∗
      bytesAt (sp - 8) rwPerm (qword r) -∗ bytesQ sp dq pm (qword ra) -∗
      epiK E Φ (f .GPR) sp ra b r dq pm -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc H2 H3 Hra K
  have a1 : Gr[4]! + 8#64 = sp - 16 := by rw [h4]; bv_omega
  have a2 : Gr[4]! + 8#64 + (8 : BitVec 64) = sp - 8 := by rw [h4]; bv_omega
  have a3 : Gr[4]! + 8#64 + (8 : BitVec 64) + (8 : BitVec 64) = sp := by rw [h4]; bv_omega
  rcases he with hrip | hrip
  all_goals
    xstep Hc; xstep Hc
    xstep Hc with H2 (v := b)
    all_goals try (rw [a1])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
    xstep Hc with H3 (v := r)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self])
    all_goals try (rw [a2])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
    xstep Hc with Hra (v := ra)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self])
    all_goals try (rw [a3])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword]))
    have hX : Cfg f ∧ f .RIP = ra ∧ (f .GPR)[4]! = sp + 8 ∧ (f .GPR)[0]! = Gr[5]! ∧
        (f .GPR)[3]! = b ∧ (f .GPR)[5]! = r ∧ ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self])
      · rw [a3]; try bv_omega
      · intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
    unfold epiK
    iapply K $$ %f %hX H2 H3 Hra

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds malloc_spec.Stmt]

theorem arr_post {v v2 sp len : BitVec 64} {os : OS} (hn0 : 0 < len.toNat)
    (hlen : len.toNat ≤ 100000000)
    (hb : v2.toNat % 16 = 0 ∧ 16 ≤ v2.toNat ∧ v2.toNat + 8 * len.toNat < 2 ^ 64) :
    ⊢ ptsN (v + 4#64) (.own 1) rwPerm 4 (BitVec.setWidth 32 len) -∗
      ptsN (v + 8#64) (.own 1) rwPerm 4 (BitVec.setWidth 32 len) -∗
      anyBytes (v + 12#64) 4 -∗ ptsN (v + 16#64) (.own 1) rwPerm 8 v2 -∗
      ptsN (v2 - 16) (.own 1) rwPerm 8 (BitVec.ofNat (8 * 8) (8 * len.toNat)) -∗
      mpad v2 (8 * len.toNat) -∗
      bytesAt v2 rwPerm (wordsBytes (List.replicate len.toNat undefV)) -∗
      ptsN (v - 16) (.own 1) rwPerm 8 24#(8 * 8) -∗ mpad v 24 -∗
      slots (sp - 144) 10 -∗ slots (sp - 32 - 32) 4 -∗ slots (sp - 32) 1 -∗ slots (sp - 32 + 8) 1 -∗
      slots (sp - 16) 1 -∗ slots (sp - 8) 1 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ heapInv -∗ bnAt 4485824#64 -∗
      anyBytes (4486368#64) 780 -∗ sdWorld -∗
      arrRaw v (List.replicate len.toNat undefV) ∗ newBlk v Kind.arr ∗ slots (sp - 144) 18 ∗
        ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt 4485824#64 ∗
          anyBytes (4486368#64) 780 ∗ sdWorld := by
  iintro Hl Hcap Hpad Hdp Hh Ha Hw HbS HbP Hs Hm4 H0 H1 H2 H3 Hos HS He HA HH Hx Hed Hsd
  isplitl [Hl Hcap Hpad Hdp Hw Hh Ha]
  · unfold arrRaw
    iexists len.toNat, v2, []
    isplitr; · ipureintro; exact ⟨by simp, hn0, by omega⟩
    isplitl [Hl]; · iapply ptsN_cast rfl (by simp) $$ Hl
    isplitl [Hcap]; · iapply ptsN_cast rfl (by simp) $$ Hcap
    isplitl [Hpad]; · iexact Hpad
    isplitl [Hdp]; · iexact Hdp
    iapply mblock_eq.2
    rw [List.append_nil]
    isplitr
    · ipureintro
      refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
      rw [wordsBytes_length]; simp
    isplitl [Hh]; · iexact Hh
    isplitl [Ha]; · iexact Ha
    iexact Hw
  isplitl [HbS HbP]
  · simp only [newBlk, Kind.bsz]
    isplitl [HbS]; · iexact HbS
    iexact HbP
  isplitl [Hs Hm4 H0 H1 H2 H3]
  · ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hm4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H1
    ihave Hs := slots_cat 16 1 (by bv_omega) $$ Hs H2
    iapply slots_cat 17 1 (by bv_omega) $$ Hs H3
  iexists os
  iframe

set_option maxHeartbeats 40000000 in
spec_holds array_new_spec := by
  replace hrip : f .RIP = 0x405f20#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  generalize hln : Gr[7]! = len at *
  iintro #HC #HΦ Hs HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #HR := roImg_rt $$ Hro
  ihave #Hc := array_new_code $$ Ht
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hx, Hed, Hsd⟩
  ihave ⟨Hs, Hs8⟩ := (slots_split (a := sp - 144) (b := sp - 64) 10 8 (by bv_omega)).1 $$ Hs
  ihave ⟨Hm4, Hs4⟩ := (slots_split (a := sp - 64) (b := sp - 32) 4 4 (by bv_omega)).1 $$ Hs8
  ihave ⟨⟨%w0, H0⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w1, H1⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave H1 := slots_of_ptsN $$ H1
  ihave ⟨⟨%w2, H2⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (sp - 32) w0, show sp - 32 + 8 + 8 = sp - 16 by bv_omega,
    ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w3]
  obtain ⟨r0, hr0⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 r0)
  all_goals try (rw [hs8])
  all_goals try (subst hr0; mside)
  rw [bytesOf_qword r0]
  have hs16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H2 writes (bytesOf 8 b0)
  all_goals try (rw [hs16])
  all_goals try (subst hb0; mside)
  all_goals try (subst hb0; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword b0]
  have e0 := hgpr
  xstep Hc
  simp only [gpr32, e0] at hgpr
  xstep Hc; xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by vfact
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405f32#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]!.toNat = 24 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have h3c : (f .GPR)[3]! = len := by
    rw [hgpr, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hln]
    have := hlen; rw [← hln] at this ⊢; bv_omega
  have hkc : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show sp - 32 - 32 = sp - 64 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hm4 H0
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hm4 Hos He H0
  subst hra1
  have g3 : (f2 .GPR)[3]! = len := (hk2 3 (by decide)).trans h3c
  have gk : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    refine (hk2 i ?_).trans (hkc i hi)
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  clear hk2 hkc hgpr e1 hrip M h4c h7c h3c hs32 hs16 hs8
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  ihave H0 := slot_of_qword' $$ H0
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hm4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H1
    iapply (arr_oom (sp := sp - 16) hcfg hrip (by rw [hgpr, h42]; bv_omega) hpm) $$ Ht HR [Hs] Hos HS HΦ
    iapply slots_mv (by bv_omega) $$ Hs
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hv)
  · exact absurd h0 hv
  ihave Hv := mblock_eq.1 $$ Hv
  icases Hv with ⟨%hmb, HbS, HbP, Hv⟩
  ihave ⟨Hty, Hl, Hcap, Hpad, Hdp⟩ := arr_blk $$ Hv
  rw [ptsN_eq_bytes 4 v, ptsN_eq_bytes 4 (v + 4#64), ptsN_eq_bytes 4 (v + 8#64)]
  xstep Hc with Hty writes (bytesOf 4 1#32)
  all_goals try (rw [h02])
  all_goals try mside4
  xstep Hc
  have e5 := hgpr
  xstep Hc with Hl writes (bytesOf 4 (len.setWidth 32))
  all_goals try (rw [h02])
  all_goals try mside4
  all_goals try (simp only [gpr32, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]; mside4)
  have e6 := hgpr
  xstep Hc; xstep Hc
  simp only [gpr32, e6, e5] at hrip
  simp (disch := decide) only [vector_set!_getElem!_ne, g3] at hrip
  clear e5 e6
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hty
  iintro %hu Hty
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hl := ptsN_of_bytes $$ Hl
  by_cases hl0 : len = 0
  · subst hl0
    rw [if_pos (by decide)] at hrip
    xstep Hc with Hcap writes (bytesOf 4 4#32)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self])
    all_goals try (rw [h02])
    all_goals try mside4
    xstep Hc
    have e1 := hgpr
    ihave ⟨⟨%w0', H0⟩, -⟩ := slots_succ.1 $$ H0
    rw [ptsN_eq_bytes 8 (sp - 32) w0']
    have hs32 : (f2 .GPR)[4]! - 8 = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
    generalize hG3 : f2 .GPR = G3 at *
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x405fb1#64 := ⟨_, rfl⟩
    have hs32' : G2[4]! - 8 = sp - 32 := by rw [h42]; bv_omega
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try (rw [hs32])
    all_goals try (rw [hs32'])
    all_goals try (subst hra2; mside)
    rw [bytesOf_qword ra2]
    have h4c : (f2 .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
    have h7c : (f2 .GPR)[7]!.toNat = 32 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rfl
    have hkc : ∀ i ∈ [3, 12, 13, 14, 15], (f2 .GPR)[i]! = G2[i]! := by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr, e1]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have h5c : (f2 .GPR)[5]! = v := by
      rw [hgpr, e1]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
    have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
      hcfg hrip rfl
    rw [h4c, h7c, show sp - 32 - 32 = sp - 64 by bv_omega] at M
    ihave Hm4 := slots_mv (b := sp - 64) (by bv_omega) $$ Hm4
    iapply M $$ Ht HA Hos He Hm4 H0
    iintro %f3 %v2 %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv2 HA Hm4 Hos He H0
    subst hra2
    have q3 : (f3 .GPR)[3]! = 0 := (hk3 3 (by decide)).trans ((hkc 3 (by decide)).trans g3)
    have q5 : (f3 .GPR)[5]! = v := (hk3 5 (by decide)).trans h5c
    have qk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi
      refine (hk3 i ?_).trans ((hkc i ?_).trans (gk i ?_)) <;>
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢ <;> omega
    clear hk3 hkc hgpr e1 hrip M h4c h7c h5c hs32 hs32'
    generalize hG4 : f3 .GPR = G4 at *
    xstep Hc; xstep Hc
    ihave H0 := slot_of_qword' $$ H0
    by_cases hv2 : v2 = 0
    · subst hv2
      rw [if_neg (by rw [h03]; decide)] at hrip
      ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hm4
      ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
      ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H1
      iapply (arr_oom (sp := sp - 16) hcfg hrip (by rw [hgpr, h43]; bv_omega) hpm) $$ Ht HR [Hs] Hos HS HΦ
      iapply slots_mv (by bv_omega) $$ Hs
    rw [if_pos (by rw [h03, show (v2 == 0) = false by simpa using hv2]; decide)] at hrip
    icases Hv2 with (%h0 | Hv2)
    · exact absurd h0 hv2
    rw [ptsN_eq_bytes 8 (v + 16#64)]
    xstep Hc with Hdp writes (bytesOf 8 v2)
    all_goals try (rw [q5])
    all_goals try mside
    all_goals try (rw [h03]; mside)
    iapply (arr_epi hcfg (.inr hrip) (by rw [hgpr, h43]; bv_omega) hpr') $$ Hc H2 H3 Hra
    unfold epiK
    iintro %f' %⟨hcfg', hrip', h4', h0', h3', h5', hk'⟩ H2 H3 Hra
    rw [hgpr, q5] at h0'
    have hret : XRet Gr sp ra f' := by
      refine ⟨hcfg', hrip', h4', ?_⟩
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h3', hb0]
      · rw [h5', hr0]
      all_goals rw [hk' _ (by decide), hgpr, qk _ (by decide)]
    ihave H2 := slot_of_qword' $$ H2
    ihave H3 := slot_of_qword' $$ H3
    ihave Hdp := ptsN_of_bytes $$ Hdp
    ihave Hcap := ptsN_of_bytes $$ Hcap
    iapply K $$ %f' %hret [Hty Hl Hcap Hpad Hdp Hv2 HbS HbP Hs Hm4 H0 H1 H2 H3 Hos HS He HA HH Hx Hed Hsd] Hra
    dsimp only
    rw [h0']
    isplitr
    · ipureintro; exact ⟨hmb.1, hmb.2.1, by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu⟩
    iframe Hty
    isplitl [Hl Hcap Hpad Hdp Hv2]
    · unfold arrRaw
      iexists 4, v2, List.replicate 32 0
      isplitr; · ipureintro; decide
      isplitl [Hl]; · iapply ptsN_cast rfl (by simp) $$ Hl
      isplitl [Hcap]; · iexact Hcap
      isplitl [Hpad]; · iexact Hpad
      isplitl [Hdp]; · iexact Hdp
      iapply (show mblock v2 32 (List.replicate 32 0) ⊢ mblock v2 (8 * 4)
        (wordsBytes (List.replicate (BitVec.toNat (0 : BitVec 64)) undefV) ++ List.replicate 32 0)
        from .rfl) $$ Hv2
    isplitl [HbS HbP]; · simp only [newBlk, Kind.bsz]; iframe
    isplitl [Hs Hm4 H0 H1 H2 H3]
    · ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hm4
      ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
      ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H1
      ihave Hs := slots_cat 16 1 (by bv_omega) $$ Hs H2
      iapply slots_cat 17 1 (by bv_omega) $$ Hs H3
    iexists os; iframe
  have hsw : BitVec.setWidth 32 len ≠ 0 := by intro h; apply hl0; bv_omega
  rw [if_neg (by rw [show (BitVec.setWidth 32 len == 0) = false by simpa using hsw]; decide)] at hrip
  have e7 := hgpr
  xstep Hc with Hcap writes (bytesOf 4 (len.setWidth 32))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try (rw [h02])
  all_goals try mside4
  all_goals try (simp only [gpr32, e7]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]; mside4)
  xstep Hc; xstep Hc
  have hsh : G2[3]! <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * len.toNat) := by
    rw [g3, show (3#8 &&& 63#8) = 3#8 by decide]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hsh] at hgpr
  have e1 := hgpr
  ihave ⟨⟨%w0', H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0']
  have hs32 : (f2 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have hs32' : G2[4]! - 8 = sp - 32 := by rw [h42]; bv_omega
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x405f56#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs32])
  all_goals try (rw [hs32'])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4c : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f2 .GPR)[7]!.toNat = 8 * len.toNat := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp; omega
  have hkc : ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h3c : (f2 .GPR)[3]! = BitVec.ofNat 64 (8 * len.toNat) := by
    rw [hgpr, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5c : (f2 .GPR)[5]! = v := by
    rw [hgpr, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show sp - 32 - 32 = sp - 64 by bv_omega] at M
  ihave Hm4 := slots_mv (b := sp - 64) (by bv_omega) $$ Hm4
  iapply M $$ Ht HA Hos He Hm4 H0
  iintro %f3 %v2 %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv2 HA Hm4 Hos He H0
  subst hra2
  have q3 : (f3 .GPR)[3]! = BitVec.ofNat 64 (8 * len.toNat) := (hk3 3 (by decide)).trans h3c
  have q5 : (f3 .GPR)[5]! = v := (hk3 5 (by decide)).trans h5c
  have qk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    refine (hk3 i ?_).trans ((hkc i ?_).trans (gk i ?_)) <;>
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢ <;> omega
  clear hk3 hkc hgpr e1 hrip M h4c h7c h5c h3c hs32 hs32'
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc; xstep Hc
  ihave H0 := slot_of_qword' $$ H0
  by_cases hv2 : v2 = 0
  · subst hv2
    rw [if_pos (by rw [h03]; decide)] at hrip
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hm4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H1
    iapply (arr_oom (sp := sp - 16) hcfg hrip (by rw [hgpr, h43]; bv_omega) hpm) $$ Ht HR [Hs] Hos HS HΦ
    iapply slots_mv (by bv_omega) $$ Hs
  rw [if_neg (by rw [h03, show (v2 == 0) = false by simpa using hv2]; decide)] at hrip
  icases Hv2 with (%h0 | Hv2)
  · exact absurd h0 hv2
  ihave Hv2 := mblock_eq.1 $$ Hv2
  icases Hv2 with ⟨%hb, Hh, Ha, Hv2⟩
  xstep Hc
  have e9 := hgpr
  xstep Hc
  have e8 := hgpr
  rw [ptsN_eq_bytes 8 (v + 16#64)]
  xstep Hc with Hdp writes (bytesOf 8 v2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try (rw [q5])
  all_goals try mside
  all_goals try (rw [h03]; mside)
  all_goals try (simp only [e8]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h03]; mside)
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e9, vector_set!_getElem!_ne, q3, h03] at hrip hgpr
  clear e8 e9
  generalize hGl : f3 .GPR = Gl at *
  have l0 : Gl[0]! = v2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h03]
  have l1 : Gl[1]! = v2 + BitVec.ofNat 64 (8 * len.toNat) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have l2 : Gl[2]! = undefV := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  have l4 : Gl[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43]; bv_omega
  have l5 : Gl[5]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q5]
  have lk : ∀ i ∈ [12, 13, 14, 15], Gl[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk _ (by decide)
  have hn0 : 0 < len.toNat := by bv_omega
  clear hgpr
  ihave HK : fillK E Φ Gl v2 len.toNat $$ [Hty Hl Hcap Hpad Hdp Hh Ha HbS HbP Hs Hm4 H0 H1 H2 H3
      Hos HS He HA HH Hx Hed Hsd Hra K]
  · unfold fillK
    iintro %f' %⟨hcfg', hrip', hgpr'⟩ Hw
    iapply (arr_epi hcfg' (.inl hrip') (by rw [hgpr']; simp (disch := decide) only
      [vector_set!_getElem!_ne, l4]) hpr') $$ Hc H2 H3 Hra
    unfold epiK
    iintro %f'' %⟨hcfg'', hrip'', h4'', h0'', h3'', h5'', hk''⟩ H2 H3 Hra
    rw [hgpr'] at h0'' hk''
    simp (disch := decide) only [vector_set!_getElem!_ne, l5] at h0''
    have hret : XRet Gr sp ra f'' := by
      refine ⟨hcfg'', hrip'', h4'', ?_⟩
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h3'', hb0]
      · rw [h5'', hr0]
      all_goals rw [hk'' _ (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]
      all_goals exact lk _ (by decide)
    ihave H2 := slot_of_qword' $$ H2
    ihave H3 := slot_of_qword' $$ H3
    ihave Hdp := ptsN_of_bytes $$ Hdp
    ihave Hcap := ptsN_of_bytes $$ Hcap
    iapply K $$ %f'' %hret [Hty Hl Hcap Hpad Hdp Hw Hh Ha HbS HbP Hs Hm4 H0 H1 H2 H3 Hos HS He HA HH Hx Hed Hsd] Hra
    dsimp only
    rw [h0'']
    isplitr
    · ipureintro; exact ⟨hmb.1, hmb.2.1, by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu⟩
    iframe Hty
    iapply (arr_post hn0 hlen ⟨hb.1, hb.2.1, hb.2.2.1⟩) $$ Hl Hcap Hpad Hdp Hh Ha Hw HbS HbP Hs Hm4 H0 H1
      H2 H3 Hos HS He HA HH Hx Hed Hsd
  have hn : v2.toNat + 8 * len.toNat < 2 ^ 64 := hb.2.2.1
  obtain ⟨k, hk | hk⟩ : ∃ k, len.toNat = 2 * k ∨ len.toNat = 2 * k + 1 := ⟨len.toNat / 2, by omega⟩
  · rw [hk, par_even] at hrip
    rw [if_pos (by decide)] at hrip
    have hg : f3 .GPR = fillG Gl v2 0 := by
      rw [fillG, show v2 + BitVec.ofNat 64 (8 * 0) = v2 by simp, vset_same l0 (by decide)]
      exact hGl
    iapply (fill_loop (E := E) (Φ := Φ) hn l1 l2 (k - 1) 0 (by omega) f3 hcfg hrip hg) $$ Hc [] [Hv2] HK
    · simp only [List.replicate_zero, wordsBytes, List.flatMap_nil, bytesQ_nil]
      iempintro
    · rw [show v2 + BitVec.ofNat 64 (8 * 0) = v2 by simp, Nat.sub_zero]
      iexact Hv2
  · rw [hk, par_odd] at hrip
    rw [if_neg (by decide)] at hrip
    ihave Hv2 := (show bytesAt v2 rwPerm (List.replicate (8 * len.toNat) 0) ⊢
      bytesAt v2 rwPerm (List.replicate (8 * (2 * k + 1)) 0) by rw [hk]) $$ Hv2
    ihave ⟨Hw0, Hz⟩ := zeros_split8 _ $$ Hv2
    xstep Hc with Hw0 writes (bytesOf 8 undefV)
    all_goals try mside
    all_goals try (simp only [l0, l2]; mside)
    xstep Hc
    xstep Hc
    xstep Hc
    have hd : Gl[0]! + 8#64 - Gl[1]! =
        BitVec.ofNat 64 (8 * 1) - BitVec.ofNat 64 (8 * len.toNat) := by
      rw [l0, l1]
      generalize BitVec.ofNat 64 (8 * len.toNat) = y
      rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
      bv_omega
    rw [hd] at hrip
    have hw1 : wordsBytes (List.replicate 1 undefV) = bytesOf 8 undefV := by simp [wordsBytes]
    by_cases hk0 : k = 0
    · subst hk0
      have hl1 : len.toNat = 1 := by omega
      rw [hl1, if_pos (by decide)] at hrip
      ihave Hw : bytesAt v2 rwPerm (wordsBytes (List.replicate len.toNat undefV)) $$ [Hw0]
      · rw [hl1, hw1]; iexact Hw0
      iclear Hz
      unfold fillK
      iapply HK $$ %f3 %⟨hcfg, hrip, by rw [hgpr, fillG, hl1, l0]⟩ Hw
    · rw [if_neg fun h => absurd ((ofBool_sub_eq_zero (a := 8 * 1) (b := 8 * len.toNat) (by omega)
        (by omega)).2 (by omega)) (by rw [h]; decide)] at hrip
      xstep Hc
      have hg : f3 .GPR = fillG Gl v2 1 := by rw [hgpr, fillG, l0]
      ihave Hw : bytesAt v2 rwPerm (wordsBytes (List.replicate 1 undefV)) $$ [Hw0]
      · rw [hw1]; iexact Hw0
      iapply (fill_loop (E := E) (Φ := Φ) hn l1 l2 (k - 1) 1 (by omega) f3 hcfg hrip hg) $$ Hc Hw [Hz] HK
      rw [show 8 * (len.toNat - 1) = 8 * (2 * k) by omega]
      iexact Hz

end heap

def rtNewArrayCode : List Byte :=
  [0x41, 0x54, 0x49, 0x89, 0xfc, 0x89, 0xf7, 0x55, 0x53, 0x89, 0xf3, 0xe8, 0xc0, 0xdf, 0xff, 0xff,
   0x48, 0x63, 0xd3, 0x4c, 0x89, 0xe6, 0x48, 0x8b, 0x78, 0x10, 0x48, 0x89, 0xc5, 0x48, 0xc1, 0xe2,
   0x03, 0xe8, 0x4a, 0x2d, 0x00, 0x00, 0x48, 0x89, 0xef, 0xe8, 0x92, 0xcf, 0xff, 0xff, 0x5b, 0x48,
   0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x48, 0x09, 0xe8, 0x5d, 0x41, 0x5c, 0xc3]

theorem rt_new_array_code : textCode ⊢ codeAt 0x407f50#64 rtNewArrayCode :=
  textCode_code (by decide +kernel)

theorem rna_sub (x : BitVec 64) : x - 24 - 8 = x - 32 ∧ x - 32 - 144 = x - 176 := by
  constructor <;> bv_omega

theorem rna_sub2 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega

theorem rna_shl (n : Nat) (h : n ≤ 100000000) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) <<< (3#8 &&& 63#8)).toNat = 8 * n := by
  have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have h2 : ∀ x : BitVec 32, x < 0x8000000#32 →
      BitVec.signExtend 64 x <<< (3#8 &&& 63#8) = BitVec.setWidth 64 x * 8#64 := by
    intro x hx; bv_decide
  rw [h1, h2 _ (by rw [BitVec.lt_def]; simp; omega)]
  simp [BitVec.toNat_mul]; omega

theorem rna_add (x : BitVec 64) : x - 32 + 8 + 8 = x - 16 ∧ x - 32 + 8 + 8 + 8 = x - 8 ∧
    x - 32 + 8 + 8 + 8 + 8 = x := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem rna_pop (x : BitVec 64) : x - 24 + 8 = x - 16 ∧ x - 16 + 8 = x - 8 ∧ x - 8 + 8 = x := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem rna_tag (p : BitVec 64) : 0xfffc000000000000#64 ||| p = objTag ||| p := by
  simp only [objTag]

theorem rna_slot {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem rna_slots {sp w0 w1 w2 w3 : BitVec 64} :
    ⊢ slots (sp - 176) 18 -∗ bytesAt (sp - 32) rwPerm (qword w0) -∗ bytesAt (sp - 24) rwPerm (qword w1) -∗
      bytesAt (sp - 16) rwPerm (qword w2) -∗ bytesAt (sp - 8) rwPerm (qword w3) -∗
      slots (sp - 176) 22 := by
  iintro Hs H0 H1 H2 H3
  ihave H0 := rna_slot $$ H0
  ihave H1 := rna_slot $$ H1
  ihave H2 := rna_slot $$ H2
  ihave H3 := rna_slot $$ H3
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 19 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 20 1 (by bv_omega) $$ Hs H2
  iapply slots_cat 21 1 (by bv_omega) $$ Hs H3

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem rna_body {p d : Addr} {cap : Nat} {rest : List Byte} {vs : List (BitVec 64)}
    (hcap : (List.replicate vs.length undefV).length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 28)
    (hb : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64 ∧
      (wordsBytes (List.replicate vs.length undefV) ++ rest).length = 8 * cap) :
    ⊢ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (List.replicate vs.length undefV).length) -∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (p + 12#64) 4 -∗
      bytesQ (p + 16#64) (.own 1) rwPerm (bytesOf 8 d) -∗
      ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat (8 * 8) (8 * cap)) -∗ mpad d (8 * cap) -∗
      bytesAt d rwPerm (wordsBytes vs) -∗
      bytesQ (d + BitVec.ofNat 64 (wordsBytes (List.replicate vs.length undefV)).length) (.own 1)
        rwPerm rest -∗
      objBody p .arr := by
  simp only [List.length_replicate, wordsBytes_length] at hcap hb ⊢
  iintro #Hv Hl Hcap Hpad Hdp Hh Hha Hm Hr
  ihave Hdp := ptsN_of_bytes (n := 8) $$ Hdp
  ihave Hm := (bytesQ_append (wordsBytes vs) rest d).2 $$ [Hm Hr]
  · rw [wordsBytes_length]; iframe
  ihave Hm := (mblock_eq (bs := wordsBytes vs ++ rest)).2 $$ [Hh Hha Hm]
  · isplitr
    · ipureintro
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
      have := hb.2.2.2
      simp only [List.length_append, wordsBytes_length, List.length_replicate] at this ⊢
      exact this
    iframe
  unfold objBody arrBody arrRaw
  iexists vs
  isplitl
  · iexists cap, d, rest
    isplitr; · ipureintro; exact hcap
    iframe
  · iexact Hv

variable [SafeJIT.Holds array_new_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
  [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds rt_new_array_spec := by
  replace hrip : f .RIP = 0x407f50#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hv Hs HW Hb Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, #Hdb⟩
  ihave #Hc := rt_new_array_code $$ Ht
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 176) (b := sp - 32) 18 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w1, H1⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w2, H2⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (sp - 32) w0, show sp - 32 + 8 = sp - 24 by bv_omega,
    ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 + 8 = sp - 16 by bv_omega,
    ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w3]
  obtain ⟨r12, hr12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 r12)
  all_goals try (rw [hs8])
  all_goals try (subst hr12; mside)
  rw [bytesOf_qword r12]
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have hs16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H2 writes (bytesOf 8 r5)
  all_goals try (rw [hs16])
  all_goals try (subst hr5; mside)
  all_goals try (subst hr5; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r5]
  have hs24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; bv_omega
  xstep Hc with H1 writes (bytesOf 8 r3)
  all_goals try (rw [hs24])
  all_goals try (subst hr3; mside)
  all_goals try (subst hr3; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r3]
  have e5 := hgpr
  xstep Hc
  simp only [gpr32, e5, e2] at hgpr
  have hNl : vs.length < 2 ^ 32 := by omega
  have hw : BitVec.setWidth 64 (BitVec.setWidth 32 Gr[6]!) = BitVec.ofNat 64 vs.length := by
    rw [hn]; apply BitVec.eq_of_toNat_eq; simp; omega
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have h7c : (f .GPR)[7]! = BitVec.ofNat 64 vs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hw]
  have h3c : (f .GPR)[3]! = BitVec.ofNat 64 vs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hw]
  have h12c : (f .GPR)[12]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkc : ∀ i ∈ [5, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr e5 e2
  generalize hG5 : f .GPR = G5 at *
  have hs32 : G5[4]! - 8 = sp - 32 := by
    rw [h4c, (rna_sub sp).1]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407f60#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7' : (f .GPR)[7]! = BitVec.ofNat 64 vs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have M := array_new_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [h7']; simp; omega)
  rw [h4', (rna_sub sp).2, h7', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : vs.length < 2 ^ 64)] at M
  iapply M $$ [] HΦ Hs HW H0
  · unfold rtCtx; isplitr; · ipureintro; exact hpm
    isplitr; · iexact Ht
    isplitr; · iexact Hro
    iexact Hdb
  iintro %f2 %hret2 ⟨%hp, Hty, Ha, Hnb, Hs, HW⟩ H0
  obtain ⟨hcfg2, hrip2, h42, hk2⟩ := hret2
  rw [hra1] at hrip2
  have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; exact rna_sub2 sp
  have gk : ∀ i ∈ [5, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hk2 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega), hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkc _ (by decide)
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 vs.length := by
    rw [hk2 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3c]
  have g12 : (f2 .GPR)[12]! = Gr[7]! := by
    rw [hk2 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12c]
  clear hk2 h42 M hgpr h4' h7' hs32 h4c h7c h3c h12c hkc hrip
  generalize hp0 : (f2 .GPR)[0]! = p at *
  generalize hG6 : f2 .GPR = G6 at *
  unfold arrRaw
  icases Ha with ⟨%cap, %d, %rest, %hcap, Hl, Hcap, Hpad, Hdp, Hm⟩
  ihave Hm := mblock_eq.1 $$ Hm
  icases Hm with ⟨%hb, Hh, Hha, Hm⟩
  ihave ⟨Hm, Hr⟩ := (bytesQ_append _ _ _).1 $$ Hm
  rw [ptsN_eq_bytes 8 (p + 16#64) d]
  xstep Hc
  xstep Hc
  xstep Hc with Hdp (v := d)
  all_goals try (rw [hp0]; mside)
  xstep Hc
  xstep Hc
  simp only [gpr32, hG6, g3] at hgpr
  have k2 : (f2 .GPR)[2]!.toNat = (wordsBytes vs).length := by
    rw [hgpr, wordsBytes_length]
    simp (disch := decide) only [vector_set!_getElem!_self]
    exact rna_shl _ (by omega)
  have k6 : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g12]
  have k7 : (f2 .GPR)[7]! = d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k5 : (f2 .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp0]
  have k4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  have k3 : (f2 .GPR)[3]! = BitVec.ofNat 64 vs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  have kk : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact gk _ (by decide)
  clear hgpr hpost4 g3 g4 g12 gk
  generalize hG7 : f2 .GPR = G7 at *
  have hs32' : G7[4]! - 8 = sp - 32 := by rw [k4, (rna_sub sp).1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407f76#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs32'])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32']
  have h2' : (f2 .GPR)[2]!.toNat = (wordsBytes vs).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k2]
  have h6' : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k6]
  have h7' : (f2 .GPR)[7]! = d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k7]
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := wordsBytes vs)
    (ds := wordsBytes (List.replicate vs.length undefV)) (ra := ra2) (dq := dq) (dq' := .own 1)
    (pm := ps) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2' (by simp [wordsBytes_length]) hps
    ⟨rfl, rfl⟩ rfl
  rw [h4', h6', h7'] at M
  iapply M $$ Ht Hb Hm H0
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ Hb Hm H0
  rw [hra2] at hrip3
  have q5 : (f3 .GPR)[5]! = p := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k5]
  have q4 : (f3 .GPR)[4]! = sp - 24 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self]; exact rna_sub2 sp
  have qk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hg3, hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact kk _ (by decide)
  rw [h6', h7']
  clear hg3 hgpr h4' h2' h6' h7' k2 k3 k4 k5 k6 k7 kk hs32' M
  ihave HB := rna_body hcap hb $$ Hv Hl Hcap Hpad Hdp Hh Hha Hm Hr
  ihave ⟨HH, HWk⟩ := rtWorld_heap $$ HW
  ihave Hty := (show ptsN p (.own 1) rwPerm 4 1#32 ⊢ ptsN p (.own 1) rwPerm 4 Kind.arr.code from .rfl) $$ Hty
  xstep Hc
  have q7 : (f3 .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q5]
  have q4' : (f3 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have q5' : (f3 .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q5]
  have qk' : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk _ (by decide)
  clear hgpr q4 q5 qk hcfg3 hrip3
  generalize hG8 : f3 .GPR = G8 at *
  have hs32'' : G8[4]! - 8 = sp - 32 := by rw [q4', (rna_sub sp).1]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x407f7e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs32''])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have s4 : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32'']
  have s7 : (f3 .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q7]
  have s5 : (f3 .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q5']
  have sk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk' _ (by decide)
  have GA := gc_add_spec (LS := []) (k := .arr) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [s7]; exact hp)
  rw [s4, s7] at GA
  iapply GA $$ Ht HH Hty [] HB Hnb H0
  · simp only [objRest]; iempintro
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, Ho⟩ H0
  rw [hra3] at hrip4
  ihave HW := HWk $$ HH
  have t4 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; exact rna_sub2 sp
  have t5 : (f4 .GPR)[5]! = p := by rw [hk4 5 (by decide), s5]
  have tk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hk4 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
    exact sk i hi
  clear hk4 h44 s4 s5 s7 sk GA
  generalize hG9 : f4 .GPR = G9 at *
  xstep Hc with H1 (v := r3)
  all_goals try (rw [t4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  xstep Hc
  xstep Hc
  have u4 : (f4 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, t4]
    exact (rna_pop sp).1
  have u0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t5]; exact rna_tag p
  have u3 : (f4 .GPR)[3]! = Gr[3]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr3]
  have uk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact tk _ (by decide)
  clear hgpr t4 t5 tk
  generalize hG10 : f4 .GPR = G10 at *
  xstep Hc with H2 (v := r5)
  all_goals try (rw [u4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have v4 : (f4 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, u4]
    exact (rna_pop sp).2.1
  have v0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u0]
  have vk : ∀ i ∈ [3, 5, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, u3, hr5] <;>
      exact uk _ (by decide)
  clear hgpr u4 u0 u3 uk
  generalize hG11 : f4 .GPR = G11 at *
  xstep Hc with H3 (v := r12)
  all_goals try (rw [v4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have w4 : (f4 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, v4]
    exact (rna_pop sp).2.2
  have w0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v0]
  have wk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr12] <;>
      exact vk _ (by decide)
  clear hgpr v4 v0 vk
  generalize hG12 : f4 .GPR = G12 at *
  xstep Hc with Hra (v := ra)
  all_goals try (rw [w4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, w4]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact wk _ (by simp [calleeSaved])
  have x0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, w0]
  iapply K $$ %f4 %hret [Ho Hb Hs H0 H1 H2 H3 HW] Hra
  iexists p
  isplitr; · ipureintro; exact x0
  iframe Ho Hb HW
  iapply rna_slots $$ Hs H0 H1 H2 H3

end heap

end SafeJIT.X86.Sep
