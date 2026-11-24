/-
`fmt_int` (`src/libc/fmt.c`) in separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.FmtField

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `fmt_int`, `0x408cc0`–`0x408d89`. -/
def fmtIntCode : List Byte :=
  [0x55, 0xb8, 0xf2, 0x84, 0x41, 0x00, 0x49, 0x89, 0xfa, 0x49, 0x89, 0xf3, 0x53, 0xbb, 0x03, 0x85,
   0x41, 0x00, 0x48, 0x83, 0xec, 0x28, 0x45, 0x85, 0xc9, 0x48, 0x0f, 0x45, 0xd8, 0x48, 0x85, 0xd2,
   0x0f, 0x84, 0x9a, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x4d, 0x63, 0xc0, 0x31, 0xf6, 0x48, 0x8d,
   0x6c, 0x24, 0x17, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x89, 0xf8, 0x31, 0xd2, 0x49, 0x89, 0xe9,
   0x49, 0xf7, 0xf0, 0x49, 0x29, 0xf1, 0x48, 0x83, 0xc6, 0x01, 0x0f, 0xb6, 0x14, 0x13, 0x41, 0x88,
   0x11, 0x48, 0x89, 0xfa, 0x48, 0x89, 0xc7, 0x4c, 0x39, 0xc2, 0x72, 0x06, 0x48, 0x83, 0xfe, 0x17,
   0x76, 0xd6, 0xba, 0x18, 0x00, 0x00, 0x00, 0x48, 0x29, 0xf2, 0x49, 0x63, 0x43, 0x10, 0x85, 0xc0,
   0x78, 0x3e, 0x49, 0x89, 0xc0, 0x41, 0xc7, 0x43, 0x04, 0x00, 0x00, 0x00, 0x00, 0x49, 0x29, 0xf0,
   0x48, 0x39, 0xc6, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x0f, 0x43, 0xc0, 0x48, 0x83, 0xec, 0x08,
   0x48, 0x63, 0xc9, 0x4c, 0x89, 0xd7, 0x56, 0x4c, 0x89, 0xde, 0x4c, 0x8d, 0x4c, 0x14, 0x10, 0xba,
   0x2d, 0x82, 0x41, 0x00, 0xe8, 0x77, 0xfd, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0x5d, 0xc3,
   0x45, 0x31, 0xc0, 0x48, 0x85, 0xf6, 0x41, 0x0f, 0x94, 0xc0, 0xeb, 0xd0, 0x0f, 0x1f, 0x40, 0x00,
   0x31, 0xf6, 0xba, 0x18, 0x00, 0x00, 0x00, 0xeb, 0xa1]

variable [G : EngineGS]

theorem fmt_int_code : textCode ⊢ codeAt 0x408cc0#64 fmtIntCode := textCode_code (by decide +kernel)

theorem fi_rem_lt (x : BitVec 128) (y : BitVec 64) (hy : y ≠ 0) :
    ((x % y.setWidth 128).setWidth 64).toNat < y.toNat := by
  have hy' : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hy
    · exact h
  have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  have := Nat.mod_lt x.toNat hy'
  rw [Nat.mod_eq_of_lt (by omega)]; exact this

section
variable {E : CoPset} {Φ : Byte → IP}

/-- `fmt_int`'s digit loop at `0x408cf8` with `n` digits written. -/
def fiLoop (E : CoPset) (Φ : Byte → IP) (sp T : Addr) (dT : List Byte) (pm : Perm)
    (G0 : Vector (BitVec 64) 16) (n : Nat) : Prop :=
  ∀ (f : Regs) (bs : List Byte), bs.length = 24 → n < 24 → Cfg f → f .RIP = 0x408cf8#64 →
    (f .GPR)[4]! = sp - 56 → (f .GPR)[5]! = sp - 33 → (f .GPR)[3]! = T →
    (f .GPR)[6]! = BitVec.ofNat 64 n → 0 < (f .GPR)[8]!.toNat → (f .GPR)[8]!.toNat ≤ 16 →
    (∀ j ∈ [1, 10, 11, 12, 13, 14, 15], (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408cc0#64 fmtIntCode -∗ □ bytesQ T .discard pm dT -∗ bytesAt (sp - 56) rwPerm bs -∗
      (∀ (f' : Regs) (n' : Nat) (bs' : List Byte), ⌜Cfg f' ∧ f' .RIP = 0x408d22#64 ∧ n' ≤ 24 ∧
          bs'.length = 24 ∧ (f' .GPR)[4]! = sp - 56 ∧ (f' .GPR)[6]! = BitVec.ofNat 64 n' ∧
          (∀ j ∈ [1, 10, 11, 12, 13, 14, 15], (f' .GPR)[j]! = G0[j]!)⌝ -∗
        bytesAt (sp - 56) rwPerm bs' -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem fi_iter {sp T : Addr} {dT : List Byte} {pm : Perm} {G0 : Vector (BitVec 64) 16}
    (hpm : pm.r = true) (hdT : dT.length = 16) (n : Nat)
    (hnext : n + 1 < 24 → fiLoop E Φ sp T dT pm G0 (n + 1)) : fiLoop E Φ sp T dT pm G0 n := by
  intro f bs hbl hn hcfg hrip h4 h5 h3 h6 hb1 hb2 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #HT Hb K
  xstep Hc
  xstep Hc
  xstep Hc
  have hb0 : Gr[8]! ≠ 0 := by intro h; rw [h] at hb1; simp at hb1
  xstep Hc
  · exact hb0
  · simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  have hR : ((f .GPR)[2]!).toNat < Gr[8]!.toNat := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact fi_rem_lt _ _ hb0
  have g9 : (f .GPR)[9]! = sp - 33 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
  have g : ∀ j ∈ [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  have hR16 : G2[2]!.toNat < dT.length := by omega
  have ha : G2[3]! + G2[2]! = T + BitVec.ofNat 64 G2[2]!.toNat := by rw [g 3 (by simp), h3]; simp
  have hb9 : G2[9]! - G2[6]! = sp - 56 + BitVec.ofNat 64 (23 - n) := by
    have e : BitVec.ofNat 64 (23 - n) = 23#64 - BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [g9, g 6 (by simp), h6, e]; generalize BitVec.ofNat 64 n = x; bv_omega
  xstep Hc with HT (v := dT.getD G2[2]!.toNat 0)
  all_goals try rw [ha]
  · exact (huser _ hR16).canonical
  · exact hdat.load1 hR16
  · exact hdat.readable hfit hpm hR16
  xstep Hc with Hb writes (bs.set (23 - n) (dT.getD G2[2]!.toNat 0))
  all_goals try rw [hb9]
  · exact (huser _ (by omega)).canonical
  · exact hdat.readable hfit rfl (by omega)
  · exact hdat.writable hfit rfl (by omega)
  · exact writes_store1 (by omega) _
  · exact hdat.store1 (by omega) (by omega) _
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have k4 : (f .GPR)[4]! = sp - 56 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 4 (by simp), h4]
  have k5 : (f .GPR)[5]! = sp - 33 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 5 (by simp), h5]
  have k3 : (f .GPR)[3]! = T := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 3 (by simp), h3]
  have k8 : (f .GPR)[8]! = Gr[8]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 8 (by simp)]
  have k6 : (f .GPR)[6]! = BitVec.ofNat 64 (n + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g 6 (by simp), h6]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have kS : ∀ j ∈ [1, 10, 11, 12, 13, 14, 15], (f .GPR)[j]! = G0[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
     rw [g _ (by simp)]; exact hS _ (by simp))
  have hl' : (bs.set (23 - n) (dT.getD G2[2]!.toNat 0)).length = 24 := by simp [hbl]
  clear hgpr
  by_cases hc : G2[7]!.usubOverflow G2[8]! = true
  · rw [hc, if_pos (by decide)] at hrip
    iapply K $$ %f %(n + 1) %_ %⟨hcfg, hrip, by omega, hl', k4, k6, kS⟩ Hb
  · rw [Bool.not_eq_true] at hc; rw [hc, if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    rw [k6] at hrip
    by_cases hlt : n + 1 < 24
    · have hcond : BitVec.ofBool ((BitVec.ofNat 64 (n + 1)).usubOverflow 23#64) = 1#1 ∨
          BitVec.ofBool (BitVec.ofNat 64 (n + 1) - 23#64 == 0) = 1#1 := by
        rcases Nat.lt_or_ge (n + 1) 23 with h | h
        · left; simp [BitVec.usubOverflow, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega), h]
        · right; obtain rfl : n = 22 := by omega
          decide
      rw [if_pos hcond] at hrip
      iapply (hnext hlt f _ hl' hlt hcfg hrip (by rw [hgpr, k4]) (by rw [hgpr, k5]) (by rw [hgpr, k3])
        (by rw [hgpr, k6]) (by rw [hgpr, k8]; exact hb1) (by rw [hgpr, k8]; exact hb2)
        (by rw [hgpr]; exact kS)) $$ Hc [HT] Hb K
      imodintro; iexact HT
    · obtain rfl : n = 23 := by omega
      rw [if_neg (by decide)] at hrip
      iapply K $$ %f %24 %_ %⟨hcfg, hrip, by omega, hl', by rw [hgpr, k4], by rw [hgpr, k6],
        by rw [hgpr]; exact kS⟩ Hb

theorem fi_all {sp T : Addr} {dT : List Byte} {pm : Perm} {G0 : Vector (BitVec 64) 16}
    (hpm : pm.r = true) (hdT : dT.length = 16) :
    ∀ k n, 24 - n ≤ k → fiLoop E Φ sp T dT pm G0 n := by
  intro k; induction k with
  | zero => intro n hn f bs _ hn'; omega
  | succ k ih => intro n hn; exact fi_iter hpm hdT n (fun _ => ih (n + 1) (by omega))

variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]

/-- `fmt_int`'s postcondition. -/
abbrev fiPost (sp : Addr) (Gr : Vector (BitVec 64) 16) (os : OS) (acc : List Byte) (r : Nat)
    (left : BitVec 32) (width : BitVec 64) (prec : BitVec 32) : IP :=
  iprop(∃ os' out zero', ⌜SameFds os os' ∧ out.length ≤ intMax width prec⌝ ∗
    slots (sp - 336) 42 ∗ osIs os' ∗ sinkAt os' Gr[7]! (acc ++ out) (r - out.length) ∗
    specAt Gr[6]! left zero' width ∗ ptsN (Gr[6]! + 16) (.own 1) rwPerm 4 prec)

set_option maxHeartbeats 4000000 in
/-- `fmt_int` from `0x408d4c`: the call to `field` and the epilogue. -/
theorem fi_call {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {Gr : Vector (BitVec 64) 16} {os : OS}
    {acc : List Byte} {r : Nat} {left zero' : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {f : Regs} {n k zeros : Nat} {bs : List Byte}
    (hpr' : pm'.r = true) (hpm : pm.r = true) (hal : sp.toNat % 16 = 8) (hr : intMax width prec ≤ r)
    (hcfg : Cfg f) (hrip : f .RIP = 0x408d4c#64) (hn : n ≤ 24) (hbl : bs.length = 24) (hk : k ≤ 1)
    (hz : k + zeros + n ≤ 26 + prec.toInt.toNat)
    (h4 : (f .GPR)[4]! = sp - 56) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (24 - n)) (h8 : (f .GPR)[8]! = BitVec.ofNat 64 zeros)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k)
    (h10 : (f .GPR)[10]! = Gr[7]!) (h11 : (f .GPR)[11]! = Gr[6]!)
    (hS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]!) :
    ⊢ textCode -∗ codeAt 0x408cc0#64 fmtIntCode -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗ □ padRo pm -∗
      slots (sp - 336) 32 -∗ word8 (sp - 80) -∗ word8 (sp - 72) -∗ word8 (sp - 64) -∗
      bytesAt (sp - 56) rwPerm bs -∗ slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ osIs os -∗ sinkAt os Gr[7]! acc r -∗
      specAt Gr[6]! left zero' width -∗ ptsN (Gr[6]! + 16) (.own 1) rwPerm 4 prec -∗
      bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => fiPost sp Gr os acc r left width prec) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #Hm #Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk Hsp Hp Hr K
  xstep Hc
  have h1' : gpr32 f 1 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1
  xstep Hc
  xstep Hc
  ihave ⟨%w, H72⟩ := H72
  rw [ptsN_eq_bytes 8 (sp - 72) w]
  xstep Hc with H72 writes (bytesOf 8 G1[6]!)
  all_goals try rw [h4, show sp - 56 - 8#64 - 8 = sp - 72 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%w, H80⟩ := H80
  rw [ptsN_eq_bytes 8 (sp - 80) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408d69#64 := ⟨_, rfl⟩
  xstep Hc with H80 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 56 - 8#64 - 8 - 8 = sp - 80 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = sp - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h10
  have q6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h11
  have q2 : (f .GPR)[2]! = 0x41822d#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q9 : (f .GPR)[9]! = sp - 56 + BitVec.ofNat 64 (24 - n) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4, h2]; bv_omega
  have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (List.replicate k (45 : Byte)).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h1', List.length_replicate]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 zeros := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h8
  have qS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
    (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
     exact hS _ (by simp))
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by
    rw [q4]; bv_omega
  have htl : (bs.take (24 - n)).length = 24 - n := by simp only [List.length_take, hbl]; omega
  have hdl : (bs.drop (24 - n)).length = n := by simp only [List.length_drop, hbl]; omega
  have hpi := BitVec.toInt_lt (x := prec)
  have hfo := fieldOut_len' left zero' width (List.replicate k (45 : Byte)) zeros (bs.drop (24 - n))
  have hfo' : (fieldOut left zero' width (List.replicate k (45 : Byte)) zeros (bs.drop (24 - n))).length ≤
      intMax width prec := by
    rw [hfo]; simp only [List.length_replicate, hdl, fieldFill, intMax]; omega
  ihave Hb := (bytesQ_append (bs.take (24 - n)) (bs.drop (24 - n)) (sp - 56)).1 $$ [Hb]
  · rw [List.take_append_drop]; iexact Hb
  rw [htl]
  ihave ⟨Hb1, Hb2⟩ := Hb
  ihave H72 : ptsN (sp - 80 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (bs.drop (24 - n)).length) $$ [H72]
  · rw [hdl, ← h6, show sp - 80 + 8 = sp - 72 by bv_omega, ptsN_eq_bytes]; iexact H72
  ihave Hpre : bytesQ (0x41822d#64) .discard pm (List.replicate k 45) $$ []
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [List.replicate_zero, bytesQ_nil]; iempintro
    · rw [List.replicate_one]; iexact Hm
  have M := field_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (acc := acc) (r := r) (left := left) (zero := zero') (width := width) (dqp := .discard) (pp := pm)
    (pre := List.replicate k 45) (zeros := zeros) (dqb := .own 1) (pb := rwPerm) (body := bs.drop (24 - n))
    (dqn := .own 1) (pn := rwPerm) (pm := pm) hcfg (by rw [hrip]) rfl hal' hpm hpm rfl rfl q1 q8
    (by simp only [List.length_replicate, hdl]; omega) (by omega)
  rw [q4, q7, q6, q2, q9, show sp - 80 - 256 = sp - 336 by bv_omega] at M
  iapply M $$ Ht Hro Hs Hos Hk Hsp Hpre Hb2 H72 [H80]
  · rw [← bytesOf_qword]; iexact H80
  iintro %f' %hx ⟨%os', %hs, Hs, Hos, Hk, Hsp, Hpre, Hb2, H72⟩ H80
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have c : ∀ j ∈ [12, 13, 14, 15], (f' .GPR)[j]! = Gr[j]! := fun j hj =>
    (hcs' j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)).trans
      (qS j hj)
  clear hcfg hrip
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408d69#64 := by rw [hrip', hra1]
  clear hgpr hzmm hcs' hrip' hcfg'
  generalize hG2 : f' .GPR = G2 at *
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) _, ptsN_eq_bytes 8 (sp - 8) _]
  xstep Hc with H16 (v := Gr[3]!)
  all_goals try (rw [h4', show (sp - 80 + 8 + 56#64 : BitVec 64) = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with H8 (v := Gr[5]!)
  all_goals try (rw [h4', show (sp - 80 + 8 + 56#64 + 8 : BitVec 64) = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4', show (sp - 80 + 8 + 56#64 + 8 + 8 : BitVec 64) = sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hx : XRet Gr sp ra f' := by
    refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [h4']; bv_omega
    · rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact c _ (by simp)
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H16 := slots_of_ptsN $$ H16
  ihave H8 := slots_of_ptsN $$ H8
  ihave H72 := slots_of_ptsN $$ H72
  ihave H64 := slots_of_word $$ H64
  ihave H80 : slots (sp - 80) 1 $$ [H80]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact H80
  ihave Hb := (bytesQ_append (bs.take (24 - n)) (bs.drop (24 - n)) (sp - 56)).2 $$ [Hb1 Hb2]
  · rw [htl]; isplitl [Hb1]
    · iexact Hb1
    · iexact Hb2
  rw [List.take_append_drop]
  ihave Hb := bytes_slots 3 (sp - 56) bs (by omega) $$ Hb
  ihave Hs := slots_cat 32 1 (by bv_omega) $$ Hs H80
  ihave Hs := slots_cat 33 1 (by bv_omega) $$ Hs H72
  ihave Hs := slots_cat 34 1 (by bv_omega) $$ Hs H64
  ihave Hs := slots_cat 35 3 (by bv_omega) $$ Hs Hb
  ihave Hs := slots_cat 38 2 (by bv_omega) $$ Hs H32
  ihave Hs := slots_cat 40 1 (by bv_omega) $$ Hs H16
  ihave Hs := slots_cat 41 1 (by bv_omega) $$ Hs H8
  iapply K $$ %f' %hx [Hs Hos Hk Hsp Hp] Hr
  iexists os', fieldOut left zero' width (List.replicate k 45) zeros (bs.drop (24 - n)), zero'
  isplitr
  · ipureintro; exact ⟨hs, hfo'⟩
  iframe

set_option maxHeartbeats 4000000 in
/-- `fmt_int` from `0x408d2a`: the zero count from the precision. -/
theorem fi_tail {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {Gr : Vector (BitVec 64) 16} {os : OS}
    {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {f : Regs} {n k : Nat} {bs : List Byte}
    (hpr' : pm'.r = true) (hpm : pm.r = true) (hal : sp.toNat % 16 = 8) (hr : intMax width prec ≤ r)
    (hcfg : Cfg f) (hrip : f .RIP = 0x408d2a#64) (hn : n ≤ 24) (hbl : bs.length = 24) (hk : k ≤ 1)
    (h4 : (f .GPR)[4]! = sp - 56) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (24 - n))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k)
    (h10 : (f .GPR)[10]! = Gr[7]!) (h11 : (f .GPR)[11]! = Gr[6]!)
    (hS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]!) :
    ⊢ textCode -∗ codeAt 0x408cc0#64 fmtIntCode -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗ □ padRo pm -∗
      slots (sp - 336) 32 -∗ word8 (sp - 80) -∗ word8 (sp - 72) -∗ word8 (sp - 64) -∗
      bytesAt (sp - 56) rwPerm bs -∗ slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ osIs os -∗ sinkAt os Gr[7]! acc r -∗
      specAt Gr[6]! left zero width -∗ ptsN (Gr[6]! + 16) (.own 1) rwPerm 4 prec -∗
      bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => fiPost sp Gr os acc r left width prec) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #Hm #Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk ⟨Hl, Hz, Hwd⟩ Hp Hr K
  rw [ptsN_eq_bytes 4 (Gr[6]! + 16) _]
  xstep Hc with Hp (v := prec)
  all_goals try rw [h11]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have hp0 : gpr32 f 0 = prec := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    generalize prec = x; bv_decide
  have g : ∀ j, j ≠ 0 → (f .GPR)[j]! = G1[j]! := by
    intro j hj; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)]
  have g0 : (f .GPR)[0]! = BitVec.signExtend 64 prec := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  rw [hp0] at hrip
  by_cases hneg : prec.msb = true
  · rw [hneg, if_pos (by decide)] at hrip
    xstep Hc
    xstep Hc
    have x8 : gprAt f 8 = 0 := by
      unfold gprAt; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
    xstep Hc
    xstep Hc
    rw [x8] at hgpr
    have y : ∀ j, j ≠ 0 → j ≠ 8 → (f .GPR)[j]! = G1[j]! := fun j h0 h8 => by
      rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8)]; exact g j h0
    have y8 : (f .GPR)[8]! = BitVec.ofNat 64 (if n = 0 then 1 else 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [g 6 (by decide), h6]
      by_cases h0 : n = 0
      · subst h0; decide
      · have : BitVec.ofNat 64 n ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [show (BitVec.ofNat 64 n == 0) = false by simpa using this, if_neg h0]; decide
    ihave Hp := ptsN_of_bytes $$ Hp
    iapply (fi_call (zeros := if n = 0 then 1 else 0) (zero' := zero) hpr' hpm hal hr hcfg hrip hn hbl hk
      (by split <;> omega) (by rw [y 4 (by decide) (by decide), h4]) (by rw [y 6 (by decide) (by decide), h6])
      (by rw [y 2 (by decide) (by decide), h2]) y8 (by rw [y 1 (by decide) (by decide), h1])
      (by rw [y 10 (by decide) (by decide), h10]) (by rw [y 11 (by decide) (by decide), h11])
      (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [y j (by omega) (by omega)]; exact hS j (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)))
      $$ Ht Hc Hm Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk [Hl Hz Hwd] Hp Hr K
    isplitl [Hl]
    · iexact Hl
    isplitl [Hz]
    · iexact Hz
    · iexact Hwd
  · rw [Bool.not_eq_true] at hneg; rw [hneg, if_neg (by decide)] at hrip
    xstep Hc
    rw [ptsN_eq_bytes 4 (Gr[6]! + 4) _]
    xstep Hc with Hz writes (bytesOf 4 (0 : BitVec 32))
    all_goals try rw [g 11 (by decide), h11]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hsx : G2[0]! = BitVec.setWidth 64 prec := by
      rw [g0]; revert hneg; generalize prec = x; intro hneg; bv_decide
    have hti : prec.toInt = prec.toNat := BitVec.toInt_eq_toNat_of_msb hneg
    have y : ∀ j, j ≠ 0 → j ≠ 8 → (f .GPR)[j]! = G1[j]! := fun j h0 h8 => by
      rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
      exact g j h0
    have y8 : (f .GPR)[8]! = BitVec.ofNat 64 (prec.toNat - n) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [hsx, g 6 (by decide), h6]
      have hpl := prec.isLt
      by_cases hlt : n < prec.toNat
      · have hc : (BitVec.ofNat 64 n).usubOverflow (BitVec.setWidth 64 prec) = true := by
          simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, BitVec.toNat_setWidth, decide_eq_true_eq]
          omega
        rw [hc, if_neg (by decide)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · have hc : (BitVec.ofNat 64 n).usubOverflow (BitVec.setWidth 64 prec) = false := by
          simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, BitVec.toNat_setWidth, decide_eq_false_iff_not]
          omega
        rw [hc, if_pos (by decide), Nat.sub_eq_zero_of_le (by omega)]
    ihave Hp := ptsN_of_bytes $$ Hp
    ihave Hz := ptsN_of_bytes $$ Hz
    iapply (fi_call (zeros := prec.toNat - n) (zero' := 0) hpr' hpm hal hr hcfg hrip hn hbl hk
      (by rw [hti]; simp; omega) (by rw [y 4 (by decide) (by decide), h4]) (by rw [y 6 (by decide) (by decide), h6])
      (by rw [y 2 (by decide) (by decide), h2]) y8 (by rw [y 1 (by decide) (by decide), h1])
      (by rw [y 10 (by decide) (by decide), h10]) (by rw [y 11 (by decide) (by decide), h11])
      (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [y j (by omega) (by omega)]; exact hS j (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)))
      $$ Ht Hc Hm Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk [Hl Hz Hwd] Hp Hr K
    isplitl [Hl]
    · iexact Hl
    isplitl [Hz]
    · iexact Hz
    · iexact Hwd

theorem fi_open {sp : Addr} :
    slots (sp - 336) 42 ⊢ slots (sp - 336) 32 ∗ word8 (sp - 80) ∗ word8 (sp - 72) ∗ word8 (sp - 64) ∗
      slots (sp - 56) 3 ∗ slots (sp - 32) 2 ∗ word8 (sp - 16) ∗ word8 (sp - 8) := by
  iintro Hs
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 41 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H16, -⟩ := slots_pick (b := sp - 16) 40 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H32⟩ := (slots_split (a := sp - 336) (b := sp - 32) 38 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hb⟩ := (slots_split (a := sp - 336) (b := sp - 56) 35 3 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H64, -⟩ := slots_pick (b := sp - 64) 34 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H72, -⟩ := slots_pick (b := sp - 72) 33 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H80, -⟩ := slots_pick (b := sp - 80) 32 0 rfl (by bv_omega) rfl $$ Hs
  iframe

theorem fi_sx {x : BitVec 64} (h1 : 0 < (x.setWidth 32).toNat) (h2 : (x.setWidth 32).toNat ≤ 16) :
    0 < (BitVec.signExtend 64 (x.setWidth 32)).toNat ∧ (BitVec.signExtend 64 (x.setWidth 32)).toNat ≤ 16 := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.2 (by omega))]
  simp only [BitVec.toNat_setWidth] at h1 h2 ⊢; omega

set_option maxHeartbeats 4000000 in
spec_holds fmt_int_spec := by
  replace hrip : f .RIP = 0x408cc0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  obtain ⟨k, hk, hk1⟩ : ∃ k, k ≤ 1 ∧ Gr[1]!.setWidth 32 = BitVec.ofNat 32 k := by
    rcases hneg with h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, le_refl _, h⟩
  iintro #Ht #Hu #Hl #Hm #Hro Hs Hos Hk Hsp Hp Hr K
  ihave #Hc := fmt_int_code $$ Ht
  ihave ⟨Hs, H80, H72, H64, Hbuf, H32, H16, H8⟩ := fi_open $$ Hs
  ihave ⟨%w, H8⟩ := H8
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with H8 writes (bytesOf 8 Gr[5]!)
  all_goals try rw [hsp]
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%w, H16⟩ := H16
  rw [ptsN_eq_bytes 8 (sp - 16) w]
  xstep Hc with H16 writes (bytesOf 8 Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  have h9 : gpr32 f 9 = Gr[9]!.setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc
  rw [h9] at hgpr
  ihave #HT : bytesQ (if BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1 then 4293874#64 else 4293891#64)
      .discard pm (if BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1 then du else dl) $$ []
  · by_cases hc : BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1
    · rw [if_pos hc, if_pos hc]; iexact Hu
    · rw [if_neg hc, if_neg hc]; iexact Hl
  have hdT : (if BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1 then du else dl).length = 16 := by
    split <;> assumption
  generalize (if BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1 then 4293874#64 else 4293891#64) = T at hgpr ⊢
  generalize (if BitVec.ofBool (Gr[9]!.setWidth 32 == 0) = 0#1 then du else dl) = dT at hdT ⊢
  have g : ∀ j ∈ [1, 2, 6, 7, 8, 12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have g3 : (f .GPR)[3]! = T := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g4 : (f .GPR)[4]! = sp - 56 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have g10 : (f .GPR)[10]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g11 : (f .GPR)[11]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave Hbuf := slots_any 3 (sp - 56) $$ Hbuf
  unfold anyBytes
  ihave ⟨%bs, %hbl, Hb⟩ := Hbuf
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H16 := ptsN_of_bytes $$ H16

  xstep Hc
  xstep Hc
  by_cases hz : Gr[2]! = 0
  · rw [if_pos (by rw [g 2 (by simp), hz]; decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have h4 : (f .GPR)[4]! = sp - 56 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
    have h6 : (f .GPR)[6]! = BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h2 : (f .GPR)[2]! = BitVec.ofNat 64 (24 - 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 1 (by simp)]; exact hk1
    have h10 : (f .GPR)[10]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g10
    have h11 : (f .GPR)[11]! = Gr[6]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g11
    have hS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g _ (by simp))
    iapply (fi_tail (n := 0) (k := k) hpr' hpm hal hr hcfg hrip (by omega) (by simpa using hbl) hk h4 h6 h2 h1
      h10 h11 hS) $$ Ht Hc Hm Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk Hsp Hp Hr K
  · rw [if_neg (by rw [g 2 (by simp)]; have : (Gr[2]! == 0) = false := (by simpa using hz); rw [this]; decide)] at hrip
    xstep Hc
    have h8' : gpr32 f 8 = Gr[8]!.setWidth 32 := by
      unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 8 (by simp)]
    xstep Hc
    rw [h8'] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    have h4 : (f .GPR)[4]! = sp - 56 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
    have h5 : (f .GPR)[5]! = sp - 33 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; bv_omega
    have h3 : (f .GPR)[3]! = T := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
    have h6 : (f .GPR)[6]! = BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h8 : (f .GPR)[8]! = BitVec.signExtend 64 (BitVec.setWidth 32 Gr[8]!) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have e1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g 1 (by simp)]; exact hk1
    have e10 : (f .GPR)[10]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g10
    have e11 : (f .GPR)[11]! = Gr[6]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g11
    have eS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g _ (by simp))
    have hb := fi_sx hb1 hb2
    rw [← h8] at hb
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    iapply (fi_all (G0 := G2) hpm hdT 24 0 (by omega) f bs (by simpa using hbl) (by omega) hcfg hrip
      (by rw [hG2]; exact h4) (by rw [hG2]; exact h5) (by rw [hG2]; exact h3) (by rw [hG2]; exact h6)
      (by rw [hG2]; exact hb.1) (by rw [hG2]; exact hb.2) (fun j _ => by rw [hG2])) $$ Hc HT Hb
    iintro %f' %n' %bs' %⟨hcfg', hrip', hn', hbl', h4', h6', hS'⟩ Hb
    clear hcfg hrip hzf hsf hpf hcf hof hzmm
    generalize hF : f' .GPR = F at *
    xstep Hc
    xstep Hc
    have h4 : (f' .GPR)[4]! = sp - 56 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4'
    have h6 : (f' .GPR)[6]! = BitVec.ofNat 64 n' := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6'
    have h2 : (f' .GPR)[2]! = BitVec.ofNat 64 (24 - n') := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h6']
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have h1 : (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS' 1 (by simp)]; exact e1
    have h10 : (f' .GPR)[10]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS' 10 (by simp)]; exact e10
    have h11 : (f' .GPR)[11]! = Gr[6]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS' 11 (by simp)]; exact e11
    have hS : ∀ j ∈ [12, 13, 14, 15], (f' .GPR)[j]! = Gr[j]! := by
      intro j hj; have hj' := hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS' _ (by simp)]; exact eS _ hj')
    iapply (fi_tail (n := n') (k := k) hpr' hpm hal hr hcfg hrip hn' hbl' hk h4 h6 h2 h1
      h10 h11 hS) $$ Ht Hc Hm Hro Hs H80 H72 H64 Hb H32 H16 H8 Hos Hk Hsp Hp Hr K

end

end SafeJIT.X86.Sep
