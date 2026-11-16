/-
`fmt_int` (`src/libc/fmt.c`) in separation logic.
-/
import SafeJITX86.Sep.FmtField

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `fmt_int`, `0x40e660`–`0x40e729`. -/
def fmtIntCode : List Byte :=
  [0x55, 0xb8, 0x61, 0x25, 0x41, 0x00, 0x49, 0x89, 0xfa, 0x49, 0x89, 0xf3, 0x53, 0xbb, 0x72, 0x25,
   0x41, 0x00, 0x48, 0x83, 0xec, 0x28, 0x45, 0x85, 0xc9, 0x48, 0x0f, 0x45, 0xd8, 0x48, 0x85, 0xd2,
   0x0f, 0x84, 0x9a, 0x00, 0x00, 0x00, 0x48, 0x89, 0xd7, 0x4d, 0x63, 0xc0, 0x31, 0xf6, 0x48, 0x8d,
   0x6c, 0x24, 0x17, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x89, 0xf8, 0x31, 0xd2, 0x49, 0x89, 0xe9,
   0x49, 0xf7, 0xf0, 0x49, 0x29, 0xf1, 0x48, 0x83, 0xc6, 0x01, 0x0f, 0xb6, 0x14, 0x13, 0x41, 0x88,
   0x11, 0x48, 0x89, 0xfa, 0x48, 0x89, 0xc7, 0x4c, 0x39, 0xc2, 0x72, 0x06, 0x48, 0x83, 0xfe, 0x17,
   0x76, 0xd6, 0xba, 0x18, 0x00, 0x00, 0x00, 0x48, 0x29, 0xf2, 0x49, 0x63, 0x43, 0x10, 0x85, 0xc0,
   0x78, 0x3e, 0x49, 0x89, 0xc0, 0x41, 0xc7, 0x43, 0x04, 0x00, 0x00, 0x00, 0x00, 0x49, 0x29, 0xf0,
   0x48, 0x39, 0xc6, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x0f, 0x43, 0xc0, 0x48, 0x83, 0xec, 0x08,
   0x48, 0x63, 0xc9, 0x4c, 0x89, 0xd7, 0x56, 0x4c, 0x89, 0xde, 0x4c, 0x8d, 0x4c, 0x14, 0x10, 0xba,
   0x2b, 0x22, 0x41, 0x00, 0xe8, 0x77, 0xfd, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0x5d, 0xc3,
   0x45, 0x31, 0xc0, 0x48, 0x85, 0xf6, 0x41, 0x0f, 0x94, 0xc0, 0xeb, 0xd0, 0x0f, 0x1f, 0x40, 0x00,
   0x31, 0xf6, 0xba, 0x18, 0x00, 0x00, 0x00, 0xeb, 0xa1]

variable [G : EngineGS]

theorem fmt_int_code : textCode ⊢ codeAt 0x40e660#64 fmtIntCode := textCode_code (by decide +kernel)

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

/-- `fmt_int`'s digit loop at `0x40e698` with `n` digits written. -/
def fiLoop (E : CoPset) (Φ : Byte → IP) (sp T : Addr) (dT : List Byte) (pm : Perm)
    (G0 : Vector (BitVec 64) 16) (n : Nat) : Prop :=
  ∀ (f : Regs) (bs : List Byte), bs.length = 24 → n < 24 → Cfg f → f .RIP = 0x40e698#64 →
    (f .GPR)[4]! = sp - 56 → (f .GPR)[5]! = sp - 33 → (f .GPR)[3]! = T →
    (f .GPR)[6]! = BitVec.ofNat 64 n → 0 < (f .GPR)[8]!.toNat → (f .GPR)[8]!.toNat ≤ 16 →
    (∀ j ∈ [1, 10, 11], (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x40e660#64 fmtIntCode -∗ □ bytesQ T .discard pm dT -∗ bytesAt (sp - 56) rwPerm bs -∗
      (∀ (f' : Regs) (n' : Nat) (bs' : List Byte), ⌜Cfg f' ∧ f' .RIP = 0x40e6c2#64 ∧ n' ≤ 24 ∧
          bs'.length = 24 ∧ (f' .GPR)[4]! = sp - 56 ∧ (f' .GPR)[6]! = BitVec.ofNat 64 n' ∧
          (∀ j ∈ [1, 10, 11], (f' .GPR)[j]! = G0[j]!)⌝ -∗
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
  have g : ∀ j ∈ [1, 3, 4, 5, 6, 8, 10, 11], (f .GPR)[j]! = Gr[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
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
  have kS : ∀ j ∈ [1, 10, 11], (f .GPR)[j]! = G0[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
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
/-- `fmt_int` from `0x40e6ec`: the call to `field` and the epilogue. -/
theorem fi_call {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {Gr : Vector (BitVec 64) 16} {os : OS}
    {acc : List Byte} {r : Nat} {left zero' : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {f : Regs} {n k zeros : Nat} {bs : List Byte}
    (hpr' : pm'.r = true) (hpm : pm.r = true) (hal : sp.toNat % 16 = 8) (hr : intMax width prec ≤ r)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e6ec#64) (hn : n ≤ 24) (hbl : bs.length = 24) (hk : k ≤ 1)
    (hz : k + zeros + n ≤ 26 + prec.toInt.toNat)
    (h4 : (f .GPR)[4]! = sp - 56) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (24 - n)) (h8 : (f .GPR)[8]! = BitVec.ofNat 64 zeros)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 k)
    (h10 : (f .GPR)[10]! = Gr[7]!) (h11 : (f .GPR)[11]! = Gr[6]!)
    (hS : ∀ j ∈ [12, 13, 14, 15], (f .GPR)[j]! = Gr[j]!) :
    ⊢ textCode -∗ codeAt 0x40e660#64 fmtIntCode -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗ □ padRo pm -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e709#64 := ⟨_, rfl⟩
  xstep Hc with H80 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 56 - 8#64 - 8 - 8 = sp - 80 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = sp - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h10
  have q6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h11
  have q2 : (f .GPR)[2]! = 0x41222b#64 := by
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
  ihave Hpre : bytesQ (0x41222b#64) .discard pm (List.replicate k 45) $$ []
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
  have hrip : f' .RIP = 0x40e709#64 := by rw [hrip', hra1]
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

end

end SafeJIT.X86.Sep
