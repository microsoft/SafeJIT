import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState
import SafeJITX86.BridgeW7

/-! `gen_set_local` (`src/x86_64/jit.c`): proof of `gen_set_local_spec`: a call to `load_stack`,
an `emit` call, the loop clearing the stack slots that alias the local (`ssrc`), and the local's
type (`ltype`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_set_local`, `0x40d620`–`0x40d6c8`. -/
def xslCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x4c, 0x63, 0xe2, 0x55, 0x45, 0x8d, 0x6c, 0x24, 0xff, 0x48, 0x89, 0xfd,
   0x53, 0x44, 0x89, 0xea, 0x48, 0x63, 0xde, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x83, 0xec, 0x08,
   0xe8, 0xeb, 0xf9, 0xff, 0xff, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xef, 0x8d,
   0x04, 0xdd, 0x00, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00,
   0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x50, 0x6a, 0x03, 0xe8, 0x51, 0xeb, 0xff, 0xff, 0x58,
   0x5a, 0x45, 0x85, 0xed, 0x7e, 0x30, 0x48, 0x8b, 0x95, 0x48, 0x01, 0x00, 0x00, 0x41, 0x8d, 0x4c,
   0x24, 0xfe, 0x48, 0x8d, 0x42, 0x04, 0x48, 0x8d, 0x0c, 0x88, 0xeb, 0x08, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0x83, 0xc0, 0x04, 0x39, 0x1a, 0x75, 0x06, 0xc7, 0x02, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89,
   0xc2, 0x48, 0x39, 0xc8, 0x75, 0xea, 0x48, 0x8b, 0x85, 0x40, 0x01, 0x00, 0x00, 0x42, 0x0f, 0xb6,
   0x54, 0x20, 0xff, 0x48, 0x8b, 0x85, 0x50, 0x01, 0x00, 0x00, 0x88, 0x14, 0x18, 0x48, 0x83, 0xc4,
   0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3]

variable [G : EngineGS]

theorem xslCode_code : textCode ⊢ codeAt 0x40d620#64 xslCode := textCode_code (by decide +kernel)

/-- `ssrc` after clearing the aliases of local `l` among the first `m` stack slots. -/
def xslUpd (ss : List Int) (l : Int) (m : Nat) : List Int :=
  (List.range ss.length).map fun (k : Nat) => if (k : Int) < m ∧ ss.getD k (-1) = l then -1 else ss.getD k (-1)

omit G in
theorem xslUpd_length (ss : List Int) (l : Int) (m : Nat) : (xslUpd ss l m).length = ss.length := by
  simp [xslUpd]

omit G in
theorem xslUpd_getElem (ss : List Int) (l : Int) (m k : Nat) (hk : k < ss.length) :
    (xslUpd ss l m)[k]'(by rw [xslUpd_length]; exact hk) = if k < m ∧ ss[k] = l then -1 else ss[k] := by
  simp [xslUpd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

omit G in
theorem xslUpd_zero (ss : List Int) (l : Int) : xslUpd ss l 0 = ss := by
  apply List.ext_getElem (by simp [xslUpd_length])
  intro k h1 h2
  rw [xslUpd_getElem _ _ _ _ h2]; simp

omit G in
theorem xslUpd_get (ss : List Int) (l : Int) (m k : Nat) (hk : k < ss.length) (hm : m ≤ k) :
    (xslUpd ss l m)[k]'(by rw [xslUpd_length]; exact hk) = ss[k] := by
  rw [xslUpd_getElem _ _ _ _ hk, if_neg (by omega)]

omit G in
theorem xslUpd_succ (ss : List Int) (l : Int) (m : Nat) (hm : m < ss.length) :
    xslUpd ss l (m + 1) = if ss[m] = l then (xslUpd ss l m).set m (-1) else xslUpd ss l m := by
  apply List.ext_getElem (by split <;> simp [xslUpd_length])
  intro k h1 h2
  have hk : k < ss.length := by simpa [xslUpd_length] using h1
  by_cases hkm : m = k
  · subst hkm
    by_cases he : ss[m] = l <;> simp [he, xslUpd_getElem _ _ _ _ hk, List.getElem_set]
  · have : (k < m + 1) ↔ (k < m) := by omega
    split <;> simp [List.getElem_set, hkm, xslUpd_getElem _ _ _ _ hk, this]

omit G in
theorem xsl_ceq {v : Int} {l : Nat} (hv : -1 ≤ v ∧ v < 2 ^ 28) (hl : l < 2 ^ 16) :
    (BitVec.ofBool (BitVec.ofInt 32 v - BitVec.ofNat 32 l == 0) = 0#1) ↔ v ≠ l := by
  have key : BitVec.ofInt 32 v = BitVec.ofNat 32 l ↔ v = l := by
    constructor
    · intro h
      have := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
      rw [this, BitVec.toInt_eq_toNat_of_msb]
      · simp; omega
      · rw [BitVec.msb_eq_decide]; simp; omega
    · rintro rfl; apply BitVec.eq_of_toNat_eq; simp
  by_cases h : v = l
  · simp [h]
  · have : BitVec.ofInt 32 v - BitVec.ofNat 32 l ≠ 0 := by
      intro h0; exact h (key.1 (by rw [← BitVec.sub_add_cancel (BitVec.ofInt 32 v) (BitVec.ofNat 32 l), h0]; simp))
    have h2 : (BitVec.ofInt 32 v - BitVec.ofNat 32 l == 0#32) = false := by simpa using this
    simp [h2, h]

omit G in
theorem xsl_aeq {q : Addr} {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (BitVec.ofBool (q + BitVec.ofNat 64 a - (q + BitVec.ofNat 64 b) == 0) = 0#1) ↔ a ≠ b := by
  have e : q + BitVec.ofNat 64 a - (q + BitVec.ofNat 64 b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
    bv_omega
  rw [e]
  by_cases h : a = b
  · simp [h]
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro h0
      have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
        rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 a) (BitVec.ofNat 64 b), h0]; simp
      have := congrArg BitVec.toNat h1; simp at this; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact h this
    have h2 : (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = false := by simpa using this
    simp [h2, h]

set_option maxHeartbeats 4000000 in
/-- One iteration of the `ssrc` loop (`0x40d694`): entry `k`. -/
theorem xsl_iter {E : CoPset} {Φ : Byte → IP} {g : Regs} {q : Addr} {ss : List Int} {l D k : Nat}
    (hl : l < 2 ^ 16) (hss : ∀ v ∈ ss, -1 ≤ v ∧ v < 2 ^ 28) (hD : D ≤ ss.length) (hlen : ss.length < 2 ^ 28)
    (hk : k < D) (hcfg : Cfg g) (hrip : g .RIP = 0x40d694#64)
    (h2 : (g .GPR)[2]! = q + BitVec.ofNat 64 (4 * k)) (h0 : (g .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4))
    (h1 : (g .GPR)[1]! = q + BitVec.ofNat 64 (4 * D)) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 l) :
    ⊢ codeAt 0x40d620#64 xslCode -∗
      mblock q (4 * ss.length) (xjI32 ((xslUpd ss l k).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k + 1 = D then 0x40d6a6#64 else 0x40d690#64) ∧
          (g' .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (g' .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
          ∀ i, i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock q (4 * ss.length) (xjI32 ((xslUpd ss l (k + 1)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hm K
  generalize hG : g .GPR = G0 at *
  have hkl : k < ss.length := by omega
  have hkv : k < ((xslUpd ss l k).map (BitVec.ofInt 32)).length := by simp [xslUpd_length]; omega
  ihave ⟨Pk, Km⟩ := xg_mset32 hkv $$ Hm
  have hv : ((xslUpd ss l k).map (BitVec.ofInt 32))[k] = BitVec.ofInt 32 ss[k] := by
    simp only [List.getElem_map]; rw [xslUpd_get ss l k k hkl (le_refl _)]
  rw [hv, ptsN_eq_bytes 4 (q + BitVec.ofNat 64 (4 * k))]
  xstep Hc with Pk (v := BitVec.ofInt 32 ss[k])
  all_goals try rw [h2]
  all_goals try pside
  xstep Hc
  have e3 : gpr32 g 3 = BitVec.ofNat 32 l := by
    unfold gpr32; rw [hG, h3]; apply BitVec.eq_of_toNat_eq; simp
  have hvk : -1 ≤ ss[k] ∧ ss[k] < 2 ^ 28 := hss _ (List.getElem_mem hkl)
  simp only [e3] at hrip
  have hDk : 4 * k + 4 < 2 ^ 62 ∧ 4 * D < 2 ^ 62 := by omega
  by_cases he : ss[k] = l
  · rw [if_neg (mt (xsl_ceq hvk hl).1 (fun h => h he))] at hrip
    iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Pk
    case hlen => rw [bytesOf_length, bytesOf_length]
    case hS =>
      intro μ os hcode hdat hfit huser
      x86_step (cycle_store_imm32_l_m0 (b := 0x02#8) (i := 4294967295#32))
      all_goals try (xreg; exact h2)
      all_goals try (rw [h2])
      all_goals try xgside4
    iintro !> Pk %f2 %hpost
    obtain ⟨hcfg2, hrip2, hgpr2, -⟩ := hpost
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Hm := Km $$ %(4294967295#32) Pk
    have eq : ((xslUpd ss l k).map (BitVec.ofInt 32)).set k 4294967295#32 =
        (xslUpd ss l (k + 1)).map (BitVec.ofInt 32) := by
      rw [xslUpd_succ _ _ _ hkl, if_pos he, List.map_set]; rfl
    rw [eq]
    clear hgpr hrip hcfg
    xstep Hc
    xstep Hc
    xstep Hc
    rw [h0, h1] at hrip
    have hr : f .RIP = (if k + 1 = D then 0x40d6a6#64 else 0x40d690#64) := by
      rw [hrip]; by_cases hkD : k + 1 = D
      · rw [if_neg (mt (xsl_aeq hDk.1 hDk.2).1 (fun h => h (by omega))), if_pos hkD]
      · rw [if_pos ((xsl_aeq hDk.1 hDk.2).2 (by omega)), if_neg hkD]
    have hp : Cfg f ∧ f .RIP = (if k + 1 = D then 0x40d6a6#64 else 0x40d690#64) ∧
        (f .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (f .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
        ∀ i, i ≠ 2 → (f .GPR)[i]! = G0[i]! :=
      ⟨hcfg, hr, by xreg; exact h0, by xreg; exact h0,
        fun i hi => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩
    iapply K $$ %f %hp Hm
  · rw [if_pos ((xsl_ceq hvk hl).2 he)] at hrip
    xstep Hc
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Hm := Km $$ %(BitVec.ofInt 32 ss[k]) Pk
    have eq : ((xslUpd ss l k).map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 ss[k]) =
        (xslUpd ss l (k + 1)).map (BitVec.ofInt 32) := by
      rw [xslUpd_succ _ _ _ hkl, if_neg he, ← hv]; exact List.set_getElem_self _
    rw [eq]
    xstep Hc
    xstep Hc
    rw [h0, h1] at hrip
    have hr : f .RIP = (if k + 1 = D then 0x40d6a6#64 else 0x40d690#64) := by
      rw [hrip]; by_cases hkD : k + 1 = D
      · rw [if_neg (mt (xsl_aeq hDk.1 hDk.2).1 (fun h => h (by omega))), if_pos hkD]
      · rw [if_pos ((xsl_aeq hDk.1 hDk.2).2 (by omega)), if_neg hkD]
    have hp : Cfg f ∧ f .RIP = (if k + 1 = D then 0x40d6a6#64 else 0x40d690#64) ∧
        (f .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (f .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
        ∀ i, i ≠ 2 → (f .GPR)[i]! = G0[i]! :=
      ⟨hcfg, hr, by xreg; exact h0, by xreg; exact h0,
        fun i hi => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩
    iapply K $$ %f %hp Hm

set_option maxHeartbeats 4000000 in
/-- The whole `ssrc` loop from `0x40d694` with `m + 1` iterations left. -/
theorem xsl_loop {E : CoPset} {Φ : Byte → IP} {q : Addr} {ss : List Int} {l D : Nat}
    (hl : l < 2 ^ 16) (hss : ∀ v ∈ ss, -1 ≤ v ∧ v < 2 ^ 28) (hD : D ≤ ss.length) (hlen : ss.length < 2 ^ 28) :
    ∀ m k (g : Regs), k + m + 1 = D → Cfg g → g .RIP = 0x40d694#64 →
    (g .GPR)[2]! = q + BitVec.ofNat 64 (4 * k) → (g .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) →
    (g .GPR)[1]! = q + BitVec.ofNat 64 (4 * D) → (g .GPR)[3]! = BitVec.ofNat 64 l →
    ⊢ codeAt 0x40d620#64 xslCode -∗
      mblock q (4 * ss.length) (xjI32 ((xslUpd ss l k).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40d6a6#64 ∧ ∀ i, i ≠ 0 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock q (4 * ss.length) (xjI32 ((xslUpd ss l D).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k g hk hcfg hrip h2 h0 h1 h3
    iintro #Hc Hm K
    iapply (xsl_iter hl hss hD hlen (by omega) hcfg hrip h2 h0 h1 h3) $$ Hc Hm
    iintro %g' %hp Hm
    obtain ⟨hc', hr', -, -, hfr⟩ := hp
    rw [if_pos (by omega)] at hr'
    have hk' : k + 1 = D := by omega
    rw [hk']
    iapply K $$ %g' %⟨hc', hr', fun i _ hi => hfr i hi⟩ Hm
  | succ m ih =>
    intro k g hk hcfg hrip h2 h0 h1 h3
    iintro #Hc Hm K
    iapply (xsl_iter hl hss hD hlen (by omega) hcfg hrip h2 h0 h1 h3) $$ Hc Hm
    iintro %f %hp Hm
    obtain ⟨hcfg', hrip', g2, g0, hfr⟩ := hp
    rw [if_neg (by omega)] at hrip'
    clear hcfg hrip
    have hcfg := hcfg'
    have hrip := hrip'
    clear hcfg' hrip'
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    have e0 : (f .GPR)[0]! = q + BitVec.ofNat 64 (4 * (k + 1) + 4) := by
      xreg; rw [g0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have e2 : (f .GPR)[2]! = q + BitVec.ofNat 64 (4 * (k + 1)) := by
      xreg; rw [g2, show 4 * (k + 1) = 4 * k + 4 by omega]
    have e1 : (f .GPR)[1]! = q + BitVec.ofNat 64 (4 * D) := by
      xreg; rw [hfr 1 (by decide), h1]
    have e3 : (f .GPR)[3]! = BitVec.ofNat 64 l := by
      xreg; rw [hfr 3 (by decide), h3]
    iapply (ih (k + 1) f (by omega) hcfg hrip e2 e0 e1 e3) $$ Hc Hm
    iintro %g' %hp Hm
    iapply K $$ %g' %⟨hp.1, hp.2.1, fun i i0 i2 => by
      rw [hp.2.2 i i0 i2, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm i0), hfr i i2]⟩ Hm

omit G in
theorem xsl_sext {x : Nat} (h : x < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofInt 32 (x : Int)) = BitVec.ofNat 64 x := by
  rw [BitVec.ofInt_natCast, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

omit G in
theorem xsl_r13 {D : Nat} (h : D < 2 ^ 30) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (D + 1) + 18446744073709551615#64)) = BitVec.ofNat 64 D := by
  have e : BitVec.ofNat 64 (D + 1) + 18446744073709551615#64 = BitVec.ofNat 64 D := by
    rw [show (18446744073709551615#64) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le] <;> simp <;> omega
  rw [e]; apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem xslUpd_mem {ss : List Int} {l : Int} {m : Nat} {v : Int} (h : v ∈ xslUpd ss l m) : v = -1 ∨ v ∈ ss := by
  simp only [xslUpd, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  split
  · left; rfl
  · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

omit G in
theorem xslUpd_inv {st lt : List Nat} {ss : List Int} {l : Int} {m : Nat} (h : xjTyInv st ss lt) :
    xjTyInv st (xslUpd ss l m) lt := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h
  refine ⟨by rw [xslUpd_length]; exact t1, t2, t3, t4, t5, t6, fun v hv => ?_⟩
  rcases xslUpd_mem hv with rfl | hv
  · omega
  · exact t7 v hv

theorem xsl_rcx (pq : BitVec 64) {D : Nat} (h1 : 1 ≤ D) (h2 : D < 2 ^ 28) :
    pq + 4#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (D + 1) + 18446744073709551614#64)) <<< 2#2 =
      pq + BitVec.ofNat 64 (4 * D) := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have a : BitVec.ofNat 64 (D + 1 + 1) = BitVec.ofNat 64 D + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have b : BitVec.ofNat 64 D + 2#64 + 18446744073709551614#64 = BitVec.ofNat 64 D := by bv_omega
  have c : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 D)) = BitVec.ofNat 64 D := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have d : BitVec.ofNat 64 (4 * (D + 1)) = BitVec.ofNat 64 D <<< 2#2 + 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [a, b, c, d]; bv_omega

/-- The state after `gen_set_local` (from the state `s2` after the `emit`). -/
def xslPost (s2 : Jit.JS) (l D : Nat) : Jit.JS :=
  { s2 with ssrc := xslUpd s2.ssrc l D, ltype := s2.ltype.set l (s2.stype.getD D 0) }

theorem xsl_a1 (ps : BitVec 64) (D : Nat) :
    ps + BitVec.ofNat 64 (D + 1) + 18446744073709551615#64 = ps + BitVec.ofNat 64 D := by
  rw [show BitVec.ofNat 64 (D + 1) = BitVec.ofNat 64 D + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp]
  bv_omega

set_option maxHeartbeats 16000000 in
/-- From `0x40d6a6` (after the `ssrc` loop): the `ltype` update and the epilogue. -/
theorem xslc_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w1 : BitVec 64} {l D : Nat}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d6a6#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h5 : (f .GPR)[5]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (D + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 l)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (hD : D + 1 ≤ e.fi.fc.maxStack) (hlo : l < e.fi.fc.nlocals) :
    ⊢ codeAt 0x40d620#64 xslCode -∗ xgW e (n - 5) (sp - 40) s2 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp { s2 with ltype := s2.ltype.set l (s2.stype.getD D 0) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW P1 P2 P3 P4 P5 Hr Hk
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hDs : D < s2.stype.length := by rw [htl.1, e.hfc]; omega
  have hll : l < s2.ltype.length := by rw [htl.2.2.1, e.hfc]; omega
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h5])
  all_goals try pside
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := D) (by simp; omega) $$ Ms
  have hv : (s2.stype.map (BitVec.ofNat 8))[D]'(by simp; omega) = BitVec.ofNat 8 s2.stype[D] := by
    simp only [List.getElem_map]
  rw [hv, ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 D) _]
  xstep Hc with Pk (v := (BitVec.ofNat 8 s2.stype[D] : BitVec (8 * 1)))
  all_goals try (rw [h12, xsl_a1])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have a4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = e.j := by xreg; exact h5
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 l := by xreg; exact h3
  have a2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D]) := by xreg
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i3 i5 i12 i13
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have hi2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi i3 i5 i12 i13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (rw [a5])
  all_goals try pside
  have hgd : s2.stype.getD D 0 = s2.stype[D] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDs]
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D])) = BitVec.ofNat 8 (s2.stype.getD D 0) := by
    rw [hgd]; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pl, Ml⟩ := xg_mset8 (k := l) (by simp; omega) $$ Ml
  rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l) _]
  xstep Hc with Pl writes (bytesOf 1 ((BitVec.ofNat 8 (s2.stype.getD D 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a3])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pl := ptsN_of_bytes $$ Pl
  ihave Ml := Ml $$ Pl
  have b4 : (f .GPR)[4]! = sp - 40 := by xreg; exact a4
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i3 i5 i12 i13
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i3 i5 i12 i13
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [b4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i3 i5 i12 i13
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i3 i5 i12 i13
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P2 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i5 i12 i13
    by_cases i3 : i = 3
    · subst i3; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i3 i5 i12 i13
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P3 (v := Gr[5]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i12 i13
    by_cases i5 : i = 5
    · subst i5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i5 i12 i13
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi i13
    by_cases i12 : i = 12
    · subst i12; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i12 i13
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P5 (v := Gr[13]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases i13 : i = 13
    · subst i13; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i13
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [a4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
  iapply Hk $$ %f %hret [HW Ms Mq Ml Pps Ppq Ppl P1 P2 P3 P4 P5] Hr
  isplitr
  · ipureintro; trivial
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppl := ptsN_of_bytes $$ Ppl
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set D (BitVec.ofNat 8 s2.stype[D])) =
      mblock ps s2.stype.length (s2.stype.map (BitVec.ofNat 8)) := by
    rw [← hv, List.set_getElem_self]
  ihave Ms := xg_cv hMs $$ Ms
  have hMl : mblock pl s2.ltype.length ((s2.ltype.map (BitVec.ofNat 8)).set l (BitVec.ofNat 8 (s2.stype.getD D 0))) =
      mblock pl (s2.ltype.set l (s2.stype.getD D 0)).length
        ((s2.ltype.set l (s2.stype.getD D 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ml := xg_cv hMl $$ Ml
  have hinv' : xjTyInv s2.stype s2.ssrc (s2.ltype.set l (s2.stype.getD D 0)) := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    refine ⟨t1, t2, by simpa using t3, by simpa using t4, t5, ?_, by simpa using t7⟩
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact t6 x hx
    · rw [hgd]; exact t5 _ (List.getElem_mem _)
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  isplitl [P1 P2 P3 P4 P5]
  · ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  iapply HW
  · ipureintro; simp
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  iframe

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_set_local_spec := by
  obtain ⟨D, rfl⟩ : ∃ D : Nat, d = D + 1 := ⟨(d - 1).toNat, by omega⟩
  have hm : Jit.jexec (Jit.genSetLocal l (D + 1)) e.i s =
      ((), xslPost (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 ((l : Int) * 8)) e.i
          (Jit.jexec (Jit.loadStack 11 D) e.i s).2).2 l D) := by
    have h0 : Jit.jexec (Jit.genSetLocal l (D + 1)) e.i s =
        ((), let s2 := (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 ((l : Int) * 8)) e.i
            (Jit.jexec (Jit.loadStack 11 ((D : Int) + 1 - 1)) e.i s).2).2
          { s2 with
            ssrc := (List.range s2.ssrc.length).map (fun (k : Nat) =>
              if (k : Int) < (D : Int) + 1 - 1 ∧ s2.ssrc.getD k (-1) = (l : Int) then -1 else s2.ssrc.getD k (-1))
            ltype := s2.ltype.set l (s2.stype.getD ((D : Int) + 1 - 1).toNat 0) }) := rfl
    rw [show ((D : Int) + 1 - 1) = D by omega, Int.toNat_natCast] at h0
    exact h0
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d620#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xslCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r13
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %edx,%r12
  have e2 : gpr32 f 2 = BitVec.ofInt 32 ((D : Int) + 1) := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -1(%r12),%r13d
  xstep Hc
  -- mov %rdi,%rbp
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %r13d,%edx
  have e13 : gpr32 f 13 = BitVec.ofNat 32 D := by
    unfold gpr32; xreg; rw [show ((D : Int) + 1) = ((D + 1 : Nat) : Int) by omega, xsl_sext (by omega), xsl_r13 (by omega)]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e13] at hgpr
  -- movslq %esi,%rbx
  have e6 : gpr32 f 6 = BitVec.ofNat 32 l := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  xstep Hc
  have hD : D < 30001 := by omega
  have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 (D + 1) := by
    xreg; rw [show ((D : Int) + 1) = ((D + 1 : Nat) : Int) by omega, xsl_sext (by omega)]
  have hf13 : (f .GPR)[13]! = BitVec.ofNat 64 D := by
    xreg; rw [show ((D : Int) + 1) = ((D + 1 : Nat) : Int) by omega, xsl_sext (by omega)]
    exact xsl_r13 (by omega)
  have hf3 : (f .GPR)[3]! = BitVec.ofNat 64 l := by
    xreg; rw [← BitVec.ofInt_natCast, xsl_sext (by omega)]
  have hf5 : (f .GPR)[5]! = e.j := by xreg; exact h7
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13
    have hx : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hf2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hf4 : (f .GPR)[4]! = sp - 40 := by xreg; bv_omega
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have hf6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 40 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d645#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hf4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact hf7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := 11) (k := D)
    hcl (by omega) (by xreg; exact hf6) (by xreg; exact hf2) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 l := by rw [hk2 3 (by decide)]; xreg; exact hf3
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide)]; xreg; exact hf5
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (D + 1) := by rw [hk2 12 (by decide)]; xreg; exact hf12
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 D := by rw [hk2 13 (by decide)]; xreg; exact hf13
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 => by
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hk2 i hi, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hfk i hi h3 h5 h12 h13]
  clear hgpr hcfg hrip hcl hfk hf3 hf5 hf12 hf13 hk2 hf2 hf4 hf6 hf7 hG1
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack 11 (D : Int)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hv0 : BitVec.setWidth 64 (BitVec.setWidth 32 (G2[3]! <<< 3#2 + 0#64)) = BitVec.ofNat 64 (l * 8) := by
    rw [g3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc
  xstep Hc
  xstep Hc
  -- push rax
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (BitVec.ofNat 64 (l * 8)))
  all_goals try (rw [h42])
  all_goals try (rw [hv0])
  all_goals try mside
  -- push $3
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d66f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (rw [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h42]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g5⟩
  have hvd : (BitVec.ofNat 64 (l * 8)).setWidth 32 = BitVec.ofInt 32 ((l : Int) * 8) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    simp [BitVec.toInt_eq_toNat_bmod, Int.bmod]
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 3) (vd := BitVec.ofNat 64 (l * 8))
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 11) (rm := 3) (mem := true)
    (disp := (l : Int) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by have := xg_loadStack_len 11 D e.i s; rw [hs1] at this; omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  try rw [show sp - 64 = sp - 56 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have g3 : (f3 .GPR)[3]! = BitVec.ofNat 64 l := by rw [hk3 3 (by decide), hfk 3 (by decide), g3]
  have g5 : (f3 .GPR)[5]! = e.j := by rw [hk3 5 (by decide), hfk 5 (by decide), g5]
  have g12 : (f3 .GPR)[12]! = BitVec.ofNat 64 (D + 1) := by rw [hk3 12 (by decide), hfk 12 (by decide), g12]
  have g13 : (f3 .GPR)[13]! = BitVec.ofNat 64 D := by rw [hk3 13 (by decide), hfk 13 (by decide), g13]
  have gk3 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f3 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 => by rw [hk3 i hi, hfk i hi, gk i hi h3 h5 h12 h13]
  clear hgpr hcfg hrip M hce hfk hk3 gk hG2
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 ((l : Int) * 8)) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (sp - 56) _]
  xstep Hc with Q1 (v := (3 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  have a4 : (f3 .GPR)[4]! = sp - 48 := by xreg; rw [h43]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) _]
  xstep Hc with Q2 (v := BitVec.ofNat 64 (l * 8))
  all_goals try (rw [a4])
  all_goals try (rw [h43, show sp - 56 + 8 = sp - 48 by bv_omega])
  all_goals try mside
  have a4 : (f3 .GPR)[4]! = sp - 40 := by xreg; rw [h43]; bv_omega
  have a3 : (f3 .GPR)[3]! = BitVec.ofNat 64 l := by xreg; exact g3
  have a5 : (f3 .GPR)[5]! = e.j := by xreg; exact g5
  have a12 : (f3 .GPR)[12]! = BitVec.ofNat 64 (D + 1) := by xreg; exact g12
  have a13 : (f3 .GPR)[13]! = BitVec.ofNat 64 D := by xreg; exact g13
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi i3 i5 i12 i13
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have hi2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk3 i hi i3 i5 i12 i13
  clear hgpr gk3 g3 g5 g12 g13
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave HW := xgW_pop (e := e) (n := n - 5) (sp := sp - 40) 2 (by omega) (by bv_omega) $$ [Q1 Q2 HW]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 8 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  generalize hG4 : f3 .GPR = G4 at *
  have e13 : gpr32 f3 13 = BitVec.ofNat 32 D := by
    unfold gpr32; rw [hG4, a13]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e13] at hzf hsf
  xstep Hc
  rcases Nat.eq_zero_or_pos D with rfl | hDp
  · rw [if_pos (by decide)] at hrip
    rw [show xslPost s2 l 0 = { s2 with ltype := s2.ltype.set l (s2.stype.getD 0 0) } by
      unfold xslPost; rw [xslUpd_zero]]
    have hR : f3 .GPR = G4 := by assumption
    iapply (xslc_tail (D := 0) (s2 := s2) hn hcfg hrip (by rw [hR]; exact a4) hsp hn8 (by rw [hR]; exact a5)
      (by rw [hR]; exact a12) (by rw [hR]; exact a3) (fun i hi i3 i5 i12 i13 => by rw [hR]; exact ak i hi i3 i5 i12 i13)
      hpm (by omega) hlo) $$ Hc HW P1 P2 P3 P4 P5 Hr Hk
  · rw [if_neg (by
      have : ¬ (BitVec.ofNat 32 D == 0) = true := by
        simp only [beq_iff_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hm : (BitVec.ofNat 32 D).msb = false := by
        rw [BitVec.msb_eq_decide]; simp; omega
      rw [show (BitVec.ofNat 32 D == 0) = false from by simpa using this, hm]; decide)] at hrip
    ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
    unfold xjTypes
    ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
    have hDs : D ≤ s2.ssrc.length := by rw [htl.2.1, e.hfc]; omega
    rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
    xstep Hc with Ppq (v := pq)
    all_goals try (rw [hgpr, a5])
    all_goals try (rw [a5])
    all_goals try pside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have q : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f3 .GPR)[i]! = G4[i]! := by
      intro i i0 i1 i2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have r2 : (f3 .GPR)[2]! = pq + BitVec.ofNat 64 (4 * 0) := by xreg; simp
    have r0 : (f3 .GPR)[0]! = pq + BitVec.ofNat 64 (4 * 0 + 4) := by xreg
    have r1 : (f3 .GPR)[1]! = pq + BitVec.ofNat 64 (4 * D) := by
      xreg; rw [a12]; exact xsl_rcx pq hDp (by omega)
    have r3 : (f3 .GPR)[3]! = BitVec.ofNat 64 l := by rw [q 3 (by decide) (by decide) (by decide)]; exact a3
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 (s2.ssrc.map (BitVec.ofInt 32))) =
        mblock pq (4 * s2.ssrc.length) (xjI32 ((xslUpd s2.ssrc l 0).map (BitVec.ofInt 32))) := by
      rw [xslUpd_zero]
    ihave Mq := xg_cv hMq $$ Mq
    iapply (xsl_loop (q := pq) (ss := s2.ssrc) (l := l) (D := D) (by omega)
      (fun v hv => ⟨(t7 v hv).1, by have := (t7 v hv).2; omega⟩) hDs (by omega)
      (D - 1) 0 f3 (by omega) hcfg hrip r2 r0 r1 r3) $$ Hc Mq
    iintro %g' %⟨hcg, hrg, hfg⟩ Mq
    have b : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = G4[i]! := fun i i0 i1 i2 => by
      rw [hfg i i0 i2, q i i0 i1 i2]
    rw [show xslPost s2 l D = { ({ s2 with ssrc := xslUpd s2.ssrc l D } : Jit.JS) with
      ltype := s2.ltype.set l (s2.stype.getD D 0) } from rfl]
    iapply (xslc_tail (D := D) (s2 := { s2 with ssrc := xslUpd s2.ssrc l D }) hn hcg hrg
      (by rw [b 4 (by decide) (by decide) (by decide)]; exact a4) hsp hn8
      (by rw [b 5 (by decide) (by decide) (by decide)]; exact a5)
      (by rw [b 12 (by decide) (by decide) (by decide)]; exact a12)
      (by rw [b 3 (by decide) (by decide) (by decide)]; exact a3)
      (fun i hi i3 i5 i12 i13 => by
        have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
          refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [calleeSaved] at hi)
        rw [b i hx.1 hx.2.1 hx.2.2]; exact ak i hi i3 i5 i12 i13)
      hpm (by omega) hlo) $$ Hc [HW Pps Ppq Ppl Ms Mq Ml] P1 P2 P3 P4 P5 Hr Hk
    iapply HW
    · ipureintro; simp [xslUpd_length]
    iexists ps, pq, pl
    isplitr
    · ipureintro; exact xslUpd_inv ⟨t1, t2, t3, t4, t5, t6, t7⟩
    ihave Ppq := ptsN_of_bytes $$ Ppq
    rw [xslUpd_length]
    iframe

end SafeJIT.X86.Sep
