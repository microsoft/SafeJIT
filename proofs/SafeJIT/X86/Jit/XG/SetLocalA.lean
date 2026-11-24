import SafeJIT.X86.Jit.XG.Dup2
import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.BridgeW7

/-! `gen_set_local` (`src/x86_64/jit.c`): proof of `gen_set_local_spec`.  The pending copies of
the local among the pending slots get their own register (`convLocal`: a `load_local` call
each), then `load_stack` into the local's register (or into `T0` and an `emit` storing it to the
frame), the loop clearing the stack slots that alias the local (`ssrc`), and the local's type. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_set_local`, `0x40ec60`–`0x40edd9`. -/
def vslSlCode : List Byte :=
  [0x41, 0x57, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xfd, 0x41, 0x54,
   0x4c, 0x63, 0xe6, 0x55, 0x48, 0x63, 0xea, 0x53, 0x44, 0x8d, 0x75, 0xff, 0x89, 0xf3, 0x44, 0x89,
   0xf2, 0x48, 0x83, 0xec, 0x18, 0x8b, 0x87, 0x7c, 0x01, 0x00, 0x00, 0x29, 0xc2, 0x39, 0xca, 0x0f,
   0x4e, 0xca, 0x85, 0xd2, 0x0f, 0x8e, 0x86, 0x00, 0x00, 0x00, 0x45, 0x31, 0xff, 0x4c, 0x63, 0xe6,
   0x44, 0x01, 0xf8, 0x49, 0x8b, 0x95, 0x80, 0x01, 0x00, 0x00, 0x4c, 0x63, 0xc0, 0x42, 0x80, 0x3c,
   0x02, 0x02, 0x74, 0x1c, 0x41, 0x83, 0xc7, 0x01, 0x44, 0x39, 0xf9, 0x7e, 0x63, 0x41, 0x8b, 0x85,
   0x7c, 0x01, 0x00, 0x00, 0xeb, 0xda, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x49, 0x8b, 0x95, 0x88, 0x01, 0x00, 0x00, 0x4e, 0x39, 0x24, 0xc2, 0x75, 0xd7, 0x99, 0x4c, 0x89,
   0xef, 0x89, 0x4c, 0x24, 0x0c, 0x41, 0x83, 0xc7, 0x01, 0xc1, 0xea, 0x1e, 0x4c, 0x89, 0x04, 0x24,
   0x01, 0xd0, 0x83, 0xe0, 0x03, 0x29, 0xd0, 0x89, 0xda, 0x48, 0x98, 0x8b, 0x34, 0x85, 0xd0, 0x9d,
   0x41, 0x00, 0xe8, 0x29, 0xe8, 0xff, 0xff, 0x49, 0x8b, 0x85, 0x80, 0x01, 0x00, 0x00, 0x4c, 0x8b,
   0x04, 0x24, 0x8b, 0x4c, 0x24, 0x0c, 0x42, 0xc6, 0x04, 0x00, 0x01, 0x44, 0x39, 0xf9, 0x7f, 0x9d,
   0x83, 0xfb, 0x03, 0x7f, 0x73, 0x42, 0x8b, 0x34, 0xa5, 0xe0, 0x9d, 0x41, 0x00, 0x44, 0x89, 0xf2,
   0x4c, 0x89, 0xef, 0xe8, 0x38, 0xfd, 0xff, 0xff, 0x45, 0x85, 0xf6, 0x7e, 0x31, 0x49, 0x8b, 0x95,
   0x48, 0x01, 0x00, 0x00, 0x8d, 0x4d, 0xfe, 0x48, 0x8d, 0x42, 0x04, 0x48, 0x8d, 0x0c, 0x88, 0xeb,
   0x0b, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x04, 0x39, 0x1a, 0x75, 0x06,
   0xc7, 0x02, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0xc2, 0x48, 0x39, 0xc1, 0x75, 0xea, 0x49, 0x8b,
   0x85, 0x40, 0x01, 0x00, 0x00, 0x0f, 0xb6, 0x54, 0x28, 0xff, 0x49, 0x8b, 0x85, 0x50, 0x01, 0x00,
   0x00, 0x42, 0x88, 0x14, 0x20, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41,
   0x5e, 0x41, 0x5f, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0x44, 0x89, 0xf2, 0xbe, 0x0b, 0x00, 0x00, 0x00,
   0x4c, 0x89, 0xef, 0xe8, 0xc8, 0xfc, 0xff, 0xff, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x4c,
   0x89, 0xef, 0x8d, 0x04, 0xdd, 0x00, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41,
   0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x50, 0x6a, 0x03, 0xe8, 0x4e, 0xd5,
   0xff, 0xff, 0x58, 0x5a, 0xe9, 0x5f, 0xff, 0xff, 0xff]

/-! ## The model -/

/-- One step of `convLocal` at slot `k`. -/
def vslClStep (i : Jit.JIn) (l : Nat) (s : Jit.JS) (k : Nat) : Jit.JS :=
  if s.pkind.getD k 0 = Jit.P_LOCAL ∧ s.parg.getD k 0 = BitVec.ofNat 64 l then
    { (Jit.jexec (Jit.loadLocal (Jit.preg k) l) i s).2 with
      pkind := (Jit.jexec (Jit.loadLocal (Jit.preg k) l) i s).2.pkind.set k Jit.P_REG }
  else s

theorem vsl_conv_zero (i : Jit.JIn) (l k : Nat) (s : Jit.JS) :
    Jit.jexec (Jit.convLocal l k 0) i s = ((), s) := rfl

theorem vsl_conv_succ (i : Jit.JIn) (l k c : Nat) (s : Jit.JS) :
    Jit.jexec (Jit.convLocal l k (c + 1)) i s = Jit.jexec (Jit.convLocal l (k + 1) c) i (vslClStep i l s k) := by
  simp only [Jit.convLocal, Jit.jexec_bind, Jit.jexec_get, vslClStep]
  split <;> rfl

/-- `loadLocal` only appends at most 10 bytes. -/
theorem vsl_ll_eq (rd l : Nat) (i : Jit.JIn) (s : Jit.JS) :
    ∃ b : List Byte, (Jit.jexec (Jit.loadLocal rd l) i s).2 = { s with buf := s.buf ++ b } ∧ b.length ≤ 10 := by
  unfold Jit.loadLocal
  split
  · exact ⟨_, by simp only [Jit.MOV, Jit.jexec_emit], vsl_emitB_len 0 1 0x89 (Jit.locReg l) false rd 0⟩
  · exact ⟨_, by simp only [Jit.jexec_LOAD], vsl_emitB_len 0 1 0x8b rd true Jit.R_SLOTS (Jit.localOff l)⟩

theorem vsl_cl_eq (i : Jit.JIn) (l : Nat) (s : Jit.JS) (k : Nat) :
    ∃ b : List Byte, ∃ pk : List Nat, vslClStep i l s k = { s with buf := (s.buf ++ b), pkind := pk } ∧
      b.length ≤ 10 ∧ pk.length = s.pkind.length := by
  unfold vslClStep
  split
  · obtain ⟨b, hb, hl⟩ := vsl_ll_eq (Jit.preg k) l i s
    rw [hb]
    exact ⟨b, _, rfl, hl, by simp⟩
  · exact ⟨[], s.pkind, by simp, by simp, rfl⟩

/-- `ssrc` after clearing the aliases of local `l` among the first `m` stack slots. -/
def vslUpd (ss : List Int) (l : Int) (m : Nat) : List Int :=
  (List.range ss.length).map fun (k : Nat) => if (k : Int) < m ∧ ss.getD k (-1) = l then -1 else ss.getD k (-1)

/-- The state after `gen_set_local`, from the state `s2` before the `ssrc` loop. -/
def vslSlPost (s2 : Jit.JS) (l D : Nat) : Jit.JS :=
  { s2 with ssrc := vslUpd s2.ssrc l D, ltype := s2.ltype.set l (s2.stype.getD D 0) }

/-- The store of `gen_set_local` (after `convLocal`). -/
def vslSlStore (i : Jit.JIn) (l D : Nat) (s1 : Jit.JS) : Jit.JS :=
  if l < 4 then (Jit.jexec (Jit.loadStack (Jit.locReg l) D) i s1).2
  else (Jit.jexec (Jit.STORE 3 ((l : Int) * 8) 11) i (Jit.jexec (Jit.loadStack 11 D) i s1).2).2

theorem vsl_sl_jexec (l D : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genSetLocal l ((D : Int) + 1)) i s =
      ((), vslSlPost (vslSlStore i l D
        (Jit.jexec (Jit.convLocal l s.pb (min ((D : Int) - s.pb).toNat 4)) i s).2) l D) := by
  have e1 : (D : Int) + 1 - 1 = D := by omega
  simp only [Jit.genSetLocal, Jit.jexec_bind, Jit.jexec_get, e1, Int.toNat_natCast]
  unfold vslSlStore vslSlPost vslUpd
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  by_cases h : l < 4
  · simp only [Jit.NLREG, h, if_true, Jit.jexec_bind, hm]; rfl
  · simp only [Jit.NLREG, h, if_false, Jit.jexec_bind, hm]; rfl

variable [G : EngineGS]

theorem vslSlCode_code : textCode ⊢ codeAt 0x40ec60#64 vslSlCode := textCode_code (by decide +kernel)

theorem vsl_b8 (a b : BitVec 32) : bytesOf 8 (b ++ a) = bytesOf 4 a ++ bytesOf 4 b := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

/-- Open a slot as two 4-byte halves. -/
theorem vsl_spill_open {a : Addr} :
    slots a 1 ⊢ ∃ lo hi : BitVec 32, bytesAt a rwPerm (bytesOf 4 lo) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 hi) := by
  iintro L
  ihave ⟨⟨%w, L⟩, -⟩ := slots_succ.1 $$ L
  have hw : w = w.extractLsb' 32 32 ++ w.extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all <;> congr 1 <;> omega
  rw [ptsN_eq_bytes, hw, vsl_b8]
  have hs := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 4 (w.extractLsb' 0 32))
    (bytesOf 4 (w.extractLsb' 32 32)) a
  rw [bytesOf_length] at hs
  ihave ⟨L1, L2⟩ := hs.1 $$ L
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe L1
  iexact L2

/-- Close two 4-byte halves into a slot. -/
theorem vsl_spill_close {a : Addr} {lo hi : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 lo) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 hi) ⊢ slots a 1 := by
  iintro ⟨L, H⟩
  iapply slots_succ.2
  isplitl [L H]
  · iexists hi ++ lo
    rw [ptsN_eq_bytes, vsl_b8]
    have hs := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 4 lo) (bytesOf 4 hi) a
    rw [bytesOf_length] at hs
    iapply hs.2
    iframe L
    iexact H
  iapply slots_zero

omit G in
theorem vslUpd_length (ss : List Int) (l : Int) (m : Nat) : (vslUpd ss l m).length = ss.length := by
  simp [vslUpd]

omit G in
theorem vslUpd_getElem (ss : List Int) (l : Int) (m k : Nat) (hk : k < ss.length) :
    (vslUpd ss l m)[k]'(by rw [vslUpd_length]; exact hk) = if k < m ∧ ss[k] = l then -1 else ss[k] := by
  simp [vslUpd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

omit G in
theorem vslUpd_zero (ss : List Int) (l : Int) : vslUpd ss l 0 = ss := by
  apply List.ext_getElem (by simp [vslUpd_length])
  intro k h1 h2
  rw [vslUpd_getElem _ _ _ _ h2]; simp

omit G in
theorem vslUpd_get (ss : List Int) (l : Int) (m k : Nat) (hk : k < ss.length) (hm : m ≤ k) :
    (vslUpd ss l m)[k]'(by rw [vslUpd_length]; exact hk) = ss[k] := by
  rw [vslUpd_getElem _ _ _ _ hk, if_neg (by omega)]

omit G in
theorem vslUpd_succ (ss : List Int) (l : Int) (m : Nat) (hm : m < ss.length) :
    vslUpd ss l (m + 1) = if ss[m] = l then (vslUpd ss l m).set m (-1) else vslUpd ss l m := by
  apply List.ext_getElem (by split <;> simp [vslUpd_length])
  intro k h1 h2
  have hk : k < ss.length := by simpa [vslUpd_length] using h1
  by_cases hkm : m = k
  · subst hkm
    by_cases he : ss[m] = l <;> simp [he, vslUpd_getElem _ _ _ _ hk, List.getElem_set]
  · have : (k < m + 1) ↔ (k < m) := by omega
    split <;> simp [List.getElem_set, hkm, vslUpd_getElem _ _ _ _ hk, this]

omit G in
theorem vsl_sl_ceq {v : Int} {l : Nat} (hv : -1 ≤ v ∧ v < 2 ^ 28) (hl : l < 2 ^ 16) :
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
theorem vsl_sl_aeq {q : Addr} {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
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
/-- One iteration of the `ssrc` loop (`0x40ed5c`): entry `k`. -/
theorem vsl_sl_iter {E : CoPset} {Φ : Byte → IP} {g : Regs} {q : Addr} {ss : List Int} {l D k : Nat}
    (hl : l < 2 ^ 16) (hss : ∀ v ∈ ss, -1 ≤ v ∧ v < 2 ^ 28) (hD : D ≤ ss.length) (hlen : ss.length < 2 ^ 28)
    (hk : k < D) (hcfg : Cfg g) (hrip : g .RIP = 0x40ed5c#64)
    (h2 : (g .GPR)[2]! = q + BitVec.ofNat 64 (4 * k)) (h0 : (g .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4))
    (h1 : (g .GPR)[1]! = q + BitVec.ofNat 64 (4 * D)) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 l) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗
      mblock q (4 * ss.length) (xjI32 ((vslUpd ss l k).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k + 1 = D then 0x40ed6e#64 else 0x40ed58#64) ∧
          (g' .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (g' .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
          ∀ i, i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock q (4 * ss.length) (xjI32 ((vslUpd ss l (k + 1)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hm K
  generalize hG : g .GPR = G0 at *
  have hkl : k < ss.length := by omega
  have hkv : k < ((vslUpd ss l k).map (BitVec.ofInt 32)).length := by simp [vslUpd_length]; omega
  ihave ⟨Pk, Km⟩ := xg_mset32 hkv $$ Hm
  have hv : ((vslUpd ss l k).map (BitVec.ofInt 32))[k] = BitVec.ofInt 32 ss[k] := by
    simp only [List.getElem_map]; rw [vslUpd_get ss l k k hkl (le_refl _)]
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
  · rw [if_neg (mt (vsl_sl_ceq hvk hl).1 (fun h => h he))] at hrip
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
    have eq : ((vslUpd ss l k).map (BitVec.ofInt 32)).set k 4294967295#32 =
        (vslUpd ss l (k + 1)).map (BitVec.ofInt 32) := by
      rw [vslUpd_succ _ _ _ hkl, if_pos he, List.map_set]; rfl
    rw [eq]
    clear hgpr hrip hcfg
    xstep Hc
    xstep Hc
    xstep Hc
    rw [h0, h1] at hrip
    have hr : f .RIP = (if k + 1 = D then 0x40ed6e#64 else 0x40ed58#64) := by
      rw [hrip]; by_cases hkD : k + 1 = D
      · rw [if_neg (mt (vsl_sl_aeq hDk.2 hDk.1).1 (fun h => h (by omega))), if_pos hkD]
      · rw [if_pos ((vsl_sl_aeq hDk.2 hDk.1).2 (by omega)), if_neg hkD]
    have hp : Cfg f ∧ f .RIP = (if k + 1 = D then 0x40ed6e#64 else 0x40ed58#64) ∧
        (f .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (f .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
        ∀ i, i ≠ 2 → (f .GPR)[i]! = G0[i]! :=
      ⟨hcfg, hr, by xreg; exact h0, by xreg; exact h0,
        fun i hi => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩
    iapply K $$ %f %hp Hm
  · rw [if_pos ((vsl_sl_ceq hvk hl).2 he)] at hrip
    xstep Hc
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Hm := Km $$ %(BitVec.ofInt 32 ss[k]) Pk
    have eq : ((vslUpd ss l k).map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 ss[k]) =
        (vslUpd ss l (k + 1)).map (BitVec.ofInt 32) := by
      rw [vslUpd_succ _ _ _ hkl, if_neg he, ← hv]; exact List.set_getElem_self _
    rw [eq]
    xstep Hc
    xstep Hc
    rw [h0, h1] at hrip
    have hr : f .RIP = (if k + 1 = D then 0x40ed6e#64 else 0x40ed58#64) := by
      rw [hrip]; by_cases hkD : k + 1 = D
      · rw [if_neg (mt (vsl_sl_aeq hDk.2 hDk.1).1 (fun h => h (by omega))), if_pos hkD]
      · rw [if_pos ((vsl_sl_aeq hDk.2 hDk.1).2 (by omega)), if_neg hkD]
    have hp : Cfg f ∧ f .RIP = (if k + 1 = D then 0x40ed6e#64 else 0x40ed58#64) ∧
        (f .GPR)[2]! = q + BitVec.ofNat 64 (4 * k + 4) ∧ (f .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) ∧
        ∀ i, i ≠ 2 → (f .GPR)[i]! = G0[i]! :=
      ⟨hcfg, hr, by xreg; exact h0, by xreg; exact h0,
        fun i hi => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩
    iapply K $$ %f %hp Hm

set_option maxHeartbeats 4000000 in
/-- The whole `ssrc` loop from `0x40ed5c` with `m + 1` iterations left. -/
theorem vsl_sl_loop {E : CoPset} {Φ : Byte → IP} {q : Addr} {ss : List Int} {l D : Nat}
    (hl : l < 2 ^ 16) (hss : ∀ v ∈ ss, -1 ≤ v ∧ v < 2 ^ 28) (hD : D ≤ ss.length) (hlen : ss.length < 2 ^ 28) :
    ∀ m k (g : Regs), k + m + 1 = D → Cfg g → g .RIP = 0x40ed5c#64 →
    (g .GPR)[2]! = q + BitVec.ofNat 64 (4 * k) → (g .GPR)[0]! = q + BitVec.ofNat 64 (4 * k + 4) →
    (g .GPR)[1]! = q + BitVec.ofNat 64 (4 * D) → (g .GPR)[3]! = BitVec.ofNat 64 l →
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗
      mblock q (4 * ss.length) (xjI32 ((vslUpd ss l k).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ed6e#64 ∧ ∀ i, i ≠ 0 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock q (4 * ss.length) (xjI32 ((vslUpd ss l D).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k g hk hcfg hrip h2 h0 h1 h3
    iintro #Hc Hm K
    iapply (vsl_sl_iter hl hss hD hlen (by omega) hcfg hrip h2 h0 h1 h3) $$ Hc Hm
    iintro %g' %hp Hm
    obtain ⟨hc', hr', -, -, hfr⟩ := hp
    rw [if_pos (by omega)] at hr'
    have hk' : k + 1 = D := by omega
    rw [hk']
    iapply K $$ %g' %⟨hc', hr', fun i _ hi => hfr i hi⟩ Hm
  | succ m ih =>
    intro k g hk hcfg hrip h2 h0 h1 h3
    iintro #Hc Hm K
    iapply (vsl_sl_iter hl hss hD hlen (by omega) hcfg hrip h2 h0 h1 h3) $$ Hc Hm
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
theorem vsl_sl_sext {x : Nat} (h : x < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofInt 32 (x : Int)) = BitVec.ofNat 64 x := by
  rw [BitVec.ofInt_natCast, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

omit G in
theorem vslUpd_mem {ss : List Int} {l : Int} {m : Nat} {v : Int} (h : v ∈ vslUpd ss l m) : v = -1 ∨ v ∈ ss := by
  simp only [vslUpd, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  split
  · left; rfl
  · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

omit G in
theorem vslUpd_inv {st lt : List Nat} {ss : List Int} {l : Int} {m : Nat} (h : xjTyInv st ss lt) :
    xjTyInv st (vslUpd ss l m) lt := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h
  refine ⟨by rw [vslUpd_length]; exact t1, t2, t3, t4, t5, t6, fun v hv => ?_⟩
  rcases vslUpd_mem hv with rfl | hv
  · omega
  · exact t7 v hv

theorem vsl_sl_rcx (pq : BitVec 64) {D : Nat} (h1 : 1 ≤ D) (h2 : D < 2 ^ 28) :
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


end SafeJIT.X86.Sep
