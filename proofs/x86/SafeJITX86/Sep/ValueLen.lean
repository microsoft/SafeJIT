import SafeJITX86.SpecParam
import SafeJITX86.Sep.Value
import SafeJITX86.Sep.Runtime
import SafeJITX86.Sep.HeapStr
import SafeJITX86.Sep.BignumLemmas
import SafeJITX86.Sep.Intf.Runtime
import SafeJIT.Sep.Model.Perror
import SafeJIT.Sep.Model.Object

set_option linter.unusedSectionVars false

/-! `rt_get_length` in separation logic. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def rtLenCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x74, 0x21, 0x48,
   0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf8, 0x48, 0x83, 0xf8, 0x01,
   0x76, 0x6b, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xc3, 0x0f, 0x1f, 0x00,
   0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc7, 0x8b, 0x07, 0x83,
   0xf8, 0x01, 0x74, 0x09, 0x83, 0xf8, 0x04, 0x74, 0x17, 0x85, 0xc0, 0x75, 0xd5, 0x48, 0xba, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0xf9, 0xff, 0x8b, 0x47, 0x04, 0x48, 0x09, 0xd0, 0xc3, 0x66, 0x90,
   0x48, 0x8b, 0x47, 0x08, 0x0f, 0x1f, 0x40, 0x00, 0x48, 0x89, 0xc2, 0x48, 0x8b, 0x00, 0x48, 0x85,
   0xc0, 0x74, 0xaf, 0x8b, 0x4a, 0x08, 0x85, 0xc9, 0x75, 0xee, 0x8b, 0x42, 0x0c, 0x83, 0xe8, 0x01,
   0x78, 0xa0, 0x48, 0x8b, 0x57, 0x10, 0x48, 0x98, 0x48, 0x8b, 0x04, 0xc2, 0xc3, 0x50, 0xe8, 0xbd,
   0xed, 0xff, 0xff, 0xbf, 0xc8, 0x2b, 0x41, 0x00, 0x48, 0x89, 0xc6, 0x31, 0xc0, 0xe8, 0xae, 0xe0,
   0xff, 0xff]

variable [G : EngineGS]

theorem rt_len_code : textCode ⊢ codeAt 0x407ea0#64 rtLenCode := textCode_code (by decide +kernel)

/-- `"TypeError: Cannot read properties of "`. -/
def lenPre : List Byte := sb "TypeError: Cannot read properties of "
/-- `" (reading 'length')"`. -/
def lenPost : List Byte := sb " (reading 'length')"

def lenFs : List Byte := lenPre ++ 37 :: 115 :: lenPost

theorem len_ro {pm : Perm} : roImg pm ⊢ bytesQ 0x412bc8#64 .discard pm (lenFs ++ [0]) :=
  roImg_bytes (by decide +kernel)

theorem len_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (len_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem len_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 1 0 = a) :
    VaF R [] lenFs ⟨8, 48, 0⟩ [a] := by
  unfold lenFs
  have hp : parseDir (115#8 :: lenPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := lenPost } := by rfl
  refine len_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact len_vaF_lits lenPost (by decide +kernel) (VaF.nil _ _)

theorem len_fmt (a : Addr) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS lenFs [a] [⟨a, dq, pm, s⟩]
      (lenPre.length + (s.length + (lenPost.length + 0))) := by
  unfold lenFs
  have hp : parseDir (115#8 :: lenPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := lenPost } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.lits lenPost (by decide +kernel) (FmtS.nil _)


theorem le_a (x : BitVec 64) : x - 16 = x - 1584 + BitVec.ofNat 64 (8 * 196) ∧ x - 16 + 8 = x - 8 ∧
    x - 8 - 8 = x - 16 ∧ x - 16 - 1568 = x - 1584 ∧ x - 16 + 8 - 8 = x - 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem le_al {x : BitVec 64} (hal : x.toNat % 16 = 8) (hsl : 1592 ≤ x.toNat) :
    (x - 16).toNat % 16 = 8 ∧ 1576 ≤ (x - 16).toNat := by
  constructor <;> bv_omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds type_name_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The error tail of `rt_get_length` (`0x407f2d`, `null`/`undefined` receiver): never returns. -/
theorem len_err {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x407f2d#64) (hsp : (f .GPR)[4]! = sp)
    (hal : sp.toNat % 16 = 8) (hsl : 1592 ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ slots (sp - 1584) 198 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #HC #Hv Hs HW HΦ
  ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
  icases HC2 with ⟨%hpm, #Ht, #Hro⟩
  ihave #Hc := rt_len_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  ihave #HF := roImg_fmt $$ Hro
  ihave #HB := len_ro $$ Hro
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 1584) (b := sp - 16) 196 2 (le_a sp).1).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 16 + 8) w0, (le_a sp).2.1]
  obtain ⟨r0, hr0⟩ : ∃ v : BitVec 64, v = Gr[0]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H0 writes (bytesOf 8 r0)
  all_goals try (rw [hs8])
  all_goals try (subst hr0; mside)
  rw [bytesOf_qword r0]
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; exact (le_a sp).2.2.1
  have h7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407f33#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7' : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have T := type_name_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl
  rw [h4', h7'] at T
  iapply T $$ HC Hv HW H1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨#HT, HW⟩ H1
  rw [hra1] at hrip2
  clear hgpr T h4' h7' hs16 h7
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hs16 : (f2 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]
    exact (le_a sp).2.2.2.2
  have h6 : (f2 .GPR)[6]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7 : (f2 .GPR)[7]! = 0x412bc8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407f42#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra2)
  all_goals try (rw [hs16])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h6' : (f2 .GPR)[6]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have h7' : (f2 .GPR)[7]! = 0x412bc8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT⟩ := (show tyName pm G2[0]! ⊢ iprop(∃ s : List Byte, ⌜G2[0]! ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ G2[0]! .discard pm (s ++ [0])) from .rfl) $$ HT
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  have hlp : lenPre.length = 37 := by decide
  have hlq : lenPost.length = 19 := by decide
  have J := js_error_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := lenFs) (O := []) (dqo := .own 1) (po := rwPerm) (args := [G2[0]!])
    (ss := [⟨G2[0]!, .discard, pm, s⟩]) hcfg hrip
    (by rw [h4']; exact (le_al hal hsl).1) (by rw [h4']; exact (le_al hal hsl).2) hpm hpm rfl
    (by decide +kernel) (by decide +kernel)
    (fun R hR => len_vaF (by
      have := hR.2.1 1 (by decide) (by decide)
      rw [← h6']; simpa using this))
    ⟨_, len_fmt G2[0]! s ha hpm h0s, by rw [hlp, hlq]; omega⟩
  rw [h4', h7', (le_a sp).2.2.2.1] at J
  iapply J $$ Ht HF HR Hs Hos HS HB [] [HT] Hbn Hd HΦ
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; isplitl; · iexact HT
    iempintro

set_option hygiene false in
/-- The side conditions of a load from `bytesOf n w`. -/
macro "lside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | exact hdat.load8' hfit)

set_option hygiene false in
macro "lside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (have := hdat.load hfit (n := 4) (off := 0) (by simp [bytesOf])
     simp only [Nat.zero_add] at this
     rw [leBytes_bytesOf4] at this
     simpa using this))

theorem shapeAt_ne0' {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s ≠ 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.1

/-- Registers other than RAX, RCX and RDX are unchanged. -/
def Keep3 (A B : Vector (BitVec 64) 16) : Prop := ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → A[i]! = B[i]!

theorem ll_w (k : Nat) (hk : k < 8192) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (k + 1))) - 1#32).msb = false ∧
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (k + 1))) - 1#32) =
      BitVec.ofNat 64 k := by
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (k + 1))) = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]
  have h1 : (BitVec.ofNat 32 (k + 1) - 1#32) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [h1]
  constructor
  · rw [BitVec.msb_eq_decide]; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofBool_eq1 {b : Bool} : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> decide

theorem Keep3.trans {A B C : Vector (BitVec 64) 16} (h1 : Keep3 A B) (h2 : Keep3 B C) : Keep3 A C :=
  fun i a b c => (h1 i a b c).trans (h2 i a b c)

set_option maxHeartbeats 8000000 in
/-- The loop of `shape_slot(s, PROP_LENGTH)` inlined in `rt_get_length` (`0x407f08`), with `s` in
RAX: it ends at `0x407ec2` (not found) or at `0x407f22` with the slot in RAX. -/
theorem len_loop {E : CoPset} {Φ : Byte → IP} {pm : Perm} :
    ∀ (ns : List Nat) (f : Regs), ns.length ≤ 8192 → Cfg f → f .RIP = 0x407f08#64 →
    ⊢ □ rtCtx pm -∗ □ shapeAt (f .GPR)[0]! ns -∗
      ((∀ f', ⌜Cfg f' ∧ f' .RIP = 0x407ec2#64 ∧ Keep3 (f' .GPR) (f .GPR)⌝ -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ f' (m : Nat), ⌜Cfg f' ∧ f' .RIP = 0x407f22#64 ∧ Keep3 (f' .GPR) (f .GPR) ∧ m < ns.length ∧
          (f' .GPR)[0]! = BitVec.ofNat 64 m⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro ns
  induction ns with
  | nil =>
    intro f _ hcfg hrip
    generalize hG : f .GPR = Gr at *
    iintro #HC #Hs K
    ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
    icases HC2 with ⟨%hpm, #Ht, -⟩
    ihave #Hc := rt_len_code $$ Ht
    simp only [shapeAt]
    icases Hs with ⟨%hr, -, #Hp, -⟩
    rw [ptsN_eq_bytes 8]
    xstep Hc
    xstep Hc with Hp (v := 0)
    all_goals try lside
    xstep Hc
    xstep Hc
    split at hrip
    · icases K with ⟨K, -⟩
      iapply K
      ipureintro
      refine ⟨hcfg, hrip, fun i h0 h1 h2 => ?_⟩
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    · rename_i h; exact absurd (by decide) h
  | cons n ns ih =>
    intro f hl hcfg hrip
    generalize hG : f .GPR = Gr at *
    iintro #HC #Hs K
    ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
    icases HC2 with ⟨%hpm, #Ht, -⟩
    ihave #Hc := rt_len_code $$ Ht
    simp only [shapeAt]
    icases Hs with ⟨%par, %⟨hs0, hal, hn⟩, -, -, #Hpar, #Hname, #Hnp, #Hrest⟩
    ihave %hp0 := shapeAt_ne0' $$ Hrest
    rw [ptsN_eq_bytes 8, ptsN_eq_bytes 4, ptsN_eq_bytes 4]
    xstep Hc
    xstep Hc with Hpar (v := par)
    all_goals try lside
    xstep Hc
    xstep Hc
    split at hrip
    · exfalso; rename_i h; rw [ofBool_eq1, beq_iff_eq] at h; exact hp0 h
    xstep Hc with Hname (v := BitVec.ofNat 32 n)
    all_goals try lside4
    xstep Hc
    gfix
    xstep Hc
    split at hrip
    · have h0 : (f .GPR)[0]! = par := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have hk : Keep3 (f .GPR) Gr := fun i a b c => by
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      iapply ih f (by simp at hl; omega) hcfg hrip $$ HC [] [K]
      · rw [h0]; iexact Hrest
      isplit
      · icases K with ⟨K, -⟩
        iintro %f' %⟨h1, h2, h3⟩; iapply K; ipureintro; exact ⟨h1, h2, h3.trans hk⟩
      · icases K with ⟨-, K⟩
        iintro %f' %m %⟨h1, h2, h3, h4, h5⟩; iapply K; ipureintro
        exact ⟨h1, h2, h3.trans hk, by simp; omega, h5⟩
    xstep Hc with Hnp (v := BitVec.ofNat 32 (ns.length + 1))
    all_goals try lside4
    xstep Hc
    gfix
    try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hsf
    xstep Hc
    have hlen : ns.length < 8192 := by simp at hl; omega
    split at hrip
    · exfalso; rename_i h; rw [(ll_w _ hlen).1] at h; exact absurd h (by decide)
    icases K with ⟨-, K⟩
    iapply K $$ %f %ns.length
    ipureintro
    refine ⟨hcfg, hrip, fun i a b c => ?_, by simp, ?_⟩
    · rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      exact (ll_w _ hlen).2

set_option hygiene false in
/-- Return from `rt_get_length` at a `ret` (RSP and the callee-saved registers untouched). -/
macro "lret" : tactic => `(tactic| (
  xstep Hc with Hra (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply K $$ %f %hret [HW Hs] Hra
  dsimp only
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  iframe HW Hs))

set_option hygiene false in
macro "lret2" : tactic => `(tactic| (
  xstep Hc with Hra (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet G2 sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp2]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have hret := hret.mono hcs2
  iapply K $$ %f %hret [HW Hs] Hra
  dsimp only
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  iframe HW Hs))

set_option hygiene false in
macro "lclean" : tactic => `(tactic|
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, vector_set!_getElem!_ne] at *)

set_option hygiene false in
macro "undefv" : tactic => `(tactic| (unfold valOk; iright; ileft; ipureintro; exact undef_ok))

set_option hygiene false in
macro "lerr" : tactic => `(tactic| (
  have h4 : (f .GPR)[4]! = sp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  have h7 : (f .GPR)[7]! = Gr[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply len_err hcfg hrip h4 hal hsl $$ HC [] Hs HW HΦ
  rw [h7]; iexact Hv))

set_option hygiene false in
macro "atpc " a:term:max : tactic => `(tactic| (have _ : f .RIP = $a := by rw [hrip] <;> decide))

set_option hygiene false in
macro "lstep" : tactic => `(tactic| (
  xstep Hc
  all_goals (try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr)
  all_goals (try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf)
  all_goals (try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hsf)))

theorem idx_eq1 (m : Nat) (hm : m < 8192) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
  have h1 : BitVec.ofNat 64 m < 8192#64 := by rw [BitVec.lt_def]; simp <;> omega
  generalize BitVec.ofNat 64 m = w at *; bv_decide

theorem idx_eq2 (m : Nat) (hm : m < 8192) : BitVec.ofNat 64 m <<< (3#2) = BitVec.ofNat 64 (8 * m) := by
  have h1 : BitVec.ofNat 64 m < 8192#64 := by rw [BitVec.lt_def]; simp <;> omega
  have h2 : BitVec.ofNat 64 (8 * m) = 8#64 * BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul] <;> omega
  rw [h2]; generalize BitVec.ofNat 64 m = w at *; bv_decide

theorem undef_ok : IsSpecial 0xfffa000000000003#64 := by unfold IsSpecial ptrMask; constructor <;> decide

theorem num_ok (w : BitVec 32) : IsNum (BitVec.setWidth 64 w ||| 0xfff9000000000000#64) := by
  unfold IsNum; right; bv_decide

set_option maxHeartbeats 16000000 in
spec_holds rt_get_length_spec := by
  replace hrip : f .RIP = 0x407ea0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #Hv Hs HW #HΦ Hra K
  ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
  icases HC2 with ⟨%hpm, #Ht, -⟩
  ihave #Hc := rt_len_code $$ Ht
  ihave Hv' := (show valOk Gr[7]! ⊢ iprop(⌜IsNum Gr[7]!⌝ ∨ ⌜IsSpecial Gr[7]!⌝ ∨
      ∃ k, ⌜Gr[7]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[7]! &&& ptrMask) k) from .rfl) $$ Hv
  icases Hv' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ecc#64); xstep Hc)
    all_goals try (exfalso; lclean; unfold IsNum at hn; generalize Gr[7]! = v at *; rcases hn with h | h <;> bv_decide)
    lret
    undefv
  · obtain ⟨hs1, hs2⟩ := hs
    have hs2' : Gr[7]! &&& 0xFFFFFFFFFFFF#64 ≤ 3#64 := by unfold ptrMask at hs2; bv_omega
    clear hs2
    repeat' (first | split at hrip | ((fail_if_success (first | atpc 0x407ecc#64 | atpc 0x407f2d#64)); xstep Hc))
    all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
    all_goals first | lerr | (lret; undefv)
  · replace ht : Gr[7]! >>> 48 = 0xFFFC#64 := ht
    rcases k with cs | _ | fi | _ | _
    · ihave ⟨%dq, Hty, Hl, Hb, Hret⟩ := rtWorld_str $$ HW Ho
      rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask), ptsN_eq_bytes 4 ((Gr[7]! &&& ptrMask) + 4#64)]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407edd#64); xstep Hc)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Hty 0
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ef7#64); lstep)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Hl (BitVec.ofNat 32 cs.length)
      ihave HW := Hret $$ Hty Hl Hb
      xstep Hc
      lret
      unfold valOk; ileft; ipureintro; exact num_ok _
    · ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
        stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)
        from .rfl) $$ HW
      ihave ⟨%hp, #Hty, -⟩ := (show objAt (Gr[7]! &&& ptrMask) Kind.arr ⊢ iprop(⌜(Gr[7]! &&& ptrMask).toNat % 16 = 0 ∧ 16 ≤ (Gr[7]! &&& ptrMask).toNat ∧
        (Gr[7]! &&& ptrMask).toNat < 2 ^ 47⌝ ∗
        tyIs (Gr[7]! &&& ptrMask) Kind.arr ∗ objRo (Gr[7]! &&& ptrMask) Kind.arr) from .rfl) $$ Ho
      ihave ⟨HH, Ht⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem, Kind.code]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave ⟨%vs, ⟨%cap, %d, %rest, %hcap, Hl, Hcap, Hpad, Hdp, Hm⟩, Hvs⟩ :=
        (show objBody (Gr[7]! &&& ptrMask) Kind.arr ⊢ iprop(∃ vs, (∃ (cap : Nat) (d : Addr) (rest : List Byte),
          ⌜vs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 28⌝ ∗
          ptsN ((Gr[7]! &&& ptrMask) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) ∗
          ptsN ((Gr[7]! &&& ptrMask) + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗
          anyBytes ((Gr[7]! &&& ptrMask) + 12#64) 4 ∗ ptsN ((Gr[7]! &&& ptrMask) + 16#64) (.own 1) rwPerm 8 d ∗
          mblock d (8 * cap) (wordsBytes vs ++ rest)) ∗ [∗list] v ∈ vs, valOk v) from .rfl) $$ Hb
      rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask), ptsN_eq_bytes 4 ((Gr[7]! &&& ptrMask) + 4#64)]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407edd#64); xstep Hc)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Ht 1
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ef7#64); lstep)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Hl (BitVec.ofNat 32 vs.length)
      lstep
      ihave HH := Hcl $$ [Hl Hcap Hpad Hdp Hm Hvs]
      · simp only [objBody, arrBody, arrRaw]
        iexists vs; isplitr [Hvs]
        · iexists cap, d, rest; rw [ptsN_eq_bytes 4 ((Gr[7]! &&& ptrMask) + 4#64)]; iframe; ipureintro; exact hcap
        · iexact Hvs
      ihave HH := heap_return $$ HH Hty [Ht]
      · simp only [objMem, Kind.code]; rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask)]; iexact Ht
      ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
      · unfold rtWorld; iexists os; iframe
      lret
      unfold valOk; ileft; ipureintro; exact num_ok _
    · ihave ⟨%dq, Hty, Hret⟩ := rtWorld_ty $$ HW Ho
      rw [ptsN_eq_bytes 4]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407edd#64); xstep Hc)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Hty (Kind.code (.fn fi))
      ihave HW := Hret $$ Hty
      simp only [Kind.code] at hgpr
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ecc#64); lstep)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      lret
      undefv
    · ihave ⟨%dq, Hty, Hret⟩ := rtWorld_ty $$ HW Ho
      rw [ptsN_eq_bytes 4]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407edd#64); xstep Hc)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Hty (Kind.code .nat)
      ihave HW := Hret $$ Hty
      simp only [Kind.code] at hgpr
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ecc#64); lstep)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      lret
      undefv
    · ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
        stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)
        from .rfl) $$ HW
      ihave ⟨%hp, #Hty, -⟩ := (show objAt (Gr[7]! &&& ptrMask) Kind.obj ⊢ iprop(⌜(Gr[7]! &&& ptrMask).toNat % 16 = 0 ∧ 16 ≤ (Gr[7]! &&& ptrMask).toNat ∧
        (Gr[7]! &&& ptrMask).toNat < 2 ^ 47⌝ ∗
        tyIs (Gr[7]! &&& ptrMask) Kind.obj ∗ objRo (Gr[7]! &&& ptrMask) Kind.obj) from .rfl) $$ Ho
      ihave ⟨HH, Ht⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave Hb := (show objBody (Gr[7]! &&& ptrMask) Kind.obj ⊢ objBodyO (Gr[7]! &&& ptrMask) from .rfl) $$ Hb
      unfold objBodyO objRaw
      icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
      rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask), ptsN_eq_bytes 8 ((Gr[7]! &&& ptrMask) + 8#64)]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407edd#64); xstep Hc)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      ld4 Ht 4
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407f00#64); lstep)
      all_goals try (exfalso; lclean; generalize Gr[7]! = v at *; bv_decide)
      xstep Hc with Hsh (v := sh)
      all_goals try (simpa [ptrMask] using (huser 0 (by simp)).canonical)
      all_goals try (simpa [ptrMask] using hdat.readable hfit rfl (off := 0) (by simp))
      all_goals try (have := hdat.load8' hfit; simpa [ptrMask] using this)
      xstep Hc
      have h0 : (f .GPR)[0]! = sh := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      have hcs0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro i hi; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      have h40 : (f .GPR)[4]! = sp := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
      have h70 : (f .GPR)[7]! = Gr[7]! &&& 0xFFFFFFFFFFFF#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      iapply len_loop ns f (by omega) hcfg hrip $$ HC [] [Hs Ht Hcap Hsh Hdp Hm Hcl Hos HS He HA Hbn Hd Hsd K Hra]
      · rw [h0]; iexact Hsa
      isplit
      · iintro %f %⟨hcfg, hrip, hk'⟩
        ihave HH := Hcl $$ [Hcap Hsh Hdp Hm]
        · simp only [objBody, objBodyO, objRaw]
          iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
          · iexists cap, d, rest; rw [ptsN_eq_bytes 8 ((Gr[7]! &&& ptrMask) + 8#64)]; iframe; ipureintro; exact hc
          isplit
          · iexact Hsa
          · iexact Hvs
        ihave HH := heap_return $$ HH Hty [Ht]
        · simp only [objMem]; rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask)]; iexact Ht
        ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
        · unfold rtWorld; iexists os; iframe
        generalize hG2 : f .GPR = G2 at *
        have hsp2 : G2[4]! = sp := by rw [hk' 4 (by decide) (by decide) (by decide), h40]
        have hcs2 : ∀ i ∈ calleeSaved, G2[i]! = Gr[i]! := by
          intro i hi
          have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
          rw [hk' i this.1 this.2.1 this.2.2, hcs0 i hi]
        repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x407ecc#64); xstep Hc)
        lret2
        undefv
      · iintro %f %m %⟨hcfg, hrip, hk', hm, h0'⟩
        generalize hG2 : f .GPR = G2 at *
        have hsp2 : G2[4]! = sp := by rw [hk' 4 (by decide) (by decide) (by decide), h40]
        have hcs2 : ∀ i ∈ calleeSaved, G2[i]! = Gr[i]! := by
          intro i hi
          have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
          rw [hk' i this.1 this.2.1 this.2.2, hcs0 i hi]
        have h72 : G2[7]! = Gr[7]! &&& 0xFFFFFFFFFFFF#64 := by
          rw [hk' 7 (by decide) (by decide) (by decide), h70]
        unfold mblock
        icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
        have hmv : m < vs.length := by omega
        ihave ⟨Hel, Hbc⟩ := arr_elem vs rest m d hmv $$ Hb
        rw [ptsN_eq_bytes 8 ((Gr[7]! &&& ptrMask) + 16#64), ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * m))]
        xstep Hc with Hdp (v := d)
        all_goals try (rw [h72]; simp only [ptrMask] at hdat hfit huser; lside)
        lstep
        rw [idx_eq1 m (by omega)] at hgpr
        xstep Hc with Hel (v := vs[m])
        all_goals try (rw [idx_eq2 m (by omega)]; lside)
        rw [← ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * m))]
        ihave Hb := Hbc $$ Hel
        ihave HH := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
        · simp only [objBody, objBodyO, objRaw]
          iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hbh Hbp Hb]
          · iexists cap, d, rest
            rw [ptsN_eq_bytes 8 ((Gr[7]! &&& ptrMask) + 8#64), ptsN_eq_bytes 8 ((Gr[7]! &&& ptrMask) + 16#64)]
            iframe
            isplitl []
            · ipureintro; exact hc
            unfold mblock; iframe; ipureintro; exact hmb
          isplit
          · iexact Hsa
          · iexact Hvs
        ihave HH := heap_return $$ HH Hty [Ht]
        · simp only [objMem]; rw [ptsN_eq_bytes 4 (Gr[7]! &&& ptrMask)]; iexact Ht
        ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
        · unfold rtWorld; iexists os; iframe
        lret2
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs

end heap
end SafeJIT.X86.Sep
