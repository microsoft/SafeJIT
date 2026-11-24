import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Gc
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.Sep.Model.SetElem
import SafeJIT.X86.Sep.HeapLemmas
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
/-! `gc_mark(v)` (`0x404e70`) in separation logic, on top of `xrealloc_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def gcMarkCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x75, 0x21, 0x48,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x21, 0xc3,
   0x8b, 0x03, 0x83, 0xf8, 0x01, 0x76, 0x11, 0x83, 0xf8, 0x04, 0x74, 0x0c, 0x5b, 0xc3, 0x66, 0x90,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x53, 0xf8, 0xf6, 0xc2, 0x01, 0x75,
   0xeb, 0x48, 0x83, 0xca, 0x01, 0x48, 0x89, 0x53, 0xf8, 0x85, 0xc0, 0x74, 0xdf, 0x48, 0x8b, 0x35,
   0x1c, 0x84, 0x02, 0x00, 0x48, 0x3b, 0x35, 0x0d, 0x84, 0x02, 0x00, 0x48, 0x8b, 0x3d, 0x16, 0x84,
   0x02, 0x00, 0x74, 0x14, 0x48, 0x8d, 0x46, 0x01, 0x48, 0x89, 0x1c, 0xf7, 0x5b, 0x48, 0x89, 0x05,
   0xfc, 0x83, 0x02, 0x00, 0xc3, 0x0f, 0x1f, 0x00, 0x48, 0x8d, 0x04, 0x36, 0x48, 0xc1, 0xe6, 0x04,
   0x48, 0x89, 0x05, 0xe1, 0x83, 0x02, 0x00, 0xe8, 0xb4, 0x12, 0x00, 0x00, 0x48, 0x8b, 0x35, 0xdd,
   0x83, 0x02, 0x00, 0x48, 0x89, 0x05, 0xde, 0x83, 0x02, 0x00, 0x48, 0x89, 0xc7, 0xeb, 0xc5]

variable [G : EngineGS]

theorem gc_mark_code : textCode ⊢ codeAt 0x404e70#64 gcMarkCode := textCode_code (by decide +kernel)

theorem gcNA_x86 : (gcNA : Addr) = 0x42d2e0#64 := rfl
theorem gcCapA_x86 : (gcCapA : Addr) = 0x42d2d8#64 := rfl
theorem gcStkA_x86 : (gcStkA : Addr) = 0x42d2e8#64 := rfl

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
local macro "gfact" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega))

theorem gm_slot {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem gm_slots {sp : Addr} {w0 b : BitVec 64} :
    ⊢ slots (sp - 160) 18 -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 w0) -∗ bytesAt (sp - 8) rwPerm (qword b) -∗
      slots (sp - 160) 20 := by
  iintro Hs H0 H1
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H1 := gm_slot $$ H1
  iapply (slots_split (a := sp - 160) (b := sp - 16) 18 2 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2
  isplitl [H0]
  · iexists w0; iexact H0
  · rw [show sp - 16 + 8 = sp - 8 by bv_omega]; iexact H1

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 2000000 in
/-- `0x404e9c`: `pop rbx; ret`. -/
theorem gm_pop (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x404e9c#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hcs : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x404e70#64 gcMarkCode -∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hr K
  xstep Hc with Hb (v := Gr[3]!)
  · rw [h4]; exact hdat.load8 hfit
  · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with Hr (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 8 + 8 = sp by bv_omega]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 8 + 8 = sp by bv_omega]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hb Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hcs _ (by decide)

set_option maxHeartbeats 4000000 in
/-- `0x404ed4`: push `p` (RBX) on the mark stack `d` (RDI) at `n` (RSI), then pop RBX and return. -/
theorem gm_push (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {T : List Addr}
    {cap : Nat} {d p : Addr} {rest : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x404ed4#64) (h4 : (f .GPR)[4]! = sp - 8)
    (h3 : (f .GPR)[3]! = p) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 T.length) (h7 : (f .GPR)[7]! = d)
    (hcs : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) (hlt : T.length < cap)
    (hb : (wordsBytes T ++ rest).length = 8 * cap) (hd : d.toNat + 8 * cap < 2 ^ 64) :
    ⊢ codeAt 0x404e70#64 gcMarkCode -∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗ ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) -∗
      bytesAt d rwPerm (wordsBytes T ++ rest) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗
        bytesQ sp dq' pm' (qword ra) -∗
        ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 (T ++ [p]).length) -∗
        bytesAt d rwPerm (wordsBytes (T ++ [p]) ++ rest.drop 8) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hr := hb
  simp only [List.length_append, wordsBytes_length] at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hr Hn Hd K
  ihave ⟨Hb1, -, ⟨%v, Hs⟩, Hb4⟩ := arr_ext_open T rest d T.length (Nat.le_refl _) (by omega) $$ Hd
  have ea : BitVec.ofNat 64 T.length <<< 3#2 = BitVec.ofNat 64 (8 * T.length) := by
    have : T.length < 2 ^ 61 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : T.length < 2 ^ 64)]; simp; omega
  rw [ptsN_eq_bytes 8 _ v]
  xstep Hc
  xstep Hc with Hs writes (bytesOf 8 p)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3, h6, h7, ea])
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 8) (by simp) (by decide) _
  xstep Hc with Hb (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  rw [ptsN_eq_bytes 8 gcNA]
  xstep Hc with Hn writes (bytesOf 8 (BitVec.ofNat 64 T.length + 1#64))
  all_goals try (simp only [gcNA_x86, h6] at hdat hfit huser ⊢)
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · exact writes_store _
  · rw [show BitVec.ofNat 64 (T.length + 1) = BitVec.ofNat 64 T.length + 1#64 by
      rw [BitVec.ofNat_add]]
    exact hdat.store (n := 8) (by simp) (by decide) _
  xstep Hc with Hr (v := ra)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4,
    show sp - 8 + 8 = sp by bv_omega])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hb Hr [Hn] [Hb1 Hs Hb4]
  · gfact
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hcs _ (by decide)
  · rw [ptsN_eq_bytes 8 gcNA]
    simp only [List.length_append, List.length_singleton]
    rw [BitVec.ofNat_add]; iexact Hn
  · ihave H := arr_ext_close T (rest.drop (8 * 0 + 8)) d 0 p $$ [Hb1 Hs Hb4]
    · iframe Hb1; simp only [List.replicate, wordsBytes, List.flatMap_nil, Nat.add_zero, Nat.mul_zero,
        Nat.sub_self]
      rw [ptsN_eq_bytes]
      iframe
      simp only [bytesQ_nil]; iempintro
    simp only [List.replicate, List.append_nil, Nat.mul_zero, Nat.zero_add]
    iexact H
end

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
spec_holds gc_mark_spec := by
  replace hrip : f .RIP = 0x404e70#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  generalize hv : Gr[7]! = v at *
  iintro #HC #HΦ #Hv Hsl HA HM Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #HR := roImg_rt $$ Hro
  ihave #Hc := gc_mark_code $$ Ht
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, hv] at hrip
  split at hrip
  · rename_i h
    have htag : ¬ v >>> 48 = 0xFFFC#64 := by
      intro e; revert h; simp only [BitVec.ofBool, beq_iff_eq]; bv_decide
    xstep Hc with Hra (v := ra)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, hsp])
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply K $$ %f %hret [Hsl HA HM] Hra
    iexists S, T; iframe; ipureintro; exact ⟨fun _ h => h, fun h => absurd h htag⟩
  rename_i h
  have htag : v >>> 48 = 0xFFFC#64 := by
    revert h; simp only [BitVec.ofBool, beq_iff_eq]; bv_decide
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht', #Ho⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  ihave %hp := objAt_pure $$ Ho
  unfold markSt
  icases HM with ⟨Hauth, Hm, %hT, Hstk⟩
  ihave %hk : ⌜get? M (v &&& ptrMask) = some k⌝ $$ [Hauth]
  · unfold objAt tyIs; icases Ho with ⟨-, #Ht, -⟩
    iapply ghost_map_lookup $$ Hauth Ht
  ihave ⟨Hsl, Hs2⟩ := (slots_split (a := sp - 160) (b := sp - 16) 18 2 (by bv_omega)).1 $$ Hsl
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 16) w0, show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 b0)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, hsp])
  all_goals try (subst hb0; mside)
  rw [bytesOf_qword b0]
  xstep Hc
  xstep Hc
  have hrbx : (f .GPR)[3]! = v &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hv]
    unfold ptrMask; rfl
  have h4' : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  have hcs : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  subst hb0
  have hpa : Gr[7]! &&& 281474976710655#64 = v &&& ptrMask := by rw [hv]; rfl
  generalize hpp : v &&& ptrMask = p at hp hk hrbx hpa ⊢
  by_cases hi : k.Imm
  · ihave #Hty := objAt_ty_imm hi $$ Ho
    rw [ptsN_eq_bytes 4 p]
    xstep Hc with Hty (v := k.code)
    all_goals try rw [hpa]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.load4 hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    have g0 : gpr32 f 0 = k.code := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
    have hc2 : k.code = 2#32 ∨ k.code = 3#32 := by cases k <;> simp_all [Kind.Imm, Kind.code]
    xstep Hc
    xstep Hc
    rw [g0, if_neg (by rcases hc2 with h | h <;> rw [h] <;> decide)] at hrip
    have g0 : gpr32 f 0 = k.code := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
    xstep Hc
    xstep Hc
    rw [g0, if_neg (by rcases hc2 with h | h <;> rw [h] <;> decide)] at hrip
    have h4c : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    have hcsc : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi'; rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply gm_pop hpr' hcfg hrip h4c hcsc $$ Hc H1 Hra
    iintro %f' %hret H1 Hra
    iapply K $$ %f' %hret [Hsl H0 H1 HA Hauth Hm Hstk] Hra
    iexists S, T
    isplitr
    · ipureintro
      refine ⟨fun _ h => h, fun _ k' hk' hc => ?_⟩
      rw [hpp, hk] at hk'; cases hk'; exact absurd hi (fun h => Kind.not_coll_imm hc h)
    isplitl [Hsl H0 H1]
    · iapply gm_slots $$ Hsl H0 H1
    iframe HA
    try unfold markSt
    iframe Hauth Hm Hstk; ipureintro; exact hT
  have hc : k.Coll := (Kind.coll_or_imm k).resolve_right hi
  icases mark_open (L := L) hk hc $$ Hm with ⟨Hty, Hh, Hcl⟩
  rw [ptsN_eq_bytes 4 p]
  xstep Hc with Hty (v := k.code)
  all_goals try rw [hpa]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have g0 : gpr32 f 0 = k.code := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  have hc3 : k.code = 0#32 ∨ k.code = 1#32 ∨ k.code = 4#32 := by
    cases k <;> simp_all [Kind.Coll, Kind.code]
  xstep Hc
  xstep Hc
  by_cases hk4 : k.code = 4#32
  focus
    rw [g0, if_neg (by rw [hk4]; decide)] at hrip
    have g0 : gpr32 f 0 = k.code := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
    xstep Hc
    xstep Hc
    rw [g0, if_pos (by rw [hk4]; decide)] at hrip
  rotate_left
  rw [g0, if_pos (by rcases hc3 with h | h | h <;> (try exact absurd h hk4) <;> rw [h] <;> decide)] at hrip
  all_goals
    rw [ptsN_eq_bytes 8 (p - 8#64), bytesOf_qword (mhdr L S p)]
    xstep Hc with Hh (v := mhdr L S p)
    all_goals try rw [hpa, show p + 18446744073709551608#64 = p - 8#64 by bv_omega]
    · simpa using (huser 0 (by simp [qword])).canonical
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc
    xstep Hc
    have hbit := mhdr_bit0 hok.2.2.2.2 p (L := L) (S := S)
    have h4c : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    have hcsc : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi'; rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    by_cases hm : p ∈ S
    · simp only [hm, if_true] at hbit
      rw [if_pos (by revert hbit; generalize mhdr L S p = x; intro h; bv_decide)] at hrip
      iapply gm_pop hpr' hcfg hrip h4c hcsc $$ Hc H1 Hra
      iintro %f' %hret H1 Hra
      icases Hcl with ⟨Hcl, -⟩
      iapply K $$ %f' %hret [Hsl H0 H1 HA Hauth Hcl Hty Hh Hstk] Hra
      iexists S, T
      isplitr
      · ipureintro
        exact ⟨fun _ h => h, fun _ _ _ _ => by rw [hpp]; exact hm⟩
      isplitl [Hsl H0 H1]
      · iapply gm_slots $$ Hsl H0 H1
      iframe HA
      try unfold markSt
      iframe Hauth Hstk
      isplitl [Hcl Hty Hh]
      · iapply Hcl $$ Hty Hh
      · ipureintro; exact hT
    simp only [hm, if_false] at hbit
    rw [if_neg (by revert hbit; generalize mhdr L S p = x; intro h; bv_decide)] at hrip
    xstep Hc
    xstep Hc with Hh writes (qword (mhdr L S p ||| 1#64))
    all_goals try rw [hpa, show p + 18446744073709551608#64 = p - 8#64 by bv_omega]
    all_goals try simp only [← bytesOf_qword] at hdat hfit huser ⊢
    · simpa using (huser 0 (by simp)).canonical
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 8) (by simp) (by decide) _
    have g0 : gpr32 f 0 = k.code := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      bv_decide
    xstep Hc
    xstep Hc
    rw [g0] at hrip
    have h4c : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    have hcsc : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi'; rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [ptsN_eq_bytes 8 (p - 8#64) (mhdr L S p ||| 1#64), bytesOf_qword (mhdr L S p ||| 1#64)]
    icases Hcl with ⟨-, Hcl⟩
    ihave Hm := Hcl $$ %hm Hty Hh
    by_cases hs : k.code = 0#32
    · rw [if_pos (by rw [hs]; decide)] at hrip
      obtain ⟨cs, rfl⟩ : ∃ cs, k = .str cs := by cases k <;> simp_all [Kind.code, Kind.Coll]
      iapply gm_pop hpr' hcfg hrip h4c hcsc $$ Hc H1 Hra
      iintro %f' %hret H1 Hra
      iapply K $$ %f' %hret [Hsl H0 H1 HA Hauth Hm Hstk] Hra
      iexists p :: S, T
      isplitr
      · ipureintro
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ _ _ _ => by rw [hpp]; exact List.mem_cons_self⟩
      isplitl [Hsl H0 H1]
      · iapply gm_slots $$ Hsl H0 H1
      iframe HA
      try unfold markSt
      simp only [markT]
      iframe Hauth Hstk Hm
      ipureintro; exact hT
    rw [if_neg (by revert hs; rcases hc3 with h | h | h <;> rw [h] <;> decide)] at hrip
    have hTk : markT T p k = T ++ [p] := by
      cases k <;> simp_all [Kind.code, Kind.Coll, markT]
    rw [hTk]
    unfold mstk
    icases Hstk with ⟨%cap, %d, %rest, %hcap, Hcap, Hn, Hsk, Hb⟩
    unfold mblock
    icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
    rw [ptsN_eq_bytes 8 gcNA, ptsN_eq_bytes 8 gcCapA, ptsN_eq_bytes 8 gcStkA]
    xstep Hc with Hn (v := BitVec.ofNat 64 T.length)
    all_goals try simp only [gcNA_x86] at hdat hfit huser ⊢
    · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    xstep Hc with Hcap (v := BitVec.ofNat 64 cap)
    all_goals try simp only [gcCapA_x86] at hdat hfit huser ⊢
    · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    xstep Hc with Hsk (v := d)
    all_goals try simp only [gcStkA_x86] at hdat hfit huser ⊢
    · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    xstep Hc
    have hc8 := hdm.2.2.1
    have hbl := hdm.2.2.2
    have hTp : ∀ q ∈ T ++ [p], get? M q = some .arr ∨ get? M q = some .obj := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hT q hq
      · rw [List.mem_singleton.1 hq, hk]; cases k <;> simp_all [Kind.code, Kind.Coll]
    rw [← ptsN_eq_bytes 8 gcNA, ← ptsN_eq_bytes 8 gcCapA, ← ptsN_eq_bytes 8 gcStkA]
    split at hrip
    · rename_i hjb
      have hTc : T.length = cap := by
        have e : BitVec.ofNat 64 T.length = BitVec.ofNat 64 cap := by
          revert hjb; generalize BitVec.ofNat 64 T.length = a; generalize BitVec.ofNat 64 cap = b
          intro h; bv_decide
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        exact this
      xstep Hc
      xstep Hc
      rw [ptsN_eq_bytes 8 gcCapA]
      xstep Hc with Hcap writes (bytesOf 8 (BitVec.ofNat 64 T.length + BitVec.ofNat 64 T.length))
      all_goals try simp only [gcCapA_x86] at hdat hfit huser ⊢
      · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
      · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
      · exact writes_store _
      · exact hdat.store (n := 8) (by simp) (by decide) _
      unfold mpad
      icases Hdp with ⟨%hpad, Hdp1, Hdp2⟩
      have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
        bv_omega
      have hx : xmSize (BitVec.ofNat 64 T.length <<< (4#8 &&& 63#8)) = 16 * cap := by
        have e : BitVec.ofNat 64 T.length <<< (4#8 &&& 63#8) = BitVec.ofNat 64 (16 * cap) := by
          rw [← hTc, show (4#8 &&& 63#8) = 4#8 by decide]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
          simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          rw [Nat.mod_eq_of_lt (by omega : T.length < 2 ^ 64)]; simp; omega
        rw [e]; unfold xmSize
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
        simp; omega
      have e1 := hgpr
      generalize hG1 : f .GPR = G1 at *
      obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404efc#64 := ⟨_, rfl⟩
      xstep Hc with H0 writes (bytesOf 8 ra1)
      all_goals try (rw [hs16])
      all_goals try (subst hra1; mside)
      rw [bytesOf_qword ra1]
      have h4c : (f .GPR)[4]! = sp - 16 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
      have h7c : (f .GPR)[7]! = d := by
        rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have h6c : (f .GPR)[6]! = BitVec.ofNat 64 T.length <<< (4#8 &&& 63#8) := by
        rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have h3k : (f .GPR)[3]! = p := by
        rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hpa]
      have hk1 : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr, e1]
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      unfold allocW
      icases HA with ⟨%os, Hos, HS, He, HA⟩
      have Mx := xrealloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
        (pm' := rwPerm) (bs := wordsBytes T ++ rest) hcfg hrip rfl hpm
      rw [h4c, h7c, h6c, hx, show sp - 16 - 144 = sp - 160 by bv_omega] at Mx
      iapply Mx $$ Ht HR HΦ Hsl Hos HS He HA [Hdh Hdp1 Hdp2 Hdb] H0
      · iright
        unfold mblock mpad
        rw [hbl]
        iframe
        ipureintro; exact ⟨⟨hdm.1, hdm.2.1, hc8, rfl⟩, hpad⟩
      iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm', HA, Hsl, Hos, HS, He⟩ H0
      icases Hm' with (⟨%hm', -⟩ | Hm')
      · exfalso; have := hm'.2; omega
      subst hra1
      have g3 : (f2 .GPR)[3]! = p := (hk2 3 (by decide)).trans h3k
      have gk : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
        intro i hi
        refine (hk2 i ?_).trans (hk1 i hi)
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
        omega
      clear hk2 hk1 hgpr e1 hrip Mx h4c h7c h6c h3k hs16
      generalize hG2 : f2 .GPR = G2 at *
      generalize hd' : G2[0]! = d' at *
      unfold mblock
      icases Hm' with ⟨%hdm', Hdh, Hdp, Hdb⟩
      rw [ptsN_eq_bytes 8 gcNA]
      xstep Hc with Hn (v := BitVec.ofNat 64 T.length)
      all_goals try simp only [gcNA_x86] at hdat hfit huser ⊢
      · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
      · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
      rw [ptsN_eq_bytes 8 gcStkA]
      xstep Hc with Hsk writes (bytesOf 8 d')
      all_goals try simp only [gcStkA_x86, hd'] at hdat hfit huser ⊢
      · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
      · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
      · exact writes_store _
      · exact hdat.store (n := 8) (by simp) (by decide) _
      xstep Hc
      xstep Hc
      have hc2 := hdm'.2.2.1
      have hb2 : (wordsBytes T ++ (rest ++ List.replicate (8 * cap) 0)).length = 8 * (2 * cap) := by
        simp only [List.length_append, wordsBytes_length, List.length_replicate] at hbl ⊢; omega
      have hrep : 16 * cap - (wordsBytes T ++ rest).length = 8 * cap := by rw [hbl]; omega
      rw [hrep, List.append_assoc] at *
      have h4g : (f2 .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
      have h3g : (f2 .GPR)[3]! = p := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
      have h6g : (f2 .GPR)[6]! = BitVec.ofNat 64 T.length := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have h7g : (f2 .GPR)[7]! = d' := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hd']
      have hcsg : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
        intro i hi'; rw [hgpr, ← gk i hi']
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
        rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
      have ecap : BitVec.ofNat 64 T.length + BitVec.ofNat 64 T.length = BitVec.ofNat 64 (2 * cap) := by
        rw [hTc]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [ecap, ← ptsN_eq_bytes 8 gcNA]
      ihave Hcap := ptsN_of_bytes $$ Hcap
      ihave Hsk := ptsN_of_bytes $$ Hsk
      iapply gm_push hpr' hcfg hrip h4g h3g h6g h7g hcsg (by omega) hb2 (by omega) $$ Hc H1 Hra Hn Hdb
      iintro %f' %hret H1 Hra Hn Hdb
      iapply K $$ %f' %hret [Hsl H0 H1 HA Hos HS He Hauth Hm Hn Hcap Hsk Hdh Hdp Hdb] Hra
      iexists p :: S, T ++ [p]
      isplitr
      · ipureintro
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ _ _ _ => by rw [hpp]; exact List.mem_cons_self⟩
      isplitl [Hsl H0 H1]
      · iapply gm_slots (w0 := 4214524#64) $$ Hsl [H0] H1
        rw [bytesOf_qword]; iexact H0
      isplitl [HA Hos HS He]
      · iexists os; iframe
      try unfold markSt
      iframe Hauth Hm
      isplitr
      · ipureintro; exact hTp
      try unfold mstk
      iexists 2 * cap, d', (rest ++ List.replicate (8 * cap) 0).drop 8
      iframe Hcap Hn Hsk
      isplitr
      · ipureintro; simp only [List.length_append, List.length_singleton]; omega
      try unfold mblock
      rw [show 8 * (2 * cap) = 16 * cap by omega]
      unfold mpad
      icases Hdp with ⟨%hq, Hq1, Hq2⟩
      iframe Hdh Hq1 Hq2 Hdb
      ipureintro
      refine ⟨⟨hdm'.1, hdm'.2.1, hc2, ?_⟩, hq⟩
      simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton,
        List.length_replicate] at hbl ⊢
      omega
    rename_i hjb
    have hlt : T.length < cap := by
      have hne : T.length ≠ cap := by
        intro e; apply hjb; rw [e]; simp
      omega
    have h4c : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    have hcsc : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi'; rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    have h3c : (f .GPR)[3]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hpa]
    have h6c : (f .GPR)[6]! = BitVec.ofNat 64 T.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h7c : (f .GPR)[7]! = d := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    iapply gm_push hpr' hcfg hrip h4c h3c h6c h7c hcsc hlt hbl (by omega) $$ Hc H1 Hra Hn Hdb
    iintro %f' %hret H1 Hra Hn Hdb
    iapply K $$ %f' %hret [Hsl H0 H1 HA Hauth Hm Hn Hcap Hsk Hdh Hdp Hdb] Hra
    iexists p :: S, T ++ [p]
    isplitr
    · ipureintro
      exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ _ _ _ => by rw [hpp]; exact List.mem_cons_self⟩
    isplitl [Hsl H0 H1]
    · iapply gm_slots $$ Hsl H0 H1
    iframe HA
    try unfold markSt
    iframe Hauth Hm
    isplitr
    · ipureintro; exact hTp
    try unfold mstk
    iexists cap, d, rest.drop 8
    iframe Hcap Hn Hsk
    isplitr
    · ipureintro; simp only [List.length_append, List.length_singleton]; omega
    try unfold mblock
    iframe Hdh Hdp Hdb
    ipureintro
    refine ⟨hdm.1, hdm.2.1, hc8, ?_⟩
    simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton] at hbl ⊢
    omega

end

end SafeJIT.X86.Sep
