import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.NewObject
import SafeJIT.X86.Sep.Array

set_option linter.unusedSectionVars false

/-! `rt_new_object`: a fresh empty object of the root shape. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def rtNewObjectCode : List Byte :=
  [0x53, 0xbf, 0x18, 0x00, 0x00, 0x00, 0xe8, 0x25, 0x1e, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x3f,
   0x48, 0x89, 0xc3, 0x48, 0x8b, 0x05, 0x0e, 0x15, 0x01, 0x00, 0xbf, 0x20, 0x00, 0x00, 0x00, 0x48,
   0xc7, 0x43, 0x08, 0x40, 0x53, 0x44, 0x00, 0x48, 0x89, 0x03, 0xe8, 0x01, 0x1e, 0x00, 0x00, 0x48,
   0x85, 0xc0, 0x74, 0x1b, 0x48, 0x89, 0x43, 0x10, 0x48, 0x89, 0xdf, 0xe8, 0xb0, 0xce, 0xff, 0xff,
   0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x48, 0x09, 0xd8, 0x5b, 0xc3, 0xbf,
   0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b,
   0x0d, 0xfb, 0xa0, 0x01, 0x00, 0xe8, 0xf6, 0x27, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8,
   0x9c, 0x37, 0x00, 0x00]

theorem rt_new_object_code : textCode ⊢ codeAt 0x408020#64 rtNewObjectCode :=
  textCode_code (by decide +kernel)

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `rt_new_object`'s out-of-memory exit from its `stderr` load on (`0x40807e`), with RSP 8
below the caller's `sp`. -/
theorem oom_tail_obj {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40807e#64)
    (h7 : (f .GPR)[7]! = 0x4183ec#64) (h2 : (f .GPR)[2]! = 14#64) (h6 : (f .GPR)[6]! = 1#64)
    (h4 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  ihave #Hc := rt_new_object_code $$ Ht
  oomtail 0x40808a#64 0x408094#64

theorem obj_blk3 {p : Addr} : bytesAt p rwPerm (List.replicate 24 0) ⊢
    bytesAt p rwPerm (bytesOf 8 (0 : BitVec 64)) ∗ bytesAt (p + 8#64) rwPerm (bytesOf 8 (0 : BitVec 64)) ∗
      bytesAt (p + 16#64) rwPerm (bytesOf 8 (0 : BitVec 64)) := by
  have hr : List.replicate 24 (0 : Byte) =
      bytesOf 8 (0 : BitVec 64) ++ (bytesOf 8 (0 : BitVec 64) ++ bytesOf 8 (0 : BitVec 64)) := by decide
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono .rfl ?_)
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp only [bytesOf_length]; exact .rfl
  · simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]

theorem obj_hdr {p : Addr} : bytesAt p rwPerm (bytesOf 8 (0x400000004#64 : BitVec 64)) ⊢
    ptsN p (.own 1) rwPerm 4 Kind.obj.code ∗ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 4) := by
  have hr : bytesOf 8 (0x400000004#64 : BitVec 64) = bytesOf 4 (4#32) ++ bytesOf 4 (4#32) := by decide
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; exact .rfl
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]; exact .rfl

theorem rno_sub (x : BitVec 64) : x - 8 - 8 = x - 16 ∧ x - 16 - 32 = x - 48 ∧ x - 16 + 8 = x - 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem rno_sub2 (x : BitVec 64) : x - 16 + 8 - 8 = x - 16 := by bv_omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem obj_body {p d : Addr} :
    ⊢ □ shapeAt rootShapeA [] -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 4) -∗
      bytesAt (p + 8#64) rwPerm (bytesOf 8 (0x445340#64 : BitVec 64)) -∗
      bytesAt (p + 16#64) rwPerm (bytesOf 8 d) -∗ mblock d 32 (List.replicate 32 0) -∗
      objBody p .obj := by
  iintro #Hsh Hcap Hs Hd Hm
  ihave Hs := ptsN_of_bytes (n := 8) $$ Hs
  ihave Hd := ptsN_of_bytes (n := 8) $$ Hd
  simp only [objBody, objBodyO, objRaw]
  iexists rootShapeA, [], []
  isplitl [Hcap Hs Hd Hm]
  · iexists 4, d, List.replicate 32 0
    isplitr; · ipureintro; decide
    iframe Hcap
    isplitl [Hs]; · iexact Hs
    iframe Hd
    iapply (show mblock d 32 (List.replicate 32 0) ⊢
      mblock d (8 * 4) (wordsBytes [] ++ List.replicate 32 0) from .rfl) $$ Hm
  isplitl; · iexact Hsh
  simp only [bigSepL]; iempintro

variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds rt_new_object_spec := by
  replace hrip : f .RIP = 0x408020#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hsh Hs HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := rt_new_object_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  ihave #Hk := roImg_bytes (a := 0x419548#64) (bs := bytesOf 8 (0x400000004#64 : BitVec 64))
    (by decide +kernel) $$ Hro
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
    stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)
    from .rfl) $$ HW
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 128) (b := sp - 48) 10 4 (by bv_omega)).1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 16) w1, (rno_sub sp).2.2, ptsN_eq_bytes 8 (sp - 8) w0]
  obtain ⟨r3, hr3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H0 writes (bytesOf 8 r3)
  all_goals try (rw [hs8])
  all_goals try (subst hr3; mside)
  rw [bytesOf_qword r3]
  xstep Hc
  have h4c : (f .GPR)[4]! - 8 = sp - 16 := by vfact
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h7c : (f .GPR)[7]!.toNat = 24 := by vfact
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40802b#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra1)
  all_goals try (rw [h4c])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hk' : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h4' : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]
  have h7' : (f .GPR)[7]!.toNat = 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', (rno_sub sp).2.1] at M
  iapply M $$ Ht HA Hos He Hs4 H1
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs4 Hos He H1
  rw [hra1] at hrip2
  have gk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := fun i hi =>
    (hk2 i hi).trans (hk' i hi)
  clear hk2 hk hk' hgpr hrip M h4c h7c h4' h7'
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  by_cases hv : v = 0
  · subst hv
    ihave H0 := slot_of_qword' $$ H0
    rw [if_pos (by rw [h02]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc
    ihave H1 := slot_of_qword' $$ H1
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H1
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H0
    iapply (oom_tail_obj (sp := sp) hcfg hrip (by vfact) (by vfact) (by vfact)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega) hpm) $$
      Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Hm0, Hm8, Hm16⟩ := obj_blk3 $$ Hm
  xstep Hc
  xstep Hc with Hk (v := 0x400000004#64)
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · rw [bytesOf_qword] at hdat hfit
    simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])
  xstep Hc
  have hb3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have hb0 : (f2 .GPR)[0]! = 0x400000004#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hm8 writes (bytesOf 8 (0x445340#64 : BitVec 64))
  all_goals try (rw [h02])
  all_goals try mside
  xstep Hc with Hm0 writes (bytesOf 8 (0x400000004#64 : BitVec 64))
  all_goals try (rw [hb3])
  all_goals try (rw [h02])
  all_goals try mside
  ihave ⟨Hty, Hcap⟩ := obj_hdr $$ Hm0
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hm16
  iintro %hu Hm16
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      rw [Nat.mod_eq_of_lt (by omega)] at h2; omega⟩
  have q4 : (f2 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; exact (rno_sub2 sp)
  have q3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have q7 : (f2 .GPR)[7]!.toNat = 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rfl
  have qk : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact gk _ (by decide)
  clear hgpr hb3 hb0
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40804f#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra2)
  all_goals try (rw [q4])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have r4 : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]
  have r7 : (f2 .GPR)[7]!.toNat = 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q7]
  have r3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3]
  have rk : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk _ (by decide)
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [r4, r7] at M
  iapply M $$ Ht HA Hos He Hs4 H1
  iintro %f3 %w %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hw HA Hs4 Hos He H1
  rw [hra2] at hrip3
  have s3 : (f3 .GPR)[3]! = v := (hk3 3 (by decide)).trans r3
  have sk : ∀ i ∈ [5, 12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := fun i hi =>
    (hk3 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)).trans
      (rk i hi)
  clear hk3 hgpr hrip M r4 r7 r3 rk q4 q3 q7 qk
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc; xstep Hc
  by_cases hw : w = 0
  · subst hw
    rw [if_pos (by rw [h03]; decide)] at hrip
    ihave H0 := slot_of_qword' $$ H0
    xstep Hc; xstep Hc; xstep Hc
    ihave H1 := slot_of_qword' $$ H1
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H1
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H0
    iapply (oom_tail_obj (sp := sp) hcfg hrip (by vfact) (by vfact) (by vfact)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h43]; bv_omega) hpm) $$
      Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h03, show (w == 0) = false by simpa using hw]; decide)] at hrip
  icases Hw with (%h0 | Hw)
  · exact absurd h0 hw
  xstep Hc with Hm16 writes (bytesOf 8 w)
  all_goals try (rw [s3])
  all_goals try (rw [h03])
  all_goals try mside
  xstep Hc
  have t4 : (f3 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43]; exact rno_sub2 sp
  have t7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s3]
  have t3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s3]
  have tk : ∀ i ∈ [5, 12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact sk _ (by decide)
  clear hgpr s3 sk h43
  generalize hG5 : f3 .GPR = G5 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x408060#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra3)
  all_goals try (rw [t4])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have u4 : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t4]
  have u7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, t7]
  have u3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, t3]
  have uk : ∀ i ∈ [5, 12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact tk _ (by decide)
  ihave HB := obj_body $$ Hsh Hcap Hm8 Hm16 Hw
  have GA := gc_add_spec (LS := []) (k := .obj) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [u7]; exact hp)
  rw [u4, u7] at GA
  iapply GA $$ Ht HH Hty [] HB [HbS HbP] H1
  · simp only [objRest]; iempintro
  · simp only [newBlk, Kind.bsz]; iframe
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, Ho⟩ H1
  rw [hra3] at hrip4
  have w4 : (f4 .GPR)[4]! = sp - 8 := by rw [h44]; bv_omega
  have w3 : (f4 .GPR)[3]! = v := by rw [hk4 3 (by decide), u3]
  have wk : ∀ i ∈ [5, 12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    rw [hk4 i (by rcases hi' with rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact uk i hi
  clear hk4 h44 u4 u7 u3 uk t4 t7 t3 tk GA
  generalize hG6 : f4 .GPR = G6 at *
  xstep Hc; xstep Hc
  have x4 : (f4 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, w4]
  have x0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, w3]
    exact rna_tag v
  have xk : ∀ i ∈ [5, 12, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact wk _ (by decide)
  clear hgpr w4 w3 wk
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc with H0 (v := r3)
  all_goals try (rw [x4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have y4 : (f4 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, x4]
    bv_omega
  have y0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x0]
  have yk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr3] <;>
      exact xk _ (by decide)
  clear hgpr x4 x0 xk
  generalize hG8 : f4 .GPR = G8 at *
  xstep Hc with Hra (v := ra)
  all_goals try (rw [y4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, y4]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact yk _ (by simp [calleeSaved])
  have z0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y0]
  ihave H0 := slot_of_qword' $$ H0
  ihave H1 := slot_of_qword' $$ H1
  ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
  ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H0
  iapply K $$ %f4 %hret [Ho Hs HS HH Hbn Hd Hsd HA Hos He] Hra
  iexists v
  isplitr; · ipureintro; exact z0
  iframe Ho Hs
  iapply (show iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt &x#64 ∗
    anyBytes &edig#64 780 ∗ sdWorld) ⊢ rtWorld from .rfl)
  iexists os
  iframe

end heap

end SafeJIT.X86.Sep
