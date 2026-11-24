import SafeJIT.X86.Sep.ToStrTail

/-! `to_string`'s common tail (`0x4065b1`): copy the C string in the local buffer into a
fresh string object and return it. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The tail at `0x4065b1`: the result is the C string `cs` in the buffer at `sp - 120`. -/
theorem ts_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {cs rest : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x4065b1#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (hB : (cs ++ 0 :: rest).length = 64) (hz : (0 : Byte) ∉ cs) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ slots (sp - 216) 12 -∗
      bytesAt (sp - 120) rwPerm (cs ++ 0 :: rest) -∗ slots (sp - 56) 1 -∗ rtWorld -∗ joinSt nj -∗
      tsFr E Φ sp ra dq' pm' Gr nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ Hs Hr Hloc Hb Hz HW HJ K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := ts_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  have hlen : cs.length < 64 := by simp at hB; omega
  xstep Hc
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [h5]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4065b9#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have h7' : (f .GPR)[7]! = sp - 120 := by tsrfact [e7]
  have h5' : (f .GPR)[5]! = sp - 120 := by tsrfact [e5]
  clear hgpr
  rw [show cs ++ 0 :: rest = (cs ++ [0]) ++ rest by simp]
  ihave ⟨Hb, Hbr⟩ := (bytesQ_append (cs ++ [0]) rest (sp - 120)).1 $$ Hb
  have S := strlen_spec (E := E) (Φ := Φ) (s := cs) (ra := ra1) (dq := .own 1) (dq' := .own 1)
    (pm := rwPerm) (pm' := rwPerm) hcfg hrip hz rfl rfl
  rw [h4', h7'] at S
  iapply S $$ Ht Hb Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ Hb Hr
  rw [hra1] at hrip2
  have l0 : (f2 .GPR)[0]! = BitVec.ofNat 64 cs.length := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have l4 : (f2 .GPR)[4]! = sp - 216 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have l5 : (f2 .GPR)[5]! = sp - 120 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, h5']
  clear hg2 hrip S h4' h5' h7'
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have m7 : (f2 .GPR)[7]!.toNat = cs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, l0]
    simp; omega
  have m3 : (f2 .GPR)[3]! = BitVec.ofNat 64 cs.length := by tsrfact [l0]
  have m5 : (f2 .GPR)[5]! = sp - 120 := by tsrfact [l5]
  have m4 : (f2 .GPR)[4]! - 8 = sp - 224 := by tsrfact [l4]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4065c5#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (rw [m4])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 224 := by tsrfact [m4]
  have h7' : (f2 .GPR)[7]!.toNat = cs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m7
  have p3 : (f2 .GPR)[3]! = BitVec.ofNat 64 cs.length := by tsrfact [m3]
  have p5 : (f2 .GPR)[5]! = sp - 120 := by tsrfact [m5]
  clear hgpr
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1808) (b := sp - 256) 194 4 (by bv_omega)).1 $$ Hs
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', show sp - 224 - 32 = sp - 256 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 Hr
  iintro %f3 %v %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv HA Hs4 Hos He Hr
  rw [hra2] at hrip3
  have n3 : (f3 .GPR)[3]! = BitVec.ofNat 64 cs.length := (hk3 3 (by decide)).trans p3
  have n5 : (f3 .GPR)[5]! = sp - 120 := (hk3 5 (by decide)).trans p5
  have n4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43]; bv_omega
  clear hk3 h43 M hrip p3 p5 h4' h7' m3 m4 m5 m7 l0 l4 l5
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show sp - 224 - 32 = sp - 256 by bv_omega]
  have q4 : (f3 .GPR)[4]! = sp - 216 := by tsrfact [n4]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h03]; decide)] at hrip
    ihave Hr := ts_slot1 $$ Hr
    ihave ⟨Hl1, -⟩ := (slots_split (a := sp - 216) (b := sp - 208) 1 11 (by bv_omega)).1 $$ Hloc
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 336) 184 10 (by bv_omega)).1 $$ Hs
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs Hr
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs Hl1
    iapply (ts_oom (sp0 := sp) hcfg hrip q4 hpm) $$ Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h03, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Hty, Hl0, Hm, Hn⟩ := str_blk $$ Hm
  have q0 : (f3 .GPR)[0]! = v := by tsrfact [h03]
  have q3 : (f3 .GPR)[3]! = BitVec.ofNat 64 cs.length := by tsrfact [n3]
  have q5 : (f3 .GPR)[5]! = sp - 120 := by tsrfact [n5]
  have q15 : (f3 .GPR)[15]! = v := by tsrfact [h03]
  clear hgpr h03 n3 n4 n5
  generalize hG5 : f3 .GPR = G5 at *
  rw [ptsN_eq_bytes 4 v]
  xstep Hc with Hty writes (bytesOf 4 0)
  all_goals try (rw [q0])
  all_goals try nside
  xstep Hc
  have r0 : (f3 .GPR)[0]! = v := by tsrfact [q0]
  have r3 : (f3 .GPR)[3]! = BitVec.ofNat 64 cs.length := by tsrfact [q3]
  have r4 : (f3 .GPR)[4]! = sp - 216 := by tsrfact [q4]
  have r5 : (f3 .GPR)[5]! = sp - 120 := by tsrfact [q5]
  have r6 : (f3 .GPR)[6]! = v + 8 := by tsrfact [q0]
  have r15 : (f3 .GPR)[15]! = v := by tsrfact [q15]
  clear hgpr q0 q3 q4 q5 q15
  generalize hG6 : f3 .GPR = G6 at *
  have he3 : gpr32 f3 3 = BitVec.ofNat 32 cs.length := by simp only [gpr32, hG6, r3]; bv_omega
  rw [ptsN_eq_bytes 4 (v + 4#64)]
  xstep Hc with Hl0 writes (bytesOf 4 (BitVec.ofNat 32 cs.length))
  all_goals try (rw [r0])
  all_goals try nside
  all_goals try (rw [he3]; nside)
  have ea : v + 8#64 + BitVec.ofNat 64 cs.length = v + BitVec.ofNat 64 cs.length + 8#64 := by ac_rfl
  rw [ptsN_eq_bytes 1 (v + 8#64 + BitVec.ofNat 64 cs.length), ea]
  xstep Hc with Hn writes (bytesOf 1 0)
  all_goals try (rw [r0, r3])
  all_goals try nside
  rw [← ea, sn_b1]
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hty
  iintro %hu Hty
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      first | omega | (rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)⟩
  ihave Hl0 := ptsN_of_bytes $$ Hl0
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hb := (bytesQ_append (cs ++ [0]) rest (sp - 120)).2 $$ [Hb Hbr]
  · isplitl [Hb]
    · iexact Hb
    · iexact Hbr
  rw [← show cs ++ 0 :: rest = (cs ++ [0]) ++ rest by simp]
  have C := ts_copy (E := E) (Φ := Φ) (sp := sp) (p := v) (B := cs ++ 0 :: rest)
    (D := List.replicate cs.length 0) (len := cs.length) hcfg hrip (by rw [hgpr, r4])
    (by rw [hgpr, r5]) (by rw [hgpr, r3]) (by rw [hgpr, r6]) hB hlen (by simp)
  rw [hgpr, r4, r15] at C
  iapply C $$ Hc Hb Hm
  iintro %f4 %D' %⟨hcfg4, hrip4, h44, h154, hD'⟩ Hb Hm
  clear C hgpr hrip r0 r3 r4 r5 r6 r15 he3
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc
  have s7 : (f4 .GPR)[7]! = v := by tsrfact [h154]
  have s15 : (f4 .GPR)[15]! = v := by tsrfact [h154]
  have s4 : (f4 .GPR)[4]! - 8 = sp - 224 := by tsrfact [h44]
  clear hgpr
  generalize hG8 : f4 .GPR = G8 at *
  obtain ⟨ra3, hra3⟩ : ∃ w : BitVec 64, w = 0x40660d#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (rw [s4])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have t4 : (f4 .GPR)[4]! = sp - 224 := by tsrfact [s4]
  have t7 : (f4 .GPR)[7]! = v := by tsrfact [s7]
  have t15 : (f4 .GPR)[15]! = v := by tsrfact [s15]
  ihave Hty := (show ptsN v (.own 1) rwPerm 4 0#32 ⊢ ptsN v (.own 1) rwPerm 4 (Kind.str D').code
    from .rfl) $$ Hty
  rw [← hD']
  have GA := gc_add_spec (LS := []) (k := .str D') (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [t7]; exact hp)
  rw [t4, t7] at GA
  iapply GA $$ Ht HH Hty [Hl0 Hm Hn] [] [HbS HbP] Hr
  · simp only [objRest]
    isplitr
    · ipureintro; simp only [maxStrLen]; omega
    isplitl [Hl0]
    · iexact Hl0
    · iapply (bytesQ_append D' [0] (v + 8#64)).2
      isplitl [Hm]
      · iexact Hm
      · iexact Hn
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; iframe
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨HH, Ho⟩ Hr
  rw [hra3] at hrip5
  have u15 : (f5 .GPR)[15]! = v := by
    rw [hk5 15 (by decide), t15]
  have u4 : (f5 .GPR)[4]! = sp - 216 := by rw [h45]; bv_omega
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 194 4 (by bv_omega) $$ Hs Hs4
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 199 12 (by bv_omega) $$ Hs Hloc
  ihave Hb := bytes_slots 8 (sp - 120) _ (by rw [hB]) $$ Hb
  ihave Hs := slots_cat 211 8 (by bv_omega) $$ Hs Hb
  ihave Hs := slots_cat 219 1 (by bv_omega) $$ Hs Hz
  iapply (ts_epi hpr' hsl hcfg5 hrip5 u4 u15) $$ Hc Ho Hs [Hos HS He HA HH Hbn Hd Hsd] HJ K
  unfold rtWorld
  iexists os
  iframe

end heap
end SafeJIT.X86.Sep
