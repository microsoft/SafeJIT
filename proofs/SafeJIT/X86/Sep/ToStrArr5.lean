import SafeJIT.X86.Sep.ToStrArr4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: a `null`/`undefined` element (`0x406a80`) and the loop head. -/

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
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

private theorem tsn_z8 : bytesOf 8 (0 : BitVec (8 * 8)) = List.replicate 8 0 := by decide
private theorem tsn_z1 : bytesOf 1 (0 : BitVec (8 * 1)) = [0] := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406a80`: a `null` or `undefined` element is joined as the empty string. -/
theorem tsa_nul {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p b : Addr} {pos cap i : Nat} {bs : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406a80#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pos) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap)
    (h14 : (f .GPR)[14]! = b) (h15 : (f .GPR)[15]! = p)
    (hpos : pos ≤ cap) (hc0 : 0 < cap) (hc1 : cap < 2 ^ 31) (hlp : pos ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28)
    (NEXT : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗
      bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) -∗ rtWorld -∗ joinSt (nj + 1) -∗
      mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  ihave #HR := (rtCtx_rt (pm := pm)) $$ HC
  iintro #HΦ #Ha ⟨Hs, Hr, H20, Fr⟩ Hi HW HJ Hm
  ihave #Hc := ts_code $$ Ht
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  have e7 : (f .GPR)[7]!.toNat = 9 := by tsrfact []
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [h12]
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [h13]
  have e14 : (f .GPR)[14]! = b := by tsrfact [h14]
  have e15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406a8a#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra1]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have h7' : (f .GPR)[7]!.toNat = 9 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e7
  have p12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [e12]
  have p13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [e13]
  have p14 : (f .GPR)[14]! = b := by tsrfact [e14]
  have p15 : (f .GPR)[15]! = p := by tsrfact [e15]
  clear hgpr
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1808) (b := sp - 256) 194 4 (by bv_omega)).1 $$ Hs
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', show sp - 224 - 32 = sp - 256 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 Hr
  iintro %f3 %v %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv HA Hs4 Hos He Hr
  rw [hra1] at hrip3
  have n12 : (f3 .GPR)[12]! = BitVec.ofNat 64 pos := (hk3 12 (by decide)).trans p12
  have n13 : (f3 .GPR)[13]! = BitVec.ofNat 64 cap := (hk3 13 (by decide)).trans p13
  have n14 : (f3 .GPR)[14]! = b := (hk3 14 (by decide)).trans p14
  have n15 : (f3 .GPR)[15]! = p := (hk3 15 (by decide)).trans p15
  have n4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43]; bv_omega
  clear hk3 h43 M hrip p12 p13 p14 p15 h4' h7' e4 e7 e12 e13 e14 e15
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
    ihave Hl1 := ts_slot1 $$ Hi
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 336) 184 10 (by bv_omega)).1 $$ Hs
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs Hr
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs Hl1
    iapply (ts_oom (sp0 := sp) hcfg hrip q4 hpm) $$ Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h03, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm0⟩
  rw [show List.replicate 9 (0 : Byte) = List.replicate 8 0 ++ [0] from rfl]
  ihave ⟨H8, H1⟩ := (bytesQ_append _ _ v).1 $$ Hm0
  rw [show v + BitVec.ofNat 64 (List.replicate 8 (0 : Byte)).length = v + 8#64 by simp, ← tsn_z8, ← tsn_z1]
  have q0 : (f3 .GPR)[0]! = v := by tsrfact [h03]
  have q3 : (f3 .GPR)[3]! = v := by tsrfact [h03]
  have q12 : (f3 .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [n12]
  have q13 : (f3 .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [n13]
  have q14 : (f3 .GPR)[14]! = b := by tsrfact [n14]
  have q15 : (f3 .GPR)[15]! = p := by tsrfact [n15]
  clear hgpr h03 n4 n12 n13 n14 n15
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc with H8 writes (bytesOf 8 0)
  all_goals try (rw [q0])
  all_goals try mside
  xstep Hc
  xstep Hc with H1 writes (bytesOf 1 0)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q0])
  all_goals try nside
  have s7 : (f3 .GPR)[7]! = v := by tsrfact [q0]
  have s4 : (f3 .GPR)[4]! - 8 = sp - 224 := by tsrfact [q4]
  have s3 : (f3 .GPR)[3]! = v := by tsrfact [q3]
  have s12 : (f3 .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [q12]
  have s13 : (f3 .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [q13]
  have s14 : (f3 .GPR)[14]! = b := by tsrfact [q14]
  have s15 : (f3 .GPR)[15]! = p := by tsrfact [q15]
  clear hgpr
  generalize hG8 : f3 .GPR = G8 at *
  obtain ⟨ra3, hra3⟩ : ∃ w : BitVec 64, w = 0x406aa9#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (rw [s4])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have t4 : (f3 .GPR)[4]! = sp - 224 := by tsrfact [s4]
  have t7 : (f3 .GPR)[7]! = v := by tsrfact [s7]
  have hG8' : ∀ j ∈ calleeSaved, (f3 .GPR)[j]! = G8[j]! := by
    intro j hj; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ H8
  iintro %hu H8
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      first | omega | (rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)⟩
  rw [show bytesOf 8 (0 : BitVec (8 * 8)) = bytesOf 4 (0 : BitVec (8 * 4)) ++ bytesOf 4 (0 : BitVec (8 * 4))
    by decide]
  ihave ⟨Hty, Hl0⟩ := (bytesQ_append _ _ v).1 $$ H8
  rw [show v + BitVec.ofNat 64 (bytesOf 4 (0 : BitVec (8 * 4))).length = v + 4#64 by simp [bytesOf_length]]
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hl0 := ptsN_of_bytes $$ Hl0
  ihave Hty := (show ptsN v (.own 1) rwPerm 4 0#32 ⊢ ptsN v (.own 1) rwPerm 4 (Kind.str []).code
    from .rfl) $$ Hty
  have GA := gc_add_spec (LS := []) (k := .str []) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [t7]; exact hp)
  rw [t4, t7] at GA
  iapply GA $$ Ht HH Hty [Hl0 H1] [] [HbS HbP] Hr
  · simp only [objRest]
    isplitr
    · ipureintro; simp [maxStrLen]
    iframe Hl0
    rw [tsn_z1, List.nil_append]; iexact H1
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; iframe
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨HH, #Ho⟩ Hr
  rw [hra3] at hrip5
  have u4 : (f5 .GPR)[4]! = sp - 216 := by rw [h45]; bv_omega
  have u3 : (f5 .GPR)[3]! = v := by rw [hk5 3 (by decide), hG8' 3 (by decide), s3]
  have u12 : (f5 .GPR)[12]! = BitVec.ofNat 64 pos := by rw [hk5 12 (by decide), hG8' 12 (by decide), s12]
  have u13 : (f5 .GPR)[13]! = BitVec.ofNat 64 cap := by rw [hk5 13 (by decide), hG8' 13 (by decide), s13]
  have u14 : (f5 .GPR)[14]! = b := by rw [hk5 14 (by decide), hG8' 14 (by decide), s14]
  have u15 : (f5 .GPR)[15]! = p := by rw [hk5 15 (by decide), hG8' 15 (by decide), s15]
  clear hk5 hgpr
  generalize hG9 : f5 .GPR = G9 at *
  xstep Hc
  have hW : (f5 .GPR) = G9 := hgpr
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 194 4 (by bv_omega) $$ Hs Hs4
  iapply (tsa_mid (s := v) (cs := []) hpr' hsl hal hcfg hrip (by rw [hW]; exact u4) (by rw [hW]; exact u3)
    (by rw [hW]; exact u12) (by rw [hW]; exact u13) (by rw [hW]; exact u14) (by rw [hW]; exact u15)
    hpos hc0 hc1 hlp hi NEXT) $$ HC HΦ Ha Ho [Hs Hr H20 Fr] Hi [Hos HS He HA HH Hbn Hd Hsd] HJ Hm
  · simp only [tsaF]; iframe
  · unfold rtWorld; iexists os; iframe

end heap
end SafeJIT.X86.Sep
