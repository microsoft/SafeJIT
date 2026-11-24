import SafeJIT.X86.Sep.GetElemBase

set_option linter.unusedSectionVars false
/-! The error tail of `rt_get_elem` (`0x407c27`): `null[i]`/`undefined[i]` throw a `TypeError`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem ge_prefix {a : Addr} {dq : DFrac} {p : Perm} (s t : List Byte) :
    bytesQ a dq p (s ++ t) ⊢ bytesQ a dq p s := by
  iintro H
  ihave ⟨H, -⟩ := (bytesQ_append _ _ a).1 $$ H
  iexact H

/-- The 196 words below `sp - 16` that `js_error` needs, out of `to_string`'s block. -/
theorem ge_js {sp : Addr} {nj : Nat} (hsl : 8 * geWx nj ≤ sp.toNat) :
    slots (sp - 16 - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ⊢ slots (sp - 16 - 1568) 196 := by
  have h := slots_split (a := sp - 16 - BitVec.ofNat 64 (8 * tsWx nj)) (b := sp - 16 - 1568)
    (tsWx nj - 196) 196 (by unfold geWx tnWx at hsl; unfold tsWx at hsl ⊢; bv_omega)
  rw [Nat.sub_add_cancel (by unfold tsWx; omega)] at h
  iintro H
  ihave ⟨-, H⟩ := h.1 $$ H
  iexact H

omit G in
theorem ge_dir {b : Addr} {dq : DFrac} {k : List Byte} (hb : b ≠ 0) (h0k : 0 ∉ k) :
    DirS (115#8 :: geErrPost) [b] [⟨b, dq, rwPerm, k⟩] k.length := by
  have hp : parseDir (115#8 :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
  exact ⟨hb, fun _ => h0k⟩

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds to_string_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407c2f`: back from `to_string` with the key's string `c`; name the receiver's type and throw. -/
theorem ge_err2 {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs}
    {a c ra : BitVec 64} {cs : List Byte}
    (hcfg : Cfg f) (hsl : 8 * geWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407c2f#64) (h4 : (f .GPR)[4]! = sp - 8) (h3 : (f .GPR)[3]! = a)
    (h0 : (f .GPR)[0]! = c) (hv : a = 0xfffa000000000002#64 ∨ a = 0xfffa000000000003#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407ac0#64 geCode -∗ □ objAt c (.str cs) -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) -∗
      bytesAt (sp - 16) rwPerm (qword ra) -∗ rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hs A B HW
  ihave #Ht := rtCtx_text $$ HC
  ihave #Htn := type_name_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave A := ge_js hsl $$ A
  generalize hF : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  have hs8' : F1[4]! - 8#64 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407c3a#64 := ⟨_, rfl⟩
  rw [← bytesOf_qword ra]
  xstep Hc
  xstep Hc
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals pl_noniris (try (rw [hs8]))
  all_goals pl_noniris (try (rw [hs8']))
  all_goals pl_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h1c : (f .GPR)[1]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
  iapply (tyn_nullish (pm := rwPerm) (dq := .own 1) hcfg hrip rfl h4c rfl (by rw [h7c]; exact hv)) $$ Htn B
  iintro %f %⟨hc2, hr2, h42, h02, hk2⟩ B
  rw [h7c] at h02
  have h12 : (f .GPR)[1]! = c := by rw [hk2 1 (by decide) (by decide) (by decide), h1c]
  clear hrip hcfg hgpr hzf hsf hpf hcf hof hzmm h7c h1c h4c hk2
  rw [hra2] at hr2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  gfix
  have e4 := hgpr
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h42]
    bv_omega
  rw [← bytesOf_qword ra2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x407c4d#64 := ⟨_, rfl⟩
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with B writes (bytesOf 8 ra3)
  all_goals pl_noniris (try (rw [hs16]))
  all_goals pl_noniris (try (subst hra3; mside))
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = 0x418aa8#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have h6c : (f .GPR)[6]! = tynN a := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have h2c : (f .GPR)[2]! = c + 8#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  ihave #HT := (rtCtx_ro.trans (tynN_ro a)) $$ HC
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT2⟩ := (show tyName pm (tynN a) ⊢ iprop(∃ s : List Byte, ⌜tynN a ≠ 0 ∧ (37 : Byte) ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜(0 : Byte) ∉ s⌝ ∗ bytesQ (tynN a) .discard pm (s ++ [0])) from .rfl) $$ HT
  ihave %hp := objAt_pure $$ Hs
  ihave %hcs := objAt_str_len $$ Hs
  ihave ⟨%dq, HW, -, -, HB, -⟩ := rtWorld_borrow_str $$ HW Hs
  obtain ⟨k, t, h0k, hkl, hk⟩ := cstr_prefix cs
  rw [hk]
  ihave HB := ge_prefix _ _ $$ HB
  have hne : c + 8#64 ≠ 0 := by bv_omega
  ihave #Hm := geErr_msg $$ HC
  unfold rtWorldL
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have hfmt := gpErr_fmt (dq := .discard) _ _ [] s [⟨c + 8#64, dq, rwPerm, k⟩] k.length ha hpm h0s
    (ge_dir hne h0k)
  have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := geErrF) (O := [])
    (ss := [⟨tynN a, .discard, pm, s⟩, ⟨c + 8#64, dq, rwPerm, k⟩])
    (args := [(f .GPR)[6]!, (f .GPR)[2]!]) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; unfold geWx tnWx tsWx at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    (fun R hR => gpErr_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    ⟨_, by rw [h6c, h2c]; exact hfmt, by
      unfold maxStrLen at hcs; simp only [geErrPre, geErrMid, geErrPost, sb]; simp; omega⟩
  rw [h4c, h7c] at M
  iapply M $$ HC A Hos HSt Hm [] [HT2 HB] Hb Hd HΦ B
  · simp only [argsAt]; iempintro
  · simp only [strsAt]
    isplitl [HT2]; · iexact HT2
    isplitl [HB]; · iexact HB
    iempintro

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407c27`: `null[i]` or `undefined[i]`: a `TypeError` naming the key. Never returns. -/
theorem ge_err {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs} {a i : BitVec 64}
    (hcfg : Cfg f) (hsl : 8 * geWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407c27#64) (h4 : (f .GPR)[4]! = sp - 8) (h3 : (f .GPR)[3]! = a)
    (h6 : (f .GPR)[6]! = i) (hv : a = 0xfffa000000000002#64 ∨ a = 0xfffa000000000003#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407ac0#64 geCode -∗ □ valOk i -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hi Hs HW HJ
  ihave ⟨A, B⟩ := (ge_split hsl).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  have htn : tnWx nj = 6 + tsWx nj := by unfold tnWx; omega
  rw [htn]
  ihave ⟨-, A⟩ := (slots_split (a := sp - 16 - BitVec.ofNat 64 (8 * (6 + tsWx nj)))
    (b := sp - 16 - BitVec.ofNat 64 (8 * tsWx nj)) 6 (tsWx nj)
    (by unfold geWx tnWx at hsl; unfold tsWx at hsl ⊢; bv_omega)).1 $$ A
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  have hs8' : F0[4]! - 8#64 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407c2f#64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals pl_noniris (try (rw [hs8]))
  all_goals pl_noniris (try (rw [hs8']))
  all_goals pl_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
  have h3c : (f .GPR)[3]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have M := to_string_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega)
    (by rw [h4c]; unfold geWx tnWx at hsl; bv_omega)
  rw [h4c, h7c] at M
  iapply M $$ HC HΦ Hi A HW HJ B
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ ⟨%cs, #Hs, A, HW, -⟩ B
  subst hra1
  have h31 : (f1 .GPR)[3]! = a := (hk1 3 (by decide)).trans h3c
  have h41' : (f1 .GPR)[4]! = sp - 8 := by rw [h41]; bv_omega
  iapply (ge_err2 (cs := cs) hcfg1 hsl hal hrip1 h41' h31 rfl hv) $$ HC HΦ Hc Hs A B HW

end heap
end SafeJIT.X86.Sep
