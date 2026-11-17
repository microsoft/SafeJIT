import SafeJITX86.Sep.ToStrSn
import SafeJITX86.Sep.Intf.Snprintf
import SafeJITX86.Sep.Intf.Memcpy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path (`number_to_cstr`, inlined): the endings, which print the digits
into the buffer and join the common tail. Only the buffer's bounds matter (the result is some
string), so the contents written are forgotten. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Access to the `n` bytes at offset `i` of a byte range. -/
theorem tsn_sub {a : Addr} (L : List Byte) (i n : Nat) (h : i + n ≤ L.length) :
    bytesAt a rwPerm L ⊢ bytesAt (a + BitVec.ofNat 64 i) rwPerm ((L.drop i).take n) ∗
      (∀ L', ⌜L'.length = n⌝ -∗ bytesAt (a + BitVec.ofNat 64 i) rwPerm L' -∗
        bytesAt a rwPerm (L.take i ++ L' ++ L.drop (i + n))) := by
  have e : L = L.take i ++ ((L.drop i).take n ++ L.drop (i + n)) := by
    conv => lhs; rw [← List.take_append_drop i L, ← List.take_append_drop n (L.drop i)]
    rw [List.drop_drop]
  have hti : (L.take i).length = i := by simp; omega
  have htn : ((L.drop i).take n).length = n := by simp; omega
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append (L.take i) _ a).1 $$ [H]
  · rw [← e]; iexact H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hti, htn]
  iframe H2
  iintro %L' %hl H2
  iapply (bytesQ_append _ _ _).2
  isplitl [H1 H2]
  · iapply (bytesQ_append _ _ _).2
    iframe H1
    rw [hti]; iexact H2
  iapply bytesQ_mv _ $$ H3
  simp only [List.length_append, hti, hl]; bv_omega

/-- `tsn_sub` for reading: the bytes, and the whole back. -/
theorem tsn_subr {a : Addr} (L : List Byte) (i n : Nat) (h : i + n ≤ L.length) :
    bytesAt a rwPerm L ⊢ bytesAt (a + BitVec.ofNat 64 i) rwPerm ((L.drop i).take n) ∗
      (bytesAt (a + BitVec.ofNat 64 i) rwPerm ((L.drop i).take n) -∗ bytesAt a rwPerm L) := by
  iintro H
  ihave ⟨H, Hk⟩ := tsn_sub L i n h $$ H
  iframe H
  iintro H
  ihave H := Hk $$ %_ %(by simp; omega) H
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  iexact H

/-- `memcpy` of `n` bytes from offset `s` of the locals `L` to offset `d` of the buffer `B`,
forgetting what is copied. -/
theorem tn_cpy [SafeJIT.Holds memcpy_spec.Stmt] {E : CoPset} {Φ : Byte → IP} {sp ra1 : Addr} {f : Regs}
    {L B : List Byte} (s d n : Nat) (hs : s + n ≤ L.length) (hd : d + n ≤ B.length) (hcfg : Cfg f)
    (hrip : f .RIP = &memcpy#64) (h4 : (f .GPR)[4]! = sp - 224)
    (h6 : (f .GPR)[6]! = sp - 216 + BitVec.ofNat 64 s) (h7 : (f .GPR)[7]! = sp - 120 + BitVec.ofNat 64 d)
    (h2 : (f .GPR)[2]!.toNat = n) :
    ⊢ textCode -∗ bytesAt (sp - 216) rwPerm L -∗ bytesAt (sp - 120) rwPerm B -∗
      bytesAt (sp - 224) rwPerm (qword ra1) -∗
      (∀ f' B', ⌜Cfg f' ∧ f' .RIP = ra1 ∧ (∃ r1 r8 : BitVec 64, f' .GPR =
          (((((f .GPR).set! 0 (f .GPR)[7]!).set! 8 r8).set! 1 r1).set! 4 ((f .GPR)[4]! + 8))) ∧
          B'.length = B.length⌝ -∗
        bytesAt (sp - 216) rwPerm L -∗ bytesAt (sp - 120) rwPerm B' -∗
        bytesAt (sp - 224) rwPerm (qword ra1) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HL HB Hr Hk
  ihave ⟨HS, HkL⟩ := tsn_subr L s n hs $$ HL
  ihave ⟨HD, HkB⟩ := tsn_sub B d n hd $$ HB
  have S := memcpy_spec (E := E) (Φ := Φ) (bs := (L.drop s).take n) (ds := (B.drop d).take n) (ra := ra1)
    (dq := .own 1) (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg hrip
    (by rw [h2]; simp; omega) (by simp; omega) rfl ⟨rfl, rfl⟩ rfl
  iapply S $$ Ht [HS] [HD] [Hr]
  · iapply bytesQ_mv h6.symm $$ HS
  · iapply bytesQ_mv h7.symm $$ HD
  · iapply bytesQ_mv h4.symm $$ Hr
  iintro %f' %⟨hcfg', hrip', hg'⟩ HS HD Hr
  ihave HS := bytesQ_mv h6 $$ HS
  ihave HD := bytesQ_mv h7 $$ HD
  ihave Hr := bytesQ_mv h4 $$ Hr
  ihave HL := HkL $$ HS
  ihave HB := HkB $$ %_ %(by simp; omega) HD
  iapply Hk $$ %f' %_ %⟨hcfg', hrip', hg', by simp; omega⟩ HL HB Hr

theorem tsn_fmt_ecd (a : List (BitVec 64)) (h : 2 ≤ a.length) :
    ∃ mr, FmtS [101, 37, 99, 37, 100] a [] mr ∧ mr ≤ 28 := by
  have hd := FmtS.dir [100] (a.drop 1) [] [] 26 0 ?_ (FmtS.nil _)
  · have hc := FmtS.dir [99, 37, 100] a [] [] 1 26 ?_ ?_
    · exact ⟨_, FmtS.lit 101 _ _ _ _ (by decide) hc, by decide⟩
    · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
        Dir.nargs, intMax]; omega
    · simpa [parseDir, pw, pflags, pnum, pprec, plen, Dir.nargs, Dir.hasArg, Dir.isInt] using hd
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax]; omega

theorem tn_vaF_ecd {R : List (BitVec 64)} {c d : BitVec 64} (hc : R.getD 2 0 = c) (hd : R.getD 3 0 = d) :
    VaF R [] [101, 37, 99, 37, 100] ⟨16, 48, 0⟩ [c, d] := by
  refine VaF.lit _ _ _ _ (by decide) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using hc
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    refine VaF.dir _ _ ⟨32, 48, 0⟩ _ ?_ ?_ (by decide) ?_
    · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
      simpa using hd
    · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
      exact VaF.nil _ _

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The number path's resources at RSP = `sp - 216`: as `tsB`, with the locals (`L`: spill
words, the digits at offset 16 and `tmp` at 48) and the buffer `B` opened. -/
abbrev nmS (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (L B : List Byte) : IP :=
  iprop(slots (sp - 1808) 198 ∗ slots (sp - 224) 1 ∗ bytesAt (sp - 216) rwPerm L ∗
    bytesAt (sp - 120) rwPerm B ∗ slots (sp - 56) 1 ∗ rtWorld ∗ joinSt nj ∗
    tsFr E Φ sp ra dq' pm' Gr nj)

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x4068b1`: `*o = 0` at offset `j` of the buffer, then the tail. -/
theorem tn_end {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (j : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x4068b1#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h2 : (f .GPR)[2]! = sp - 120 + BitVec.ofNat 64 j) (hj : j < 64)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  xstep Hc with Hb writes (tsPut B j 1 0#8)
  all_goals try tsbside j [h2, hB]
  xstep Hc
  ihave Hl := bytes_slots 12 _ L (by omega) $$ Hl
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h5]) (by simp only [tsPut_len, hB]; omega)
    ⟨j, hj, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega), Nat.sub_self]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

variable [SafeJIT.Holds sprintf_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x406887`: `o += sprintf(o, "e%c%d", sign, abs(n - 1))` at offset `o` of the buffer, then
`*o = 0`. -/
theorem tn_887 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (o : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406887#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 o) (ho : o ≤ 35)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  ihave #HF := roImg_fmt $$ Hro
  ihave #HSr := (show roImg pm ⊢ sprRo pm from by
    unfold sprRo; exact roImg_bytes (by decide +kernel)) $$ Hro
  ihave #Hfs := (show roImg pm ⊢ bytesQ 0x412426#64 .discard pm ([101, 37, 99, 37, 100] ++ [0]) from
    roImg_bytes (by decide +kernel)) $$ Hro
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  iterate 10 xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have e7 : (f .GPR)[7]! = sp - 120 + BitVec.ofNat 64 o := by tsrfact [h12]
  have e12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 o := by tsrfact [h12]
  have e6 : (f .GPR)[6]! = 0x412426#64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4068ab#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f4 : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have f5 : (f .GPR)[5]! = sp - 120 := by tsrfact [e5]
  have f7 : (f .GPR)[7]! = sp - 120 + BitVec.ofNat 64 o := by tsrfact [e7]
  have f12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 o := by tsrfact [e12]
  have f6 : (f .GPR)[6]! = 0x412426#64 := by tsrfact [e6]
  clear hgpr
  have hW := tsWx_ge nj
  ihave ⟨Hd, HkB⟩ := tsn_sub B o 29 (by omega) $$ Hb
  ihave ⟨Hs6, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 1760) 6 192 (by bv_omega)).1 $$ Hs
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩
  have S := sprintf_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (m := 28)
    (dqf := .discard) (pf := pm) (fs := [101, 37, 99, 37, 100]) (dqo := .discard) (po := pm) (O := [])
    (args := [(f .GPR)[2]!, (f .GPR)[1]!]) (ss := []) (pm := pm) (ws0 := (B.drop o).take 29)
    hcfg hrip rfl (by rw [f4]; bv_omega) hpm hpm (by decide) (by decide) hpm
    (fun R hR => tn_vaF_ecd (hR.2.1 2 (le_refl _) (by decide)) (hR.2.1 3 (by decide) (by decide)))
    (tsn_fmt_ecd _ (by simp)) (by decide) (by rw [f4]; bv_omega) (by simp; omega)
  rw [f4, f7, f6, show sp - 224 - 1536 = sp - 1760 by bv_omega] at S
  iapply S $$ Ht HF HSr Hs Hos Hd Hfs [] [] Hbn Hdg Hr
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; iempintro
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %ws, %⟨hsf, hol, -, hso, hret⟩, Hs, Hos, Hd, -, -, -,
    Hbn, Hdg⟩ Hr
  obtain ⟨hwl, -, -⟩ := hso
  ihave Hb := HkB $$ %ws %hwl Hd
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 6 192 (by bv_omega) $$ Hs6 Hs
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os'; iframe; iapply ts_std_same hsf $$ HS
  have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = sp - 120 := (hk2 5 (by decide)).trans f5
  have g12 : (f2 .GPR)[12]! = sp - 120 + BitVec.ofNat 64 o := (hk2 12 (by decide)).trans f12
  clear S hk2 h42
  generalize hGf : f2 .GPR = G2 at *
  rw [hra1] at hrip2
  xstep Hc
  xstep Hc
  have hx : BitVec.signExtend 64 (BitVec.setWidth 32 (pfRet out.length)) = BitVec.ofNat 64 out.length := by
    have := (by decide : ∀ n, n < 29 →
      BitVec.signExtend 64 (BitVec.setWidth 32 (pfRet n)) = BitVec.ofNat 64 n)
    exact this _ (by omega)
  have h2 : (f2 .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (o + out.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32]
    rw [hGf, hret, hx, g12, BitVec.ofNat_add]; bv_omega
  iapply tn_end (B := B.take o ++ ws ++ B.drop (o + 29)) (o + out.length) hpr' hsl hcfg hrip (by tsrfact [g4]) (by tsrfact [g5]) h2 (by omega) hL
    (by simp; omega) $$ HC HΦ
  unfold nmS; iframe

set_option maxHeartbeats 8000000 in
/-- `0x406870`: the exponent form `d[.ddd]e±x` at offset `σ` of the buffer, `K` digits. -/
theorem tn_870 [SafeJIT.Holds memcpy_spec.Stmt] {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac}
    {pm' pm : Perm} {nj : Nat} {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406870#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (hσ : σ ≤ 1) (hK1 : 1 ≤ K) (hK : K ≤ 32) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  xstep Hc with Hl (v := leBytes 1 fun j => L.getD (16 + j) 0)
  all_goals try tsbside 16 [h4, hL]
  xstep Hc with Hb writes (tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0))
  all_goals try tsbside σ [h12, hB]
  have c15 : gpr32 f 15 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h15]; bv_omega
  xstep Hc
  xstep Hc
  rw [c15] at hrip
  have hc := (by decide : ∀ K, K < 33 → ((BitVec.ofBool (BitVec.ofNat 32 K - 1#32 == 0) = 0#1 ∧
    BitVec.ofBool (BitVec.ofNat 32 K - 1#32).msb = BitVec.ofBool ((BitVec.ofNat 32 K).ssubOverflow 1#32)) ↔
      1 < K)) K (by omega)
  by_cases hK2 : 1 < K
  · rw [if_pos (hc.2 hK2)] at hrip
    have hB1 : (tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0)).length = 64 := by
      simp only [tsPut_len, hB]; omega
    generalize tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0) = B1 at *
    have g12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
    xstep Hc with Hb writes (tsPut B1 (σ + 1) 1 0x2e#8)
    all_goals try tsbside (σ + 1) [g12, hB1]
    xstep Hc
    xstep Hc
    have d2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 K - 1#32) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h15]; bv_omega
    iterate 3 xstep Hc
    have e2 : (f .GPR)[2]!.toNat = K - 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32]
      rw [d2]
      exact (by decide : ∀ K, K < 33 → 2 ≤ K → (BitVec.signExtend 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 (BitVec.ofNat 32 K - 1#32)))).toNat = K - 1) K (by omega) (by omega)
    have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
    have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
    have e6 : (f .GPR)[6]! = sp - 216 + BitVec.ofNat 64 17 := by tsrfact [h4]
    have e7 : (f .GPR)[7]! = sp - 120 + BitVec.ofNat 64 (σ + 2) := by tsrfact [h12]
    have e15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by tsrfact [h15]
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
    rw [ptsN_eq_bytes 8 (sp - 224) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406b4b#64 := ⟨_, rfl⟩
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals try (rw [e4])
    all_goals try (rw [show G0[4]! - 8 = sp - 224 by rw [h4]; bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    iapply tn_cpy (B := tsPut B1 (σ + 1) 1 0x2e#8) 17 (σ + 2) (K - 1) (by omega)
      (by simp only [tsPut_len, hB1]; omega) hcfg hrip (by tsrfact [e4]) (by tsrfact [e6]) (by tsrfact [e7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e2) $$ Ht Hl Hb Hr
    iintro %f2 %B2 %⟨hcfg2, hrip2, ⟨r1, r8, hg2⟩, hl2⟩ Hl Hb Hr
    ihave Hr := ts_slot1 $$ Hr
    rw [hra1] at hrip2
    have k4 : (f2 .GPR)[4]! = sp - 216 := by
      rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e4]; bv_omega
    have k5 : (f2 .GPR)[5]! = sp - 120 := by
      rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e5]
    have k0 : (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + 2) := by
      rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e7]
    have k15 : (f2 .GPR)[15]! = BitVec.ofNat 64 K := by
      rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e15]
    clear hg2 hgpr
    generalize hG2 : f2 .GPR = G2 at *
    xstep Hc
    xstep Hc
    iapply tn_887 (B := B2) (σ + 1 + K) hpr' hsl hal hcfg hrip (by tsrfact [k4]) (by tsrfact [k5])
      ?_ (by omega) hL (by rw [hl2]; simp only [tsPut_len, hB1]; omega) $$ HC HΦ
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k0, k15]; bv_omega
    unfold nmS; iframe
  rw [if_neg (mt hc.1 hK2)] at hrip
  xstep Hc
  iapply tn_887 (ra := ra) (dq' := dq') (Gr := Gr) (B := tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0))
    (σ + 1) hpr' hsl hal hcfg hrip
    (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h12]) (by omega) hL (by simp only [tsPut_len, hB]; omega) $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
