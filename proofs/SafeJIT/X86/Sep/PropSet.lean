import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.PropSetSlow
import SafeJIT.X86.Sep.PropSetErr

set_option linter.unusedSectionVars false
/-! `rt_set_prop` (at `0x408180`) satisfies `rt_set_prop_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Open `rt_set_prop`'s six save slots at the top of its frame. -/
theorem sp_open {S : Addr} (hsl : 1640 ≤ S.toNat) :
    slots (S - 1632) 204 ⊢ slots (S - 1632) 198 ∗
      (∃ w : BitVec 64, ptsN (S - 48) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (S - 40) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (S - 32) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (S - 24) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (S - 16) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (S - 8) (.own 1) rwPerm 8 w) := by
  iintro Hs
  ihave ⟨Hs, H⟩ := (slots_split (b := S - 48) 198 6 (by bv_omega)).1 $$ Hs
  ihave ⟨H1, H⟩ := slots_succ.1 $$ H
  ihave ⟨H2, H⟩ := slots_succ.1 $$ H
  ihave ⟨H3, H⟩ := slots_succ.1 $$ H
  ihave ⟨H4, H⟩ := slots_succ.1 $$ H
  ihave ⟨H5, H⟩ := slots_succ.1 $$ H
  ihave ⟨H6, -⟩ := slots_succ.1 $$ H
  rw [show S - 48 + 8 = S - 40 by bv_omega, show S - 40 + 8 = S - 32 by bv_omega,
    show S - 32 + 8 = S - 24 by bv_omega, show S - 24 + 8 = S - 16 by bv_omega,
    show S - 16 + 8 = S - 8 by bv_omega]
  iframe

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds js_error_spec.Stmt]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
variable [SafeJIT.Holds libc_exit_spec.Stmt]

theorem sp_world : rtWorld ⊢ ∃ os, spW os ∗ heapInv ∗ (spW os -∗ heapInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HSt, He, HA, HH, HR⟩
  iexists os
  isplitl [Hos HSt He HA]
  · unfold spW; iframe
  iframe HH
  iintro ⟨Hos, HSt, He, HA⟩ HH
  iexists os; iframe

set_option maxHeartbeats 8000000 in
/-- `0x4081e5`: a plain object in RDI and R12; compare its shape with the inline cache in RSI. -/
theorem sp_obj {E : CoPset} {Φ : Byte → IP} {S w ic p sh d : Addr} {n cap : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4081e5#64) (hsl : 1640 ≤ S.toNat)
    (h4 : (f .GPR)[4]! = S - 56) (h6 : (f .GPR)[6]! = ic) (h7 : (f .GPR)[7]! = p)
    (h12 : (f .GPR)[12]! = p) (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗
      □ propName n -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 8 (p + 8#64), bytesOf_qword]
  xstep Hc with Hsh (v := sh)
  all_goals pl_noniris (try (rw [h7]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals pl_noniris (try (simp [qword]))
  rw [← bytesOf_qword sh, ← ptsN_eq_bytes 8 (p + 8#64)]
  have g : ∀ i, i ≠ 15 → (f .GPR)[i]! = F0[i]! := by
    intro i h; simp (disch := omega) only [hgpr, vector_set!_getElem!_ne]
  have h15 : (f .GPR)[15]! = sh := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  unfold icCell
  icases HI with ⟨%sh0, %nx0, %sl0, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  rw [ptsN_eq_bytes 8 ic, bytesOf_qword]
  xstep Hc with Hi0 (v := sh0)
  all_goals pl_noniris (try (rw [g 6 (by decide), h6]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals pl_noniris (try (simp [qword]))
  rw [← bytesOf_qword sh0, ← ptsN_eq_bytes 8 ic]
  xstep Hc
  have g' : ∀ i, i ≠ 15 → (f .GPR)[i]! = F0[i]! := by
    intro i h; rw [hgpr]; exact g i h
  have h15' : (f .GPR)[15]! = sh := by rw [hgpr]; exact h15
  rw [h15] at hrip
  split at hrip
  · rename_i hb
    have he : sh0 = sh := by revert hb; bv_decide
    subst he
    iapply (sp_fast hcfg hrip ((g' 4 (by decide)).trans h4) ((g' 6 (by decide)).trans h6)
      ((g' 7 (by decide)).trans h7) ((g' 14 (by decide)).trans h14) hc) $$
      Hc Hx Hsa Hvs Hok Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HS Hs HW K
  · ihave HI := sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
    iapply (sp_slow hcfg hrip hsl ((g' 4 (by decide)).trans h4) ((g' 6 (by decide)).trans h6)
      ((g' 12 (by decide)).trans h12) ((g' 13 (by decide)).trans h13) ((g' 14 (by decide)).trans h14)
      h15' hc) $$ HC HΦ Hc Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HS Hs HW K

set_option maxHeartbeats 4000000 in
/-- `0x4081dd`, the object in RDI not a plain object (its kind code `c ≠ 4`): return the value. -/
theorem sp_nonobj {E : CoPset} {Φ : Byte → IP} {S ra w p : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {dq : DFrac} {c : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 1640 ≤ S.toNat) (hrip : f .RIP = 0x4081dd#64)
    (h4 : (f .GPR)[4]! = S - 56) (h7 : (f .GPR)[7]! = p) (h14 : (f .GPR)[14]! = w) (hc : c ≠ 4#32) :
    ⊢ codeAt 0x408180#64 spCode -∗ ptsN p dq rwPerm 4 c -∗ spFr S Gr -∗ slots (S - 1632) 198 -∗
      bytesQ S dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr S ra f' ∧ (f' .GPR)[0]! = w⌝ -∗ ptsN p dq rwPerm 4 c -∗ slots (S - 1632) 204 -∗
        bytesQ S dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ht Fr Hs Hra K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 p c]
  xstep Hc with Ht (v := c)
  all_goals pl_noniris (try (rw [h7]))
  all_goals pl_noniris (try pside)
  rw [← ptsN_eq_bytes 4 p c]
  xstep Hc; xstep Hc
  split at hrip
  · iapply (sp_ret (w := w) hpr' hcfg hsl hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14)) $$ Hc Fr Hs Hra
    iintro %f' %hx Hs Hra
    iapply K $$ %f' %hx Ht Hs Hra
  · rename_i hb; exfalso; revert hb hc; bv_decide

set_option hygiene false in
local macro "sp_push " H:ident v:term : tactic => `(tactic| (
  obtain ⟨b, hb⟩ : ∃ w : BitVec 64, w = $v := ⟨_, rfl⟩
  xstep Hc with $H:ident writes (bytesOf 8 b)
  all_goals pl_noniris (try (rw [hs]))
  all_goals pl_noniris (try (rw [hs']))
  all_goals pl_noniris (try (subst hb; mside))
  rw [bytesOf_qword b]
  subst hb))

set_option hygiene false in
local macro "sp_simp" : tactic => `(tactic|
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds rt_set_prop_spec := by
  replace hrip : f .RIP = 0x408180#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = S at *
  iintro #HC #Hv #Hx #Hpn HI Hs HW HS #HΦ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := sp_code $$ Ht
  ihave ⟨Hs, ⟨%w3, H3⟩, ⟨%w5, H5⟩, ⟨%w12, H12⟩, ⟨%w13, H13⟩, ⟨%w14, H14⟩, ⟨%w15, H15⟩⟩ :=
    sp_open hsl $$ Hs
  rw [ptsN_eq_bytes 8 (S - 8) w15, ptsN_eq_bytes 8 (S - 16) w14, ptsN_eq_bytes 8 (S - 24) w13,
    ptsN_eq_bytes 8 (S - 32) w12, ptsN_eq_bytes 8 (S - 40) w5, ptsN_eq_bytes 8 (S - 48) w3]
  have hs : Gr[4]! - 8 = S - 8 := by rw [hsp]
  have hs' : Gr[4]! - 8#64 = S - 8 := by rw [hsp]; rfl
  sp_push H15 Gr[15]!
  clear hs hs'
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  have e2 := hgpr
  generalize hF2 : f .GPR = F2 at *
  have hs : F2[4]! - 8 = S - 16 := by rw [e2, e1]; sp_simp; bv_omega
  have hs' : F2[4]! - 8#64 = S - 16 := hs
  have hv : F2[14]! = Gr[14]! := by rw [e2, e1]; sp_simp
  sp_push H14 F2[14]!
  rw [hv]; clear hs hs' hv
  have e3 := hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc
  have e4 := hgpr
  generalize hF4 : f .GPR = F4 at *
  xstep Hc
  have e5 := hgpr
  generalize hF5 : f .GPR = F5 at *
  have hs : F5[4]! - 8 = S - 24 := by rw [e5, e4, e3, e2, e1]; sp_simp; bv_omega
  have hs' : F5[4]! - 8#64 = S - 24 := hs
  have hv : F5[13]! = Gr[13]! := by rw [e5, e4, e3, e2, e1]; sp_simp
  sp_push H13 F5[13]!
  rw [hv]; clear hs hs' hv
  have e6 := hgpr
  generalize hF6 : f .GPR = F6 at *
  xstep Hc
  have e7 := hgpr
  generalize hF7 : f .GPR = F7 at *
  have hs : F7[4]! - 8 = S - 32 := by rw [e7, e6, e5, e4, e3, e2, e1]; sp_simp; bv_omega
  have hs' : F7[4]! - 8#64 = S - 32 := hs
  have hv : F7[12]! = Gr[12]! := by rw [e7, e6, e5, e4, e3, e2, e1]; sp_simp
  sp_push H12 F7[12]!
  rw [hv]; clear hs hs' hv
  have e8 := hgpr
  generalize hF8 : f .GPR = F8 at *
  have hs : F8[4]! - 8 = S - 40 := by rw [e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp; bv_omega
  have hs' : F8[4]! - 8#64 = S - 40 := hs
  have hv : F8[5]! = Gr[5]! := by rw [e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp
  sp_push H5 F8[5]!
  rw [hv]; clear hs hs' hv
  have e9 := hgpr
  generalize hF9 : f .GPR = F9 at *
  have hs : F9[4]! - 8 = S - 48 := by rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp; bv_omega
  have hs' : F9[4]! - 8#64 = S - 48 := hs
  have hv : F9[3]! = Gr[3]! := by rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp
  sp_push H3 F9[3]!
  rw [hv]; clear hs hs' hv
  have e10 := hgpr
  generalize hF10 : f .GPR = F10 at *
  xstep Hc
  have e11 := hgpr
  generalize hF11 : f .GPR = F11 at *
  have h4 : F11[4]! = S - 56 := by
    rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp; bv_omega
  have h0 : F11[0]! = Gr[7]! >>> 48 := by
    rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp; first | rfl | bv_decide
  have h13 : F11[13]! = Gr[6]! := by rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp
  have h14 : F11[14]! = Gr[2]! := by rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; sp_simp
  have hk : ∀ j, j ≠ 0 → j ≠ 4 → j ≠ 13 → j ≠ 14 → F11[j]! = Gr[j]! := by
    intro j a b c d; rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9 hF10
  ihave Fr : spFr S Gr $$ [H3 H5 H12 H13 H14 H15]
  · isplitl [H3]; · iexact H3
    isplitl [H5]; · iexact H5
    isplitl [H12]; · iexact H12
    isplitl [H13]; · iexact H13
    isplitl [H14]; · iexact H14
    iexact H15
  clear hsp
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i ho
    simp only [Functions.RAX] at ho
    have hob : Gr[7]! >>> 48 = 0xFFFC#64 := by
      rw [← h0]; revert ho; generalize F11[0]! = v; bv_decide
    ihave Hv' := (show valOk Gr[7]! ⊢ iprop(⌜IsNum Gr[7]!⌝ ∨ ⌜IsSpecial Gr[7]!⌝ ∨
      ∃ k, ⌜Gr[7]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[7]! &&& ptrMask) k) from .rfl) $$ Hv
    icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
    · exfalso; unfold IsNum at hn; revert hob hn; generalize Gr[7]! = v; bv_decide
    · exfalso; obtain ⟨hs, -⟩ := hs; revert hob hs; generalize Gr[7]! = v; bv_decide
    ihave ⟨-, #Hty, -⟩ := (show objAt (Gr[7]! &&& ptrMask) k ⊢ iprop(⌜_⌝ ∗ tyIs _ k ∗
      objRo _ k) from .rfl) $$ Ho
    xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → i ≠ 7 → (f .GPR)[i]! = F11[i]! := by
      intro i h0 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7 : (f .GPR)[7]! = Gr[7]! &&& ptrMask := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hk 7 (by decide) (by decide) (by decide) (by decide)]
      first | rfl | (unfold ptrMask; bv_decide)
    clear hgpr
    generalize hpp : Gr[7]! &&& ptrMask = p at *
    generalize hF : f .GPR = F0 at *
    have h4' : F0[4]! = S - 56 := (g 4 (by decide) (by decide)).trans h4
    have h14' : F0[14]! = Gr[2]! := (g 14 (by decide) (by decide)).trans h14
    have h6 : F0[6]! = Gr[6]! :=
      (g 6 (by decide) (by decide)).trans (hk 6 (by decide) (by decide) (by decide) (by decide))
    have h13' : F0[13]! = Gr[6]! := (g 13 (by decide) (by decide)).trans h13
    cases k
    case obj =>
      ihave ⟨%os, HWo, HH, Hwc⟩ := sp_world $$ HW
      ihave ⟨HH, Htt⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave Hb := (show objBody p Kind.obj ⊢ objBodyO p from .rfl) $$ Hb
      unfold objBodyO objRaw
      icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
      rw [ptsN_eq_bytes 4 p]
      xstep Hc with Htt (v := (4 : BitVec 32))
      all_goals pl_noniris (try (rw [h7]))
      all_goals pl_noniris (try pside)
      rw [← ptsN_eq_bytes 4 p]
      xstep Hc; xstep Hc
      split at hrip
      · rename_i hb; exfalso; revert hb; decide
      have g2 : ∀ i, i ≠ 12 → (f .GPR)[i]! = F0[i]! := by
        intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      have h12 : (f .GPR)[12]! = p := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h7
      iapply (sp_obj (w := Gr[2]!) (ic := Gr[6]!) (p := p) (os := os) hcfg hrip hsl
        ((g2 4 (by decide)).trans h4') ((g2 6 (by decide)).trans h6) ((g2 7 (by decide)).trans h7)
        h12 ((g2 13 (by decide)).trans h13') ((g2 14 (by decide)).trans h14') hc) $$
        HC HΦ Hc Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HS Hs HWo
      iintro %f' %⟨hcfg', hrip', h4'', h14''⟩ Ho HI HS Hs HWo
      ihave Ho := (show objBodyO p ⊢ objBody p Kind.obj from .rfl) $$ Ho
      ihave HH := Hcl $$ Ho
      ihave HH := heap_return $$ HH Hty [Htt]
      · simp only [objMem]; iexact Htt
      ihave HW := Hwc $$ HWo HH
      iapply (sp_ret (w := Gr[2]!) hpr' hcfg' hsl hrip' h4'' h14'') $$ Hc Fr Hs Hra
      iintro %f'' %⟨hx, h0'⟩ Hs Hra
      iapply K $$ %f'' %hx [HI Hs HW HS] Hra
      dsimp only; iframe
      ipureintro; exact h0'
    all_goals
      ihave ⟨%dq, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
      iapply (sp_nonobj (w := Gr[2]!) hpr' hcfg hsl hrip (by rw [hF]; exact h4') (by rw [hF]; exact h7)
        (by rw [hF]; exact h14') (by first | decide | simp [Kind.code])) $$ Hc Htt Fr Hs Hra
      iintro %f' %⟨hx, h0'⟩ Htt Hs Hra
      ihave HW := Hret $$ Htt
      iapply K $$ %f' %hx [HI Hs HW HS] Hra
      dsimp only; iframe
      ipureintro; exact h0'
  · rename_i ho
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F11[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h4' : (f .GPR)[4]! = S - 56 := (g 4 (by decide)).trans h4
    have h14' : (f .GPR)[14]! = Gr[2]! := (g 14 (by decide)).trans h14
    have h7 : (f .GPR)[7]! = Gr[7]! := (g 7 (by decide)).trans (hk 7 (by decide) (by decide) (by decide) (by decide))
    have h6 : (f .GPR)[6]! = Gr[6]! := (g 6 (by decide)).trans (hk 6 (by decide) (by decide) (by decide) (by decide))
    split at hrip
    · rename_i hb
      have hv : (f .GPR)[7]! = 0xfffa000000000002#64 ∨ (f .GPR)[7]! = 0xfffa000000000003#64 := by
        rw [h7, ← hk 7 (by decide) (by decide) (by decide) (by decide)]
        revert hb; generalize F11[7]! = v; bv_decide
      unfold icCell
      icases HI with ⟨%w0, %w1, %w3, -, -, Hi2, -, -⟩
      rw [← h6]
      iapply (sp_err hcfg hrip h4' hal hsl hv) $$ HC Hpn Hi2 Hs HW HΦ
    · iapply (sp_ret hpr' hcfg hsl hrip h4' h14') $$ Hc Fr Hs Hra
      iintro %f' %⟨hx, h0'⟩ Hs Hra
      iapply K $$ %f' %hx [HI Hs HW HS] Hra
      dsimp only; iframe
      ipureintro; exact h0'

end heap
end SafeJIT.X86.Sep
