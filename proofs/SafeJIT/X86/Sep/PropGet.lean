import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.PropGetSlow

set_option linter.unusedSectionVars false
/-! `rt_get_prop` (`0x4080a0`): `v.name` through an inline cache. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The object case of `rt_get_prop` (`0x4080f4`, the object in RDI): the inline cache hit, or
the slow path. -/
theorem gp_obj {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} {ic p sh d : Addr} {n cap : Nat} {ns : List Nat}
    {vs : List (BitVec 64)} {rest : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4080f4#64) (h4 : (f .GPR)[4]! = sp)
    (h6 : (f .GPR)[6]! = ic) (h7 : (f .GPR)[7]! = p)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hvs : vs.length = ns.length)
    (hns : ns.length ≤ 8192) :
    ⊢ codeAt 0x4080a0#64 gpCode -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ valOk (f' .GPR)[0]! -∗ icCell ic n -∗
        ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
        ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hsa #Hvs Hsh Hdp Hm Hi Hra K
  icases (show icCell ic n ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
    ptsN ic (.own 1) rwPerm 8 sh ∗ ptsN (ic + 8#64) (.own 1) rwPerm 8 nx ∗
    ptsN (ic + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ ptsN (ic + 20#64) (.own 1) rwPerm 4 sl ∗
    icOk n sh nx sl) from .rfl) $$ Hi with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  generalize hG : f .GPR = G0 at *
  subst h4 h6 h7
  rw [ptsN_eq_bytes 8 (G0[7]! + 8#64) sh]
  xstep Hc with Hsh (v := sh)
  gside
  have e1 := hgpr
  rw [ptsN_eq_bytes 8 G0[6]! w0]
  xstep Hc with Hi0 (v := w0)
  gside
  xstep Hc
  split at hrip
  · rename_i hb
    have hw : w0 = sh := by revert hb; bv_decide
    subst w0
    rw [ptsN_eq_bytes 8 (G0[6]! + 8#64) w1]
    xstep Hc with Hi1 (v := w1)
    gside
    xstep Hc
    split at hrip
    · rename_i hb2
      have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro i hi; simp [calleeSaved] at hi
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
        exact hk i (by simp [calleeSaved]; omega)
      have h4' : (f .GPR)[4]! = G0[4]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      have h6' : (f .GPR)[6]! = G0[6]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      have h7' : (f .GPR)[7]! = G0[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      have h8' : (f .GPR)[8]! = sh := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [← ptsN_eq_bytes 8 G0[6]! sh, ← ptsN_eq_bytes 8 (G0[6]! + 8#64) w1, ← ptsN_eq_bytes 8 (G0[7]! + 8#64) sh]
      iapply (gp_slow hpr' hcfg hrip h4' h6' h7' h8' hk' hvs hns) $$ Hc Hsa Hvs Hok Hdp Hm Hi0 Hi1 Hi2 Hi3 Hra
      iintro %f' %hx Hv Hi Hdp Hm Hra
      iapply K $$ %f' %hx Hv Hi Hsh Hdp Hm Hra
    · rename_i hb2
      have hw1 : w1 = 0 := by revert hb2; bv_decide
      subst w1
      ihave %hs0 := gp_shapeAt_ne0 $$ Hsa
      ihave ⟨%ns', Hsa', Hc'⟩ := (show icOk n sh 0 w3 ⊢ iprop(∃ ns', shapeAt sh ns' ∗
          (⌜(0 : Addr) = 0 ∧ w3.toNat < ns'.length⌝ ∨ ⌜(0 : Addr) ≠ 0 ∧ w3.toNat = ns'.length ∧
            ns'.length < 4⌝ ∗ shapeAt 0 (n :: ns'))) by
          unfold icOk; iintro (%h | H)
          · exact absurd h hs0
          · iexact H) $$ Hok
      ihave %he := shapeAt_agree $$ Hsa Hsa'
      subst he
      icases Hc' with (%⟨-, hsl⟩ | ⟨%⟨h, -⟩, -⟩)
      rotate_left
      · exact absurd rfl h
      have hmv : w3.toNat < vs.length := by omega
      unfold mblock
      icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
      ihave ⟨He, Hbc⟩ := arr_elem vs rest w3.toNat d hmv $$ Hb
      rw [ptsN_eq_bytes 4 (G0[6]! + 20#64) w3]
      xstep Hc with Hi3 (v := w3)
      gside
      have e2 := hgpr
      rw [ptsN_eq_bytes 8 (G0[7]! + 16#64) d]
      xstep Hc with Hdp (v := d)
      gside
      have e3 := hgpr
      have hsh : BitVec.setWidth 64 w3 <<< 3#2 = BitVec.ofNat 64 (8 * w3.toNat) := by
        have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
        rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
      rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * w3.toNat)) vs[w3.toNat]]
      xstep Hc with He (v := vs[w3.toNat])
      all_goals pl_noniris (try (simp (disch := decide) only [e3, e2, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self] at *))
      all_goals pl_noniris (try (rw [hsh]))
      all_goals pl_noniris (try pside)
      have h4f : (f .GPR)[4]! = G0[4]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      have hkf : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro i hi; simp [calleeSaved] at hi
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
        exact hk i (by simp [calleeSaved]; omega)
      have h0f : (f .GPR)[0]! = vs[w3.toNat] := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      iapply (gp_ret hpr' hcfg (Or.inr (Or.inr hrip)) h4f hkf) $$ Hc Hra
      iintro %f'' %⟨hx, h0''⟩ Hra
      ihave Hb := Hbc $$ He
      iapply K $$ %f'' %hx [] [Hi0 Hi1 Hi2 Hi3] Hsh Hdp [Hbh Hbp Hb] Hra
      · rw [h0'', h0f]
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
      · unfold icCell
        iexists sh, 0#64, w3
        rw [ptsN_eq_bytes 8 G0[6]!, ptsN_eq_bytes 8 (G0[6]! + 8#64), ptsN_eq_bytes 4 (G0[6]! + 20#64)]
        isplitl [Hi0]; · iexact Hi0
        isplitl [Hi1]; · iexact Hi1
        isplitl [Hi2]; · iexact Hi2
        isplitl [Hi3]; · iexact Hi3
        iexact Hok
      · iframe; ipureintro; exact hmb
  · rename_i hb
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hk i (by simp [calleeSaved]; omega)
    have h4' : (f .GPR)[4]! = G0[4]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have h6' : (f .GPR)[6]! = G0[6]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have h7' : (f .GPR)[7]! = G0[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have h8' : (f .GPR)[8]! = sh := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← ptsN_eq_bytes 8 G0[6]! w0, ← ptsN_eq_bytes 8 (G0[7]! + 8#64) sh]
    iapply (gp_slow hpr' hcfg hrip h4' h6' h7' h8' hk' hvs hns) $$ Hc Hsa Hvs Hok Hdp Hm Hi0 Hi1 Hi2 Hi3 Hra
    iintro %f' %hx Hv Hi Hdp Hm Hra
    iapply K $$ %f' %hx Hv Hi Hsh Hdp Hm Hra

set_option maxHeartbeats 8000000 in
/-- `0x4080ef`, the object in RDI not a plain object (its kind code `c ≠ 4`): `undefined`. -/
theorem gp_nonobj {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} {p : Addr} {dq : DFrac} {c : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4080ef#64) (h4 : (f .GPR)[4]! = sp)
    (h7 : (f .GPR)[7]! = p) (h0 : (f .GPR)[0]! = 0xfffa000000000003#64)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hc : c ≠ 4#32) :
    ⊢ codeAt 0x4080a0#64 gpCode -∗ ptsN p dq rwPerm 4 c -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ valOk (f' .GPR)[0]! -∗ ptsN p dq rwPerm 4 c -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ht Hra K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 p c]
  xstep Hc with Ht (v := c)
  all_goals pl_noniris (try (rw [h7]))
  all_goals pl_noniris (try pside)
  xstep Hc
  split at hrip
  · have h4' : (f .GPR)[4]! = sp := by simp only [hgpr]; exact h4
    have h0' : (f .GPR)[0]! = 0xfffa000000000003#64 := by simp only [hgpr]; exact h0
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by simp only [hgpr]; exact hk
    iapply (gp_ret hpr' hcfg (Or.inl hrip) h4' hk') $$ Hc Hra
    iintro %f' %⟨hx, h0''⟩ Hra
    rw [← ptsN_eq_bytes 4 p c]
    iapply K $$ %f' %hx [] Ht Hra
    rw [h0'', h0']; iapply gp_valOk_undef
  · rename_i hb; exfalso; revert hb hc; bv_decide

variable [SafeJIT.Holds js_error_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds rt_get_prop_spec := by
  replace hrip : f .RIP = 0x4080a0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #Hv #Hpn Hi Hs HW #HΦ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := gp_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · rename_i ho
    simp (disch := decide) only [vector_set!_getElem!_self, Functions.RAX] at ho
    ihave Hv' := (show valOk Gr[7]! ⊢ iprop(⌜IsNum Gr[7]!⌝ ∨ ⌜IsSpecial Gr[7]!⌝ ∨
      ∃ k, ⌜Gr[7]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[7]! &&& ptrMask) k) from .rfl) $$ Hv
    icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
    · exfalso; unfold IsNum at hn; revert ho hn; generalize Gr[7]! = v; bv_decide
    · exfalso; obtain ⟨hs, -⟩ := hs; revert ho hs; generalize Gr[7]! = v; bv_decide
    ihave ⟨-, #Hty, -⟩ := (show objAt (Gr[7]! &&& ptrMask) k ⊢ iprop(⌜_⌝ ∗ tyIs _ k ∗
      objRo _ k) from .rfl) $$ Ho
    ihave %hpa := objAt_pure $$ Ho
    xstep Hc; xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7 : (f .GPR)[7]! = Gr[7]! &&& ptrMask := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      first | rfl | (unfold ptrMask; bv_decide)
    have h0 : (f .GPR)[0]! = 0xfffa000000000003#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    clear hgpr
    generalize hpp : Gr[7]! &&& ptrMask = p at *
    generalize hF : f .GPR = F0 at *
    have h4 : F0[4]! = sp := (g 4 (by decide) (by decide)).trans hsp
    have h6 : F0[6]! = Gr[6]! := g 6 (by decide) (by decide)
    have hk : ∀ i ∈ calleeSaved, F0[i]! = Gr[i]! := by
      intro i hi; simp [calleeSaved] at hi; exact g i (by omega) (by omega)
    cases k
    case obj =>
      ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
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
      xstep Hc
      split at hrip
      · rename_i hb; exfalso; revert hb; decide
      have h4' : (f .GPR)[4]! = sp := by simp only [hgpr]; exact h4
      have h6' : (f .GPR)[6]! = Gr[6]! := by simp only [hgpr]; exact h6
      have h7' : (f .GPR)[7]! = p := by simp only [hgpr]; exact h7
      have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by simp only [hgpr]; exact hk
      iapply (gp_obj (n := n) hpr' hcfg hrip h4' h6' h7' hk' hc.1 (by omega)) $$ Hc Hsa Hvs Hsh Hdp Hm Hi Hra
      iintro %f' %hx Hv Hi Hsh Hdp Hm Hra
      ihave HH := Hcl $$ [Hcap Hsh Hdp Hm]
      · simp only [objBody, objBodyO, objRaw]
        iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
        · iexists cap, d, rest; iframe; ipureintro; exact hc
        isplit
        · iexact Hsa
        · iexact Hvs
      rw [← ptsN_eq_bytes 4 p]
      ihave HH := heap_return $$ HH Hty [Htt]
      · simp only [objMem]; iexact Htt
      ihave HW := Hwc $$ HH
      iapply K $$ %f' %hx [Hv Hi Hs HW] Hra
      dsimp only; iframe
    all_goals
      ihave ⟨%dq, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
      iapply (gp_nonobj hpr' hcfg hrip (by rw [hF]; exact h4) (by rw [hF]; exact h7) (by rw [hF]; exact h0) (by rw [hF]; exact hk) (by first | decide | simp [Kind.code])) $$ Hc Htt Hra
      iintro %f' %hx Hv Htt Hra
      ihave HW := Hret $$ Htt
      iapply K $$ %f' %hx [Hv Hi Hs HW] Hra
      dsimp only; iframe
  · rename_i ho
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp [calleeSaved] at hi; exact g i (by omega)
    have h4 : (f .GPR)[4]! = sp := (g 4 (by decide)).trans hsp
    split at hrip
    · rename_i hb
      have hv : Gr[7]! = 0xfffa000000000002#64 ∨ Gr[7]! = 0xfffa000000000003#64 := by
        revert hb; generalize Gr[7]! = v; bv_decide
      icases (show icCell Gr[6]! n ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
        ptsN Gr[6]! (.own 1) rwPerm 8 sh ∗ ptsN (Gr[6]! + 8#64) (.own 1) rwPerm 8 nx ∗
        ptsN (Gr[6]! + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
        ptsN (Gr[6]! + 20#64) (.own 1) rwPerm 4 sl ∗ icOk n sh nx sl) from .rfl) $$ Hi
        with ⟨%w0, %w1, %w3, -, -, Hi2, -, -⟩
      rw [← g 6 (by decide)] at *
      rw [← g 7 (by decide)] at hv
      iapply (gp_err hcfg hrip h4 hal hsl hv) $$ HC Hpn Hi2 Hs HW HΦ
    · iapply (gp_undef hpr' hcfg hrip h4 hk) $$ Hc Hra
      iintro %f' %hx Hv' Hra
      iapply K $$ %f' %hx [Hv' Hi Hs HW] Hra
      dsimp only; iframe

end heap

end SafeJIT.X86.Sep
