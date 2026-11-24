/-
`tok_is` on the x86 token layout `tokAtX` (the shape of `cTkX`'s tokens), reusing the internal
lemmas of `SafeJIT.X86.Sep.CompTokIs`. `tok_is` only reads `kind` (4 bytes), `start` and `len`
(4 bytes), so the padding words of `tokAtX` are not touched.
-/
import SafeJIT.X86.Sep.CompTokIs
import SafeJIT.X86.Sep.Intf.CompLex

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]

theorem tix_close {a src sp : Addr} {bs : List Byte} {t : Tok} {w0 w1 w2 w3 : BitVec 64}
    {wk wp : BitVec 32}
    (ht : t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length) :
    ptsN a (.own 1) rwPerm 4 t.kind ∗ ptsN (a + 4#64) (.own 1) rwPerm 4 wk ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
    ptsN (a + 20#64) (.own 1) rwPerm 4 t.line ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗ ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.sb.length) ∗
    ptsN (a + 44#64) (.own 1) rwPerm 4 wp ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) ∗
    sv (sp - 32) w0 ∗ sv (sp - 24) w1 ∗ sv (sp - 16) w2 ∗ sv (sp - 8) w3 ⊢
    tokAtX a src bs t ∗ slots (sp - 32) 4 := by
  iintro ⟨K0, K0', K1, K2, K2', K3, K4, K5, K5', KD, S0, S1, S2, S3⟩
  isplitr [S0 S1 S2 S3]
  · iapply tokAtX_eq.2
    isplitr; · ipureintro; exact ht
    isplitl [K0]; · iexact K0
    isplitl [K0']; · iexists _; iexact K0'
    isplitl [K1]; · iexact K1
    isplitl [K2]; · iexact K2
    isplitl [K2']; · iexact K2'
    isplitl [K3]; · iexact K3
    isplitl [K4]; · iexact K4
    isplitl [K5]; · iexact K5
    isplitl [K5']; · iexists _; iexact K5'
    iexact KD
  · iapply ti_frame sp w0 w1 w2 w3; iframe

set_option maxHeartbeats 8000000 in
/-- `tok_is_spec` on an x86-layout token `tokAtX`. -/
theorem tok_is_x {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {src : Addr} {bs : List Byte} {t : Tok} {p : Perm} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &tok_is#64) (hpr' : pm'.r = true) (hp : p.r = true) :
    ⊢ textCode -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (f .GPR)[6]! .discard p s -∗
      tokAtX (f .GPR)[7]! src bs t -∗ slots ((f .GPR)[4]! - 32) 4 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        tokAtX (f .GPR)[7]! src bs t ∗ slots ((f .GPR)[4]! - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  replace hrip : f .RIP = 0x401300#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #Hb #HS HT Hsl Hr K
  ihave #Hc := tok_is_code $$ Ht
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩, ⟨%a2, S2⟩, ⟨%a3, S3⟩⟩ := ti_unframe sp $$ Hsl
  ihave ⟨%ht, K0, ⟨%wk, K0'⟩, K1, K2, K2', K3, K4, K5, ⟨%wp, K5'⟩, KD⟩ := tokAtX_eq.1 $$ HT
  simp only [sv, ptsN_eq_bytes]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs8 : (f .GPR)[4]! - 8 = sp - 8 := by rw [hG, hsp]
  xstep Hc with S3 writes (bytesOf 8 b12)
  all_goals try (rw [hs8])
  all_goals try (rw [hsp])
  all_goals try (subst hb12; mside)
  rw [hsp] at hgpr
  -- xor %r12d,%r12d; push %rbp; push %rbx
  xstep Hc
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  xstep Hc with S2 writes (bytesOf 8 b5)
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try (subst hb5; mside)
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with S1 writes (bytesOf 8 b3)
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try (subst hb3; mside)
  xstep Hc with K0 (v := t.kind)
  all_goals try pside
  have hax : gpr32 f 0 = t.kind := by simp [gpr32, hgpr]
  xstep Hc
  have hax2 : gpr32 f 0 = t.kind - 3#32 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; rw [← hax]; simp [gpr32]
  xstep Hc; xstep Hc
  rw [hax2] at hrip
  by_cases hk : t.kind = 3#32 ∨ t.kind = 4#32
  rotate_left
  · rw [if_neg (by revert hk; generalize t.kind = k; bv_decide)] at hrip
    have h4 : (f .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      bv_omega
    have hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rw [hgpr]
      rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    have X := ti_exit (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') hpr' (Gr := Gr) hcfg hrip
      h4 hr
    simp only [ptsN_eq_bytes] at X
    subst hb3 hb5 hb12
    iapply X $$ Hc S1 S2 S3 Hr
    iintro %f' %hret S1 S2 S3 Hr
    iapply K $$ %f' %hret [-Hr] Hr
    have C := tix_close (wk := wk) (wp := wp) (a := Gr[7]!) (src := src) (sp := sp) (t := t) ht
      (w0 := a0) (w1 := Gr[3]!) (w2 := Gr[5]!) (w3 := Gr[12]!)
    simp only [sv, ptsN_eq_bytes] at C
    iapply C; iframe
  rw [if_pos (by revert hk; generalize t.kind = k; bv_decide)] at hrip
  xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40132e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hb
  unfold cstrQ
  icases Hd with ⟨%h0d, #Hd⟩
  icases HS with ⟨%h0s, #HSb⟩
  have M := strlen_spec (E := E) (Φ := Φ) (s := s) (ra := ra1) (dq := .discard) (dq' := .own 1)
    (pm := p) (pm' := rwPerm) hcfg hrip h0s hp rfl
  have m4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_omega
  have m7 : (f .GPR)[7]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [m4, m7] at M
  iapply M $$ Ht HSb S0
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ - S0
  clear M
  rw [hgpr] at hgpr2
  subst hra1
  have h3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hr : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rw [hgpr2]
    rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have X := ti_mid (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') (pm' := pm') hpr' (Gr := Gr)
    (src := src) (bs := bs) (t := t) (s := s) (p := p) (w := 0x40132e#64) hcfg2 hrip2 hp h0d h0s h3 h5 h4 hr
  simp only [ptsN_eq_bytes] at X
  subst hb3 hb5 hb12
  rw [← bytesOf_qword (0x40132e#64)]
  iapply X $$ Ht Hc Hd HSb K1 K2 S0 S1 S2 S3 Hr
  iintro %f' %hret K1 K2 ⟨%w0, S0⟩ S1 S2 S3 Hr
  iapply K $$ %f' %hret [-Hr] Hr
  have C := tix_close (wk := wk) (wp := wp) (a := Gr[7]!) (src := src) (sp := sp) (t := t) ht
    (w0 := w0) (w1 := Gr[3]!) (w2 := Gr[5]!) (w3 := Gr[12]!)
  simp only [sv, ptsN_eq_bytes] at C
  iapply C; iframe

end SafeJIT.X86.Sep
