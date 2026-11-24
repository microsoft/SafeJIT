/-
`strcpy` (at `0x40ae70`, `src/libc/string.c`) in the separation logic: it copies the
C string at RSI into the owned destination at RDI and returns RDI.

    410810: movzbl (%rsi),%ecx
    410813: mov    %rdi,%rax
    410816: test   %cl,%cl
    410818: je     410840
    41081a: xor    %edx,%edx
    41081c: nopl   0x0(%rax)
    410820: mov    %cl,(%rax,%rdx,1)
    410823: add    $0x1,%rdx
    410827: movzbl (%rsi,%rdx,1),%ecx
    41082b: test   %cl,%cl
    41082d: jne    410820
    41082f: add    %rax,%rdx
    410832: movb   $0x0,(%rdx)
    410835: ret
    410836: cs nopw 0x0(%rax,%rax,1)
    410840: mov    %rdi,%rdx
    410843: movb   $0x0,(%rdx)
    410846: ret
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Strcpy
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strcpy`, `0x40ae70`–`0x40aea7`. -/
def strcpyCode : List Byte :=
  [0x0f, 0xb6, 0x0e, 0x48, 0x89, 0xf8, 0x84, 0xc9, 0x74, 0x26, 0x31, 0xd2, 0x0f, 0x1f, 0x40, 0x00,
   0x88, 0x0c, 0x10, 0x48, 0x83, 0xc2, 0x01, 0x0f, 0xb6, 0x0c, 0x16, 0x84, 0xc9, 0x75, 0xf1, 0x48,
   0x01, 0xc2, 0xc6, 0x02, 0x00, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xfa, 0xc6, 0x02, 0x00, 0xc3]

variable [G : EngineGS]

theorem strcpy_code : textCode ⊢ codeAt 0x40ae70#64 strcpyCode := textCode_code (by decide +kernel)

omit G in
/-- The destination after copying byte `i`. -/
theorem strcpy_take_drop_set {bs ds : List Byte} {i : Nat} (hl : ds.length = bs.length)
    (hi : i < bs.length) :
    (bs.take i ++ ds.drop i).set i (bs.getD i 0) = bs.take (i + 1) ++ ds.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_set, List.length_append, List.length_take, List.length_drop] at h1
    rw [List.getElem_set]
    split
    · subst_vars
      rw [List.getElem_append_left (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, hi]
    · rename_i hne
      by_cases hj : j < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_drop, List.length_take]
        congr 1; omega

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq dq' : DFrac} {ps pd pm' : Perm}
  {s ds : List Byte} {Gr : Vector (BitVec 64) 16}

/-- `strcpy`'s postcondition. -/
abbrev strcpyQ (dq : DFrac) (ps pd : Perm) (s : List Byte) (Gr : Vector (BitVec 64) 16) :
    Regs → IP :=
  fun f' => iprop(⌜(f' .GPR)[0]! = Gr[7]!⌝ ∗ cstrQ Gr[6]! dq ps s ∗ bytesAt Gr[7]! pd (s ++ [0]))

theorem strcpy_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40ae95#64 ∨ f .RIP = 0x40aea6#64) (r1 r2 : BitVec 64)
    (hgpr : f .GPR = ((Gr.set! 0 Gr[7]!).set! 1 r1).set! 2 r2) :
    ⊢ codeAt 0x40ae70#64 strcpyCode -∗ cstrQ Gr[6]! dq ps s -∗ bytesAt Gr[7]! pd (s ++ [0]) -∗
      bytesQ sp dq' pm' (qword ra) -∗ retK E Φ sp ra dq' pm' Gr (strcpyQ dq ps pd s Gr) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hd Hr HK
  subst hsp
  rcases hrip with hrip | hrip <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : XRet Gr Gr[4]! ra f := by
      refine ⟨hcfg, hrip, by rw [hgpr]; simp, ?_⟩
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    iapply HK $$ %f %hret [Hs Hd] Hr
    isplitr
    · ipureintro; rw [hgpr]; simp
    isplitl [Hs]
    · iexact Hs
    · iexact Hd

/-- The loop at `0x40ae80`, at byte `i`. -/
abbrev strcpyLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq dq' : DFrac) (ps pd pm' : Perm)
    (s ds : List Byte) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40ae80#64 →
    f .GPR = ((Gr.set! 0 Gr[7]!).set! 1 (BitVec.setWidth 64 ((s ++ [0]).getD i 0))).set! 2
      (BitVec.ofNat 64 i) →
    ⊢ codeAt 0x40ae70#64 strcpyCode -∗ bytesQ Gr[6]! dq ps (s ++ [0]) -∗
      bytesAt Gr[7]! pd ((s ++ [0]).take i ++ ds.drop i) -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (strcpyQ dq ps pd s Gr) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem strcpy_iter (h0 : (0 : Byte) ∉ s) (hl : ds.length = s.length + 1) (hsp : Gr[4]! = sp)
    (hsr : ps.r = true) (hdr : pd.r = true) (hdw : pd.w = true) (hpr' : pm'.r = true)
    (i : Nat) (hi : i < s.length)
    (hnext : i + 1 < s.length → strcpyLoop E Φ sp ra dq dq' ps pd pm' s ds Gr (i + 1)) :
    strcpyLoop E Φ sp ra dq dq' ps pd pm' s ds Gr i := by
  intro f hcfg hrip hgpr
  iintro #Hc Hs Hd Hr HK
  -- mov %cl,(%rax,%rdx,1)
  xstep Hc with Hd writes ((s ++ [0]).take (i + 1) ++ ds.drop (i + 1))
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.readable hfit hdr (by simp; omega)
  · exact hdat.writable hfit hdw (by simp; omega)
  · exact writes_store1 (by simp; omega) _
  · rw [← strcpy_take_drop_set (by simp; omega) (by simp; omega)]
    exact hdat.store1 (by simp at hfit ⊢; omega) (by simp; omega) _
  · simp; omega
  -- add $0x1,%rdx; movzbl (%rsi,%rdx,1),%ecx
  xstep Hc
  xstep Hc with Hs (v := (s ++ [0]).getD (i + 1) 0)
  · exact (huser (i + 1) (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hsr (by simp; omega)
  -- test %cl,%cl; jne 410820
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero h0 (j := i + 1) (by omega)
  by_cases hn : i + 1 = s.length
  · rw [if_neg (by rw [hz.2 hn]; decide)] at hrip
    -- add %rax,%rdx; movb $0x0,(%rdx); ret
    xstep Hc
    xstep Hc with Hd writes (s ++ [0])
    all_goals try rw [BitVec.add_comm (BitVec.ofNat 64 (i + 1)) Gr[7]!]
    · exact (huser (i + 1) (by simp; omega)).canonical
    · exact hdat.readable hfit hdr (by simp; omega)
    · exact hdat.writable hfit hdw (by simp; omega)
    · exact writes_store1 (by simp; omega) _
    · have e : ((s ++ [0]).take (i + 1) ++ ds.drop (i + 1)).set (i + 1) 0#8 = s ++ [0] := by
        have := strcpy_take_drop_set (bs := s ++ [0]) (ds := ds) (i := i + 1) (by simp; omega)
          (by simp; omega)
        rw [hz.2 hn] at this
        refine this.trans ?_
        rw [List.take_of_length_le (by simp; omega), List.drop_of_length_le (by omega),
          List.append_nil]
      rw [← e]
      exact hdat.store1 (by simp at hfit ⊢; omega) (by simp; omega) _
    · simp; omega
    iapply (strcpy_exit hsp hpr' hcfg (.inl hrip) _ _ (by rw [hgpr]; vset_ext)) $$ Hc [Hs] Hd Hr HK
    simp only [cstrQ]
    isplitr
    · ipureintro; exact h0
    · iexact Hs
  · rw [if_pos (by rw [beq_eq_false_iff_ne.2 (fun h => hn (hz.1 h))]; decide)] at hrip
    iapply (hnext (by omega) f hcfg hrip (by rw [hgpr]; vset_ext)) $$ Hc Hs Hd Hr HK

theorem strcpy_loop (h0 : (0 : Byte) ∉ s) (hl : ds.length = s.length + 1) (hsp : Gr[4]! = sp)
    (hsr : ps.r = true) (hdr : pd.r = true) (hdw : pd.w = true) (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = s.length → strcpyLoop E Φ sp ra dq dq' ps pd pm' s ds Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strcpy_iter h0 hl hsp hsr hdr hdw hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strcpy_iter h0 hl hsp hsr hdr hdw hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

spec_holds strcpy_spec := by
  replace hrip : f .RIP = 0x40ae70#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Hs Hd Hr HK
  ihave ⟨%h0, Hs⟩ := (show cstrQ Gr[6]! dq ps s ⊢ iprop(⌜0 ∉ s⌝ ∗ bytesQ Gr[6]! dq ps (s ++ [0]))
    from by unfold cstrQ; exact .rfl) $$ Hs
  ihave #Hc := strcpy_code $$ Ht
  -- movzbl (%rsi),%ecx; mov %rdi,%rax; test %cl,%cl; je 410840
  xstep Hc with Hs (v := (s ++ [0]).getD 0 0)
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load1 (i := 0) (by simp)
  · simpa using hdat.readable hfit hsr (n := 1) (off := 0) (by simp)
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases hs : s = []
  · subst hs
    simp only [List.length_nil] at hl
    rw [if_pos (by decide)] at hrip
    -- mov %rdi,%rdx; movb $0x0,(%rdx); ret
    xstep Hc
    xstep Hc with Hd writes ([] ++ [0])
    · simpa using (huser 0 (by omega)).canonical
    · simpa using hdat.readable hfit hdr (n := 1) (off := 0) (by omega)
    · simpa using hdat.writable hfit hdw (n := 1) (off := 0) (by omega)
    · simpa using writes_store1 (a := Gr[7]!) (μ := μ) (i := 0) (n := ds.length) (by omega) 0#8
    · have h := hdat.store1 (i := 0) (by omega) (by omega) 0#8
      rcases ds with _ | ⟨c, _ | ⟨c', ds⟩⟩
      · simp at hl
      rotate_left; · simp at hl
      simpa using h
    · simp; omega
    iapply (strcpy_exit rfl hpr' hcfg (.inr hrip) (BitVec.setWidth 64 (([] ++ [0] : List Byte).getD 0 0)) Gr[7]! (by rw [hgpr]; vset_ext)) $$ Hc [Hs] Hd Hr HK
    simp only [cstrQ]
    isplitr
    · ipureintro; exact h0
    · iexact Hs
  have hs0 : (s ++ [0]).getD 0 0 ≠ 0 := fun h =>
    hs (List.eq_nil_of_length_eq_zero ((cstr_getD_eq_zero h0 (j := 0) (by omega)).1 h).symm)
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 hs0]; decide)] at hrip
  -- xor %edx,%edx; nopl 0x0(%rax)
  xstep Hc
  xstep Hc
  have hloop := strcpy_loop (E := E) (Φ := Φ) (ra := ra) (dq := dq) (dq' := dq') (pd := pd)
    (pm' := pm') h0 hl (rfl : Gr[4]! = _) hsr hdr hdw hpr'
  iapply (hloop (s.length - 1) 0 (by have := List.length_pos_iff.2 hs; omega) f hcfg hrip
    (by rw [hgpr]; vset_ext)) $$ Hc Hs [Hd] Hr HK
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  iexact Hd

end SafeJIT.X86.Sep
