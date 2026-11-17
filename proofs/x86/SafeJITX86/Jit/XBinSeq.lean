import SafeJITX86.Jit.Intf.Inv
import SafeJITX86.Jit.XBinStep
import SafeJITX86.Jit.XBinBridge
import SafeJITX86.Jit.XBinExec

/-! # Sequencing emitted code (for the binary and unary operators)

The emitters of `genBinop`/`genUnop` only append to the code (`XAp`): the code facts `XCF` of a
sequence split along it (`XCF.bind`), and the code facts of a single emitter give its final
bytes (`JSeg`), with the `rel32` fields of guards patched to the deopt stub and of forward
branches to their targets. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

theorem xb_jseg_of_getD {C : List Byte} {n : Nat} {bs : List Byte} (hl : n + bs.length ≤ C.length)
    (h : ∀ k < bs.length, C.getD (n + k) 0 = bs.getD k 0) : JSeg C n bs := by
  have e : (C.drop n).take bs.length = bs := by
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    have := h k h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem (show n + k < C.length by omega), Option.getD_some] at this
    simp [this]
  refine ⟨C.take n, C.drop (n + bs.length), ?_, by simp; omega⟩
  conv => lhs; rw [← List.take_append_drop n C, ← List.take_append_drop bs.length (C.drop n)]
  rw [e, List.drop_drop, List.append_assoc]

/-! ## Appending emitters -/

/-- The jumps and guards of `s` have their `rel32` fields in its code. -/
def XStB (s : JS) : Prop := (∀ f ∈ s.fix, f.1 + 4 ≤ s.buf.length) ∧ ∀ g ∈ s.guards, g + 4 ≤ s.buf.length

theorem XStW.stB {s : JS} (h : XStW s) : XStB s := ⟨h.1.1, h.2⟩

/-- `s'` extends `s`: more code, and jumps and guards in the new code. -/
def XExt (s s' : JS) : Prop :=
  (∃ bs, s'.buf = s.buf ++ bs) ∧
  (∃ fs, s'.fix = s.fix ++ fs ∧ ∀ f ∈ fs, s.buf.length ≤ f.1 ∧ f.1 + 4 ≤ s'.buf.length) ∧
  (∃ gs, s'.guards = s.guards ++ gs ∧ ∀ g ∈ gs, s.buf.length ≤ g ∧ g + 4 ≤ s'.buf.length) ∧
  (s'.failed = false → s.failed = false)

theorem XExt.refl (s : JS) : XExt s s :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩

theorem XExt.len {s s' : JS} (h : XExt s s') : s.buf.length ≤ s'.buf.length := by
  obtain ⟨bs, e⟩ := h.1; rw [e]; simp

theorem XExt.trans {s1 s2 s3 : JS} (h1 : XExt s1 s2) (h2 : XExt s2 s3) : XExt s1 s3 := by
  have l1 := h1.len; have l2 := h2.len
  obtain ⟨⟨b1, eb1⟩, ⟨f1, ef1, hf1⟩, ⟨g1, eg1, hg1⟩, hl1⟩ := h1
  obtain ⟨⟨b2, eb2⟩, ⟨f2, ef2, hf2⟩, ⟨g2, eg2, hg2⟩, hl2⟩ := h2
  refine ⟨⟨b1 ++ b2, by rw [eb2, eb1, List.append_assoc]⟩, ⟨f1 ++ f2, by rw [ef2, ef1, List.append_assoc], ?_⟩,
    ⟨g1 ++ g2, by rw [eg2, eg1, List.append_assoc], ?_⟩, hl1 ∘ hl2⟩
  · intro f hf; rcases List.mem_append.1 hf with hf | hf
    · have := hf1 f hf; omega
    · have := hf2 f hf; omega
  · intro g hg; rcases List.mem_append.1 hg with hg | hg
    · have := hg1 g hg; omega
    · have := hg2 g hg; omega

theorem XExt.stB {s s' : JS} (h : XExt s s') (hs : XStB s) : XStB s' := by
  have l := h.len
  obtain ⟨-, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, -⟩ := h
  refine ⟨fun f hm => ?_, fun g hm => ?_⟩
  · rw [ef] at hm; rcases List.mem_append.1 hm with hm | hm
    · have := hs.1 f hm; omega
    · exact (hf f hm).2
  · rw [eg] at hm; rcases List.mem_append.1 hm with hm | hm
    · have := hs.2 g hm; omega
    · exact (hg g hm).2

/-- `m` only appends (`XExt`). -/
def XAp {α} (m : JM α) : Prop := ∀ i s, XExt s (jexec m i s).2

theorem XAp.bind {α β} {m : JM α} {k : α → JM β} (h1 : XAp m) (h2 : ∀ a, XAp (k a)) :
    XAp (m >>= k) := fun i s => by
  rw [jexec_bind]; exact (h1 i s).trans (h2 _ i _)

theorem XAp.pure {α} (a : α) : XAp (Pure.pure a : JM α) := fun i s => by simp; exact XExt.refl s

theorem XAp.ite {α} {c : Prop} [Decidable c] {a b : JM α} (ha : XAp a) (hb : XAp b) :
    XAp (if c then a else b) := by split <;> assumption

theorem XAp.map {α β} {g : α → β} {m : JM α} (h : XAp m) : XAp (g <$> m) := fun i s => h i s

theorem xb_getD_app_l {l1 l2 : List Byte} {k : Nat} (h : k < l1.length) :
    (l1 ++ l2).getD k 0 = l1.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem xb_getD_app_r {l1 l2 : List Byte} {k : Nat} (h : l1.length ≤ k) :
    (l1 ++ l2).getD k 0 = l2.getD (k - l1.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- An emitter appending code and keeping the jumps and guards. -/
def XPl {α} (m : JM α) : Prop := ∀ i s, ∃ bs, (jexec m i s).2.buf = s.buf ++ bs ∧
  (jexec m i s).2.fix = s.fix ∧ (jexec m i s).2.guards = s.guards ∧ (jexec m i s).2.failed = s.failed

theorem XPl.ap {α} {m : JM α} (h : XPl m) : XAp m := fun i s => by
  obtain ⟨bs, e1, e2, e3, e4⟩ := h i s
  exact ⟨⟨bs, e1⟩, ⟨[], by simp [e2]⟩, ⟨[], by simp [e3]⟩, by rw [e4]; exact id⟩

theorem XAp.app {α} {m : JM α} (h : ∀ i s, ∃ bs, (jexec m i s).2 = { s with buf := s.buf ++ bs }) :
    XAp m := XPl.ap fun i s => by obtain ⟨bs, e⟩ := h i s; rw [e]; exact ⟨bs, rfl, rfl, rfl, rfl⟩

theorem xap_put8 (b : BitVec 8) : XAp (put8 b) := XAp.app fun _ _ => ⟨[b], rfl⟩
theorem xap_put32 (v : BitVec 32) : XAp (put32 v) := XAp.app fun i s => ⟨le32 v, by simp⟩
theorem xap_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    XAp (emit pfx w opc reg mem rm disp) := XAp.app fun i s => ⟨_, by rw [jexec_emit]⟩

/-! ## Splitting code facts -/

/-- The code facts at `k` with nothing patched there. -/
theorem XCd.plain {i : JIn} {q : Nat} {s : JS} {k : Nat} (h : XCd i q s k)
    (hf : ∀ f ∈ s.fix, ¬ xjIn32 f.1 k) (hg : ∀ g ∈ s.guards, ¬ xjIn32 g k) :
    (compile i).buf.getD k 0 = s.buf.getD k 0 :=
  h.2.2.2 (fun a t hm => hf (a, t) hm) hg

theorem XCF.split {i : JIn} {q : Nat} {s s1 s2 : JS} (hc : XCF i q s s2) (h1 : XExt s s1)
    (h2 : XExt s1 s2) : XCF i q s s1 ∧ XCF i q s1 s2 := by
  have l1 := h1.len
  obtain ⟨⟨bs, eb⟩, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, hl⟩ := h2
  refine ⟨⟨hl hc.1, fun k hk1 hk2 => ?_⟩, ⟨hc.1, fun k hk1 hk2 => hc.2 k (by omega) hk2⟩⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc.2 k hk1 (by rw [eb]; simp; omega)
  have nf : ∀ f ∈ fs, ¬ xjIn32 f.1 k := fun f hm h => by have := hf f hm; omega
  have ng : ∀ g ∈ gs, ¬ xjIn32 g k := fun g hm h => by have := hg g hm; omega
  refine ⟨c1, fun a t hm => c2 a t (by rw [ef]; exact List.mem_append_left _ hm), fun hn g hm => ?_,
    fun hn hn' => ?_⟩
  · refine c3 (fun a t hm' => ?_) g (by rw [eg]; exact List.mem_append_left _ hm)
    rw [ef] at hm'; rcases List.mem_append.1 hm' with hm' | hm'
    · exact hn a t hm'
    · exact nf _ hm'
  · rw [c4 (fun a t hm' => ?_) (fun g hm' => ?_), eb, xb_getD_app_l hk2]
    · rw [ef] at hm'; rcases List.mem_append.1 hm' with hm' | hm'
      · exact hn a t hm'
      · exact nf _ hm'
    · rw [eg] at hm'; rcases List.mem_append.1 hm' with hm' | hm'
      · exact hn' g hm'
      · exact ng _ hm'

theorem XCF.bind {α β} {i : JIn} {q : Nat} {s : JS} {m : JM α} {k : α → JM β} (h1 : XAp m)
    (h2 : ∀ a, XAp (k a)) (hc : XCF i q s (jexec (m >>= k) i s).2) :
    XCF i q s (jexec m i s).2 ∧ XCF i q (jexec m i s).2 (jexec (k (jexec m i s).1) i (jexec m i s).2).2 :=
  XCF.split (by rwa [jexec_bind] at hc) (h1 i s) (h2 _ i _)

/-- The final code of a plain emission. -/
theorem XCF.seg {i : JIn} {q : Nat} {s s' : JS} {bs : List Byte} (hc : XCF i q s s')
    (hb : s'.buf = s.buf ++ bs) (hf : s'.fix = s.fix) (hg : s'.guards = s.guards) (hs : XStB s) (hne : bs ≠ []) :
    JSeg (compile i).buf s.buf.length bs := by
  have hl : s'.buf.length = s.buf.length + bs.length := by rw [hb]; simp
  refine xb_jseg_of_getD ?_ fun k hk => ?_
  · have h : 0 < bs.length := List.length_pos_iff.2 hne
    have := (hc.2 (s.buf.length + bs.length - 1) (by omega) (by omega)).1; omega
  · have c := hc.2 (s.buf.length + k) (by omega) (by omega)
    rw [c.2.2.2 (fun a t hm h => by rw [hf] at hm; have := hs.1 _ hm; simp at this; omega)
      (fun g hm h => by rw [hg] at hm; have := hs.2 _ hm; omega), hb,
      xb_getD_app_r (by omega)]
    simp

/-! ## Triples over emitters

`XTr ε q s m R P Q`: the final code of `m` (emitted from `s`), run with the resources `R` from
registers satisfying `XRegsOk ε` and `P` at its start, either takes one of its guards to the
deopt stub `q` or falls through to its end with `Q`, keeping `R`. -/

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

def XTr (ε : XJEnv) (q : Nat) (s : JS) {α} (m : JM α) (R : IP) (P Q : Regs → Prop) : Prop :=
  ∀ (E : CoPset) (Φ : Byte → IP) (f : Regs), XCF ε.i q s (jexec m ε.i s).2 → XStB s →
    x86JitFits ε.B (compile ε.i).buf.length → (compile ε.i).buf.length < 2 ^ 31 → q < 2 ^ 31 →
    XRegsOk ε f → f .RIP = jpc ε.B s.buf.length → P f →
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ((⌜(jexec m ε.i s).2.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B q⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec m ε.i s).2.buf.length ∧ Q g⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem XTr.conseq {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {P P' Q Q' : Regs → Prop}
    (h : XTr ε q s m R P' Q') (hp : ∀ f, P f → P' f) (hq : ∀ f, Q' f → Q f) : XTr ε q s m R P Q := by
  intro E Φ f hc hs hfit hlen hq' hr hrip hP
  iintro #Hc HR HK
  iapply (h E Φ f hc hs hfit hlen hq' hr hrip (hp f hP)) $$ Hc HR
  isplit
  · icases HK with ⟨HD, -⟩; iexact HD
  · icases HK with ⟨-, HK⟩
    iintro %g %hg
    iapply HK; ipureintro; exact ⟨hg.1, hg.2.1, hq _ hg.2.2⟩

theorem XTr.bind {ε : XJEnv} {q : Nat} {s : JS} {α β} {m : JM α} {k : α → JM β} {R : IP}
    {P S Q : Regs → Prop} (h1 : XAp m) (h2 : ∀ a, XAp (k a)) (t1 : XTr ε q s m R P S)
    (t2 : XTr ε q (jexec m ε.i s).2 (k (jexec m ε.i s).1) R S Q) : XTr ε q s (m >>= k) R P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  obtain ⟨c1, c2⟩ := XCF.bind h1 h2 hc
  have x2 := h2 (jexec m ε.i s).1 ε.i (jexec m ε.i s).2
  rw [jexec_bind]
  iintro #Hc HR HK
  iapply (t1 E Φ f c1 hs hfit hlen hq hr hrip hP) $$ Hc HR
  isplit
  · icases HK with ⟨HD, -⟩
    iintro %hg
    iapply HD; ipureintro
    obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := x2
    rw [eg]; simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h => absurd h hg
  · iintro %g %hg HR
    iapply (t2 E Φ g c2 ((h1 ε.i s).stB hs) hfit hlen hq hg.1 hg.2.1 hg.2.2) $$ Hc HR HK

/-- Code-free state changes. -/
theorem XTr.nocode {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {P : Regs → Prop}
    (hb : (jexec m ε.i s).2.buf = s.buf) : XTr ε q s m R P P := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  iintro #Hc HR HK
  icases HK with ⟨-, HK⟩
  iapply HK $$ %f %⟨hr, by rw [hb]; exact hrip, hP⟩ HR

/-- A plain emitter appending `bs`, from a run of its bytes. -/
theorem XTr.plain {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {P Q : Regs → Prop}
    {bs : List Byte}
    (he : (jexec m ε.i s).2 = { s with buf := s.buf ++ bs }) (hne : bs ≠ [])
    (hstep : ∀ (E : CoPset) (Φ : Byte → IP) (f : Regs) (n : Nat), JSeg (compile ε.i).buf n bs →
      x86JitFits ε.B (compile ε.i).buf.length → XRegsOk ε f → f .RIP = jpc ε.B n → P f →
      ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
        (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + bs.length) ∧ Q g⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) : XTr ε q s m R P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  have hj := hc.seg (by rw [he]) (by rw [he]) (by rw [he]) hs hne
  iintro #Hc HR HK
  icases HK with ⟨-, HK⟩
  iapply (hstep E Φ f _ hj hfit hr hrip hP) $$ Hc HR
  rw [he]; simp only [List.length_append]; iexact HK

end

end SafeJIT.X86.Jit
