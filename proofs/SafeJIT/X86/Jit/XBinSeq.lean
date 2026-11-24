import SafeJIT.X86.Jit.Intf.Inv
import SafeJIT.X86.Jit.XBinStep
import SafeJIT.X86.Jit.XBinBridge
import SafeJIT.X86.Jit.XBinExec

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

/-- The jumps and guards of `s` have their `rel32` fields in its code (and its loop heads are
in its code). -/
def XStB (s : JS) : Prop :=
  (∀ f ∈ s.fix, f.1 + 4 ≤ s.buf.length) ∧ (∀ g ∈ s.guards, g + 4 ≤ s.buf.length) ∧ xjHB s

theorem XStW.stB {s : JS} (h : XStW s) : XStB s := ⟨h.1.1, h.2.1, h.2.2⟩

/-- `s'` extends `s`: more code, and jumps and guards in the new code (and the same loop
heads). -/
def XExt (s s' : JS) : Prop :=
  (∃ bs, s'.buf = s.buf ++ bs) ∧
  (∃ fs, s'.fix = s.fix ++ fs ∧ ∀ f ∈ fs, s.buf.length ≤ f.1 ∧ f.1 + 4 ≤ s'.buf.length) ∧
  (∃ gs, s'.guards = s.guards ++ gs ∧ ∀ g ∈ gs, s.buf.length ≤ g ∧ g + 4 ≤ s'.buf.length) ∧
  (s'.failed = false → s.failed = false) ∧ s'.head = s.head

theorem XExt.refl (s : JS) : XExt s s :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

theorem XExt.len {s s' : JS} (h : XExt s s') : s.buf.length ≤ s'.buf.length := by
  obtain ⟨bs, e⟩ := h.1; rw [e]; simp

theorem XExt.head {s s' : JS} (h : XExt s s') : s'.head = s.head := h.2.2.2.2

theorem XExt.trans {s1 s2 s3 : JS} (h1 : XExt s1 s2) (h2 : XExt s2 s3) : XExt s1 s3 := by
  have l1 := h1.len; have l2 := h2.len
  obtain ⟨⟨b1, eb1⟩, ⟨f1, ef1, hf1⟩, ⟨g1, eg1, hg1⟩, hl1, hh1⟩ := h1
  obtain ⟨⟨b2, eb2⟩, ⟨f2, ef2, hf2⟩, ⟨g2, eg2, hg2⟩, hl2, hh2⟩ := h2
  refine ⟨⟨b1 ++ b2, by rw [eb2, eb1, List.append_assoc]⟩, ⟨f1 ++ f2, by rw [ef2, ef1, List.append_assoc], ?_⟩,
    ⟨g1 ++ g2, by rw [eg2, eg1, List.append_assoc], ?_⟩, hl1 ∘ hl2, hh2.trans hh1⟩
  · intro f hf; rcases List.mem_append.1 hf with hf | hf
    · have := hf1 f hf; omega
    · have := hf2 f hf; omega
  · intro g hg; rcases List.mem_append.1 hg with hg | hg
    · have := hg1 g hg; omega
    · have := hg2 g hg; omega

theorem XExt.hb {s s' : JS} (h : XExt s s') (hs : xjHB s) : xjHB s' := fun t => by
  have := hs t; have := h.len; rw [h.head]; omega

theorem XExt.stB {s s' : JS} (h : XExt s s') (hs : XStB s) : XStB s' := by
  have l := h.len
  have hb := h.hb hs.2.2
  obtain ⟨-, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, -⟩ := h
  refine ⟨fun f hm => ?_, fun g hm => ?_, hb⟩
  · rw [ef] at hm; rcases List.mem_append.1 hm with hm | hm
    · have := hs.1 f hm; omega
    · exact (hf f hm).2
  · rw [eg] at hm; rcases List.mem_append.1 hm with hm | hm
    · have := hs.2.1 g hm; omega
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

/-- An emitter appending code and keeping the jumps, guards and loop heads. -/
def XPl {α} (m : JM α) : Prop := ∀ i s, ∃ bs, (jexec m i s).2.buf = s.buf ++ bs ∧
  (jexec m i s).2.fix = s.fix ∧ (jexec m i s).2.guards = s.guards ∧ (jexec m i s).2.failed = s.failed ∧
  (jexec m i s).2.head = s.head

theorem XPl.ap {α} {m : JM α} (h : XPl m) : XAp m := fun i s => by
  obtain ⟨bs, e1, e2, e3, e4, e5⟩ := h i s
  exact ⟨⟨bs, e1⟩, ⟨[], by simp [e2]⟩, ⟨[], by simp [e3]⟩, by rw [e4]; exact id, e5⟩

theorem XAp.app {α} {m : JM α} (h : ∀ i s, ∃ bs, (jexec m i s).2 = { s with buf := s.buf ++ bs }) :
    XAp m := XPl.ap fun i s => by obtain ⟨bs, e⟩ := h i s; rw [e]; exact ⟨bs, rfl, rfl, rfl, rfl, rfl⟩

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
  obtain ⟨⟨bs, eb⟩, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, hl, -⟩ := h2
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
      (fun g hm h => by rw [hg] at hm; have := hs.2.1 _ hm; omega), hb,
      xb_getD_app_r (by omega)]
    simp

/-! ## Register invariants -/

/-- `A` only depends on the general registers outside `rs`. -/
def XFr (rs : List Nat) (A : Regs → Prop) : Prop :=
  ∀ f g : Regs, (∀ r, r < 16 → r ∉ rs → (g .GPR)[r]! = (f .GPR)[r]!) → A f → A g

/-- The scratch registers of the emitted code: `rax`, `rcx`, `rdx`, `r10` (`T1`), `r11` (`T0`). -/
def xScr : List Nat := [0, 1, 2, 10, 11]

/-- The registers while the code of an instruction runs: the pinned ones (`XPin`) and the
invariant `I` (the register locals and the pending stack slots), which does not depend on the
scratch registers. -/
def XRk (ε : XJEnv) (I : Regs → Prop) (f : Regs) : Prop := XPin ε f ∧ I f ∧ XFr xScr I

theorem XFr.mono {rs rs' : List Nat} {A : Regs → Prop} (h : XFr rs' A) (hs : ∀ r ∈ rs, r ∈ rs') :
    XFr rs A := fun f g hfg hA => h f g (fun r hr hn => hfg r hr (fun hm => hn (hs r hm))) hA

theorem XLocOk.fr {ls : List (BitVec 64)} {rs : List Nat} (hrs : ∀ r ∈ rs, r < 12) :
    XFr rs (fun f => XLocOk f ls) := fun f g hfg h =>
  h.agree fun r h1 h2 => hfg r h2 (fun hm => by have := hrs r hm; omega)

theorem XRk.of_regs {ε : XJEnv} {f : Regs} {ls : List (BitVec 64)} (h : XRegsOk ε f ls) :
    XRk ε (fun g => XLocOk g ls) f :=
  ⟨h.1, h.2, XLocOk.fr (by simp [xScr])⟩

theorem XRk.regs {ε : XJEnv} {f : Regs} {ls : List (BitVec 64)} (h : XRk ε (fun g => XLocOk g ls) f) :
    XRegsOk ε f ls := ⟨h.1, h.2.1⟩

/-! ## Triples over emitters

`XTr ε I q s m R P Q`: the final code of `m` (emitted from `s`), run with the resources `R` from
registers satisfying `XRegsOk ε` and `P` at its start, either takes one of its guards to the
deopt stub `q` or falls through to its end with `Q`, keeping `R`. -/

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

def XTr (ε : XJEnv) (I : Regs → Prop) (q : Nat) (s : JS) {α} (m : JM α) (R : IP) (P Q : Regs → Prop) : Prop :=
  ∀ (E : CoPset) (Φ : Byte → IP) (f : Regs), XCF ε.i q s (jexec m ε.i s).2 → XStB s →
    x86JitFits ε.B (compile ε.i).buf.length → (compile ε.i).buf.length < 2 ^ 31 → q < 2 ^ 31 →
    XRk ε I f → f .RIP = jpc ε.B s.buf.length → P f →
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ((⌜(jexec m ε.i s).2.guards ≠ []⌝ -∗ ∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B q⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec m ε.i s).2.buf.length ∧ Q g⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem XTr.conseq {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {I : Regs → Prop} {P P' Q Q' : Regs → Prop}
    (h : XTr ε I q s m R P' Q') (hp : ∀ f, P f → P' f) (hq : ∀ f, Q' f → Q f) : XTr ε I q s m R P Q := by
  intro E Φ f hc hs hfit hlen hq' hr hrip hP
  iintro #Hc HR HK
  iapply (h E Φ f hc hs hfit hlen hq' hr hrip (hp f hP)) $$ Hc HR
  isplit
  · icases HK with ⟨HD, -⟩; iexact HD
  · icases HK with ⟨-, HK⟩
    iintro %g %hg
    iapply HK; ipureintro; exact ⟨hg.1, hg.2.1, hq _ hg.2.2⟩

theorem XTr.bind {ε : XJEnv} {q : Nat} {s : JS} {α β} {m : JM α} {k : α → JM β} {R : IP} {I : Regs → Prop}
    {P S Q : Regs → Prop} (h1 : XAp m) (h2 : ∀ a, XAp (k a)) (t1 : XTr ε I q s m R P S)
    (t2 : XTr ε I q (jexec m ε.i s).2 (k (jexec m ε.i s).1) R S Q) : XTr ε I q s (m >>= k) R P Q := by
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
theorem XTr.nocode {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {I : Regs → Prop} {P : Regs → Prop}
    (hb : (jexec m ε.i s).2.buf = s.buf) : XTr ε I q s m R P P := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  iintro #Hc HR HK
  icases HK with ⟨-, HK⟩
  iapply HK $$ %f %⟨hr, by rw [hb]; exact hrip, hP⟩ HR

/-- A plain emitter appending `bs`, from a run of its bytes. -/
theorem XTr.plain {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R : IP} {I : Regs → Prop} {P Q : Regs → Prop}
    {bs : List Byte}
    (he : (jexec m ε.i s).2 = { s with buf := s.buf ++ bs }) (hne : bs ≠ [])
    (hstep : ∀ (E : CoPset) (Φ : Byte → IP) (f : Regs) (n : Nat), JSeg (compile ε.i).buf n bs →
      x86JitFits ε.B (compile ε.i).buf.length → XRk ε I f → f .RIP = jpc ε.B n → P f →
      ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
        (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (n + bs.length) ∧ Q g⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) : XTr ε I q s m R P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  have hj := hc.seg (by rw [he]) (by rw [he]) (by rw [he]) hs hne
  iintro #Hc HR HK
  icases HK with ⟨-, HK⟩
  iapply (hstep E Φ f _ hj hfit hr hrip hP) $$ Hc HR
  rw [he]; simp only [List.length_append]; iexact HK

end


/-! ## Registers -/

theorem xb_regs_set {ε : XJEnv} {I : Regs → Prop} {f f' : Regs} {r : Nat} {w : BitVec 64}
    (hr : XRk ε I f) (hc : Cfg f') (hg : f' .GPR = (f .GPR).set! r w) (hr4 : r ∈ xScr) :
    XRk ε I f' := by
  obtain ⟨⟨-, h1, h2, h3⟩, hI, hF⟩ := hr
  have F : ∀ x, x < 16 → x ∉ xScr → (f' .GPR)[x]! = (f .GPR)[x]! := fun x _ hx => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (fun h => hx (h ▸ hr4))
  have n : ∀ x, x = 3 ∨ x = 4 ∨ x = 5 → x ∉ xScr := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> decide
  refine ⟨⟨hc, ?_, ?_, ?_⟩, hF f f' F hI, hF⟩
  · rw [show RSP = 4 from rfl, F 4 (by omega) (n 4 (by omega))]; exact h1
  · rw [show R_SLOTS = 3 from rfl, F 3 (by omega) (n 3 (by omega))]; exact h2
  · rw [show R_FRAME = 5 from rfl, F 5 (by omega) (n 5 (by omega))]; exact h3

theorem xb_regs_same {ε : XJEnv} {I : Regs → Prop} {f f' : Regs} (hr : XRk ε I f) (hc : Cfg f')
    (hg : f' .GPR = f .GPR) : XRk ε I f' := by
  obtain ⟨⟨-, h⟩, hI, hF⟩ := hr
  exact ⟨⟨hc, by simpa only [hg] using h⟩, hF f f' (fun r _ _ => by rw [hg]) hI, hF⟩


/-! ## Branches -/

theorem xb_jpc_rel (B : SafeJIT.Proc.Addr) {a t : Nat} (ha : a + 4 < 2 ^ 31) (ht : t < 2 ^ 31) :
    jpc B (a + 4) + (relTo a t).signExtend 64 = jpc B t := by
  unfold jpc relTo
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
  have e : ∀ n : Nat, n < 2 ^ 31 → (BitVec.ofNat 64 n).toInt = n := by
    intro n hn
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [e _ (by omega), e _ ht, Int.bmod_eq_of_le (n := (t : Int) - (a + 4)) (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem jexec_branchFwd_some (c : Nat) (i : JIn) (s : JS) :
    jexec (branchFwd (some c)) i s = (s.buf.length + 2,
      { s with buf := s.buf ++ [0x0f, 128#8 ||| BitVec.ofNat 8 c, 0, 0, 0, 0] }) := by
  simp [branchFwd, jexec_bind, put8, len, le32, jexec_map]

theorem jexec_deoptIf (c : Nat) (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    (jexec (deoptIf (some c)) i s).2 = { s with buf := s.buf ++ [0x0f, 128#8 ||| BitVec.ofNat 8 c, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 2], nguardsTotal := s.nguardsTotal + 1 } := by
  simp [deoptIf, jexec_bind, h, jexec_branchFwd_some]

theorem jexec_deoptIf_fail (c : Nat) (i : JIn) (s : JS) (h : s.guards.length = 64) :
    (jexec (deoptIf (some c)) i s).2.failed = true := by
  simp [deoptIf, jexec_bind, h, fail]

theorem xb_seg_jcc {i : JIn} {q : Nat} {s : JS} {o : BitVec 8} {g : Nat}
    (hc : XCF i q s { s with buf := s.buf ++ [0x0f, o, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 2], nguardsTotal := g })
    (hs : XStB s) : JSeg (compile i).buf s.buf.length ([0x0f, o] ++ le32 (relTo (s.buf.length + 2) q)) := by
  refine xb_jseg_of_getD ?_ fun k hk => ?_
  · have := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have c := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    have nf : ∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a (s.buf.length + k) := fun a t hm h => by
      have := hs.1 _ hm; simp at this; omega
    by_cases h2 : k < 2
    · rw [c.2.2.2 nf (fun g hm h => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · have := hs.2.1 _ hm; omega
        · omega)]
      rw [xb_getD_app_r (by omega), Nat.add_sub_cancel_left]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · rw [c.2.2.1 nf (s.buf.length + 2) (by simp) (by omega)]
      have : s.buf.length + k - (s.buf.length + 2) = k - 2 := by omega
      rw [this]
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> rfl

section
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

/-- `P` only depends on the general registers, the flags and the vector registers. -/
def XStab (P : Regs → Prop) : Prop :=
  ∀ f g : Regs, g .GPR = f .GPR → g .ZF = f .ZF → g .SF = f .SF → g .PF = f .PF → g .CF = f .CF →
    g .OF = f .OF → g .ZMM = f .ZMM → P f → P g

theorem xtr_deoptIf {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {P : Regs → Prop} {c : Nat} (hc16 : c < 16)
    (hP : XStab P) :
    XTr ε I q s (deoptIf (some c)) R P
      (fun g => P g ∧ ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 c).extractLsb' 0 4)) := by
  intro E Φ f hc hs hfit hlen hq hr hrip hPf
  have hg64 : s.guards.length ≠ 64 := fun h => by
    have := hc.1; rw [jexec_deoptIf_fail c _ _ h] at this; cases this
  rw [jexec_deoptIf c _ _ hg64] at hc ⊢
  have hj := xb_seg_jcc hc hs
  have hcfg := hr.1.1
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HD, -⟩
      iapply HD $$ %(by simp) %f %⟨hr', by
        rw [hrip, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hq]⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip], hP _ _ hgpr hzf hsf hpf hcf hof hzmm hPf, by
        simp only [BitVec.reduceOr, BitVec.reduceExtractLsb', ccHolds_o, ccHolds_no, ccHolds_b, ccHolds_ae,
          ccHolds_e, ccHolds_ne, ccHolds_be, ccHolds_a, ccHolds_s, ccHolds_ns, ccHolds_p, ccHolds_np,
          ccHolds_l, ccHolds_ge, ccHolds_le, ccHolds_g, hzf, hsf, hpf, hcf, hof]
        assumption⟩ HR
end


theorem xb_jexec_jumpToPcIf (c t : Nat) (i : JIn) (s : JS) (hj : ¬ xjHead i s t) :
    (jexec (jumpToPcIf (some c) t) i s).2 = { s with buf := s.buf ++ [0x0f, 128#8 ||| BitVec.ofNat 8 c, 0, 0, 0, 0], fix := s.fix ++ [(s.buf.length + 2, t)] } := by
  unfold xjHead at hj
  simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read]
  rw [if_neg hj]
  simp [jexec_bind, jexec_branchFwd_some]

theorem xb_set4_tail (l : List Byte) (o1 o2 : Byte) (v : BitVec 32) :
    ((((l ++ [o1, o2, 0, 0, 0, 0]).set (l.length + 2) (v.extractLsb' 0 8)).set (l.length + 2 + 1)
      (v.extractLsb' 8 8)).set (l.length + 2 + 2) (v.extractLsb' 16 8)).set (l.length + 2 + 3)
      (v.extractLsb' 24 8) = l ++ ([o1, o2] ++ le32 v) := by
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left, show ∀ k, l.length + 2 + k - l.length = 2 + k from fun k => by omega]
  simp [le32]

/-- `jumpToPcIf` straight to the head of `t`: the jump is patched at once. -/
theorem xb_jexec_jumpToPcIf_head (c t : Nat) (i : JIn) (s : JS) (hj : xjHead i s t) :
    (jexec (jumpToPcIf (some c) t) i s).2 = { s with buf := s.buf ++
      ([0x0f, 128#8 ||| BitVec.ofNat 8 c] ++ le32 (relTo (s.buf.length + 2) (s.head.getD t (-1)).toNat)) } := by
  unfold xjHead at hj
  simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read]
  rw [if_pos hj]
  simp only [jexec_bind, jexec_branchFwd_some, patchTo]
  simp only [jexec_modify]
  congr 1
  rw [← xb_set4_tail]

theorem xb_seg_fix {i : JIn} {q : Nat} {s : JS} {o : BitVec 8} {t : Nat}
    (hc : XCF i q s { s with buf := s.buf ++ [0x0f, o, 0, 0, 0, 0], fix := s.fix ++ [(s.buf.length + 2, t)] })
    (hs : XStB s) : 0 ≤ (xjLoopEnd i).pcMap.getD t (-1) ∧
      JSeg (compile i).buf s.buf.length ([0x0f, o] ++ le32 (relTo (s.buf.length + 2) (xjLab i t))) := by
  refine ⟨((hc.2 (s.buf.length + 2) (by omega) (by simp)).2.1 (s.buf.length + 2) t (by simp) (by omega)).1,
    xb_jseg_of_getD ?_ fun k hk => ?_⟩
  · have := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have c := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    by_cases h2 : k < 2
    · rw [c.2.2.2 (fun a t' hm h => by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · have := hs.1 _ hm; simp at this; omega
          · cases hm; omega)
        (fun g hm h => by have := hs.2.1 _ hm; omega)]
      rw [xb_getD_app_r (by omega), Nat.add_sub_cancel_left]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · rw [(c.2.1 (s.buf.length + 2) t (by simp) (by omega)).2]
      have : s.buf.length + k - (s.buf.length + 2) = k - 2 := by omega
      rw [this]
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> rfl

section
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

theorem xwp_jumpToPcIf_head {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ((∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  rw [xb_jexec_jumpToPcIf_head _ _ _ _ hjh] at hc ⊢
  have hj := XCF.seg (bs := [0x0f, 128#8 ||| BitVec.ofNat 8 c] ++ le32 (relTo (s.buf.length + 2)
    (s.head.getD t (-1)).toNat)) hc rfl rfl rfl hs (by simp)
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp [le32])).1
  have hd : xjDest ε.i s t = (s.head.getD t (-1)).toNat := if_pos hjh
  have hhb := hs.2.2 t
  have hh0 := hjh.1
  have hh : (s.head.getD t (-1)).toNat < 2 ^ 31 := by omega
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hh],
        fun h => absurd hjh h⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip, le32]⟩ HR

theorem xwp_jumpToPcIf_fix {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : ¬ xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ((∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  rw [xb_jexec_jumpToPcIf _ _ _ _ hjh] at hc ⊢
  have hd : xjDest ε.i s t = xjLab ε.i t := if_neg hjh
  obtain ⟨hpm, hj⟩ := xb_seg_fix hc hs
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hlab],
        fun _ => hpm⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip]⟩ HR


/-- **A jump to the code of bytecode `t`** if `c`: to its head (after its fact checks) or to its
entry. -/
theorem xwp_jumpToPcIf {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ((∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  by_cases hjh : xjHead ε.i s t
  · exact xwp_jumpToPcIf_head hc16 hc hs hfit hlen hlab hr hrip hjh
  · exact xwp_jumpToPcIf_fix hc16 hc hs hfit hlen hlab hr hrip hjh

end

/-! ## Local forward branches -/

/-- A forward conditional branch over `body`. -/
def xbFwd (c : Nat) (body : JM Unit) : JM Unit := do
  let a ← branchFwd (some c)
  body
  patchHere a

theorem xb_set4_getD (l : List Byte) (a k : Nat) (v : BitVec 32) (ha : a + 4 ≤ l.length) :
    ((((l.set a (v.extractLsb' 0 8)).set (a + 1) (v.extractLsb' 8 8)).set (a + 2) (v.extractLsb' 16 8)).set
      (a + 3) (v.extractLsb' 24 8)).getD k 0 = if xjIn32 a k then (le32 v).getD (k - a) 0 else l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h : xjIn32 a k
  · rw [if_pos h]
    rcases (by omega : k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3) with rfl | rfl | rfl | rfl <;>
      simp [le32] <;> rw [if_pos (by omega)] <;> rfl
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem xb_set4_length (l : List Byte) (a : Nat) (v : BitVec 32) :
    ((((l.set a (v.extractLsb' 0 8)).set (a + 1) (v.extractLsb' 8 8)).set (a + 2) (v.extractLsb' 16 8)).set
      (a + 3) (v.extractLsb' 24 8)).length = l.length := by simp

theorem jexec_patchHere (a : Nat) (i : JIn) (s : JS) :
    (jexec (patchHere a) i s).2 = { s with buf := (((s.buf.set a ((relTo a s.buf.length).extractLsb' 0 8)).set (a + 1) ((relTo a s.buf.length).extractLsb' 8 8)).set (a + 2) ((relTo a s.buf.length).extractLsb' 16 8)).set (a + 3) ((relTo a s.buf.length).extractLsb' 24 8) } := by
  simp [patchHere, patchTo, jexec_bind, len]

theorem XCd.congr {i : JIn} {q : Nat} {s s' : JS} {k : Nat} (h : XCd i q s' k) (hf : s.fix = s'.fix)
    (hg : s.guards = s'.guards) (hb : s.buf.getD k 0 = s'.buf.getD k 0) : XCd i q s k := by
  unfold XCd; rw [hf, hg, hb]; exact h

theorem xb_set_app {α} (l1 l2 : List α) (k : Nat) (a : α) :
    (l1 ++ l2).set (l1.length + k) a = l1 ++ l2.set k a := by
  simp

theorem xb_set4_app (l bs : List Byte) (x y : Byte) (r : BitVec 32) :
    ((((l ++ ([x, y, 0, 0, 0, 0] ++ bs)).set (l.length + 2) (r.extractLsb' 0 8)).set (l.length + 2 + 1) (r.extractLsb' 8 8)).set (l.length + 2 + 2) (r.extractLsb' 16 8)).set (l.length + 2 + 3) (r.extractLsb' 24 8) = l ++ ([x, y] ++ le32 r ++ bs) := by
  simp only [Nat.add_assoc, Nat.reduceAdd, xb_set_app]
  simp [le32]

/-- The state after the branch of `xbFwd`. -/
def xbS1 (c : Nat) (s : JS) : JS := { s with buf := s.buf ++ [0x0f, 128#8 ||| BitVec.ofNat 8 c, 0, 0, 0, 0] }

@[simp] theorem xbS1_buf (c : Nat) (s : JS) : (xbS1 c s).buf = s.buf ++ [0x0f, 128#8 ||| BitVec.ofNat 8 c, 0, 0, 0, 0] := rfl
@[simp] theorem xbS1_fix (c : Nat) (s : JS) : (xbS1 c s).fix = s.fix := rfl
@[simp] theorem xbS1_guards (c : Nat) (s : JS) : (xbS1 c s).guards = s.guards := rfl
@[simp] theorem xbS1_failed (c : Nat) (s : JS) : (xbS1 c s).failed = s.failed := rfl

/-- Pointing the `rel32` field at `a` to the end of the code. -/
def xbPatch (a : Nat) (s : JS) : JS :=
  let r := relTo a s.buf.length
  { s with buf := (((s.buf.set a (r.extractLsb' 0 8)).set (a + 1) (r.extractLsb' 8 8)).set (a + 2) (r.extractLsb' 16 8)).set (a + 3) (r.extractLsb' 24 8) }

@[simp] theorem xbPatch_fix (a : Nat) (s : JS) : (xbPatch a s).fix = s.fix := rfl
@[simp] theorem xbPatch_guards (a : Nat) (s : JS) : (xbPatch a s).guards = s.guards := rfl
@[simp] theorem xbPatch_failed (a : Nat) (s : JS) : (xbPatch a s).failed = s.failed := rfl
@[simp] theorem xbPatch_len (a : Nat) (s : JS) : (xbPatch a s).buf.length = s.buf.length := by
  simp [xbPatch]

theorem jexec_xbFwd (c : Nat) (body : JM Unit) (i : JIn) (s : JS) :
    (jexec (xbFwd c body) i s).2 = xbPatch (s.buf.length + 2) (jexec body i (xbS1 c s)).2 := by
  simp only [xbFwd, jexec_bind, jexec_branchFwd_some, jexec_patchHere, xbPatch, xbS1]

theorem xap_xbFwd (c : Nat) {body : JM Unit} (hb : XAp body) : XAp (xbFwd c body) := fun i s => by
  rw [jexec_xbFwd]
  have X := hb i (xbS1 c s)
  have l := X.len
  obtain ⟨⟨bs, eb⟩, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, hl, hh⟩ := X
  simp only [xbS1_buf, xbS1_fix, xbS1_guards, xbS1_failed, List.length_append] at l eb ef hf eg hg hl
  refine ⟨⟨[0x0f, 128#8 ||| BitVec.ofNat 8 c] ++ le32 (relTo (s.buf.length + 2) (s.buf.length + 6 + bs.length)) ++ bs, ?_⟩,
    ⟨fs, by simp [ef], fun f hm => ?_⟩, ⟨gs, by simp [eg], fun g hm => ?_⟩, by simpa using hl,
    by simpa [xbPatch, xbS1] using hh⟩
  · simp only [xbPatch, eb, List.length_append, List.append_assoc]
    rw [xb_set4_app]; simp [Nat.add_assoc]
  · have := hf f hm; simp only [xbPatch_len]; simp at this; omega
  · have := hg g hm; simp only [xbPatch_len]; simp at this; omega

theorem xb_fwd_split {i : JIn} {q c : Nat} {s : JS} {body : JM Unit} (hb : XAp body)
    (hc : XCF i q s (jexec (xbFwd c body) i s).2) (hs : XStB s) :
    XCF i q (xbS1 c s) (jexec body i (xbS1 c s)).2 ∧
    JSeg (compile i).buf s.buf.length ([0x0f, 128#8 ||| BitVec.ofNat 8 c] ++
      le32 (relTo (s.buf.length + 2) (jexec body i (xbS1 c s)).2.buf.length)) := by
  rw [jexec_xbFwd] at hc
  have X := hb i (xbS1 c s)
  have l := X.len
  obtain ⟨⟨bs, eb⟩, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, hl⟩ := X
  simp only [xbS1_buf, xbS1_fix, xbS1_guards, xbS1_failed, List.length_append, List.length_cons,
    List.length_nil] at l eb ef hf eg hg hl
  have hset : ∀ k, (xbPatch (s.buf.length + 2) (jexec body i (xbS1 c s)).2).buf.getD k 0 =
      if xjIn32 (s.buf.length + 2) k then
        (le32 (relTo (s.buf.length + 2) (jexec body i (xbS1 c s)).2.buf.length)).getD (k - (s.buf.length + 2)) 0
      else (jexec body i (xbS1 c s)).2.buf.getD k 0 := fun k => by
    simp only [xbPatch]; rw [xb_set4_getD _ _ _ _ (by omega)]
  refine ⟨⟨by simpa using hc.1, fun k hk1 hk2 => ?_⟩, xb_jseg_of_getD ?_ fun k hk => ?_⟩
  · simp only [xbS1_buf, List.length_append, List.length_cons, List.length_nil] at hk1
    refine (hc.2 k (by omega) (by simpa using hk2)).congr rfl rfl ?_
    rw [hset, if_neg (by omega)]
  · have := (hc.2 (s.buf.length + 5) (by omega) (by simp; omega)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have cc := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    rw [cc.2.2.2 (fun a t hm h => by
        simp only [xbPatch_fix, ef, List.mem_append] at hm
        rcases hm with hm | hm
        · have := hs.1 _ hm; simp at this; omega
        · have := hf _ hm; simp at this; omega)
      (fun g hm h => by
        simp only [xbPatch_guards, eg, List.mem_append] at hm
        rcases hm with hm | hm
        · have := hs.2.1 _ hm; omega
        · have := hg _ hm; omega), hset]
    by_cases h2 : k < 2
    · rw [if_neg (by omega), eb, xb_getD_app_l (by simp; omega), xb_getD_app_r (by omega),
        Nat.add_sub_cancel_left]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · rw [if_pos (by omega), show s.buf.length + k - (s.buf.length + 2) = k - 2 by omega]
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> rfl

theorem XStB.s1 {s : JS} (c : Nat) (hs : XStB s) : XStB (xbS1 c s) :=
  ⟨fun f hm => by have := hs.1 f hm; simp; omega, fun g hm => by have := hs.2.1 g hm; simp; omega,
    fun t => by have := hs.2.2 t; simp [xbS1] at this ⊢; omega⟩

section
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

/-- **A forward conditional branch over `body`**: if `c` holds, skip `body`. -/
theorem xtr_fwd {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {P P' Q : Regs → Prop} {c : Nat}
    {body : JM Unit} (hc16 : c < 16) (hb : XAp body) (hP : XStab P)
    (tb : XTr ε I q (xbS1 c s) body R P' Q)
    (htk : ∀ f, P f → ccHolds f ((128#8 ||| BitVec.ofNat 8 c).extractLsb' 0 4) → Q f)
    (hnt : ∀ f, P f → ¬ ccHolds f ((128#8 ||| BitVec.ofNat 8 c).extractLsb' 0 4) → P' f) :
    XTr ε I q s (xbFwd c body) R P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hPf
  obtain ⟨hc1, hj⟩ := xb_fwd_split hb hc hs
  have hs1 := hs.s1 c
  have hl := (hb ε.i (xbS1 c s)).len
  simp only [xbS1_buf, List.length_append, List.length_cons, List.length_nil] at hl
  rw [jexec_xbFwd] at hc
  have hend := (hc.2 ((jexec body ε.i (xbS1 c s)).2.buf.length - 1) (by omega) (by simp only [xbPatch_len]; omega)).1
  simp only [jexec_xbFwd, xbPatch_guards, xbPatch_len]
  have hcfg := hr.1.1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    have hPg := hP _ _ hgpr hzf hsf hpf hcf hof hzmm hPf
    split at hrip
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by
        rw [hrip, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) (by omega)],
        htk _ hPg (by
          simp only [BitVec.reduceOr, BitVec.reduceExtractLsb', ccHolds_o, ccHolds_no, ccHolds_b, ccHolds_ae,
            ccHolds_e, ccHolds_ne, ccHolds_be, ccHolds_a, ccHolds_s, ccHolds_ns, ccHolds_p, ccHolds_np,
            ccHolds_l, ccHolds_ge, ccHolds_le, ccHolds_g, hzf, hsf, hpf, hcf, hof]
          assumption)⟩ HR
    · have T := tb E Φ _ hc1 hs1 hfit hlen hq hr' (by simp [hrip]) (hnt _ hPg (by
          simp only [BitVec.reduceOr, BitVec.reduceExtractLsb', ccHolds_o, ccHolds_no, ccHolds_b, ccHolds_ae,
            ccHolds_e, ccHolds_ne, ccHolds_be, ccHolds_a, ccHolds_s, ccHolds_ns, ccHolds_p, ccHolds_np,
            ccHolds_l, ccHolds_ge, ccHolds_le, ccHolds_g, hzf, hsf, hpf, hcf, hof]
          assumption))
      iapply T $$ Hc HR HK
end

/-! ## Two-armed local branches -/

theorem XExt.fix_mem {s s' : JS} (h : XExt s s') {f : Nat × Nat} (hm : f ∈ s'.fix) :
    f ∈ s.fix ∨ s.buf.length ≤ f.1 ∧ f.1 + 4 ≤ s'.buf.length := by
  obtain ⟨-, ⟨fs, ef, hf⟩, -, -⟩ := h
  rw [ef] at hm; rcases List.mem_append.1 hm with hm | hm
  · exact .inl hm
  · exact .inr (hf f hm)

theorem XExt.guard_mem {s s' : JS} (h : XExt s s') {g : Nat} (hm : g ∈ s'.guards) :
    g ∈ s.guards ∨ s.buf.length ≤ g ∧ g + 4 ≤ s'.buf.length := by
  obtain ⟨-, -, ⟨gs, eg, hg⟩, -⟩ := h
  rw [eg] at hm; rcases List.mem_append.1 hm with hm | hm
  · exact .inl hm
  · exact .inr (hg g hm)

theorem XExt.fix_sub {s s' : JS} (h : XExt s s') {f : Nat × Nat} (hm : f ∈ s.fix) : f ∈ s'.fix := by
  obtain ⟨-, ⟨fs, ef, -⟩, -, -⟩ := h; rw [ef]; exact List.mem_append_left _ hm

theorem XExt.guard_sub {s s' : JS} (h : XExt s s') {g : Nat} (hm : g ∈ s.guards) : g ∈ s'.guards := by
  obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h; rw [eg]; exact List.mem_append_left _ hm

theorem XExt.getD {s s' : JS} (h : XExt s s') {k : Nat} (hk : k < s.buf.length) :
    s'.buf.getD k 0 = s.buf.getD k 0 := by
  obtain ⟨⟨bs, eb⟩, -⟩ := h; rw [eb, xb_getD_app_l hk]

theorem xbPatch_getD {a : Nat} {s : JS} (ha : a + 4 ≤ s.buf.length) (k : Nat) :
    (xbPatch a s).buf.getD k 0 =
      if xjIn32 a k then (le32 (relTo a s.buf.length)).getD (k - a) 0 else s.buf.getD k 0 := by
  simp only [xbPatch]; rw [xb_set4_getD _ _ _ _ ha]

theorem XCd.mono {i : JIn} {q : Nat} {s s' : JS} {k : Nat} (h : XCd i q s' k)
    (hf1 : ∀ f ∈ s.fix, f ∈ s'.fix) (hf2 : ∀ f ∈ s'.fix, f ∈ s.fix ∨ ¬ xjIn32 f.1 k)
    (hg1 : ∀ g ∈ s.guards, g ∈ s'.guards) (hg2 : ∀ g ∈ s'.guards, g ∈ s.guards ∨ ¬ xjIn32 g k)
    (hb : s.buf.getD k 0 = s'.buf.getD k 0) : XCd i q s k := by
  obtain ⟨c1, c2, c3, c4⟩ := h
  have nf : (∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a k) → ∀ a t, (a, t) ∈ s'.fix → ¬ xjIn32 a k :=
    fun hn a t hm hin => (hf2 _ hm).elim (fun h => hn a t h hin) (fun h => h hin)
  refine ⟨c1, fun a t hm => c2 a t (hf1 _ hm), fun hn g hm => c3 (nf hn) g (hg1 _ hm), fun hn hng => ?_⟩
  rw [hb]; exact c4 (nf hn) fun g hm hin => (hg2 g hm).elim (fun h => hng g h hin) (fun h => h hin)

/-- `if c then (skip to els) else thn; jmp end; els:` — a two-armed local branch. -/
def xbIte (c : Nat) (thn els : JM Unit) : JM Unit := do
  let a ← branchFwd (some c)
  thn
  let d ← jumpFwd
  patchHere a
  els
  patchHere d

/-- The state after the `jmp` of `xbIte`. -/
def xbSJ (s : JS) : JS := { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0] }

@[simp] theorem xbSJ_buf (s : JS) : (xbSJ s).buf = s.buf ++ [0xe9, 0, 0, 0, 0] := rfl
@[simp] theorem xbSJ_fix (s : JS) : (xbSJ s).fix = s.fix := rfl
@[simp] theorem xbSJ_guards (s : JS) : (xbSJ s).guards = s.guards := rfl
@[simp] theorem xbSJ_failed (s : JS) : (xbSJ s).failed = s.failed := rfl

theorem jexec_jumpFwd (i : JIn) (s : JS) : jexec jumpFwd i s = (s.buf.length + 1, xbSJ s) := by
  simp [jumpFwd, branchFwd, jexec_bind, put8, len, le32, jexec_map, xbSJ]

theorem jexec_xbIte (c : Nat) (thn els : JM Unit) (i : JIn) (s : JS) :
    (jexec (xbIte c thn els) i s).2 = xbPatch ((jexec thn i (xbS1 c s)).2.buf.length + 1)
      (jexec els i (xbPatch (s.buf.length + 2) (xbSJ (jexec thn i (xbS1 c s)).2))).2 := by
  simp only [xbIte, jexec_bind, jexec_branchFwd_some, jexec_jumpFwd, jexec_patchHere, xbPatch, xbS1,
    xbSJ_buf]

theorem xb_ite_split {i : JIn} {q c : Nat} {s : JS} {thn els : JM Unit} (ht : XAp thn) (he : XAp els)
    (hc : XCF i q s (jexec (xbIte c thn els) i s).2) (hs : XStB s) :
    XCF i q (xbS1 c s) (jexec thn i (xbS1 c s)).2 ∧
    XCF i q (xbPatch (s.buf.length + 2) (xbSJ (jexec thn i (xbS1 c s)).2))
      (jexec els i (xbPatch (s.buf.length + 2) (xbSJ (jexec thn i (xbS1 c s)).2))).2 ∧
    JSeg (compile i).buf s.buf.length ([0x0f, 128#8 ||| BitVec.ofNat 8 c] ++
      le32 (relTo (s.buf.length + 2) ((jexec thn i (xbS1 c s)).2.buf.length + 5))) ∧
    JSeg (compile i).buf (jexec thn i (xbS1 c s)).2.buf.length ([0xe9] ++
      le32 (relTo ((jexec thn i (xbS1 c s)).2.buf.length + 1)
        (jexec els i (xbPatch (s.buf.length + 2) (xbSJ (jexec thn i (xbS1 c s)).2))).2.buf.length)) := by
  rw [jexec_xbIte] at hc
  generalize hT : (jexec thn i (xbS1 c s)).2 = T at hc ⊢
  generalize hU : (jexec els i (xbPatch (s.buf.length + 2) (xbSJ T))).2 = U at hc ⊢
  have XT : XExt (xbS1 c s) T := hT ▸ ht i _
  have XU : XExt (xbPatch (s.buf.length + 2) (xbSJ T)) U := hU ▸ he i _
  have lT := XT.len; have lU := XU.len
  simp only [xbS1_buf, xbPatch_len, xbSJ_buf, List.length_append, List.length_cons,
    List.length_nil] at lT lU
  -- the bytes of the final code
  have hF : ∀ k, s.buf.length ≤ k → k < U.buf.length → (xbPatch (T.buf.length + 1) U).buf.getD k 0 =
      if xjIn32 (T.buf.length + 1) k then (le32 (relTo (T.buf.length + 1) U.buf.length)).getD (k - (T.buf.length + 1)) 0
      else if xjIn32 (s.buf.length + 2) k then (le32 (relTo (s.buf.length + 2) (T.buf.length + 5))).getD (k - (s.buf.length + 2)) 0
      else if k < s.buf.length + 2 then [0x0f, 128#8 ||| BitVec.ofNat 8 c].getD (k - s.buf.length) 0
      else if k < T.buf.length then T.buf.getD k 0
      else if k < T.buf.length + 5 then [0xe9, 0, 0, 0, 0].getD (k - T.buf.length) 0
      else U.buf.getD k 0 := fun k hk0 hk => by
    rw [xbPatch_getD (by omega)]
    split; · rfl
    by_cases h5 : k < T.buf.length + 5
    · rw [XU.getD (by simp; omega), xbPatch_getD (by simp; omega)]
      simp only [xbSJ_buf, List.length_append, List.length_cons, List.length_nil]
      split; · rfl
      by_cases hT' : k < T.buf.length
      · rw [xb_getD_app_l hT']
        by_cases h2 : k < s.buf.length + 2
        · rw [if_pos h2, XT.getD (by simp; omega), xbS1_buf, xb_getD_app_r hk0]
          rcases (by omega : k - s.buf.length = 0 ∨ k - s.buf.length = 1) with h | h <;> rw [h] <;> rfl
        · rw [if_neg h2, if_pos hT']
      · rw [if_neg (show ¬ k < s.buf.length + 2 by omega), if_neg hT', xb_getD_app_r (by omega)]
    · rw [if_neg (show ¬ xjIn32 (s.buf.length + 2) k by omega), if_neg (show ¬ k < s.buf.length + 2 by omega),
        if_neg (show ¬ k < T.buf.length by omega), if_neg h5]
  have hfU : ∀ f ∈ U.fix, f.1 + 4 ≤ s.buf.length ∨ (s.buf.length + 6 ≤ f.1 ∧ f.1 + 4 ≤ T.buf.length) ∨
      T.buf.length + 5 ≤ f.1 := fun f hm => by
    rcases XU.fix_mem hm with hm | hm
    · rcases XT.fix_mem hm with hm | hm
      · exact .inl (hs.1 f hm)
      · simp at hm; exact .inr (.inl ⟨by omega, hm.2⟩)
    · simp at hm; exact .inr (.inr hm.1)
  have hgU : ∀ g ∈ U.guards, g + 4 ≤ s.buf.length ∨ (s.buf.length + 6 ≤ g ∧ g + 4 ≤ T.buf.length) ∨
      T.buf.length + 5 ≤ g := fun g hm => by
    rcases XU.guard_mem hm with hm | hm
    · rcases XT.guard_mem hm with hm | hm
      · exact .inl (hs.2.1 g hm)
      · simp at hm; exact .inr (.inl ⟨by omega, hm.2⟩)
    · simp at hm; exact .inr (.inr hm.1)
  have hfail : U.failed = false := hc.1
  have hend := (hc.2 (U.buf.length - 1) (by omega) (by simp; omega)).1
  -- the code at `k`, outside all patched fields
  have hplain : ∀ k, s.buf.length ≤ k → k < s.buf.length + 2 ∨ T.buf.length ≤ k ∧ k < T.buf.length + 1 ∨
      xjIn32 (s.buf.length + 2) k ∨ xjIn32 (T.buf.length + 1) k →
      (compile i).buf.getD k 0 = (xbPatch (T.buf.length + 1) U).buf.getD k 0 := fun k hk0 hk => by
    refine (hc.2 k hk0 (by simp; omega)).2.2.2 (fun a t hm hin => ?_) (fun g hm hin => ?_)
    · have := hfU _ hm; simp at this; omega
    · have := hgU _ hm; omega
  refine ⟨⟨by have := XU.2.2.2.1 hfail; simpa using this, fun k hk1 hk2 => ?_⟩, ⟨hfail, fun k hk1 hk2 => ?_⟩,
    xb_jseg_of_getD ?_ fun k hk => ?_, xb_jseg_of_getD ?_ fun k hk => ?_⟩
  · simp only [xbS1_buf, List.length_append, List.length_cons, List.length_nil] at hk1
    refine (hc.2 k (by omega) (by simp; omega)).mono (fun f hm => XU.fix_sub hm)
      (fun f hm => (XU.fix_mem hm).elim .inl fun h => .inr (by simp at h; omega))
      (fun g hm => XU.guard_sub hm)
      (fun g hm => (XU.guard_mem hm).elim .inl fun h => .inr (by simp at h; omega)) ?_
    rw [hF k (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk2]
  · simp only [xbPatch_len, xbSJ_buf, List.length_append, List.length_cons, List.length_nil] at hk1
    refine (hc.2 k (by omega) (by simpa using hk2)).congr rfl rfl ?_
    rw [xbPatch_getD (by omega), if_neg (by omega)]
  · simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    rw [hplain _ (by omega) (by omega), hF _ (by omega) (by omega), if_neg (by omega)]
    by_cases h2 : k < 2
    · rw [if_neg (by omega), if_pos (by omega)]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    · rw [if_pos (by omega), show s.buf.length + k - (s.buf.length + 2) = k - 2 by omega]
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> rfl
  · simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    rw [hplain _ (by omega) (by omega), hF _ (by omega) (by omega)]
    by_cases h1 : k < 1
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rcases (by omega : k = 0) with rfl; simp
    · rw [if_pos (by omega), show T.buf.length + k - (T.buf.length + 1) = k - 1 by omega]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> rfl

section
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
/-- **A two-armed local branch**: if `c` holds run `els`, otherwise `thn` (then jump over `els`). -/
theorem xtr_ite {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {P Pt Pe Q : Regs → Prop} {c : Nat}
    {thn els : JM Unit} (hc16 : c < 16) (ht : XAp thn) (he : XAp els) (hP : XStab P) (hQ : XStab Q)
    (tt : XTr ε I q (xbS1 c s) thn R Pt Q) (te : ∀ s', XTr ε I q s' els R Pe Q)
    (htk : ∀ f, P f → ccHolds f ((128#8 ||| BitVec.ofNat 8 c).extractLsb' 0 4) → Pe f)
    (hnt : ∀ f, P f → ¬ ccHolds f ((128#8 ||| BitVec.ofNat 8 c).extractLsb' 0 4) → Pt f) :
    XTr ε I q s (xbIte c thn els) R P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hPf
  obtain ⟨hc1, hc2, hj, hjm⟩ := xb_ite_split ht he hc hs
  have hs1 := hs.s1 c
  have XT := ht ε.i (xbS1 c s)
  have hsT := XT.stB hs1
  rw [jexec_xbIte] at hc
  simp only [jexec_xbIte, xbPatch_guards, xbPatch_len]
  generalize hT : (jexec thn ε.i (xbS1 c s)).2 = T at hc hc1 hc2 hj hjm XT hsT ⊢
  have XU := he ε.i (xbPatch (s.buf.length + 2) (xbSJ T))
  generalize hU : (jexec els ε.i (xbPatch (s.buf.length + 2) (xbSJ T))).2 = U at hc hc2 hjm XU ⊢
  have lT := XT.len; have lU := XU.len
  simp only [xbS1_buf, xbPatch_len, xbSJ_buf, List.length_append, List.length_cons,
    List.length_nil] at lT lU
  have hsT2 : XStB (xbPatch (s.buf.length + 2) (xbSJ T)) :=
    ⟨fun f hm => by have := hsT.1 f hm; simp; omega, fun g hm => by have := hsT.2.1 g hm; simp; omega,
      fun t => by have := hsT.2.2 t; simp [xbPatch, xbSJ] at this ⊢; omega⟩
  have hend := (hc.2 (U.buf.length - 1) (by omega) (by simp; omega)).1
  have hcfg := hr.1.1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    have hPg := hP _ _ hgpr hzf hsf hpf hcf hof hzmm hPf
    split at hrip
    · have T1 := te _ E Φ _ (by rw [hU]; exact hc2) hsT2 hfit hlen hq hr' (by
        rw [hrip, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) (by omega)]
        simp) (htk _ hPg (by
          simp only [BitVec.reduceOr, BitVec.reduceExtractLsb', ccHolds_o, ccHolds_no, ccHolds_b, ccHolds_ae,
            ccHolds_e, ccHolds_ne, ccHolds_be, ccHolds_a, ccHolds_s, ccHolds_ns, ccHolds_p, ccHolds_np,
            ccHolds_l, ccHolds_ge, ccHolds_le, ccHolds_g, hzf, hsf, hpf, hcf, hof]
          assumption))
      rw [hU] at T1
      iapply T1 $$ Hc HR HK
    · have T1 := tt E Φ _ (by rw [hT]; exact hc1) hs1 hfit hlen hq hr' (by simp [hrip]) (hnt _ hPg (by
          simp only [BitVec.reduceOr, BitVec.reduceExtractLsb', ccHolds_o, ccHolds_no, ccHolds_b, ccHolds_ae,
            ccHolds_e, ccHolds_ne, ccHolds_be, ccHolds_a, ccHolds_s, ccHolds_ns, ccHolds_p, ccHolds_np,
            ccHolds_l, ccHolds_ge, ccHolds_le, ccHolds_g, hzf, hsf, hpf, hcf, hof]
          assumption))
      rw [hT] at T1
      iapply T1 $$ Hc HR
      isplit
      · iintro %hne
        icases HK with ⟨HD, -⟩
        iapply HD $$ %(fun h => hne (List.eq_nil_iff_forall_not_mem.2 fun g hm =>
          List.eq_nil_iff_forall_not_mem.1 h g (XU.guard_sub hm)))
      · iintro %g1 %⟨hr1, hrip1, hQ1⟩ HR
        have hcfg1 := hr1.1.1
        xjstep Hc hjm
        have hr2 := xb_regs_same hr1 hcfg hgpr
        icases HK with ⟨-, HK⟩
        iapply HK $$ %f %⟨hr2, by
          rw [hrip, show T.buf.length + 5 = T.buf.length + 1 + 4 by omega, xb_jpc_rel _ (by omega) (by omega)],
          hQ _ _ hgpr hzf hsf hpf hcf hof hzmm hQ1⟩ HR
end

end SafeJIT.X86.Jit
