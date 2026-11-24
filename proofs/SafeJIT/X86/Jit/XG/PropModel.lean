import SafeJIT.X86.Jit.XG.Grow

/-! `gen_get_prop`/`gen_set_prop`: the model's branch fields lie inside the code when patched
(the code buffer only grows). -/

namespace SafeJIT.X86.Jit

/-- `m` does not shrink the code buffer. -/
def XMono {α} (m : JM α) : Prop := ∀ i s, s.buf.length ≤ (jexec m i s).2.buf.length

theorem XMono.bind {α β} {m : JM α} {k : α → JM β} (h1 : XMono m) (h2 : ∀ a, XMono (k a)) :
    XMono (m >>= k) := fun i s => by
  rw [jexec_bind]; exact Nat.le_trans (h1 i s) (h2 _ i _)
theorem XMono.pure {α} (a : α) : XMono (Pure.pure a : JM α) := fun _ _ => Nat.le_refl _
theorem XMono.ite {α} {c : Prop} [Decidable c] {a b : JM α} (ha : XMono a) (hb : XMono b) :
    XMono (if c then a else b) := by split <;> assumption

theorem xmono_put8 (b : BitVec 8) : XMono (put8 b) := fun _ _ => by simp
theorem xmono_put32 (v : BitVec 32) : XMono (put32 v) := fun _ _ => by simp
theorem xmono_put64 (v : BitVec 64) : XMono (put64 v) := by
  unfold put64; exact XMono.bind (xmono_put32 _) fun _ => xmono_put32 _
theorem xmono_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    XMono (emit pfx w opc reg mem rm disp) := fun i s => by rw [jexec_emit]; simp
theorem xbf_jexec (cc : Option Nat) (i : JIn) (s : JS) :
    jexec (branchFwd cc) i s = (s.buf.length + (match cc with | none => 1 | some _ => 2),
      { s with buf := s.buf ++ (match cc with | none => [0xe9] | some c => [0x0f, BitVec.ofNat 8 (0x80 ||| c)]) ++ le32 0 }) := by
  cases cc <;> simp [branchFwd, jexec_bind, len, le32, xgrow_jexec_map]
theorem xmono_branchFwd (cc : Option Nat) : XMono (branchFwd cc) := fun i s => by
  rw [xbf_jexec]; simp
theorem xmono_patchHere (a : Nat) : XMono (patchHere a) := fun i s => by
  change _ ≤ ((((s.buf.set a _).set (a + 1) _).set (a + 2) _).set (a + 3) _).length
  simp
theorem xmono_patchAll : ∀ gs : List Nat, XMono (patchAll gs)
  | [] => XMono.pure ()
  | g :: gs => XMono.bind (xmono_patchHere g) fun _ => xmono_patchAll gs
theorem xmono_SHIFTI (k w r sh : Nat) : XMono (SHIFTI k w r sh) :=
  XMono.bind (xmono_emit _ _ _ _ _ _ _) fun _ => xmono_put8 _
theorem xmono_ALUI (op w d : Nat) (imm : Int) : XMono (ALUI op w d imm) :=
  XMono.ite (XMono.bind (xmono_emit _ _ _ _ _ _ _) fun _ => xmono_put8 _) (XMono.bind (xmono_emit _ _ _ _ _ _ _) fun _ => xmono_put32 _)
theorem xmono_MOV (d r : Nat) : XMono (MOV d r) := xmono_emit _ _ _ _ _ _ _
theorem xmono_LOAD (d b : Nat) (o : Int) : XMono (LOAD d b o) := xmono_emit _ _ _ _ _ _ _
theorem xmono_LOAD32 (d b : Nat) (o : Int) : XMono (LOAD32 d b o) := xmono_emit _ _ _ _ _ _ _
theorem xmono_STORE (b : Nat) (o : Int) (r : Nat) : XMono (STORE b o r) := xmono_emit _ _ _ _ _ _ _
theorem xmono_ALU (op w d r : Nat) : XMono (ALU op w d r) := xmono_emit _ _ _ _ _ _ _
theorem xmono_TEST (w a b : Nat) : XMono (TEST w a b) := xmono_emit _ _ _ _ _ _ _
theorem xmono_CALL_ABS (a : BitVec 64) : XMono (CALL_ABS a) := fun i s => by
  rw [jexec_CALL_ABS]; simp only [emitAbsB, List.length_append]; split <;> simp
theorem xmono_spillN : ∀ l n, XMono (spillN l n)
  | _, 0 => XMono.pure ()
  | l, n + 1 => XMono.bind (xmono_emit _ _ _ _ _ _ _) fun _ => xmono_spillN (l + 1) n
theorem xmono_callHelper (h : Nat) : XMono (callHelper h) := fun i s => by
  unfold callHelper spillLocals nlreg
  simp only [jexec_bind, jexec_read, jexec_pure]
  exact Nat.le_trans (xmono_spillN _ _ i s) (xmono_CALL_ABS _ i _)
theorem xmono_tagOf (r : Nat) : XMono (tagOf r) := XMono.bind (xmono_emit _ _ _ _ _ _ _) fun _ => xmono_SHIFTI _ _ _ _

/-- The field of `branchFwd` is its last four bytes. -/
theorem xbf_pos (cc : Option Nat) (i : JIn) (s : JS) :
    (jexec (branchFwd cc) i s).1 + 4 = (jexec (branchFwd cc) i s).2.buf.length := by
  rw [xbf_jexec]; cases cc <;> simp [le32] <;> omega

theorem xmono_le {α} {m : JM α} (h : XMono m) {a : Nat} {i : JIn} {s : JS} (ha : a ≤ s.buf.length) :
    a ≤ (jexec m i s).2.buf.length := Nat.le_trans ha (h i s)

/-- The positions `m` returns are fields inside the code, given that those of `A` are. -/
def XPos (m : JM (List Nat)) (A : List Nat) : Prop :=
  ∀ i s, (∀ a ∈ A, a + 4 ≤ s.buf.length) → ∀ x ∈ (jexec m i s).1, x + 4 ≤ (jexec m i s).2.buf.length

theorem xpos_pure {L A : List Nat} (h : ∀ x ∈ L, x ∈ A) : XPos (pure L) A := fun i s hA x hx => by
  simp only [jexec_pure] at hx ⊢; exact hA x (h x hx)

theorem xpos_seq {m : JM Unit} {k : JM (List Nat)} {A : List Nat} (h1 : XMono m) (h2 : XPos k A) :
    XPos (m >>= fun _ => k) A := fun i s hA => by
  rw [jexec_bind]; exact h2 i _ fun a ha => Nat.le_trans (hA a ha) (h1 i s)

theorem xpos_bf {cc : Option Nat} {k : Nat → JM (List Nat)} {A : List Nat} (h : ∀ g, XPos (k g) (g :: A)) :
    XPos (branchFwd cc >>= k) A := fun i s hA => by
  rw [jexec_bind]
  refine h _ i _ fun a ha => ?_
  rcases List.mem_cons.1 ha with rfl | ha
  · exact Nat.le_of_eq (xbf_pos _ _ _)
  · exact Nat.le_trans (hA a ha) (xmono_branchFwd cc i s)

/-- The miss branches of `genIcCheck` lie inside its code. -/
theorem xic_ms (obj ic : Nat) (i : JIn) (s : JS) :
    ∀ g ∈ (jexec (genIcCheck obj ic) i s).1, g + 4 ≤ (jexec (genIcCheck obj ic) i s).2.buf.length := by
  have : XPos (genIcCheck obj ic) [] := by
    unfold genIcCheck
    refine xpos_seq (xmono_tagOf _) (xpos_seq (xmono_ALUI _ _ _ _) (xpos_bf fun g1 => ?_))
    refine xpos_seq (xmono_MOV _ _) (xpos_seq (xmono_SHIFTI _ _ _ _) (xpos_seq (xmono_SHIFTI _ _ _ _) ?_))
    refine xpos_seq (xmono_LOAD32 _ _ _) (xpos_seq (xmono_ALUI _ _ _ _) (xpos_bf fun g2 => ?_))
    refine xpos_seq (xmono_LOAD _ _ _) (xpos_seq (xmono_LOAD _ _ _) (xpos_seq (xmono_ALU _ _ _ _) ?_))
    refine xpos_bf fun g3 => xpos_pure ?_
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega
  exact this i s (by simp)

end SafeJIT.X86.Jit
