import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.Helpers

/-! Bounds on how much a compiler action appends to the code buffer (`XGrow`), for the room
hypotheses of the callees (group q6). -/

namespace SafeJIT.X86.Jit

/-- `m` appends at most `k` bytes. -/
def XGrow {α} (k : Nat) (m : JM α) : Prop := ∀ i s, (jexec m i s).2.buf.length ≤ s.buf.length + k

theorem xgrow_of {α} {k K : Nat} {m : JM α} (h : XGrow k m) (hk : k ≤ K) : XGrow K m :=
  fun i s => by have := h i s; omega

theorem xgrow_bind {α β} {a b : Nat} {m : JM α} {f : α → JM β} (h1 : XGrow a m) (h2 : ∀ x, XGrow b (f x)) :
    XGrow (a + b) (m >>= f) := fun i s => by
  rw [jexec_bind]; have := h1 i s; have := h2 (jexec m i s).1 i (jexec m i s).2; omega

theorem xgrow_seq {β} {a b : Nat} {m : JM Unit} {f : JM β} (h1 : XGrow a m) (h2 : XGrow b f) :
    XGrow (a + b) (m *> f) := fun i s => by
  have := xgrow_bind (f := fun _ => f) h1 (fun _ => h2) i s
  exact this

theorem xgrow_ite {α} {a b : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : XGrow a m1) (h2 : XGrow b m2) :
    XGrow (max a b) (if c then m1 else m2) := fun i s => by
  split
  · have := h1 i s; omega
  · have := h2 i s; omega

theorem xgrow_pure {α} (x : α) : XGrow 0 (pure x : JM α) := fun _ _ => by simp
theorem xgrow_read : XGrow 0 (read : JM JIn) := fun _ _ => by simp
theorem xgrow_get : XGrow 0 (get : JM JS) := fun _ _ => by simp
theorem xgrow_modify {g : JS → JS} (h : ∀ s, (g s).buf = s.buf) : XGrow 0 (modify g : JM Unit) :=
  fun _ s => by show (g s).buf.length ≤ _; rw [h]; omega
theorem xgrow_fail : XGrow 0 fail := xgrow_modify (fun _ => rfl)
theorem xgrow_put8 (b : BitVec 8) : XGrow 1 (put8 b) := fun _ _ => by simp
theorem xgrow_put32 (v : BitVec 32) : XGrow 4 (put32 v) := fun _ _ => by simp [le32]
theorem xgrow_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    XGrow 10 (emit pfx w opc reg mem rm disp) := fun i s => Sep.xg_emit_len pfx w opc reg mem rm disp i s
theorem xgrow_LI (d : Nat) (v : Int) : XGrow 14 (LI d v) := fun i s => by
  rw [jexec_LI]; have := Sep.xg_liB_len d v; simp only [List.length_append]; omega
theorem xgrow_MOV (d s : Nat) : XGrow 10 (MOV d s) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_MOV32 (d s : Nat) : XGrow 10 (MOV32 d s) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_MOVSXD (d s : Nat) : XGrow 10 (MOVSXD d s) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_LOAD (d b : Nat) (o : Int) : XGrow 10 (LOAD d b o) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_LOAD32 (d b : Nat) (o : Int) : XGrow 10 (LOAD32 d b o) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_STORE (b : Nat) (o : Int) (r : Nat) : XGrow 10 (STORE b o r) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_ALU (op w d s : Nat) : XGrow 10 (ALU op w d s) := xgrow_emit _ _ _ _ _ _ _
theorem xgrow_CALL_ABS (a : BitVec 64) : XGrow 8 (CALL_ABS a) := fun i s => by
  rw [jexec_CALL_ABS]; simp only [emitAbsB, List.length_append]; split <;> simp [le32]
theorem xgrow_spillN : ∀ l n, XGrow (10 * n) (spillN l n)
  | _, 0 => xgrow_pure ()
  | l, n + 1 => xgrow_of (xgrow_bind (xgrow_emit _ _ _ _ _ _ _) fun _ => xgrow_spillN (l + 1) n)
      (by omega)
theorem xgrow_spillLocals : XGrow 40 spillLocals := fun i s => by
  unfold spillLocals nlreg
  simp only [jexec_bind, jexec_read, jexec_pure]
  have := xgrow_spillN 0 (min i.fc.nlocals NLREG) i s
  have : min i.fc.nlocals NLREG ≤ 4 := Nat.min_le_right _ _
  omega
theorem xgrow_callHelper (h : Nat) : XGrow 48 (callHelper h) :=
  xgrow_bind xgrow_spillLocals fun _ => xgrow_bind xgrow_read fun _ => xgrow_CALL_ABS _
theorem xgrow_len : XGrow 0 len := fun _ s => Nat.le_refl s.buf.length
theorem xgrow_stypeAt (k : Int) : XGrow 0 (stypeAt k) := fun _ s => Nat.le_refl s.buf.length
theorem xgrow_SHIFTI (kind w r sh : Nat) : XGrow 11 (SHIFTI kind w r sh) :=
  xgrow_bind (xgrow_emit _ _ _ _ _ _ _) fun _ => xgrow_put8 _
theorem xgrow_ALUI (op w d : Nat) (imm : Int) : XGrow 14 (ALUI op w d imm) := by
  unfold ALUI
  exact xgrow_of (xgrow_ite (xgrow_bind (xgrow_emit _ _ _ _ _ _ _) fun _ => xgrow_put8 _)
    (xgrow_bind (xgrow_emit _ _ _ _ _ _ _) fun _ => xgrow_put32 _)) (by omega)
theorem xgrow_jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl
theorem xgrow_branchFwd (cc : Option Nat) : XGrow 6 (branchFwd cc) := fun i s => by
  cases cc <;> simp [branchFwd, jexec_bind, len, le32, xgrow_jexec_map]
theorem xgrow_deoptIf (cc : Option Nat) : XGrow 6 (deoptIf cc) := fun i s => by
  unfold deoptIf
  simp only [jexec_bind, jexec_get]
  split
  · have := xgrow_fail i s; omega
  · have := xgrow_branchFwd cc i s
    simp only [jexec_bind, modify, modifyGet, MonadStateOf.modifyGet, ReaderT.run]
    exact this
theorem xgrow_refine (k : Int) (t : Nat) : XGrow 0 (refine k t) := fun i s => by
  simp only [refine, jexec_bind, xgrow_jexec_map, jexec_get]
  split <;> exact Nat.le_refl _

theorem xgrow_tagOf (r : Nat) : XGrow 21 (tagOf r) :=
  xgrow_bind (xgrow_MOV _ _) fun _ => xgrow_SHIFTI _ _ _ _

/-- Prove `XGrow ?k m` by structural recursion over `m`. -/
macro "xgrow" : tactic => `(tactic| ((try dsimp only); repeat' (first
  | with_reducible exact xgrow_pure _ | with_reducible exact xgrow_read
  | with_reducible exact xgrow_get | with_reducible exact xgrow_fail
  | with_reducible exact xgrow_put8 _ | with_reducible exact xgrow_put32 _
  | with_reducible exact xgrow_emit _ _ _ _ _ _ _ | with_reducible exact xgrow_LI ..
  | with_reducible exact xgrow_MOV .. | with_reducible exact xgrow_MOV32 ..
  | with_reducible exact xgrow_MOVSXD .. | with_reducible exact xgrow_LOAD ..
  | with_reducible exact xgrow_LOAD32 .. | with_reducible exact xgrow_STORE ..
  | with_reducible exact xgrow_ALU .. | with_reducible exact xgrow_ALUI ..
  | with_reducible exact xgrow_SHIFTI .. | with_reducible exact xgrow_CALL_ABS ..
  | with_reducible exact xgrow_callHelper .. | with_reducible exact xgrow_len
  | with_reducible exact xgrow_stypeAt .. | with_reducible exact xgrow_branchFwd ..
  | with_reducible exact xgrow_deoptIf .. | with_reducible exact xgrow_refine ..
  | with_reducible exact xgrow_tagOf ..
  | (with_reducible apply xgrow_modify; intro _; exact rfl)
  | with_reducible apply xgrow_ite
  | with_reducible apply xgrow_bind
  | (intro _))))

theorem xgrow_guardArray (r : Nat) (k : Int) : XGrow 128 (guardArray r k) :=
  xgrow_of (by unfold guardArray; xgrow) (by omega)
theorem xgrow_guardInt (r : Nat) (k : Int) : XGrow 64 (guardInt r k) :=
  xgrow_of (by unfold guardInt; xgrow) (by omega)
theorem xgrow_elemAddr : XGrow 80 elemAddr := xgrow_of (by unfold elemAddr; xgrow) (by omega)
theorem xgrow_boxInt (r : Nat) : XGrow 40 (boxInt r) := xgrow_of (by unfold boxInt; xgrow) (by omega)
theorem xgrow_loadStack (r : Nat) (k : Int) : XGrow 10 (loadStack r k) := fun i s => Sep.xg_loadStack_len r k i s
theorem xgrow_storeStack (r : Nat) (k : Int) (t : Nat) : XGrow 10 (storeStack r k t) :=
  xgrow_of (by unfold storeStack stackOff setPending; xgrow) (by omega)

end SafeJIT.X86.Jit
