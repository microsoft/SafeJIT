import SafeJIT.RV.Jit.StepSt
import SafeJIT.RV.Jit.Size
import SafeJIT.RV.Jit.Intf.Dispatch

/-!
# The model of `gen_step`, split as the binary does it

`genBody` as the flush and snapshot before the op (`bodyHd`) and the rest (`bodyTl`), for any
state; the bounds that the calls in `gen_step` need.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

/-- `genBody` up to the op: the flush of the slots the op can't take pending and the snapshot. -/
def bodyHd (pc op : Nat) (d : Int) : JM Unit := do
  let keep ← virtKeep pc op d
  modify fun s => { s with virt := decide (0 ≤ keep) }
  flushBelow (d - keepC keep)
  modify fun s => { s with spb := s.pb }
  snapN (← get).pb (min (d - (← get).pb).toNat NPOOL)

/-- The state after `genInsn`, the reset of the pending base and the flush before a merge point. -/
def bodyS3 (pc op : Nat) (d : Int) (i : JIn) (sP : JS) : JS :=
  let r := exec (genInsn pc op d) i sP
  let s2 := if !r.2.virt then { r.2 with pb := INT_MAX } else r.2
  let nx := pc + opSize op + r.1
  if nx < i.fc.len ∧ i.tgts.getD nx 0 ≠ 0 then (exec (flushBelow (i.fc.depthAt nx)) i s2).2 else s2

theorem genBody_split (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    exec (genBody pc op d) i s =
      let sP := (exec (bodyHd pc op d) i s).2
      ((exec (genInsn pc op d) i sP).1, (exec (genStub pc) i (bodyS3 pc op d i sP)).2) := by
  simp only [genBody, bodyHd, bodyS3, exec_bind, exec_read, exec_get, exec_modify, exec_ite, exec_pure]
  generalize exec (virtKeep pc op d) i s = K
  obtain ⟨k, K⟩ := K
  dsimp only
  rw [show (if (if k < 0 then 0 else k) > ((NPOOL - 2 : Nat) : Int) then ((NPOOL - 2 : Nat) : Int)
      else if k < 0 then 0 else k) = keepC k from rfl]
  generalize exec (genInsn pc op d) i _ = R
  obtain ⟨x, R⟩ := R
  dsimp only
  by_cases h1 : (!R.virt) = true
  · rw [if_pos h1, if_pos h1]
    (try simp only [exec_bind, exec_modify, exec_pure])
    split <;> rfl
  · rw [if_neg h1, if_neg h1]
    (try simp only [exec_pure])
    split <;> rfl

/-- The state at the start of the op. -/
theorem bodyHd_exec (pc op : Nat) (d : Int) (i : JIn) (t : JS) (hd : 0 ≤ d) (hd' : d < 2 ^ 16)
    (hnl : i.fc.nlocals < 2 ^ 20) :
    let k := (exec (virtKeep pc op d) i t).1
    let pb1 := if (t.pb : Int) < d - keepC k then (d - keepC k).toNat else t.pb
    let c := min (d - pb1).toNat NPOOL
    (exec (bodyHd pc op d) i t).2 = { t with
      buf := t.buf ++ flushW i.fc.nlocals t.pkind t.parg t.pb (min (d - keepC k - t.pb).toNat NPOOL),
      virt := decide (0 ≤ k), pb := pb1, spb := pb1,
      spk := snapL t.pkind 0 pb1 pb1 c t.spk, spa := snapL t.parg 0 pb1 pb1 c t.spa } := by
  have hk := St.keepC_nonneg (exec (virtKeep pc op d) i t).1
  have hk6 := keepC_le (exec (virtKeep pc op d) i t).1
  have e := exec_virtKeep pc op d i t
  simp only [bodyHd, exec_bind, exec_get, exec_modify]
  generalize exec (virtKeep pc op d) i t = K at e hk hk6
  obtain ⟨k, K⟩ := K
  dsimp only at e hk hk6 ⊢
  subst e
  rw [exec_flushBelow i _ _ (fun _ => by omega), exec_snapN]

/-- `virtKeep`'s result is at most the depth. -/
theorem vkF_le {i : JIn} {sty : List Nat} {pc op : Nat} {d : Nat}
    (hj : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE → 1 ≤ d) (hb : isBinop op = true → 2 ≤ d) :
    vkF i sty pc op d ≤ d := by
  unfold vkF
  repeat' split
  all_goals first | omega | (have := hb ‹_›; omega) | (have := hj ‹_›; omega)

theorem keepC_le_d {i : JIn} {sty : List Nat} {pc op : Nat} {d : Nat}
    (hj : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE → 1 ≤ d) (hb : isBinop op = true → 2 ≤ d) :
    keepC (vkF i sty pc op d) ≤ d := by
  have := vkF_le (i := i) (sty := sty) (pc := pc) hj hb
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega

/-- The pops of a conditional jump and a binop. -/
theorem instWF_pops {m : FnCode} {pc d : Nat} (h : m.InstWF pc d) :
    (m.byte pc = Op.JMP_IF_FALSE ∨ m.byte pc = Op.JMP_IF_TRUE → 1 ≤ d) ∧
    (isBinop (m.byte pc) = true → 2 ≤ d) := by
  obtain ⟨-, -, hp, -⟩ := h
  constructor
  · intro hj; unfold FnCode.effect at hp
    rcases hj with hj | hj <;> simp only [hj, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CONST, Op.GET_LOCAL,
      Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.RETURN] at hp <;> simp at hp <;> omega
  · intro hb; unfold FnCode.effect at hp
    simp only [isBinop, Op.ADD, Op.SNE, decide_eq_true_eq] at hb
    simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
      Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE] at hp
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hp
    exact hp

/-- The next instruction after a reachable one (with a fused jump) is reachable, if in the code. -/
theorem nx_depth {i : JIn} {pc : Nat} {s : JS} (hw : i.fc.CodeWF) (hd : 0 ≤ i.fc.depthAt pc)
    (hn : pc + opSize (i.fc.byte pc) + (exec (genInsn pc (i.fc.byte pc) (i.fc.depthAt pc)) i s).1 < i.fc.len) :
    0 ≤ i.fc.depthAt (pc + opSize (i.fc.byte pc) + (exec (genInsn pc (i.fc.byte pc) (i.fc.depthAt pc)) i s).1) := by
  have hI := hw.2.2.2.2.2 pc hd
  by_cases hf : isBinop (i.fc.byte pc) ∧ fbAt i pc ≠ 0 ∧ binFused i pc (i.fc.byte pc)
  · obtain ⟨hb, hfb, hu⟩ := hf
    rw [exec_BinF hb hfb hu] at hn ⊢
    dsimp only at hn ⊢
    have h1 : opSize (i.fc.byte pc) = 1 := by
      have hb' := hb
      simp only [isBinop, Op.ADD, Op.SNE, decide_eq_true_eq] at hb'
      simp only [opSize, opArgBytes]; split
      · omega
      · split <;> omega
    have hu' := hu
    unfold binFused at hu'
    obtain ⟨-, hlt, -, -⟩ := hu'
    have hd1 : 0 ≤ i.fc.depthAt (pc + 1) := by
      have := hI.2.2.2.2.2.2.2.2.2.2.2; rw [h1] at this; exact this hlt
    have hI1 := hw.2.2.2.2.2 (pc + 1) hd1
    have := hI1.2.2.2.2.2.2.2.2.2.2.2
    rw [h1] at hn ⊢
    have e : pc + 1 + (1 + opArgBytes (i.fc.byte (pc + 1))) = pc + 1 + opSize (i.fc.byte (pc + 1)) := by
      unfold opSize; omega
    rw [e] at hn ⊢
    exact this hn
  · rw [genInsn_ret0 hf] at hn ⊢
    exact hI.2.2.2.2.2.2.2.2.2.2.2 hn

/-- A reachable depth is at most `maxStack`. -/
theorem depth_ms {m : FnCode} {pc : Nat} (hw : m.CodeWF) (hd : 0 ≤ m.depthAt pc) :
    (m.depthAt pc).toNat ≤ m.maxStack :=
  (hw.2.2.2.2.2 pc hd).2.2.2.1

/-- After `preInsn`, nothing above the depth is pending. -/
theorem preInsn_pb_le (pc : Nat) (i : JIn) (s : JS) (hd : 0 ≤ i.fc.depthAt pc) :
    ((preInsn pc i s).pb : Int) ≤ i.fc.depthAt pc := by
  rw [preInsn_pb]; split
  · omega
  · split <;> omega

end SafeJIT.Jit
