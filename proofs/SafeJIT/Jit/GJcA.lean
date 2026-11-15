import SafeJIT.Jit.GInst
import SafeJIT.Jit.FixLoop

/-! # `jit_compile`: the trajectory lemmas and the main loop -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem TL.genStep_exec (pc : Nat) (i : JIn) (s : JS) (h : TL i s) : TL i (exec (genStep pc) i s).2 := by
  have := TL.genStep_spec pc i s h
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this

/-- How far a step advances: one instruction, or a compare fused with the following branch. -/
theorem genStep_size (pc : Nat) (i : JIn) (t : JS) :
    (exec (genStep pc) i t).1.1 = opSize (i.fc.byte pc) ∨
    (opSize (i.fc.byte pc) = 1 ∧ pc + 1 < i.fc.len ∧
      (exec (genStep pc) i t).1.1 = 1 + opSize (i.fc.byte (pc + 1))) := by
  rw [genStep_exec]; split
  · left; rfl
  · simp only [postStub]
    by_cases hc : isBinop (i.fc.byte pc) ∧ fbAt i pc ≠ 0 ∧ binFused i pc (i.fc.byte pc)
    · obtain ⟨hb, hf, hbf⟩ := hc
      have hb' := hb; simp [isBinop, Op.ADD, Op.SNE] at hb'
      have h1 : opSize (i.fc.byte pc) = 1 := by
        unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
      right
      rw [exec_BinF hb hf hbf, h1]
      exact ⟨rfl, hbf.2.1, by simp [opSize]⟩
    · left; rw [genInsn_ret0 hc]; rfl

/-- Steps stay on the linear decoding and within the code. -/
theorem genStep_walk {i : JIn} (hW : i.fc.WalkWF) {pc : Nat} (t : JS) (hwk : i.fc.Walk pc)
    (hpc : pc < i.fc.len) :
    pc + (exec (genStep pc) i t).1.1 ≤ i.fc.len ∧
      (pc + (exec (genStep pc) i t).1.1 < i.fc.len → i.fc.Walk (pc + (exec (genStep pc) i t).1.1)) := by
  rcases genStep_size pc i t with e | ⟨h1, h2, e⟩ <;> rw [e]
  · exact ⟨(hW pc hwk hpc).2.1, fun _ => hwk.step hpc⟩
  · have w1 : i.fc.Walk (pc + 1) := by have := hwk.step hpc; rwa [h1] at this
    have := (hW _ w1 h2).2.1
    refine ⟨by omega, fun _ => ?_⟩
    have := w1.step h2; rwa [Nat.add_assoc] at this

theorem traj_walk {i : JIn} (hW : i.fc.WalkWF) (n : Nat) (h : (traj i n).1 < i.fc.len) :
    i.fc.Walk (traj i n).1 := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    simp only [traj] at h ⊢
    by_cases hc : (traj i n).1 < i.fc.len
    · rw [if_pos hc] at h ⊢; exact (genStep_walk hW _ (ih hc) hc).2 h
    · rw [if_neg hc] at h ⊢; exact ih h

theorem TL.startState (i : JIn) : TL i (startState i) := by
  rw [startState_eq]; simp [TL, faState]

theorem traj_TL (i : JIn) (n : Nat) : TL i (traj i n).2 := by
  induction n with
  | zero => exact TL.startState i
  | succ n ih =>
    simp only [traj]; split
    · exact TL.genStep_exec _ i _ ih
    · exact ih

theorem traj_bounds {i : JIn} (hwf : i.fc.CodeWF) (n : Nat) :
    (traj i n).2.buf.length + 200 < 2 ^ 28 ∧ (traj i n).2.deoptExit < 2 ^ 28 ∧
      (traj i n).2.epilogue < 2 ^ 28 := by
  have h1 := compile_len i n
  have h0 := compile_len i 0
  have hs := compile_size i hwf.2.2.1 (by have := hwf.2.1; omega)
  have hl := hwf.2.1
  obtain ⟨e1, e2⟩ := traj_exits i n
  have hb : (startState i).deoptExit + 3 ≤ (traj i 0).2.buf.length + 3 ∧
      (startState i).epilogue ≤ (traj i 0).2.buf.length + 3 := by
    simp only [traj]; rw [startState_eq]; simp [epiOff, deoptCode_length]; omega
  omega

theorem traj_succ_pair (i : JIn) (n : Nat) (h : (traj i n).1 < i.fc.len) :
    traj i (n + 1) = ((traj i n).1 + (exec (genStep (traj i n).1) i (traj i n).2).1.1,
      (exec (genStep (traj i n).1) i (traj i n).2).2) := by
  simp only [traj, if_pos h]

theorem traj_end (i : JIn) (n : Nat) (h : i.fc.len ≤ (traj i n).1) : (traj i n).2 = loopEnd i := by
  rw [← traj_loopEnd i n, genFrom_exec, if_neg (by omega)]

theorem genFixups_cons (a t : Nat) (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups ((a, t) :: fs)) i s).2 =
      (exec (genFixups fs) i (if s.pcMap.getD t (-1) < 0 then { s with failed := true }
        else (exec (patchTo a (s.pcMap.getD t (-1)).toNat) i s).2)).2 := by
  simp only [genFixups, exec_bind, exec_get]
  by_cases h : s.pcMap.getD t (-1) < 0
  · simp only [h, if_true, fail, exec_bind, exec_modify]
  · simp only [h, if_false, exec_bind]

/-- What the fixups loop needs to know about the state after the main loop. -/
theorem loopEnd_exit {i : JIn} (hw : i.fc.CodeWF) :
    (∀ v ∈ (loopEnd i).pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) ∧ (loopEnd i).pcMap.length < 2 ^ 28 ∧
      (loopEnd i).buf.length < 2 ^ 28 ∧
      ∀ e ∈ (loopEnd i).fix, e.2 < (loopEnd i).pcMap.length ∧ e.1 < (loopEnd i).buf.length := by
  have hl : (loopEnd i).pcMap.length = i.fc.len := by rw [loopEnd_eq]; exact (traj_pcMapOK i _).1
  have h65 := hw.2.1
  refine ⟨fun v hv => ?_, by omega, ?_, fun e he => ⟨hl ▸ loopEnd_fixLt hw e he, ?_⟩⟩
  · obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hv
    obtain ⟨v', hv', hm1, hm2⟩ := loopEnd_pcMap i (t := t) (by omega)
    rw [List.getElem?_eq_getElem ht, hvt] at hv'
    cases hv'
    by_cases h0 : 0 ≤ v
    · obtain ⟨m, -, -, rfl⟩ := hm2 h0
      have := (traj_bounds hw m).1; omega
    · omega
  · rw [loopEnd_eq]; have := (traj_bounds hw i.fc.len).1; omega
  · exact (loopEnd_fixC i 0).2.2.1 e he

theorem genFixups_len (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups fs) i s).2.buf.length = s.buf.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [genFixups_cons]
    split
    · rw [ih]
    · rw [ih, patchTo_len]

theorem compile_buf_pos (i : JIn) : 0 < (compile i).buf.length := by
  have h := compile_len i 0
  have e : (traj i 0).2 = startState i := rfl
  rw [e, startState_eq] at h
  have : 0 < (deoptCode i).length := by simp [deoptCode]
  simp at h; omega

theorem codeBytes_zeros (n : Nat) : codeBytes (List.replicate n 0) = List.replicate (4 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, codeBytes, List.flatMap_cons, ← codeBytes, ih,
      show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate]
    rfl

theorem xm_sz {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2#6) = 4 * n ∧
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n)) = n := by
  rw [sext_ofNat h2]
  constructor
  · have : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [this]; unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  · unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega

section
variable [G : EngineGS] [GDeps]

theorem fnRo_bnd {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535 ∧ fi.fc.nlocals ≤ 65535 ∧ 1 ≤ fi.fc.maxStack ∧
      fi.fc.maxStack ≤ 30001⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, h2, h3, -, -⟩, -, -, -, -, -, -, -, h8, -⟩ := h
  refine ⟨?_, h1, h2, h8, h3⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c

theorem fnRo_len {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hp, -⟩
  iexact Hp


/-- The registers `jit_compile` may have changed during its main loop. -/
abbrev jcL : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxHeartbeats 8000000 in
/-- One iteration of the main loop of `jit_compile` (`+0x94`). -/
theorem gjc_iter {e : GEnv} {Φ : Byte → IP} {n : Nat} {x y f : Nat → BitVec 64} {S : Addr} {s : JS}
    {pc : Nat} (hn : 74 ≤ n) (hn' : n < 2 ^ 60) (hj : e.j = S + 32#64) (hS : S.toNat % 16 = 0)
    (y0 : y 0 = 0) (y3 : y 3 = gpAddr) (y2 : y 2 = S) (y9 : y 9 = e.fp) (y8 : y 8 = BitVec.ofNat 64 pc)
    (hclT : Clobbers x y jcL)
    (hpc : pc < e.fi.fc.len) (hop : e.fi.fc.byte pc < Op.COUNT)
    (hnx : pc + (exec (genStep pc) e.i s).1.1 ≤ e.fi.fc.len)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 200 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e n S s -∗
      (∀ y', ⌜y' 0 = 0 ∧ y' 3 = gpAddr ∧ y' 2 = S ∧ y' 9 = e.fp ∧
          y' 8 = BitVec.ofNat 64 (pc + (exec (genStep pc) e.i s).1.1) ∧ Clobbers x y' jcL⌝ -∗
        gW e n S (exec (genStep pc) e.i s).2 -∗
        WP (AExpr.run ⟨if pc + (exec (genStep pc) e.i s).1.1 < e.fi.fc.len then &jit_compile+0x94#64
          else &jit_compile+0xac#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave %hwf := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave #Hl := gRo_len $$ Hfi
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hc : GC e z := ⟨by assumption, by assumption, by rfacts; exact hS, by rfacts; exact hj.symm⟩
  have W := w_step (Φ := Φ) (f := f) (e := e) (s := s) (pc := pc) hn hn' hc (by rfacts) hpc hop hnx hcs hti hics hTL
    hw hpl hl hde hep
  unfold GSpec at W
  iapply W $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, hres⟩ HW
  rcarry hcl
  have h10 : y1 10 = BitVec.ofNat 64 (exec (genStep pc) e.i s).1.1 := hres
  generalize hk : (exec (genStep pc) e.i s).1.1 = k at hnx h10
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [h10, y8, gSext_add (by omega), sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega),
    Nat.add_comm k pc,
    show (if decide (pc + k < e.fi.fc.len) = true then (1073805680#64 : BitVec 64) else 1073805704#64) =
      (if pc + k < e.fi.fc.len then 1073805680#64 else 1073805704#64) by
        by_cases hc : pc + k < e.fi.fc.len <;> simp [hc]]
  sl_regs z2 hz2
  rcarry hz2
  iapply K $$ %z2 %⟨by rfacts, by rfacts, by rfacts, by rfacts, by rfacts, hclT⟩ HW

set_option maxHeartbeats 4000000 in
theorem gjc_loop_aux {e : GEnv} {Φ : Byte → IP} {n : Nat} {x f : Nat → BitVec 64} {S : Addr}
    (hn : 74 ≤ n) (hn' : n < 2 ^ 60) (hj : e.j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hwf : e.fi.fc.CodeWF) (hWW : e.fi.fc.WalkWF) (k : Nat) :
    ∀ m y, e.fi.fc.len - (traj e.i m).1 ≤ k → (traj e.i m).1 < e.fi.fc.len →
    y 0 = 0 → y 3 = gpAddr → y 2 = S → y 9 = e.fp → y 8 = BitVec.ofNat 64 (traj e.i m).1 →
    Clobbers x y jcL →
    ⊢ gP e Φ -∗ gW e n S (traj e.i m).2 -∗
      (∀ y', ⌜y' 0 = 0 ∧ y' 3 = gpAddr ∧ y' 2 = S ∧ y' 9 = e.fp ∧
          y' 8 = BitVec.ofNat 64 e.fi.fc.len ∧ Clobbers x y' jcL⌝ -∗
        gW e n S (loopEnd e.i) -∗ WP (AExpr.run ⟨&jit_compile+0xac#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x94#64, y, f⟩) {{ Φ }} := by
  have hfc := e.hfc
  have hWW' : e.i.fc.WalkWF := hfc ▸ hWW
  have hwf' : e.i.fc.CodeWF := hfc ▸ hwf
  induction k with
  | zero => intro m y hk hpc; omega
  | succ k ih =>
    intro m y hk hpc y0 y3 y2 y9 y8 hcl
    have hpc' : (traj e.i m).1 < e.i.fc.len := by rw [hfc]; exact hpc
    have hwk := traj_walk hWW' m hpc'
    obtain ⟨hnx, -⟩ := genStep_walk hWW' (traj e.i m).2 hwk hpc'
    obtain ⟨b1, b2, b3⟩ := traj_bounds hwf' m
    have eq := traj_succ_pair e.i m hpc'
    have hop := (hWW' _ hwk hpc').1
    rw [hfc] at hop hnx
    iintro #HP HW K
    iapply gjc_iter hn hn' hj hS y0 y3 y2 y9 y8 hcl hpc hop hnx hcs hti hics (traj_TL e.i m)
      (traj_fixW e.i m) (by rw [(traj_pcMapOK e.i m).1, hfc]) b1 b2 b3 $$ HP HW
    iintro %y' %⟨z0, z3, z2, z9, z8, zc⟩ HW
    by_cases hlt : (traj e.i m).1 + (exec (genStep (traj e.i m).1) e.i (traj e.i m).2).1.1 < e.fi.fc.len
    · rw [if_pos hlt]
      have hL : e.i.fc.len = e.fi.fc.len := by rw [hfc]
      have := ih (m + 1) y' (by
        rw [eq]; show e.fi.fc.len - ((traj e.i m).1 + _) ≤ k
        have := (exec (genStep (traj e.i m).1) e.i (traj e.i m).2).1.2; omega) (by rw [eq]; exact hlt) z0 z3 z2 z9 (by rw [eq]; exact z8) zc
      rw [eq] at this
      iapply this $$ HP HW K
    · rw [if_neg hlt]
      have heq : (traj e.i m).1 + (exec (genStep (traj e.i m).1) e.i (traj e.i m).2).1.1 = e.fi.fc.len := by
        omega
      have hle := traj_end e.i (m + 1) (by rw [eq, hfc]; simp only; omega)
      rw [eq] at hle
      simp only at hle
      rw [hle]
      rw [heq] at z8
      iapply K $$ %y' %⟨z0, z3, z2, z9, z8, zc⟩ HW

set_option maxHeartbeats 4000000 in
/-- **The main loop** of `jit_compile` (`+0x88`), to the loop exit with `loopEnd`. -/
theorem gjc_loop {e : GEnv} {Φ : Byte → IP} {n : Nat} {x y f : Nat → BitVec 64} {S : Addr}
    (hn : 74 ≤ n) (hn' : n < 2 ^ 60) (hj : e.j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hWW : e.fi.fc.WalkWF)
    (y0 : y 0 = 0) (y3 : y 3 = gpAddr) (y2 : y 2 = S) (y9 : y 9 = e.fp)
    (hclT : Clobbers x y jcL) :
    ⊢ gP e Φ -∗ gW e n S (startState e.i) -∗
      (∀ y', ⌜y' 0 = 0 ∧ y' 3 = gpAddr ∧ y' 2 = S ∧ y' 9 = e.fp ∧ Clobbers x y' jcL⌝ -∗
        gW e n S (loopEnd e.i) -∗ WP (AExpr.run ⟨&jit_compile+0xac#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave %hwf := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave #Hl := gRo_len $$ Hfi
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [sext_ofNat (by omega), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    slt_ofNat64 (by omega) (by omega)]
  sl_regs z hz
  rcarry hz
  have hfc := e.hfc
  by_cases h0 : 0 < e.fi.fc.len
  · rw [show (if (!decide (0 < e.fi.fc.len)) = true then (1073805704#64 : BitVec 64) else 1073805680#64) =
      1073805680#64 by simp [h0]]
    have := gjc_loop_aux (Φ := Φ) (f := f) hn hn' hj hS hcs hti hics hwf.1 hWW e.fi.fc.len 0 z
      (by simp only [traj]; omega) (by simp only [traj]; omega) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) (by rw [r8]; rfl) hclT
    simp only [show (traj e.i 0).2 = startState e.i from rfl] at this
    iapply this $$ [] HW
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %y' %⟨z0, z3, z2, z9, -, zc⟩ HW
    iapply K $$ %y' %⟨z0, z3, z2, z9, zc⟩ HW
  · rw [show (if (!decide (0 < e.fi.fc.len)) = true then (1073805704#64 : BitVec 64) else 1073805680#64) =
      1073805704#64 by simp [h0]]
    have hle := traj_end e.i 0 (by rw [hfc]; simp only [traj]; omega)
    simp only [traj] at hle
    rw [hle]
    iapply K $$ %z %⟨y0, y3, y2, y9, hclT⟩ HW

end
end SafeJIT.Jit
