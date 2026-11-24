import SafeJIT.RV.Jit.Intf.Step
import SafeJIT.RV.Jit.Intf.Inv

set_option linter.unusedSectionVars false

/-!
# The code of a step of the main loop

What the final code holds in the region compiled by one step of the main loop: the code of
`genInsn` (with guards pointing to the deopt stub and jumps to bytecode pcs patched), followed by
the deopt stub if there are guards.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

theorem extract_ofInt (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofInt 64 (n : Int)).extractLsb' 0 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show ((n : Int) % (2 ^ 64 : Nat)).toNat = n by omega]

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_exit.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]

spec_holds wp_stub := by
  iintro #Hj R
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_pure $$ Hj
  obtain ⟨-, hfc, hwf, -⟩ := hp
  have hlen : ε.i.fc.len ≤ 65535 := hfc ▸ hwf.2.1
  have hst : (st.length : Int) < 2 ^ 15 := hd ▸ depthAt_lt _ _
  rw [Seg.append, Seg.append] at hC
  obtain ⟨⟨h0, h1⟩, h2⟩ := hC
  iapply (wp_li (show T0 < 32 by decide) (by decide) pc (by omega) (by omega) h0 hr.1) $$ Hc
  inext
  iapply (wp_li (show T1 < 32 by decide) (by decide) _ (by omega) (by omega) h1
    (by rw [updX_ne _ _ _ _ (by decide)]; exact hr.1)) $$ Hc
  inext
  have h2' : (compile ε.i).buf[q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length]? =
      some (jalInstr (rg 0) (poff (q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length)
        (proCode ε.i).length)).encode := by
    have := (Seg.cons.1 h2).1
    rw [encJ_eq _ (by decide), List.length_append, ← Nat.add_assoc] at this
    exact this
  iapply (wp_jit_j h2' ho1 ho2) $$ Hc
  inext
  iapply (wp_exit (ls := ls) (st := st) (pc := pc) ((hr.upd (by decide) _).upd (by decide) _) hf
    (hfc ▸ hpc) (hfc ▸ hd) (hfc ▸ hls) ?_ ?_ hR) $$ Hj R
  · rw [updX_ne _ _ _ _ (by decide), updX_same _ _ _ (by decide)]; exact extract_ofInt pc (by omega)
  · rw [updX_same _ _ _ (by decide), hd]; exact extract_ofInt _ (by omega)

end

end SafeJIT.Jit
