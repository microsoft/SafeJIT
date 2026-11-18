import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjST

/-! # `xji_case` for `SET_PROP`: the tail's model and buffer-length facts of the segments -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `callHelper H_SET_PROP; patchHere done; storeStack RAX (d - 2) t`. -/
theorem xjo10_spF_model (d t done : Nat) (hd : 2 ≤ d) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.xo10SpF ((d : Int) - 2) t done) i s).2 =
      let s' : Jit.JS := { s with
        buf := xjSet4 (s.buf ++ Jit.callMB 13 80) done (Jit.relTo done (s.buf ++ Jit.callMB 13 80).length) }
      { s' with
        buf := s'.buf ++ Jit.emitB 0 1 0x89 0 true 3 (((i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8)
        stype := s'.stype.set (d - 2) t
        ssrc := s'.ssrc.set (d - 2) (-1) } := by
  have e1 : ((d : Int) - 2).toNat = d - 2 := by omega
  have e2 : ((d : Int) - 2) = ((d - 2 : Nat) : Int) := by omega
  simp [Jit.xo10SpF, Jit.callHelper, Jit.storeStack, Jit.STORE, Jit.stackOff, Jit.patchHere, Jit.patchTo,
    Jit.jexec_bind, Jit.len, xjSet4, Jit.jexec_CALL_M, Jit.jexec_emit, Jit.H_SET_PROP, Jit.R_HELPERS,
    Jit.R_SLOTS, Jit.RAX, Jit.RBX, Jit.R13, e1, e2]

/-- The lengths of the buffers between the segments of `SET_PROP`'s code generator: the miss
branches lie inside the buffer, and the buffer only grows. -/
theorem xjo10_g44_facts {pc : Nat} {d : Int} {i : Jit.JIn} {s sB sD : Jit.JS} {rA : List Nat × Jit.JS}
    {rC rE : Nat × Jit.JS}
    (hA : Jit.jexec (Jit.xo10SpA pc d) i s = rA) (hB : (Jit.jexec Jit.xo10SpB i rA.2).2 = sB)
    (hC : Jit.jexec Jit.xo10SpC i { sB with buf := sB.buf ++ [3] } = rC)
    (hD : (Jit.jexec (Jit.xo10SpD rC.1) i rC.2).2 = sD) (hE : Jit.jexec Jit.xo10SpE i sD = rE) :
    ∃ a0 a1 a2 : Nat, rA.1 = [a0, a1, a2] ∧
      a0 + 4 ≤ rE.2.buf.length ∧ a1 + 4 ≤ rE.2.buf.length ∧ a2 + 4 ≤ rE.2.buf.length ∧
      rC.1 + 4 ≤ rC.2.buf.length ∧ rE.1 + 4 ≤ rE.2.buf.length ∧
      (s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++
        Jit.liB 6 (Jit.icAddr i pc) ++
        Jit.emitB 0 1 0x8b 2 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)).length ≤ rA.2.buf.length ∧
      rA.2.buf.length ≤ sB.buf.length ∧ 0 < sB.buf.length ∧ sB.buf.length + 1 ≤ rC.2.buf.length ∧
      rC.2.buf.length ≤ sD.buf.length ∧ sD.buf.length ≤ rE.2.buf.length ∧
      rE.2.stype = s.stype ∧ rE.2.ssrc = s.ssrc ∧ rE.2.guards = s.guards := by
  subst hA hB hC hD hE
  rw [Jit.xjo10_spA_model, xic_model]
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [Jit.xjo10_spE_model, xjo10_spD_model, Jit.xjo10_spC_model, Jit.xjo10_spB_model, xic_model,
    xicB3, xicB2, xicB1, xicL0, Jit.branchFwdB, List.length_append, List.length_cons, List.length_nil,
    Jit.le32, xjSet4, List.length_set]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | exact True.intro | rfl

variable [G : EngineGS]

theorem xjo10_styLt {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ ⌜∀ t ∈ s.stype, t < 256⌝ ∗ xjSt j pmp s := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  isplitr
  · ipureintro; exact hinv.2.2.2.2.1
  have e0 : ({ s with stype := s.stype, ssrc := s.ssrc, ltype := s.ltype } : Jit.JS) = s := rfl
  rw [← e0]
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv
  iframe

end SafeJIT.X86.Sep
