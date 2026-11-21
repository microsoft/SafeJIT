import SafeJITX86.Jit.XG.GetPropC
import SafeJITX86.Jit.XG.Call

/-! `gen_get_prop` (`src/x86_64/jit.c`), part D: `callHelper H_GET_PROP; patchHere done`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.call_helper_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fb74`–`0x40fba8`: `callHelper H_GET_PROP; patchHere done`. -/
theorem xgp_t {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {dn : Nat} (hm : 30 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fb74#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h12 : G0[12]! = BitVec.ofNat 64 dn)
    (hdn : dn + 4 ≤ s.buf.length) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xq6K e Φ E m c G0 0x40fba8#64 (Jit.jexec (Jit.patchHere dn) e.i (Jit.jexec (Jit.callHelper 9) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov %rbx,%rdi; mov $9,%esi; call call_helper
  xstep Hc
  xstep Hc
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fb81#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s)
    hce (by omega) (show (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 9 by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gi[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hk5' : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hk5 i hi, hfk i hi, hk i hi]
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk5' 3 (by decide), h3]
  have g12 : (f5 .GPR)[12]! = BitVec.ofNat 64 dn := by rw [hk5' 12 (by decide), h12]
  clear hgpr hcfg hrip hce hfk hk5 h4d hk
  subst hra1
  have hl3 := xq6_callHelper_len 9 e.i s
  have hl3' : s.buf.length ≤ (Jit.jexec (Jit.callHelper 9) e.i s).2.buf.length := Jit.xmono_emit 0 0 0xff 2 true 13 (9 * 8) e.i s
  generalize hs3 : (Jit.jexec (Jit.callHelper 9) e.i s).2 = s3 at *
  replace h45 : (f5 .GPR)[4]! = c := by rw [h45]; bv_omega
  rw [show m - 1 + 1 = m by omega]
  ihave ⟨%hL, Hlen, Cl⟩ := xgW_len $$ HW
  generalize hG5 : f5 .GPR = G5 at *
  -- mov 0x10(%rbx),%edi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s3.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s3.buf.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- lea 0x4(%r12),%eax; xor %ecx,%ecx; sub %eax,%edi; movslq %r12d,%rax
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f5 0 = BitVec.ofNat 32 (dn + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hx7 : gpr32 f5 7 = BitVec.ofNat 32 s3.buf.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx0, hx7] at hgpr
  have hx12 : gpr32 f5 12 = BitVec.ofNat 32 dn := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx12, cs_sext_ofNat (by omega)] at hgpr
  ihave HW := Cl $$ Hlen
  iapply xp_patch (ca := 0x40f9a0#64) (C := xgpCode) (h := 0x40fb90#64) (nz := dn) (by simp [xpPH]) hcfg hrip
    (by xreg; exact g3) (by xreg) (by xreg; rfl) ?_ (by omega) $$ Hc HW
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← xp_rel dn s3.buf.length (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  iintro %f' %⟨hcfg', hrip', hk'⟩ HW
  iapply K $$ %f' %⟨hcfg', by rw [hrip']; rfl, ?_, ?_⟩ HW
  · rw [hk' 4 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h45
  · intro i hi
    have hi' : i ∈ xpKeep := by
      simp only [calleeSaved, xpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hk' i hi', hgpr, ← hk5' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]

end SafeJIT.X86.Sep
