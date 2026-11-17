import SafeJITX86.Jit.XBinTy
import SafeJITX86.Jit.XBinRes
import SafeJITX86.Jit.Intf.XCall

/-! # x86 JIT: running the pieces of an instruction's code

Storing the result into the VM stack, deoptimizing through the stub, the bound on the VM stack's
size. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- The VM stack lies within the 8 MiB stack area. -/
theorem xb_res_hN {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}
    (h : ε.a.toNat + 8 * ε.N = ε.Ee.toNat) :
    xjRes ε Φ ls st ⊢ ⌜8 * ε.N ≤ 0x800000⌝ ∗ xjRes ε Φ ls st := by
  unfold xjRes xjRes0 xjKontR
  iintro ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, H8, H9, ⟨%hk, Hr, Hko⟩⟩, H11⟩
  isplitr; · ipureintro; omega
  iframe
  ipureintro; exact ⟨hN, hk⟩

/-- The deopt stub of the instruction serves the guards emitted so far. -/
theorem xb_kd {ε : XJEnv} {Φ : Byte → IP} {q : Nat} {s1 s2 : JS} {ls st : List (BitVec 64)}
    {E : CoPset} (hE : E = ε.msk) (h : XExt s1 s2) :
    xjKD ε Φ q s2 ls st ⊢ ⌜s1.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B q⌝ -∗ xjRes ε Φ ls st -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hE
  unfold xjKD
  iintro HD %hg
  iapply HD; ipureintro
  obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h
  rw [eg]; simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h => absurd h hg

/-- **Storing `r` into stack entry `k`**, dropping the entries above it. -/
theorem xwp_storeStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {E : CoPset} {Φ : Byte → IP} {f : Regs} {r : Nat} {k : Int} {t : Nat}
    (hrr : r < 16) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hc : XCF ε.i q s (jexec (storeStack r k t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f)
    (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (storeStack r k t) ε.i s).2.buf.length⌝ -∗
        xjRes ε Φ0 ls (st.take k.toNat ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hb : (jexec (storeStack r k t) ε.i s).2.buf = s.buf ++ stB R_SLOTS ((ε.i.fc.nlocals + k) * 8) r := by
    simp [storeStack, stackOff, jexec_bind]
  have hj : JSeg (compile ε.i).buf s.buf.length (stB R_SLOTS ((ε.i.fc.nlocals + k) * 8) r) :=
    hc.seg hb (by simp [storeStack, stackOff, jexec_bind]) (by simp [storeStack, stackOff, jexec_bind]) hs
      (by simp [stB, emitB])
  iintro #Hc #Hv HR HK
  ihave Hb := xb_res_vstk $$ HR
  icases Hb with ⟨%hlen, Hb, Hcl0⟩
  ihave HR := Hcl0 $$ Hb
  ihave Hst := xb_res_store (k := k.toNat) hk $$ HR
  icases Hst with ⟨Hp, Hcl⟩
  rw [hls]
  have L := wp_jstore (E := E) (Φ := Φ) (r := r) (base := R_SLOTS) (p := rwPerm)
    (w := st[k.toNat]) hrr (by decide) (by decide) (by omega) (by omega) hj hfit hr.1 hrip
    (by have := xb_slot_addr (nl := ε.i.fc.nlocals) hr hk0; push_cast at this ⊢; exact this) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨xb_regs_same hr hcfg1 hg1, by rw [hrip1, hb]; simp⟩
  iapply Hcl $$ Hp Hv

end

end SafeJIT.X86.Jit
