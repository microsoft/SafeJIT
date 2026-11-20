import SafeJITX86.Jit.XOpRes
import SafeJITX86.Jit.Intf.XOps

set_option linter.unusedSectionVars false

/-! # x86 JIT: simple non-arithmetic opcodes

`spec_holds` proofs for POP, DUP2, GET/SET_LOCAL, GET/SET_GLOBAL and CONST
(interfaces in `Jit/Intf/XOps.lean`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_POP (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.POP d) i s).2 = s := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_map]

theorem xo_ex_GET_LOCAL (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.GET_LOCAL d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_SLOTS (i.fc.u16 (pc + 1) * 8) ++ stB R_SLOTS ((i.fc.nlocals + d) * 8) T0,
      stype := s.stype.set d.toNat (s.ltype.getD (i.fc.u16 (pc + 1)) 0),
      ssrc := s.ssrc.set d.toNat (i.fc.u16 (pc + 1)) } := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_bind, jexec_map, stackOff, localOff]

theorem xo_ex_SET_LOCAL (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.SET_LOCAL d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_SLOTS ((i.fc.nlocals + (d - 1)) * 8) ++ stB R_SLOTS (i.fc.u16 (pc + 1) * 8) T0,
      ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
        if (k : Int) < d - 1 ∧ s.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s.ssrc.getD k (-1),
      ltype := s.ltype.set (i.fc.u16 (pc + 1)) (s.stype.getD (d - 1).toNat 0) } := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_bind, jexec_map, stackOff, localOff, loadStack]

theorem xo_ex_GET_GLOBAL (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.GET_GLOBAL d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_GLOBALS (i.fc.u16 (pc + 1) * 8) ++ stB R_SLOTS ((i.fc.nlocals + d) * 8) T0,
      stype := s.stype.set d.toNat AT_UNKNOWN, ssrc := s.ssrc.set d.toNat (-1) } := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_bind, jexec_map, stackOff, storeStack]

theorem xo_ex_SET_GLOBAL (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.SET_GLOBAL d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_SLOTS ((i.fc.nlocals + (d - 1)) * 8) ++ stB R_GLOBALS (i.fc.u16 (pc + 1) * 8) T0 } := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_bind, jexec_map, stackOff, loadStack]

theorem xo_ex_DUP2 (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.DUP2 d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_SLOTS ((i.fc.nlocals + (d - 2)) * 8) ++ stB R_SLOTS ((i.fc.nlocals + d) * 8) T0 ++
        ldB T0 R_SLOTS ((i.fc.nlocals + (d - 1)) * 8) ++ stB R_SLOTS ((i.fc.nlocals + (d + 1)) * 8) T0,
      stype := (s.stype.set d.toNat (s.stype.getD (d - 2).toNat 0)).set (d + 1).toNat
        ((s.stype.set d.toNat (s.stype.getD (d - 2).toNat 0)).getD (d - 1).toNat 0),
      ssrc := (s.ssrc.set d.toNat (s.ssrc.getD (d - 2).toNat (-1))).set (d + 1).toNat
        ((s.ssrc.set d.toNat (s.ssrc.getD (d - 2).toNat (-1))).getD (d - 1).toNat (-1)) } := by
  simp +decide [genInsn, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genDup2, genDup, genConst, jexec_bind, jexec_map, stackOff, loadStack]

/-- The type `CONST` records for the constant `v`. -/
def xoCT (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
  else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN

theorem xo_cf_CONST : collectsFeedback Sep.Op.CONST = false := by decide

theorem xo_ex_CONST (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc Sep.Op.CONST d) i s = (0, (jexec (do
      LI T0 (constVal (i.consts.getD (i.fc.u16 (pc + 1)) 0)).toInt
      storeStack T0 d (xoCT (i.consts.getD (i.fc.u16 (pc + 1)) 0))) i s).2) := by
  simp only [genInsn, xo_cf_CONST, Bool.false_eq_true, false_and, if_false, if_true, jexec_bind]
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [hrd, xoCT]
  rfl

section
variable [G : EngineGS] [HG : HeapGS]

theorem xo_ctx {ε : XJEnv} {Φ : Byte → IP} :
    xjCtx ε Φ ⊢ ⌜x86JitIn ε.fi ε.i ∧ x86JitFits ε.B (compile ε.i).buf.length ∧
      ε.fi.fc.nlocals + ε.fi.fc.maxStack ≤ ε.N ∧ ε.a.toNat + 8 * ε.N = ε.Ee.toNat⌝ ∗
      codeAt ε.B (compile ε.i).buf := by
  unfold xjCtx
  iintro ⟨%h, #Hc, -⟩
  isplitr
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · iexact Hc

theorem xo_ty_loc {s : JS} {ls st : List (BitVec 64)} {j : Nat} (hj : j < ls.length) :
    xtyOk (G := G) (HG := HG) s ls st ⊢ □ xtyV (s.ltype.getD j 0) ls[j] := by
  unfold xtyOk
  iintro ⟨-, -, #Hl⟩
  imodintro
  iapply Hl; ipureintro; simp

theorem xo_ty_stk {s : JS} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xtyOk (G := G) (HG := HG) s ls st ⊢ □ xtyV (s.stype.getD k 0) st[k] := by
  unfold xtyOk
  iintro ⟨-, #Hs, -⟩
  imodintro
  iapply Hs; ipureintro; simp

/-- **Pushing `r`** (`mov [r_slots + 8 (nlocals + |st|)], r`). -/
theorem xo_wp_push {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {r n : Nat} {off : Int} (hrr : r < 16) (hls : ls.length = ε.i.fc.nlocals) (hN : 8 * ε.N ≤ 0x800000)
    (hlt : ls.length + st.length < ε.N) (hoff : off = (ε.i.fc.nlocals + (st.length : Int)) * 8)
    (hj : JSeg (compile ε.i).buf n (stB R_SLOTS off r))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (stB R_SLOTS off r).length) ∧
          g .GPR = f .GPR⌝ -∗
        xjRes ε Φ0 ls (st ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv HR HK
  ihave ⟨%w, Hp, Hcl⟩ := xo_res_push hlt $$ HR
  have L := wp_jstore (E := E) (Φ := Φ) (r := r) (base := R_SLOTS) (p := rwPerm)
    (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (w := w) hrr (by decide) (by decide) (by omega) (by omega) hj hfit hr.1 hrip
    (by have := xb_slot_addr (nl := ε.i.fc.nlocals) (k := (st.length : Int)) hr (by omega)
        rw [hoff, this, hls]; simp) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨xb_regs_same hr hcfg1 hg1, hrip1, hg1⟩
  iapply Hcl $$ Hp Hv

/-- **Loading a local** (`mov t0, [r_slots + 8 j]`). -/
theorem xo_wp_ldloc {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n j : Nat} (hj : j < ls.length) (hN : 8 * ε.N ≤ 0x800000) (hlt : ls.length ≤ ε.N)
    (hs : JSeg (compile ε.i).buf n (ldB T0 R_SLOTS (j * 8)))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (ldB T0 R_SLOTS (j * 8)).length) ∧
          g .GPR = (f .GPR).set! T0 ls[j]⌝ -∗ □ valOk ls[j] -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HR HK
  ihave ⟨Hp, #Hv, Hcl⟩ := xo_res_local hj $$ HR
  have L := wp_jload (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (w := ls[j]) (by decide) (by decide) (by decide) (by omega) (by omega) hs hfit hr.1 hrip
    (by rw [hr.2.2.1, show ((j : Int) * 8) = ((8 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  ihave HR := Hcl $$ Hp Hv
  rw [List.set_getElem_self]
  iapply HK $$ %f1 %⟨xb_regs_set hr hcfg1 hg1 (by decide), hrip1, hg1⟩ Hv HR

/-- **Loading a stack entry** (`mov t0, [r_slots + 8 (nlocals + k)]`). -/
theorem xo_wp_ldstk {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n k : Nat} {off : Int} (hk : k < st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hoff : off = (ε.i.fc.nlocals + (k : Int)) * 8)
    (hs : JSeg (compile ε.i).buf n (ldB T0 R_SLOTS off))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (ldB T0 R_SLOTS off).length) ∧
          g .GPR = (f .GPR).set! T0 st[k]⌝ -∗ □ valOk st[k] -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HR HK
  ihave ⟨#Hv, HR⟩ := xb_res_val hk $$ HR
  ihave ⟨%hN', Hv', Hcl⟩ := xb_res_vstk $$ HR
  have hi : ls.length + k < (ls ++ st).length := by simp; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (ls ++ st) (ls.length + k) hi $$ Hv'
  have e : (ls ++ st)[ls.length + k] = st[k] := by simp
  rw [e]
  have L := wp_jload (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + k)))
    (w := st[k]) (by decide) (by decide) (by decide) (by omega) (by omega) hs hfit hr.1 hrip
    (by have := xb_slot_addr (nl := ε.i.fc.nlocals) (k := (k : Int)) hr (by omega)
        rw [hoff, this, hls]; simp) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨xb_regs_set hr hcfg1 hg1 (by decide), hrip1, hg1⟩ Hv
  iapply Hcl; iapply Hvc; iexact Hp

/-- **Storing `t0` into a local** (`mov [r_slots + 8 j], t0`). -/
theorem xo_wp_stloc {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n j : Nat} (hj : j < ls.length) (hN : 8 * ε.N ≤ 0x800000) (hlt : ls.length ≤ ε.N)
    (hs : JSeg (compile ε.i).buf n (stB R_SLOTS (j * 8) T0))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[T0]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (stB R_SLOTS (j * 8) T0).length) ∧ g .GPR = f .GPR⌝ -∗
        xjRes ε Φ0 (ls.set j (f .GPR)[T0]!) st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv HR HK
  ihave ⟨Hp, -, Hcl⟩ := xo_res_local hj $$ HR
  have L := wp_jstore (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (p := rwPerm)
    (w := ls[j]) (by decide) (by decide) (by decide) (by omega) (by omega) hs hfit hr.1 hrip
    (by rw [hr.2.2.1, show ((j : Int) * 8) = ((8 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨xb_regs_same hr hcfg1 hg1, hrip1, hg1⟩
  iapply Hcl $$ Hp Hv

theorem xo_glob_addr {ε : XJEnv} {f : Regs} {u : Nat} (hr : XRegsOk ε f) (hin : ε.i.globals = globalsAddr) :
    (f .GPR)[R_GLOBALS]! + BitVec.ofInt 64 ((u : Int) * 8) = gVals + BitVec.ofNat 64 (8 * u) := by
  rw [hr.2.2.2.2.1, hin, show ((u : Int) * 8) = ((8 * u : Nat) : Int) by omega, BitVec.ofInt_natCast]
  rfl

/-- **Loading a global** (`mov t0, [r_globals + 8 u]`). -/
theorem xo_wp_ldglob {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n u : Nat} (hu : u < 4096) (hin : ε.i.globals = globalsAddr)
    (hs : JSeg (compile ε.i).buf n (ldB T0 R_GLOBALS (u * 8)))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls st -∗
      (∀ g w, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (ldB T0 R_GLOBALS (u * 8)).length) ∧
          g .GPR = (f .GPR).set! T0 w⌝ -∗ □ valOk w -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HR HK
  ihave ⟨%w, Hp, #Hv, Hcl⟩ := xo_res_gget hu $$ HR
  have L := xo_wp_ld12 (E := E) (Φ := Φ) (dq := .own 1) (p := rwPerm) (w := w)
    (by omega) (by omega) hs hfit hr.1 hrip (xo_glob_addr hr hin) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  ihave HR := Hcl $$ Hp
  iapply HK $$ %f1 %w %⟨xb_regs_set hr hcfg1 hg1 (by decide), hrip1, hg1⟩ Hv HR

/-- **Storing `t0` into a global** (`mov [r_globals + 8 u], t0`). -/
theorem xo_wp_stglob {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n u : Nat} (hu : u < 4096) (hin : ε.i.globals = globalsAddr)
    (hs : JSeg (compile ε.i).buf n (stB R_GLOBALS (u * 8) T0))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[T0]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + (stB R_GLOBALS (u * 8) T0).length) ∧ g .GPR = f .GPR⌝ -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv HR HK
  ihave ⟨%w0, Hp, Hcl⟩ := xo_res_gset hu $$ HR
  have L := xo_wp_st12 (E := E) (Φ := Φ) (p := rwPerm) (w := w0)
    (by omega) (by omega) hs hfit hr.1 hrip (xo_glob_addr hr hin) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  ihave HR := Hcl $$ %_ Hv Hp
  iapply HK $$ %f1 %⟨xb_regs_same hr hcfg1 hg1, hrip1, hg1⟩ HR

theorem xo_ty_congr {s s' : JS} {ls st : List (BitVec 64)} (h1 : s'.stype = s.stype)
    (h2 : s'.ssrc = s.ssrc) (h3 : s'.ltype = s.ltype) :
    xtyOk (G := G) (HG := HG) s ls st ⊢ xtyOk s' ls st := by
  unfold xtyOk; rw [h1, h2, h3]

/-- Pushing a copy of the stack entry `k`. -/
theorem xo_ty_dup {s s' : JS} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length)
    (h1 : s'.stype = s.stype.set st.length (s.stype.getD k 0))
    (h2 : s'.ssrc = s.ssrc.set st.length (s.ssrc.getD k (-1))) (h3 : s'.ltype = s.ltype) :
    xtyOk (G := G) (HG := HG) s ls st ⊢ xtyOk s' ls (st ++ [st[k]]) := by
  iintro #Hty
  ihave #Ht := xo_ty_stk hk $$ Hty
  have hsrc : xtyOk (G := G) (HG := HG) s ls st ⊢ ⌜0 ≤ s.ssrc.getD k (-1) →
      ls[(s.ssrc.getD k (-1)).toNat]? = some st[k]⌝ := by
    unfold xtyOk
    iintro ⟨%ha, -, -⟩
    ipureintro; intro h0; rw [← ha k hk h0]; simp
  ihave %hs := hsrc $$ Hty
  iapply (xo_ty_push h1 h2 h3 hs) $$ Hty Ht

theorem xo_regs_T0 {f g : Regs} {w : BitVec 64} (h : g .GPR = (f .GPR).set! T0 w) : (g .GPR)[T0]! = w := by
  rw [h, vector_set!_getElem!_self _ _ _ (by decide)]

spec_holds xwp_POP := by
  rw [xo_ex_POP]
  iintro #Hx HK Hty HR HVC
  ihave Hty := xb_ty_pop st.length $$ Hty
  ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
  simp only [List.take_left']
  unfold xjKF
  iapply HK $$ %f %ls %st %⟨hr, hrip, hls, rfl⟩ Hty HR HVC

spec_holds xwp_GET_LOCAL := by
  have he := xo_ex_GET_LOCAL pc st.length ε.i s
  rw [he] at hc ⊢
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hJ := hc.seg (bs := ldB T0 R_SLOTS (ε.i.fc.u16 (pc + 1) * 8) ++
      stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0) (by simp) rfl rfl hs.stB (by simp [emitB])
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms; omega
  iapply (xo_wp_ldloc hj hN (by omega) hJ.left hfit hr hrip) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, hg1⟩ #Hv HR
  iapply (xo_wp_push (r := T0) (by decide) hls hN hlt rfl hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [xo_regs_T0 hg1]
  ihave #Ht := xo_ty_loc hj $$ Hty
  ihave Hty := xo_ty_push (s' := { s with
      buf := s.buf ++ ldB T0 R_SLOTS (ε.i.fc.u16 (pc + 1) * 8) ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0,
      stype := s.stype.set (st.length : Int).toNat (s.ltype.getD (ε.i.fc.u16 (pc + 1)) 0),
      ssrc := s.ssrc.set (st.length : Int).toNat (ε.i.fc.u16 (pc + 1)) }) (src := (ε.i.fc.u16 (pc + 1) : Int))
    (s := s) (ls := ls) (st := st) (t := s.ltype.getD (ε.i.fc.u16 (pc + 1)) 0) (v := ls[ε.i.fc.u16 (pc + 1)])
    (by simp) (by simp) rfl (fun _ => by simp) $$ Hty Ht
  unfold xjKF
  iapply HK $$ %g %ls %_ %⟨hrg, by rw [hripg]; exact xb_jpc_eq _ (by simp; omega), hls, by simp⟩ Hty HR HVC

spec_holds xwp_SET_LOCAL := by
  have he := xo_ex_SET_LOCAL pc ((st ++ [v]).length : Int) ε.i s
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave ⟨%hlen, Hv, Hcl⟩ := xb_res_vstk $$ HR
  ihave HR := Hcl $$ Hv
  have hJ := hc.seg (bs := ldB T0 R_SLOTS ((ε.i.fc.nlocals + (((st ++ [v]).length : Int) - 1)) * 8) ++
      stB R_SLOTS (ε.i.fc.u16 (pc + 1) * 8) T0) (by rw [he]; simp) (by rw [he]) (by rw [he]) hs.stB
      (by simp [emitB])
  iapply (xo_wp_ldstk (k := st.length) (by simp) hls hN (by simp) hJ.left hfit hr hrip) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, hg1⟩ #Hv HR
  iapply (xo_wp_stloc hu hN (by simp at hlen; omega) hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [xo_regs_T0 hg1]
  simp only [List.getElem_concat_length]
  ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
  simp only [List.take_left']
  ihave Hty := xo_ty_setL (s' := (jexec (genInsn pc Sep.Op.SET_LOCAL ((st ++ [v]).length : Int)) ε.i s).2)
    (u := ε.i.fc.u16 (pc + 1)) (by rw [he]) (by rw [he]; simp) (by rw [he]; simp) $$ Hty
  unfold xjKF
  iapply HK $$ %g %_ %st %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), by simp [hls], rfl⟩ Hty HR HVC

spec_holds xwp_GET_GLOBAL := by
  have he := xo_ex_GET_GLOBAL pc st.length ε.i s
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hJ := hc.seg (bs := ldB T0 R_GLOBALS (ε.i.fc.u16 (pc + 1) * 8) ++
      stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0) (by rw [he]; simp) (by rw [he]) (by rw [he])
      hs.stB (by simp [emitB])
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms; omega
  iapply (xo_wp_ldglob hg hin.2.2.2.2.1 hJ.left hfit hr hrip) $$ Hc HR
  iintro %f1 %w %⟨hr1, hrip1, hg1⟩ #Hv HR
  iapply (xo_wp_push (r := T0) (by decide) hls hN hlt rfl hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [xo_regs_T0 hg1]
  ihave Hty := xo_ty_push (s' := (jexec (genInsn pc Sep.Op.GET_GLOBAL (st.length : Int)) ε.i s).2)
    (t := AT_UNKNOWN) (src := -1) (v := w) (by rw [he]; simp) (by rw [he]; simp) (by rw [he])
    (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; rw [show AT_UNKNOWN = 0 from rfl]; iapply xo_tyV0
  unfold xjKF
  iapply HK $$ %g %ls %_ %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), hls, by simp⟩ Hty HR HVC

spec_holds xwp_SET_GLOBAL := by
  have he := xo_ex_SET_GLOBAL pc ((st ++ [v]).length : Int) ε.i s
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hJ := hc.seg (bs := ldB T0 R_SLOTS ((ε.i.fc.nlocals + (((st ++ [v]).length : Int) - 1)) * 8) ++
      stB R_GLOBALS (ε.i.fc.u16 (pc + 1) * 8) T0) (by rw [he]; simp) (by rw [he]) (by rw [he]) hs.stB
      (by simp [emitB])
  iapply (xo_wp_ldstk (k := st.length) (by simp) hls hN (by simp) hJ.left hfit hr hrip) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, hg1⟩ #Hv HR
  iapply (xo_wp_stglob hg hin.2.2.2.2.1 hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv
  iintro %g %⟨hrg, hripg, -⟩ HR
  ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
  ihave Hty := xb_ty_pop st.length $$ Hty
  simp only [List.take_left']
  unfold xjKF
  ihave Hty := xo_ty_congr (s' := (jexec (genInsn pc Sep.Op.SET_GLOBAL ((st ++ [v]).length : Int)) ε.i s).2)
    (by rw [he]) (by rw [he]) (by rw [he]) $$ Hty
  iapply HK $$ %g %ls %st %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), hls, rfl⟩ Hty HR HVC

spec_holds xwp_DUP2 := by
  have he := xo_ex_DUP2 pc st.length ε.i s
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hJ := hc.seg (bs := ldB T0 R_SLOTS ((ε.i.fc.nlocals + ((st.length : Int) - 2)) * 8) ++
      stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0 ++
      ldB T0 R_SLOTS ((ε.i.fc.nlocals + ((st.length : Int) - 1)) * 8) ++
      stB R_SLOTS ((ε.i.fc.nlocals + ((st.length : Int) + 1)) * 8) T0) (by rw [he]; simp) (by rw [he])
      (by rw [he]) hs.stB (by simp [emitB])
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length + 1 < ε.N := by rw [hfc] at hls hms; omega
  iapply (xo_wp_ldstk (k := st.length - 2) (by omega) hls hN (by omega) hJ.left.left.left hfit hr hrip) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, hg1⟩ #Hv1 HR
  iapply (xo_wp_push (r := T0) (by decide) hls hN (by omega) rfl hJ.left.left.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv1
  iintro %f2 %⟨hr2, hrip2, hg2⟩ HR
  rw [xo_regs_T0 hg1]
  iapply (xo_wp_ldstk (st := st ++ [st[st.length - 2]]) (k := st.length - 1) (by simp; omega) hls hN (by omega)
    hJ.left.right hfit hr2 (by rw [hrip2]; simp only [List.length_append, Nat.add_assoc])) $$ Hc HR
  iintro %f3 %⟨hr3, hrip3, hg3⟩ #Hv3 HR
  iapply (xo_wp_push (r := T0) (by decide) hls hN (by simp; omega) (by simp) hJ.right hfit hr3 (by rw [hrip3]; simp only [List.length_append, Nat.add_assoc]))
    $$ Hc [] HR
  · rw [xo_regs_T0 hg3]; iexact Hv3
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [xo_regs_T0 hg3]
  have t0 : ((st.length : Int)).toNat = st.length := by omega
  have t1 : ((st.length : Int) - 2).toNat = st.length - 2 := by omega
  have t2 : ((st.length : Int) - 1).toNat = st.length - 1 := by omega
  have t3 : ((st.length : Int) + 1).toNat = st.length + 1 := by omega
  ihave Hty := xo_ty_dup (s' := { s with stype := s.stype.set st.length (s.stype.getD (st.length - 2) 0), ssrc := s.ssrc.set st.length (s.ssrc.getD (st.length - 2) (-1)) }) (k := st.length - 2) (by omega) rfl rfl rfl $$ Hty
  ihave Hty := xo_ty_dup (s' := (jexec (genInsn pc Sep.Op.DUP2 (st.length : Int)) ε.i s).2)
    (k := st.length - 1) (by simp; omega) (by rw [he]; simp only [t0, t1, t2, t3, List.length_append, List.length_singleton])
    (by rw [he]; simp only [t0, t1, t2, t3, List.length_append, List.length_singleton]) (by rw [he]) $$ Hty
  have e : (st ++ [st[st.length - 2]])[st.length - 1]'(by simp; omega) = st[st.length - 1] := by
    rw [List.getElem_append_left]
  rw [e]
  unfold xjKF
  iapply HK $$ %g %ls %_ %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), hls, by simp⟩ Hty HR HVC

theorem xo_constVal_ok {v : BitVec 64} : valOk (G := G) (HG := HG) v ⊢ valOk (constVal v) := by
  unfold constVal
  split
  · rename_i h
    iintro -
    iapply isNum_valOk
    right; simp only [INT_BOX]; bv_decide
  · exact .rfl

theorem xo_ty_const {v : BitVec 64} : ⊢ xtyV (G := G) (HG := HG) (xoCT v) (constVal v) := by
  unfold xtyV
  have h4 : xoCT v ≠ AT_ARRAY := by
    unfold xoCT; repeat' split
    all_goals decide
  rw [if_neg h4]
  isplitr
  · iempintro
  ipureintro
  intro hb
  unfold xoCT at hb
  split at hb
  · exact absurd hb (by decide)
  split at hb
  · exact absurd hb (by decide)
  split at hb
  · rename_i h1 h2 h3
    unfold constVal; rw [if_neg h1]; exact h3
  · exact absurd hb (by decide)

spec_holds xwp_CONST := by
  generalize hcv : ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0 = c
  have hv : -2 ^ 63 ≤ (constVal c).toInt ∧ (constVal c).toInt < 2 ^ 64 := by
    have h1 := BitVec.le_toInt (x := constVal c); have h2 := BitVec.toInt_lt (x := constVal c)
    simp at h1 h2; omega
  obtain ⟨bs, heL, hne, hst⟩ := xo_ptr_LI_T0 (ε := ε) (s := s) (R := xjRes ε Φ ls st) (A := fun _ => True)
    hv (fun _ _ _ h => h)
  have he : (jexec (genInsn pc Sep.Op.CONST (st.length : Int)) ε.i s).2 = { s with
      buf := s.buf ++ bs ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0,
      stype := s.stype.set st.length (xoCT c), ssrc := s.ssrc.set st.length (-1) } := by
    rw [xo_ex_CONST, hcv]; simp only [jexec_bind]; rw [heL]; simp [storeStack, stackOff, jexec_bind]
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave ⟨#Hv, HR⟩ := xo_const_ok hu $$ Hx HR
  rw [hcv]
  have hJ := hc.seg (bs := bs ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0)
    (by rw [he]; simp) (by rw [he]) (by rw [he]) hs.stB (by simp [emitB])
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms; omega
  iapply (hst ε.msk Φ f _ hJ.left hfit hr hrip trivial) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, -, hg1⟩ HR
  rw [BitVec.ofInt_toInt] at hg1
  iapply (xo_wp_push (r := T0) (by decide) hls hN hlt rfl hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [hg1]; imodintro; iapply xo_constVal_ok; iexact Hv
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [hg1]
  ihave Hty := xo_ty_push (s' := (jexec (genInsn pc Sep.Op.CONST (st.length : Int)) ε.i s).2)
    (t := xoCT c) (src := -1) (v := constVal c) (by rw [he]) (by rw [he]) (by rw [he])
    (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; iapply xo_ty_const
  unfold xjKF
  iapply HK $$ %g %ls %_ %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), hls, by simp⟩ Hty HR HVC

end

end SafeJIT.X86.Jit
