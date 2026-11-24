import SafeJIT.X86.Jit.XVStk
import SafeJIT.X86.Jit.Intf.XOps

set_option linter.unusedSectionVars false

/-! # x86 JIT: simple non-arithmetic opcodes

`spec_holds` proofs for the virtual instructions POP, DUP, DUP2, GET/SET_LOCAL, GET/SET_GLOBAL
and CONST (interfaces in `Jit/Intf/XOps.lean`): they take and leave the slots from the pending
base on pending (in pool registers, as copies of locals or as constants), as on RV64
(`SafeJIT.Jit.Ops`: `wp_DUP` … `wp_SET_LOCAL`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-! ## The code of the instructions -/

/-- The type `CONST` records for the constant `v`. -/
def xoCT (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
  else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN

theorem xo_ex_setPending (n K : Nat) (a : BitVec 64) (i : JIn) (s : JS) :
    jexec (setPending (n : Int) K a) i s = ((), { s with
      pkind := s.pkind.set n K, parg := s.parg.set n a,
      pb := if n < s.pb then n else s.pb }) := by
  simp only [setPending, xjexec_modifyS, Int.toNat_natCast, Int.ofNat_lt]

/-- The state after a `DUP` of slot `ks` into slot `kd` (`loadStack (preg kd) ks` and a pending
`P_REG` slot). -/
def xoDupS (nl : Nat) (s : JS) (ks kd : Nat) : JS := { s with
  buf := s.buf ++ xvLsB nl s (preg kd) ks,
  pkind := s.pkind.set kd P_REG, parg := s.parg.set kd 0,
  pb := if kd < s.pb then kd else s.pb,
  stype := s.stype.set kd (s.stype.getD ks 0), ssrc := s.ssrc.set kd (s.ssrc.getD ks (-1)) }

theorem xo_ex_POP (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.POP d) i s).2 = s := by
  simp +decide [genInsn, jexec_map]

theorem xo_ex_CONST (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.CONST (n : Int)) i s).2 = { s with
      pkind := s.pkind.set n P_CONST, parg := s.parg.set n (i.consts.getD (i.fc.u16 (pc + 1)) 0),
      pb := if n < s.pb then n else s.pb,
      stype := s.stype.set n (xoCT (i.consts.getD (i.fc.u16 (pc + 1)) 0)), ssrc := s.ssrc.set n (-1) } := by
  have e : (jexec (genInsn pc Sep.Op.CONST (n : Int)) i s).2 =
      (jexec (genConst (i.consts.getD (i.fc.u16 (pc + 1)) 0) (n : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  rw [e]
  simp only [genConst, jexec_bind, xo_ex_setPending, xjexec_modifyS, Int.toNat_natCast, xoCT]

theorem xo_ex_GET_LOCAL (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.GET_LOCAL (n : Int)) i s).2 = { s with
      pkind := s.pkind.set n P_LOCAL, parg := s.parg.set n (BitVec.ofNat 64 (i.fc.u16 (pc + 1))),
      pb := if n < s.pb then n else s.pb,
      stype := s.stype.set n (s.ltype.getD (i.fc.u16 (pc + 1)) 0), ssrc := s.ssrc.set n (i.fc.u16 (pc + 1)) } := by
  have e : (jexec (genInsn pc Sep.Op.GET_LOCAL (n : Int)) i s).2 =
      (jexec (genGetLocal (i.fc.u16 (pc + 1)) (n : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  rw [e]
  simp only [genGetLocal, jexec_bind, xo_ex_setPending, xjexec_modifyS, Int.toNat_natCast]

theorem xo_ex_DUP (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.DUP ((n + 1 : Nat) : Int)) i s).2 = xoDupS i.fc.nlocals s n (n + 1) := by
  have e1 : (jexec (genInsn pc Sep.Op.DUP ((n + 1 : Nat) : Int)) i s).2 =
      (jexec (genDup ((n + 1 : Nat) : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  have e : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
  rw [e1]
  simp only [genDup, jexec_bind, e, xvexec_loadStack, xo_ex_setPending, xjexec_modifyS, Int.toNat_natCast, xoDupS]

theorem xo_ex_DUP2 (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.DUP2 ((n + 2 : Nat) : Int)) i s).2 =
      xoDupS i.fc.nlocals (xoDupS i.fc.nlocals s n (n + 2)) (n + 1) (n + 3) := by
  have e1 : (jexec (genInsn pc Sep.Op.DUP2 ((n + 2 : Nat) : Int)) i s).2 =
      (jexec (genDup2 ((n + 2 : Nat) : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  have e2 : ((n + 2 : Nat) : Int) - 2 = (n : Int) := by omega
  have e3 : ((n + 2 : Nat) : Int) - 1 = ((n + 1 : Nat) : Int) := by omega
  have e4 : ((n + 2 : Nat) : Int) + 1 = ((n + 3 : Nat) : Int) := by omega
  rw [e1]
  simp only [genDup2, jexec_bind, e2, e3, e4, xvexec_loadStack, xo_ex_setPending, xjexec_modifyS,
    Int.toNat_natCast, xoDupS]

theorem xo_ex_GET_GLOBAL (pc n : Nat) (i : JIn) (s : JS) (hv : s.virt = true) :
    (jexec (genInsn pc Sep.Op.GET_GLOBAL (n : Int)) i s).2 = { s with
      buf := s.buf ++ absB 1 0x8b T0 (i.globals + BitVec.ofNat 64 (i.fc.u16 (pc + 1) * 8)) ++
        emitB 0 1 0x89 T0 false (preg n) 0,
      pkind := s.pkind.set n P_REG, parg := s.parg.set n 0, pb := if n < s.pb then n else s.pb,
      stype := s.stype.set n AT_UNKNOWN, ssrc := s.ssrc.set n (-1) } := by
  have e1 : (jexec (genInsn pc Sep.Op.GET_GLOBAL (n : Int)) i s).2 =
      (jexec (genGetGlobal (i.fc.u16 (pc + 1)) (n : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  rw [e1]
  simp [genGetGlobal, storeStack, LOAD_ABS, MOV, jexec_bind, jexec_emitAbs, jexec_emit, hv, xo_ex_setPending]

theorem xo_ex_SET_GLOBAL (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.SET_GLOBAL ((n + 1 : Nat) : Int)) i s).2 = { s with
      buf := s.buf ++ xvLsB i.fc.nlocals s T0 n ++
        absB 1 0x89 T0 (i.globals + BitVec.ofNat 64 (i.fc.u16 (pc + 1) * 8)) } := by
  have e1 : (jexec (genInsn pc Sep.Op.SET_GLOBAL ((n + 1 : Nat) : Int)) i s).2 =
      (jexec (genSetGlobal (i.fc.u16 (pc + 1)) ((n + 1 : Nat) : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  have e : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
  rw [e1]
  simp [genSetGlobal, STORE_ABS, jexec_bind, xvexec_loadStack, jexec_emitAbs]

/-- The bytes of `SET_LOCAL l` after its `convLocal` (in the state `s`). -/
def xoSetLB (nl l n : Nat) (s : JS) : List Byte :=
  if l < NLREG then xvLsB nl s (locReg l) n else xvLsB nl s T0 n ++ stB R_SLOTS (localOff l) T0

theorem xo_ex_SET_LOCAL (pc n : Nat) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.SET_LOCAL ((n + 1 : Nat) : Int)) i s).2 = { s with
      buf := s.buf ++ xvConvB (i.fc.u16 (pc + 1)) s.parg s.pkind s.pb (min (n - s.pb) NPOOL) ++
        xoSetLB i.fc.nlocals (i.fc.u16 (pc + 1)) n
          { s with pkind := xvConvK (i.fc.u16 (pc + 1)) s.parg s.pkind s.pb (min (n - s.pb) NPOOL) },
      pkind := xvConvK (i.fc.u16 (pc + 1)) s.parg s.pkind s.pb (min (n - s.pb) NPOOL),
      ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
        if (k : Int) < (n : Int) ∧ s.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s.ssrc.getD k (-1),
      ltype := s.ltype.set (i.fc.u16 (pc + 1)) (s.stype.getD n 0) } := by
  have e1 : (jexec (genInsn pc Sep.Op.SET_LOCAL ((n + 1 : Nat) : Int)) i s).2 =
      (jexec (genSetLocal (i.fc.u16 (pc + 1)) ((n + 1 : Nat) : Int)) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  have e : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
  have e2 : ((n : Int) - (s.pb : Int)).toNat = n - s.pb := by omega
  rw [e1]
  unfold xoSetLB
  by_cases hl : i.fc.u16 (pc + 1) < NLREG
  · simp [genSetLocal, jexec_bind, xvexec_convLocal, xvexec_loadStack, hl]; rfl
  · simp [genSetLocal, jexec_bind, xvexec_convLocal, xvexec_loadStack, hl, STORE, jexec_emit]; rfl

theorem xvLsB_ne (nl : Nat) (s : JS) (rd k : Nat) : xvLsB nl s rd k ≠ [] := by
  unfold xvLsB xjLiB
  repeat' split
  all_goals simp [emitB, ldB]

theorem xoSetLB_ne (nl l n : Nat) (s : JS) : xoSetLB nl l n s ≠ [] := by
  unfold xoSetLB; split
  · exact xvLsB_ne _ _ _ _
  · simp [xvLsB_ne]

theorem xo_u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  have h1 : m.byte j < 256 := by unfold FnCode.byte; exact (m.code.getD j 0).isLt
  have h2 : m.byte (j + 1) < 256 := by unfold FnCode.byte; exact (m.code.getD (j + 1) 0).isLt
  unfold FnCode.u16; omega

theorem xo_preg_rng (k : Nat) : 6 ≤ preg k ∧ preg k < 10 := by
  rcases xpreg_cases k with h | h | h | h <;> rw [h] <;> decide

theorem xo_locReg_ne {a b : Nat} (ha : a < NLREG) (hb : b < NLREG) (h : a ≠ b) : locReg a ≠ locReg b := by
  have : ∀ x y : Fin 4, x ≠ y → locReg x.val ≠ locReg y.val := by decide
  exact this ⟨a, ha⟩ ⟨b, hb⟩ (fun e => h (Fin.val_eq_of_eq e))

/-! ## Resources and registers -/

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

theorem xo_resP_hN {ε : XJEnv} {Φ0 : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} (h : ε.a.toNat + 8 * ε.N = ε.Ee.toNat) :
    xjResP ε Φ0 pk pa pb f ls st ⊢ ⌜8 * ε.N ≤ 0x800000⌝ ∗ xjResP ε Φ0 pk pa pb f ls st := by
  unfold xjResP
  iintro ⟨%hP, HR, #Hpv⟩
  ihave ⟨%hN, HR⟩ := xb_res_hN h $$ HR
  isplitl []; · ipureintro; exact hN
  isplitl []; · ipureintro; exact hP
  iframe; iexact Hpv

/-- The locals are valid (keeping the resources). -/
theorem xo_res_lval' {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {j : Nat} (hj : j < ls.length) :
    xjRes ε Φ ls st ⊢ □ valOk ls[j] ∗ xjRes ε Φ ls st := by
  unfold xjRes
  iintro ⟨%lm, %hlm, H, #Hok⟩
  isplitl []
  · imodintro; iapply Hok; ipureintro; exact List.getElem?_eq_getElem hj
  iexists lm
  isplitr; · ipureintro; exact hlm
  iframe; iexact Hok

/-- Registers that agree on the pinned registers and `r12`–`r15`. -/
theorem xo_regs_agree {ε : XJEnv} {f g : Regs} {ls : List (BitVec 64)} (hr : XRegsOk ε f ls) (hc : Cfg g)
    (hg : ∀ r, (r = 3 ∨ r = 4 ∨ r = 5 ∨ (12 ≤ r ∧ r < 16)) → (g .GPR)[r]! = (f .GPR)[r]!) :
    XRegsOk ε g ls :=
  ⟨hr.1.agree hc (fun r h => hg r (by omega)), hr.2.agree (fun r h1 h2 => hg r (by omega))⟩

/-- Push a pending slot that needs no code (`GET_LOCAL`, `CONST`). -/
theorem xo_resP_pushK {ε : XJEnv} {Φ0 : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} {K : Nat} {a v : BitVec 64}
    (hP : XPendAt pk pa pb f ls st) (hlen : st.length + 1 ≤ pb + NPOOL) (hpk : st.length < pk.length)
    (hpa : st.length < pa.length) (hv : xpval f ls st.length K a = v) (hloc : K = P_LOCAL → a.toNat < ls.length) :
    xjResP ε Φ0 pk pa pb f ls st ∗ □ valOk v ⊢
      xjResP ε Φ0 (pk.set st.length K) (pa.set st.length a) (if st.length < pb then st.length else pb) f ls
        (st ++ [v]) :=
  xv_resP_push (hP.push hlen hpk hpa hv hloc (fun _ _ _ _ => rfl))

/-- Push the pending slot `v` held in its pool register. -/
theorem xo_resP_pushReg {ε : XJEnv} {Φ0 : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f g : Regs} {ls st : List (BitVec 64)} {v : BitVec 64}
    (hP : XPendAt pk pa pb f ls st) (hlen : st.length + 1 ≤ pb + NPOOL) (hpk : st.length < pk.length)
    (hpa : st.length < pa.length) (hv : (g .GPR)[preg st.length]! = v)
    (hg : ∀ r, r ≠ preg st.length → 6 ≤ r → r < 10 → (g .GPR)[r]! = (f .GPR)[r]!) :
    xjResP ε Φ0 pk pa pb f ls st ∗ □ valOk v ⊢
      xjResP ε Φ0 (pk.set st.length P_REG) (pa.set st.length 0) (if st.length < pb then st.length else pb) g ls
        (st ++ [v]) :=
  xv_resP_push (hP.push hlen hpk hpa (by unfold xpval; rw [if_pos rfl]; exact hv) (fun h => absurd h (by decide))
    (fun k h1 h2 _ => hg _ (xpreg_ne_of h2 (by have := hP.1; unfold NPOOL at *; omega))
      (xo_preg_rng k).1 (xo_preg_rng k).2))

/-- **Pushing `r`** onto the frame (`mov [r_slots + 8 (nlocals + |st|)], r`). -/
theorem xo_wp_push {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {r n : Nat} {off : Int} (hrr : r < 16) (hls : ls.length = ε.i.fc.nlocals) (hN : 8 * ε.N ≤ 0x800000)
    (hlt : ls.length + st.length < ε.N) (hoff : off = (ε.i.fc.nlocals + (st.length : Int)) * 8)
    (hj : JSeg (compile ε.i).buf n (stB R_SLOTS off r))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (n + (stB R_SLOTS off r).length) ∧
          g .GPR = f .GPR⌝ -∗
        xjRes ε Φ0 ls (st ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv HR HK
  ihave ⟨%w, Hp, Hcl⟩ := xo_res_push hlt $$ HR
  have L := wp_jstore (E := E) (Φ := Φ) (r := r) (base := R_SLOTS) (p := rwPerm)
    (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (w := w) hrr (by decide) (by decide) (by omega) (by omega) hj hfit hr.1.1 hrip
    (xv_slot_addr hr.1 (by rw [hoff]; omega)) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨xo_regs_agree hr hcfg1 (fun r _ => by rw [hg1]), hrip1, hg1⟩
  iapply Hcl $$ Hp Hv

/-- **Loading a stack entry from the frame** (`mov t0, [r_slots + 8 (nlocals + k)]`). -/
theorem xo_wp_ldstk {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n k : Nat} {off : Int} (hk : k < st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hoff : off = (ε.i.fc.nlocals + (k : Int)) * 8)
    (hs : JSeg (compile ε.i).buf n (ldB T0 R_SLOTS off))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (n + (ldB T0 R_SLOTS off).length) ∧
          g .GPR = (f .GPR).set! T0 st[k]⌝ -∗ □ valOk st[k] -∗
        xjRes ε Φ0 ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HR HK
  ihave ⟨#Hv, HR⟩ := xb_res_val hk $$ HR
  iapply (xv_wp_ldSlot (j := ls.length + k) (v := st[k]) (by decide) (by rw [hoff]; omega) (by simp; omega)
    (fun lm h1 _ => by rw [List.getElem?_append_right (by omega), show ls.length + k - lm.length = k by omega,
      List.getElem?_eq_getElem hk]) hN hs hfit hr.1 hrip) $$ Hc HR
  iintro %g %⟨hc, hrip', hg⟩ HR
  iapply HK $$ %g %⟨xo_regs_agree hr hc (fun r h => by
    rw [hg, vector_set!_getElem!_ne _ _ _ _ (fun e => by rw [show T0 = 11 from rfl] at e; omega)]), hrip', hg⟩ Hv HR

/-- **Storing `t0` into a frame local** (`mov [r_slots + 8 j], t0`). -/
theorem xo_wp_stloc {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {E : CoPset} {Φ : Byte → IP}
    {f : Regs} {n j : Nat} (hj : j < ls.length) (hjr : NLREG ≤ j) (hN : 8 * ε.N ≤ 0x800000) (hlt : ls.length ≤ ε.N)
    (hs : JSeg (compile ε.i).buf n (stB R_SLOTS (localOff j) T0))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XPin ε f) (hrip : f .RIP = jpc ε.B n) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[T0]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = jpc ε.B (n + (stB R_SLOTS (localOff j) T0).length) ∧ g .GPR = f .GPR⌝ -∗
        xjRes ε Φ0 (ls.set j (f .GPR)[T0]!) st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv HR HK
  ihave ⟨Hp, -, Hcl⟩ := xo_res_local hj hjr $$ HR
  have L := wp_jstore (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (p := rwPerm)
    (w := ls[j]) (by decide) (by decide) (by decide) (by simp [localOff]; omega) (by simp [localOff]; omega)
    hs hfit hr.1 hrip (xv_slot_addr (j := j) hr (by simp [localOff])) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨hcfg1, hrip1, hg1⟩
  iapply Hcl $$ Hp Hv

theorem xo_regs_T0 {f g : Regs} {w : BitVec 64} (h : g .GPR = (f .GPR).set! T0 w) : (g .GPR)[T0]! = w := by
  rw [h, vector_set!_getElem!_self _ _ _ (by decide)]

/-- **A `DUP` of slot `ks`** onto the top of the stack, as a pending `P_REG` slot. -/
theorem xo_wp_dupStep {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {s : JS} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} {ks : Nat} (hks : ks < st.length) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals) (hN : 8 * ε.N ≤ 0x800000)
    (hlen : st.length + 1 ≤ s.pb + NPOOL) (hpk : st.length < s.pkind.length) (hpa : st.length < s.parg.length)
    (hvt : s.virt = true)
    (hj : JSeg (compile ε.i).buf s.buf.length (xvLsB ε.i.fc.nlocals s (preg st.length) ks))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xjResP ε Φ0 s.pkind s.parg s.pb f ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (xoDupS ε.i.fc.nlocals s ks st.length).buf.length⌝ -∗
        xjResP ε Φ0 (xoDupS ε.i.fc.nlocals s ks st.length).pkind (xoDupS ε.i.fc.nlocals s ks st.length).parg
          (xoDupS ε.i.fc.nlocals s ks st.length).pb g ls (st ++ [st[ks]]) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  simp only [xoDupS]
  iintro #Hc HR HK
  ihave ⟨#Hv, HR⟩ := xv_resP_val hks $$ HR
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP, HR, #Hpv⟩
  iapply (xv_wp_loadStack (xpreg_lt _) hks hr hP (fun h => by rw [hvt] at h; cases h) hls hN hj hfit hrip) $$ Hc HR
  iintro %g %⟨hc, hrip', hg⟩ HR
  have hne : ∀ r, r ≠ preg st.length → (g .GPR)[r]! = (f .GPR)[r]! := fun r h => by
    rw [hg, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h)]
  have hr' : XRegsOk ε g ls := xo_regs_agree hr hc (fun r h => hne r (fun e => by
    have := xo_preg_rng st.length; omega))
  ihave HR : xjResP ε Φ0 s.pkind s.parg s.pb f ls st $$ [HR]
  · iapply (xv_resP_close hP); iframe HR; iexact Hpv
  ihave HR := xo_resP_pushReg (g := g) hP hlen hpk hpa
    (by rw [hg, vector_set!_getElem!_self _ _ _ (xpreg_lt _)]) (fun r h _ _ => hne r h) $$ [HR]
  · iframe HR; iexact Hv
  iapply HK $$ %g %⟨hr', by rw [hrip']; exact xb_jpc_eq _ (by simp)⟩ HR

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

/-! ## The instructions -/

spec_holds xwp_POP := by
  rw [xo_ex_POP]
  iintro #Hx HK Hty HR HVC
  ihave Hty := xb_ty_pop st.length $$ Hty
  ihave HR := xv_resP_pop $$ HR
  simp only [List.take_left']
  unfold xjKFP
  iapply HK $$ %f %ls %st %⟨hr, hrip, hls, rfl⟩ Hty HR HVC

spec_holds xwp_DUP := by
  obtain ⟨m, hm⟩ : ∃ m, st.length = m + 1 := ⟨st.length - 1, by omega⟩
  have he := xo_ex_DUP pc m ε.i s
  rw [← hm] at he
  rw [he] at hc ⊢
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xo_resP_hN hEe $$ HR
  have hJ := hc.seg (bs := xvLsB ε.i.fc.nlocals s (preg st.length) m) rfl rfl rfl hs.stB (xvLsB_ne _ _ _ _)
  have hpk := hV.pk; have hpa := hV.pa; have hpb := hV.pb
  iapply (xo_wp_dupStep (ks := m) (by omega) hr hrip hls hN (by unfold NPOOL; omega) (by omega) (by omega)
    hvt hJ hfit) $$ Hc HR
  iintro %g %⟨hrg, hripg⟩ HR
  ihave Hty := xo_ty_dup (s' := xoDupS ε.i.fc.nlocals s m st.length) (k := m) (by omega) rfl rfl rfl $$ Hty
  unfold xjKFP
  iapply HK $$ %g %ls %_ %⟨hrg, hripg, hls, by simp⟩ Hty HR HVC

spec_holds xwp_DUP2 := by
  obtain ⟨m, hm⟩ : ∃ m, st.length = m + 2 := ⟨st.length - 2, by omega⟩
  have he := xo_ex_DUP2 pc m ε.i s
  rw [← hm] at he
  rw [he] at hc ⊢
  generalize hs1 : xoDupS ε.i.fc.nlocals s m st.length = s1 at hc ⊢
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xo_resP_hN hEe $$ HR
  have hpk := hV.pk; have hpa := hV.pa; have hpb := hV.pb
  have hb1 : s1.buf = s.buf ++ xvLsB ε.i.fc.nlocals s (preg st.length) m := by rw [← hs1]; rfl
  have hJ := hc.seg (bs := xvLsB ε.i.fc.nlocals s (preg st.length) m ++
      xvLsB ε.i.fc.nlocals s1 (preg (m + 3)) (m + 1)) (by simp [xoDupS, hb1]) (by rw [← hs1]; rfl)
      (by rw [← hs1]; rfl) hs.stB (by simp [xvLsB_ne])
  iapply (xo_wp_dupStep (ks := m) (by omega) hr hrip hls hN (by unfold NPOOL; omega) (by omega) (by omega)
    hvt hJ.left hfit) $$ Hc HR
  iintro %g %⟨hrg, hripg⟩ HR
  rw [hs1] at hripg ⊢
  have e3 : (st ++ [st[m]]).length = m + 3 := by simp; omega
  have hv1 : s1.virt = true := by rw [← hs1]; exact hvt
  have hpk1 : s1.pkind.length = s.pkind.length := by rw [← hs1]; simp [xoDupS]
  have hpa1 : s1.parg.length = s.parg.length := by rw [← hs1]; simp [xoDupS]
  have hpb1 : s1.pb = if st.length < s.pb then st.length else s.pb := by rw [← hs1]; rfl
  have hJ2 : JSeg (compile ε.i).buf s1.buf.length
      (xvLsB ε.i.fc.nlocals s1 (preg (st ++ [st[m]]).length) (m + 1)) := by
    rw [e3, hb1]; simpa using hJ.right
  iapply (xo_wp_dupStep (s := s1) (st := st ++ [st[m]]) (ks := m + 1) (by simp; omega) hrg hripg hls hN
    (by rw [e3, hpb1]; unfold NPOOL; split <;> omega) (by rw [e3, hpk1]; omega) (by rw [e3, hpa1]; omega)
    hv1 hJ2 hfit) $$ Hc HR
  iintro %g2 %⟨hrg2, hripg2⟩ HR
  ihave Hty := xo_ty_dup (s' := s1) (k := m) (by omega) (by rw [← hs1]; rfl) (by rw [← hs1]; rfl) (by rw [← hs1]; rfl) $$ Hty
  ihave Hty := xo_ty_dup (s' := xoDupS ε.i.fc.nlocals s1 (m + 1) (m + 3)) (s := s1) (ls := ls) (st := st ++ [st[m]]) (k := m + 1) (by simp; omega)
    (by rw [e3]; rfl) (by rw [e3]; rfl) rfl $$ Hty
  have e : (st ++ [st[m]])[m + 1]'(by simp; omega) = st[m + 1] := by
    rw [List.getElem_append_left]
  rw [e, e3]
  rw [e3] at hripg2
  unfold xjKFP
  iapply HK $$ %g2 %ls %_ %⟨hrg2, hripg2, hls, by simp⟩ Hty HR HVC

spec_holds xwp_GET_LOCAL := by
  have he := xo_ex_GET_LOCAL pc st.length ε.i s
  rw [he]
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xo_resP_hN hEe $$ HR
  have hpk := hV.pk; have hpa := hV.pa; have hpb := hV.pb
  have hu64 : ε.i.fc.u16 (pc + 1) < 2 ^ 64 := by have := xo_u16_lt ε.i.fc (pc + 1); omega
  have ha : (BitVec.ofNat 64 (ε.i.fc.u16 (pc + 1))).toNat = ε.i.fc.u16 (pc + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64]
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP, HR, #Hpv⟩
  ihave ⟨#Hv, HR⟩ := xo_res_lval' hj $$ HR
  ihave HR : xjResP ε Φ s.pkind s.parg s.pb f ls st $$ [HR]
  · iapply (xv_resP_close hP); iframe HR; iexact Hpv
  ihave HR := xo_resP_pushK (K := P_LOCAL) (a := BitVec.ofNat 64 (ε.i.fc.u16 (pc + 1)))
    (v := ls[ε.i.fc.u16 (pc + 1)]) hP (by unfold NPOOL; omega) (by omega) (by omega)
    (by unfold xpval; rw [if_neg (by decide), if_pos rfl, ha, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some])
    (fun _ => by rw [ha]; exact hj) $$ [HR]
  · iframe HR; iexact Hv
  ihave #Ht := xo_ty_loc hj $$ Hty
  ihave Hty := xo_ty_push (s := s) (s' := { s with
      pkind := s.pkind.set st.length P_LOCAL, parg := s.parg.set st.length (BitVec.ofNat 64 (ε.i.fc.u16 (pc + 1))),
      pb := if st.length < s.pb then st.length else s.pb,
      stype := s.stype.set st.length (s.ltype.getD (ε.i.fc.u16 (pc + 1)) 0),
      ssrc := s.ssrc.set st.length (ε.i.fc.u16 (pc + 1)) })
    (src := (ε.i.fc.u16 (pc + 1) : Int)) (t := s.ltype.getD (ε.i.fc.u16 (pc + 1)) 0) (v := ls[ε.i.fc.u16 (pc + 1)])
    rfl rfl rfl (fun _ => by simp) $$ Hty Ht
  unfold xjKFP
  iapply HK $$ %f %ls %_ %⟨hr, hrip, hls, by simp⟩ Hty HR HVC

spec_holds xwp_CONST := by
  have he := xo_ex_CONST pc st.length ε.i s
  rw [he]
  iintro #Hx HK Hty HR HVC
  have hpk := hV.pk; have hpa := hV.pa; have hpb := hV.pb
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP, HR, #Hpv⟩
  ihave ⟨#Hv, HR⟩ := xo_const_ok hu $$ Hx HR
  generalize ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0 = c
  ihave HR : xjResP ε Φ s.pkind s.parg s.pb f ls st $$ [HR]
  · iapply (xv_resP_close hP); iframe HR; iexact Hpv
  ihave HR := xo_resP_pushK (K := P_CONST) (a := c) (v := constVal c) hP (by unfold NPOOL; omega) (by omega)
    (by omega) (by unfold xpval; rw [if_neg (by decide), if_neg (by decide)]) (fun h => absurd h (by decide)) $$ [HR]
  · iframe HR; imodintro; iapply xo_constVal_ok; iexact Hv
  ihave Hty := xo_ty_push (s := s) (s' := { s with
      pkind := s.pkind.set st.length P_CONST, parg := s.parg.set st.length c,
      pb := if st.length < s.pb then st.length else s.pb,
      stype := s.stype.set st.length (xoCT c), ssrc := s.ssrc.set st.length (-1) })
    (t := xoCT c) (src := -1) (v := constVal c) rfl rfl rfl (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; iapply xo_ty_const
  unfold xjKFP
  iapply HK $$ %f %ls %_ %⟨hr, hrip, hls, by simp⟩ Hty HR HVC


theorem xo_glob_ok {ε : XJEnv} {u : Nat} (hin : x86JitIn ε.fi ε.i) (hu : u < 4096) :
    ε.i.globals + BitVec.ofNat 64 (u * 8) = gVals + BitVec.ofNat 64 (8 * u) ∧
      (gVals + BitVec.ofNat 64 (8 * u)).toNat < 2 ^ 31 := by
  refine ⟨by rw [hin.2.2.2.2.1, Nat.mul_comm]; rfl, ?_⟩
  have hgv : (gVals : Addr) = 0x435320#64 := rfl
  rw [hgv, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

spec_holds xwp_GET_GLOBAL := by
  have he := xo_ex_GET_GLOBAL pc st.length ε.i s hvt
  rw [he] at hc
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  have hpk := hV.pk; have hpa := hV.pa; have hpb := hV.pb
  obtain ⟨ha, ha2⟩ := xo_glob_ok hin hg
  have hJ := hc.seg (bs := absB 1 0x8b T0 (ε.i.globals + BitVec.ofNat 64 (ε.i.fc.u16 (pc + 1) * 8)) ++
      emitB 0 1 0x89 T0 false (preg st.length) 0) (by simp only [List.append_assoc]) rfl rfl hs.stB
      (by simp [emitB])
  rw [ha] at hJ
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP, HR, #Hpv⟩
  ihave ⟨%w, Hp, #Hw, Hcl⟩ := xo_res_gget hg $$ HR
  iapply (xo_wp_ldabs ha2 hJ.left hfit hr.1.1 hrip rfl) $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hc1, hrip1, hg1, -⟩ := h1
  ihave HR := Hcl $$ Hp
  iapply (xv_wp_mov (rd := preg st.length) (rs := T0) (xpreg_lt _) (by decide) hJ.right hfit hc1 hrip1) $$ Hc
  iintro !> %g %⟨hcg, hripg, hgg⟩
  have hne : ∀ r, r ≠ preg st.length → r ≠ T0 → (g .GPR)[r]! = (f .GPR)[r]! := fun r h1 h2 => by
    rw [hgg, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), hg1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
  have hr' : XRegsOk ε g ls := xo_regs_agree hr hcg (fun r h => hne r
    (fun e => by have := xo_preg_rng st.length; omega) (by rw [show T0 = 11 from rfl]; omega))
  have hval : (g .GPR)[preg st.length]! = w := by
    rw [hgg, vector_set!_getElem!_self _ _ _ (xpreg_lt _), hg1, vector_set!_getElem!_self _ _ _ (by decide)]
  ihave HR : xjResP ε Φ s.pkind s.parg s.pb f ls st $$ [HR]
  · iapply (xv_resP_close hP); iframe HR; iexact Hpv
  ihave HR := xo_resP_pushReg (g := g) hP (by unfold NPOOL; omega) (by omega) (by omega) hval
    (fun r h _ _ => hne r h (by rw [show T0 = 11 from rfl]; omega)) $$ [HR]
  · iframe HR; iexact Hw
  ihave Hty := xo_ty_push (s := s) (s' := (jexec (genInsn pc Sep.Op.GET_GLOBAL (st.length : Int)) ε.i s).2)
    (t := AT_UNKNOWN) (src := -1) (v := w) (by rw [he]) (by rw [he]) (by rw [he])
    (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; rw [show AT_UNKNOWN = 0 from rfl]; iapply xo_tyV0
  unfold xjKFP
  rw [he]
  iapply HK $$ %g %ls %_ %⟨hr', by rw [hripg]; exact xb_jpc_eq _ (by
    rw [xv_emitB_mov _ _ (by decide) (xpreg_lt _), ← ha]; simp only [List.length_append, List.length_cons,
      List.length_nil]), hls, by simp⟩ Hty HR HVC


spec_holds xwp_SET_GLOBAL := by
  have e : (st ++ [v]).length = st.length + 1 := by simp
  have he := xo_ex_SET_GLOBAL pc st.length ε.i s
  rw [← e] at he
  rw [he] at hc
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xo_resP_hN hEe $$ HR
  obtain ⟨ha, ha2⟩ := xo_glob_ok hin hg
  have hJ := hc.seg (bs := xvLsB ε.i.fc.nlocals s T0 st.length ++
      absB 1 0x89 T0 (ε.i.globals + BitVec.ofNat 64 (ε.i.fc.u16 (pc + 1) * 8))) (by simp only [List.append_assoc])
      rfl rfl hs.stB (by simp [xvLsB_ne])
  rw [ha] at hJ
  ihave ⟨#Hv, HR⟩ := xv_resP_val (k := st.length) (by simp) $$ HR
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP, HR, #Hpv⟩
  iapply (xv_wp_loadStack (rd := T0) (k := st.length) (by decide) (by simp) hr hP
    (fun h => by rw [hvt] at h; cases h) hls hN hJ.left hfit hrip) $$ Hc HR
  iintro %g1 %⟨hc1, hrip1, hg1⟩ HR
  ihave ⟨%w0, Hp, Hcl⟩ := xo_res_gset hg $$ HR
  iapply (xo_wp_stabs ha2 hJ.right hfit hc1 hrip1 rfl rfl) $$ Hc Hp
  iintro !> Hp %g %h2
  obtain ⟨hcg, hripg, hgg, -⟩ := h2
  have hT : (g1 .GPR)[T0]! = (st ++ [v])[st.length]'(by simp) := by
    rw [hg1, vector_set!_getElem!_self _ _ _ (by decide)]
  rw [hT]
  ihave HR := Hcl $$ %_ Hv Hp
  have hne : ∀ r, r ≠ T0 → (g .GPR)[r]! = (f .GPR)[r]! := fun r h => by
    rw [hgg, hg1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h)]
  have hr' := xo_regs_agree hr hcg (fun r h => hne r (by rw [show T0 = 11 from rfl]; omega))
  ihave HR : xjResP ε Φ s.pkind s.parg s.pb g ls (st ++ [v]) $$ [HR]
  · iapply (xv_resP_close (hP.agree (fun k _ _ _ => hne _ (fun e => by
      have := xo_preg_rng k; rw [show T0 = 11 from rfl] at e; omega)))); iframe HR; iexact Hpv
  ihave HR := xv_resP_pop $$ HR
  ihave Hty := xb_ty_pop st.length $$ Hty
  simp only [List.take_left']
  ihave Hty := xo_ty_congr (s' := (jexec (genInsn pc Sep.Op.SET_GLOBAL ((st ++ [v]).length : Int)) ε.i s).2)
    (by rw [he]) (by rw [he]) (by rw [he]) $$ Hty
  unfold xjKFP
  rw [he]
  iapply HK $$ %g %ls %st %⟨hr', by rw [hripg]; exact xb_jpc_eq _ (by
    rw [← ha]; simp only [List.length_append]), hls, rfl⟩ Hty HR HVC


spec_holds xwp_SET_LOCAL := by
  have e : (st ++ [v]).length = st.length + 1 := by simp
  have he := xo_ex_SET_LOCAL pc st.length ε.i s
  rw [← e] at he
  rw [he] at hc
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xo_resP_hN hEe $$ HR
  have hl64 : ε.i.fc.u16 (pc + 1) < 2 ^ 64 := by have := xo_u16_lt ε.i.fc (pc + 1); omega
  generalize hl : ε.i.fc.u16 (pc + 1) = l at hu hc he hl64
  generalize hcdef : min (st.length - s.pb) NPOOL = c at hc he
  generalize hpk1 : xvConvK l s.parg s.pkind s.pb c = pk1 at hc he
  have hJ := hc.seg (bs := xvConvB l s.parg s.pkind s.pb c ++
      xoSetLB ε.i.fc.nlocals l st.length { s with pkind := pk1 })
    (by simp only [List.append_assoc]) rfl rfl hs.stB (by simp [xoSetLB_ne])
  ihave ⟨#Hvv, HR⟩ := xv_resP_val (k := st.length) (by simp) $$ HR
  have ev : (st ++ [v])[st.length]'(by simp) = v := by simp
  rw [ev]
  ihave ⟨%hP0, HR⟩ := xv_resP_pend $$ HR
  have hP01 := hP0.1
  simp only [List.length_append, List.length_singleton] at hP01
  iapply (xv_wp_convLocal (st := st ++ [v]) (l := l) (pa := s.parg) (pb := s.pb) c (pk := s.pkind) (k := s.pb)
    hr hN (by omega) hl64 (Nat.le_refl _) (by simp; unfold NPOOL at hcdef; omega) hJ.left hfit hrip)
    $$ Hc HR
  iintro %g1 %⟨hc1, hrip1, hg1⟩ HR
  rw [hpk1]
  have hr1 : XRegsOk ε g1 ls := xo_regs_agree hr hc1 (fun r h => hg1 r (by omega))
  ihave HR := xb_resP $$ HR
  icases HR with ⟨%hP1, HR, #Hpv⟩
  have hnl : ∀ j, s.pb ≤ j → j < st.length → pk1.getD j 0 = P_LOCAL → (s.parg.getD j 0).toNat ≠ l := by
    intro j h1 h2 h3 h4
    apply xvConvK_noLoc (l := l) (pa := s.parg) c s.pkind s.pb j h1 (by unfold NPOOL at hcdef hP01; omega)
    rw [hpk1]; refine ⟨h3, ?_⟩
    apply BitVec.eq_of_toNat_eq; rw [h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  have hty : xtyOk (G := G) (HG := HG) s ls (st ++ [v]) ⊢
      xtyOk (jexec (genInsn pc Sep.Op.SET_LOCAL ((st ++ [v]).length : Int)) ε.i s).2 (ls.set l v) st :=
    xo_ty_setL (by rw [he]) (by rw [he]) (by rw [he])
  ihave Hty := hty $$ Hty
  unfold xjKFP
  rw [he]
  by_cases hlr : l < NLREG
  · have hJ2 := hJ.right
    unfold xoSetLB at hJ2; rw [if_pos hlr] at hJ2
    iapply (xv_wp_loadStack (s := { s with pkind := pk1 }) (rd := locReg l) (k := st.length) (xlocReg_ge hlr).2
      (by simp) hr1 hP1 (fun h => by simp [hvt] at h) hls hN hJ2 hfit hrip1) $$ Hc HR
    iintro %g2 %⟨hc2, hrip2, hg2⟩ HR
    rw [ev] at hg2
    have hne2 : ∀ r, r ≠ locReg l → (g2 .GPR)[r]! = (g1 .GPR)[r]! := fun r h => by
      rw [hg2, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h)]
    ihave HR : xjResP ε Φ pk1 s.parg s.pb g2 ls (st ++ [v]) $$ [HR]
    · iapply (xv_resP_close (hP1.agree (fun k _ _ _ => hne2 _ (xpreg_ne_loc hlr)))); iframe HR; iexact Hpv
    ihave HR := xv_resP_pop $$ HR
    ihave HR := xb_resP $$ HR
    icases HR with ⟨%hP2, HR, #Hpv2⟩
    ihave HR := xo_res_lsetR (w := v) hlr $$ HR Hvv
    ihave HR : xjResP ε Φ pk1 s.parg s.pb g2 (ls.set l v) st $$ [HR]
    · iapply (xv_resP_close (hP2.setL hnl (fun _ _ _ _ => rfl))); iframe HR; iexact Hpv2
    have hr2 : XRegsOk ε g2 (ls.set l v) := by
      refine ⟨hr1.1.agree hc2 (fun r h => hne2 r (fun e => by have := xlocReg_ge hlr; omega)), ?_⟩
      intro j w hj hw
      by_cases hjl : j = l
      · subst hjl
        rw [List.getElem?_set_self (by omega)] at hw
        obtain rfl := Option.some.inj hw
        rw [hg2, vector_set!_getElem!_self _ _ _ (xlocReg_ge hlr).2]
      · rw [List.getElem?_set_ne (Ne.symm hjl)] at hw
        rw [hne2 _ (xo_locReg_ne hj hlr hjl)]
        exact hr1.2 j w hj hw
    iapply HK $$ %g2 %(ls.set l v) %st %⟨hr2, by rw [hrip2]; exact xb_jpc_eq _ (by
      unfold xoSetLB; rw [if_pos hlr]; simp only [List.length_append]; try omega), by simp [hls], rfl⟩ Hty HR HVC
  · have hJ2 := hJ.right
    unfold xoSetLB at hJ2; rw [if_neg hlr] at hJ2
    iapply (xv_wp_loadStack (s := { s with pkind := pk1 }) (rd := T0) (k := st.length) (by decide)
      (by simp) hr1 hP1 (fun h => by simp [hvt] at h) hls hN hJ2.left hfit hrip1) $$ Hc HR
    iintro %g2 %⟨hc2, hrip2, hg2⟩ HR
    rw [ev] at hg2
    have hne2 : ∀ r, r ≠ T0 → (g2 .GPR)[r]! = (g1 .GPR)[r]! := fun r h => by
      rw [hg2, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h)]
    have hr2 : XRegsOk ε g2 ls := xo_regs_agree hr1 hc2 (fun r h => hne2 r (by rw [show T0 = 11 from rfl]; omega))
    ihave HR : xjResP ε Φ pk1 s.parg s.pb g2 ls (st ++ [v]) $$ [HR]
    · iapply (xv_resP_close (hP1.agree (fun k _ _ _ => hne2 _ (fun e => by
        have := xo_preg_rng k; rw [show T0 = 11 from rfl] at e; omega)))); iframe HR; iexact Hpv
    ihave HR := xv_resP_pop $$ HR
    ihave HR := xb_resP $$ HR
    icases HR with ⟨%hP2, HR, #Hpv2⟩
    have hT : (g2 .GPR)[T0]! = v := by rw [hg2, vector_set!_getElem!_self _ _ _ (by decide)]
    iapply (xo_wp_stloc (j := l) hu (by omega) hN (by rw [hls, hin.1]; omega) hJ2.right hfit hr2.1 hrip2)
      $$ Hc [] HR
    · rw [hT]; iexact Hvv
    iintro %g3 %⟨hc3, hrip3, hg3⟩ HR
    rw [hT]
    ihave HR : xjResP ε Φ pk1 s.parg s.pb g3 (ls.set l v) st $$ [HR]
    · iapply (xv_resP_close (hP2.setL hnl (fun j _ _ _ => by rw [hg3]))); iframe HR; iexact Hpv2
    have hr3 : XRegsOk ε g3 (ls.set l v) := by
      refine ⟨hr2.1.agree hc3 (fun r _ => by rw [hg3]), ?_⟩
      intro j w hj hw
      rw [List.getElem?_set_ne (by omega)] at hw
      rw [hg3]; exact hr2.2 j w hj hw
    iapply HK $$ %g3 %(ls.set l v) %st %⟨hr3, by rw [hrip3]; exact xb_jpc_eq _ (by
      unfold xoSetLB; rw [if_neg hlr]; simp only [List.length_append]; try omega), by simp [hls], rfl⟩ Hty HR HVC

end

end SafeJIT.X86.Jit
