import SafeJIT.X86.Jit.XBinTy
import SafeJIT.X86.Jit.XBinRes
import SafeJIT.X86.Jit.Intf.XCall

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
  unfold xjRes xjResM xjRes0 xjKontR
  iintro ⟨%lm, %hlm, ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, H8, H9, ⟨%hk, Hr, Hko⟩⟩, H11⟩, #Hok⟩
  isplitr; · ipureintro; omega
  iexists lm
  isplitr; · ipureintro; exact hlm
  isplitr [Hok]
  · iframe
    isplitr; · ipureintro; exact hN
    ipureintro; exact hk
  · iexact Hok

/-- The deopt stub of the instruction serves the guards emitted so far. -/
theorem xb_kd {ε : XJEnv} {Φ : Byte → IP} {q : Nat} {s1 s2 : JS} {ls st : List (BitVec 64)}
    {E : CoPset} (hE : E = ε.msk) (h : XExt s1 s2) :
    xjKD ε Φ q s2 ls st ⊢ ⌜s1.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B q⌝ -∗ xjRes ε Φ ls st -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hE
  unfold xjKD
  iintro HD %hg
  iapply HD; ipureintro
  obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h
  rw [eg]; simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h => absurd h hg

/-- **Storing `r` into stack entry `k`**, dropping the entries above it (nothing pending). -/
theorem xwp_storeStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {E : CoPset} {Φ : Byte → IP} {f : Regs} {r : Nat} {k : Int} {t : Nat}
    (hrr : r < 16) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hv : s.virt = false) (hc : XCF ε.i q s (jexec (storeStack r k t) ε.i s).2)
    (hs : XStB s) (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (jexec (storeStack r k t) ε.i s).2.buf.length⌝ -∗
        xjRes ε Φ0 ls (st.take k.toNat ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hb : (jexec (storeStack r k t) ε.i s).2.buf = s.buf ++ stB R_SLOTS ((ε.i.fc.nlocals + k) * 8) r := by
    simp [storeStack, stackOff, jexec_bind, jexec_get, hv]
  have hj : JSeg (compile ε.i).buf s.buf.length (stB R_SLOTS ((ε.i.fc.nlocals + k) * 8) r) :=
    hc.seg hb (by simp [storeStack, stackOff, jexec_bind, jexec_get, hv])
      (by simp [storeStack, stackOff, jexec_bind, jexec_get, hv]) hs (by simp [stB, emitB])
  have hrk := XRk.of_regs hr
  iintro #Hc #Hv HR HK
  ihave Hb := xb_res_vstk $$ HR
  icases Hb with ⟨%lm, %hlen, Hb, Hcl0⟩
  ihave HR := Hcl0 $$ Hb
  ihave Hst := xb_res_store (k := k.toNat) hk $$ HR
  icases Hst with ⟨Hp, Hcl⟩
  rw [hls]
  have L := wp_jstore (E := E) (Φ := Φ) (r := r) (base := R_SLOTS) (p := rwPerm)
    (off := (ε.i.fc.nlocals + k) * 8)
    (w := st[k.toNat]) hrr (by decide) (by decide) (by omega) (by omega) hj hfit hr.1.1 hrip
    (xb_slot_addr (j := ε.i.fc.nlocals + k.toNat) hrk (by push_cast; omega)) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨(xb_regs_same hrk hcfg1 hg1).regs, by rw [hrip1, hb]; simp⟩
  iapply Hcl $$ Hp Hv

/-! ## The pending stack slots in the code of an instruction -/

theorem XPendAt.fr {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {ls st : List (BitVec 64)}
    {rs : List Nat} (hrs : ∀ r ∈ rs, r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9) :
    XFr rs (fun f => XPendAt pk pa pb f ls st) := fun f g hfg ⟨h1, h2⟩ => by
  refine ⟨h1, fun k hk1 hk2 => ?_⟩
  obtain ⟨h3, h4⟩ := h2 k hk1 hk2
  refine ⟨?_, h4⟩
  rw [h3]; unfold xpval; split
  · rw [hfg _ (by rcases xpreg_cases k with h | h | h | h <;> rw [h] <;> omega) fun hm => by
      have := hrs _ hm; rcases xpreg_cases k with h | h | h | h <;> rw [h] at this <;> simp at this]
  · rfl

/-- The registers of an instruction's code with the pending state of `s`: the register locals
`ls` and the pending slots of the stack `st`. -/
def xbI (s : JS) (ls st : List (BitVec 64)) (f : Regs) : Prop :=
  XLocOk f ls ∧ XPendAt s.pkind s.parg s.pb f ls st

theorem xbI_fr {s : JS} {ls st : List (BitVec 64)} : XFr xScr (xbI s ls st) := fun f g hfg ⟨h1, h2⟩ =>
  ⟨XLocOk.fr (by simp [xScr]) f g hfg h1,
    XPendAt.fr (by simp [xScr]) f g hfg h2⟩

theorem XRk.of_pend {ε : XJEnv} {f : Regs} {s : JS} {ls st : List (BitVec 64)} (hr : XRegsOk ε f ls)
    (hp : XPendAt s.pkind s.parg s.pb f ls st) : XRk ε (xbI s ls st) f :=
  ⟨hr.1, ⟨hr.2, hp⟩, xbI_fr⟩

theorem XRk.pend_regs {ε : XJEnv} {f : Regs} {s : JS} {ls st : List (BitVec 64)}
    (hr : XRk ε (xbI s ls st) f) : XRegsOk ε f ls := ⟨hr.1, hr.2.1.1⟩

/-- The pending values are valid. -/
abbrev xbPV (pb : Nat) (st : List (BitVec 64)) : IP :=
  iprop(□ (∀ (k : Nat) (v : BitVec 64), ⌜pb ≤ k ∧ st[k]? = some v⌝ → valOk v))

/-- The deopt stub of a virtual instruction (starting in `s`) serves the guards emitted so far. -/
theorem xb_kdp {ε : XJEnv} {Φ : Byte → IP} {q : Nat} {s s1 s2 : JS} {ls st : List (BitVec 64)}
    {E : CoPset} (hE : E = ε.msk) (h : XExt s1 s2) :
    xjKDP ε Φ q s2 s ls st ⊢ xbPV s.pb st -∗ ⌜s1.guards ≠ []⌝ -∗ ∀ g, ⌜XRk ε (xbI s ls st) g ∧ g .RIP = jpc ε.B q⌝ -∗
      xjRes ε Φ ls (st.take s.pb) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hE
  unfold xjKDP xjResP
  iintro HD #Hpv %hg %g %⟨hrg, hrip⟩ HR
  iapply HD $$ %_ %g %⟨hrg.pend_regs, hrip⟩
  · obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h
    rw [eg]; simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h => absurd h hg
  isplitl []; · ipureintro; exact hrg.2.1.2
  isplitl [HR]; · iexact HR
  iexact Hpv

/-- Entering the code of a virtual instruction. -/
theorem xb_resP {ε : XJEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} :
    xjResP ε Φ pk pa pb f ls st ⊢ ⌜XPendAt pk pa pb f ls st⌝ ∗ xjRes ε Φ ls (st.take pb) ∗ xbPV pb st := by
  unfold xjResP; iintro ⟨%h, HR, #Hp⟩; isplitl []; · ipureintro; exact h
  iframe; iexact Hp

/-- A frame without pending slots. -/
theorem xb_resP_of_le {ε : XJEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} (h : st.length ≤ pb) :
    xjRes ε Φ ls st ⊢ xjResP ε Φ pk pa pb f ls st := by
  unfold xjResP
  iintro HR
  isplitl []; · ipureintro; exact XPendAt.of_le h
  isplitl [HR]; · rw [List.take_of_length_le h]; iexact HR
  imodintro; iintro %k %v %⟨h1, h2⟩
  have := (List.getElem?_eq_some_iff.1 h2).1; omega

set_option maxHeartbeats 400000 in
/-- `mov rd, rs` into a register of the pending pool. -/
theorem xstep_movp {ε : XJEnv} {I A : Regs → Prop} {R : IP} {E : CoPset} {Φ : Byte → IP} {f : Regs}
    {n rd rs : Nat} {v : BitVec 64} (hrd : rd = 6 ∨ rd = 7 ∨ rd = 8 ∨ rd = 9) (hrs : rs = 0 ∨ rs = 2 ∨ rs = 11)
    (hI : XFr [rd] I) (hA : XFr [rd] A) (hj : JSeg (compile ε.i).buf n (emitB 0 1 0x89 rs false rd 0))
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B n)
    (hAf : A f ∧ (f .GPR)[rs]! = v) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (n + (emitB 0 1 0x89 rs false rd 0).length) ∧ A g ∧
          (g .GPR)[rd]! = v⌝ -∗ R -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  rcases hrd with rfl | rfl | rfl | rfl <;> rcases hrs with rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) [emitB, rexOf] at hj ⊢
    iintro #Hc HR HK
    repeat xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; try exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
    simp only [hgpr]; try xjget
    have h2 := hAf.2
    first | exact h2 | simpa using h2

theorem xpreg_mod {a b : Nat} (h : preg a = preg b) : a % 4 = b % 4 := by
  unfold preg NPOOL at h
  have ha : a % 4 < 4 := Nat.mod_lt _ (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize a % 4 = x at ha h ⊢
  generalize b % 4 = y at hb h ⊢
  rcases x with _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | y <;>
    first | rfl | omega | (simp [pool, RSI, RDI, R8, R9] at h)

/-- The pending state after storing `v` (in `preg k`) to stack entry `k` virtually. -/
theorem XPendAt.store {pk : List Nat} {pa : List (BitVec 64)} {pb k : Nat} {f g : Regs}
    {ls st : List (BitVec 64)} {v : BitVec 64} (hp : XPendAt pk pa pb f ls st) (hk : k < st.length) (hpk : k < pk.length)
    (hg : ∀ r, r < 16 → r ≠ preg k → (g .GPR)[r]! = (f .GPR)[r]!) (hv : (g .GPR)[preg k]! = v) :
    XPendAt (pk.set k P_REG) (pa.set k 0) (if k < pb then k else pb) g ls (st.take k ++ [v]) := by
  obtain ⟨hl, hp⟩ := hp
  unfold NPOOL at hl
  have hlen : (st.take k ++ [v]).length = k + 1 := by simp; omega
  refine ⟨by rw [hlen]; unfold NPOOL; split <;> omega, fun j h1 h2 => ?_⟩
  rw [hlen] at h2
  rcases Nat.lt_or_ge j k with hj | hj
  · have hpb : pb ≤ j := by split at h1 <;> omega
    obtain ⟨e1, e2⟩ := hp j hpb (by omega)
    have g1 : (st.take k ++ [v])[j]? = st[j]? := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
    have hpk : (pk.set k P_REG).getD j 0 = pk.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, Nat.ne_of_gt hj]
    have hpa : (pa.set k 0).getD j 0 = pa.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, Nat.ne_of_gt hj]
    rw [g1, hpk, hpa, e1]
    refine ⟨?_, e2⟩
    unfold xpval; split
    · rw [hg _ (by rcases xpreg_cases j with h | h | h | h <;> rw [h] <;> omega)
        fun h => by have := xpreg_mod h; omega]
    · rfl
  · have : j = k := by omega
    subst this
    have g1 : (st.take j ++ [v])[j]? = some v := by
      rw [List.getElem?_append_right (List.length_take_le j st), List.length_take, Nat.min_eq_left (by omega), Nat.sub_self]; rfl
    have hpk' : (pk.set j P_REG).getD j 0 = P_REG := by
      simp [List.getD_eq_getElem?_getD, hpk]
    rw [g1, hpk']
    refine ⟨?_, fun h => absurd h (by decide)⟩
    unfold xpval; simp [hv]

/-- **Storing `r` into stack entry `k`** with pending slots. -/
theorem xwp_storeStackP {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {E : CoPset} {Φ : Byte → IP} {f : Regs} {r : Nat} {k : Int} {t : Nat}
    (hrr : r = RAX ∨ r = RDX ∨ r = T0) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hpk : k.toNat < s.pkind.length)
    (hls : ls.length = ε.i.fc.nlocals) (hN : 8 * ε.N ≤ 0x800000) (hnv : s.virt = false → st.length ≤ s.pb)
    (hc : XCF ε.i q s (jexec (storeStack r k t) ε.i s).2)
    (hs : XStB s) (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjResP ε Φ0 s.pkind s.parg s.pb f ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (jexec (storeStack r k t) ε.i s).2.buf.length⌝ -∗
        xjResP ε Φ0 (jexec (storeStack r k t) ε.i s).2.pkind (jexec (storeStack r k t) ε.i s).2.parg
          (jexec (storeStack r k t) ε.i s).2.pb g ls (st.take k.toNat ++ [(f .GPR)[r]!]) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hr16 : r < 16 := by rcases hrr with rfl | rfl | rfl <;> decide
  cases hv : s.virt
  · have e : (jexec (storeStack r k t) ε.i s).2.pkind = s.pkind ∧ (jexec (storeStack r k t) ε.i s).2.parg = s.parg ∧
        (jexec (storeStack r k t) ε.i s).2.pb = s.pb := by
      simp [storeStack, stackOff, jexec_bind, hv]
    have hl := hnv hv
    iintro #Hc #Hv HR HK
    ihave HR := xb_resP $$ HR
    icases HR with ⟨-, HR, -⟩
    rw [List.take_of_length_le hl]
    iapply xwp_storeStack (k := k) (t := t) hr16 hk0 hk hls hN hv hc hs hfit hr hrip $$ Hc Hv HR
    iintro %g %hg HR
    iapply HK $$ %g %hg
    rw [e.1, e.2.1, e.2.2]
    iapply xb_resP_of_le (by simp; omega) $$ HR
  · have hpr := xpreg_cases k.toNat
    have hb : (jexec (storeStack r k t) ε.i s).2.buf = s.buf ++ emitB 0 1 0x89 r false (preg k.toNat) 0 := by
      simp [storeStack, setPending, MOV, jexec_bind, jexec_emit, hv]
    have e : (jexec (storeStack r k t) ε.i s).2.pkind = s.pkind.set k.toNat P_REG ∧
        (jexec (storeStack r k t) ε.i s).2.parg = s.parg.set k.toNat 0 ∧
        (jexec (storeStack r k t) ε.i s).2.pb = if k.toNat < s.pb then k.toNat else s.pb := by
      simp [storeStack, setPending, MOV, jexec_bind, jexec_emit, hv]
      by_cases h : k < (s.pb : Int)
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    have hj : JSeg (compile ε.i).buf s.buf.length (emitB 0 1 0x89 r false (preg k.toNat) 0) :=
      hc.seg hb (by simp [storeStack, setPending, MOV, jexec_bind, jexec_emit, hv])
        (by simp [storeStack, setPending, MOV, jexec_bind, jexec_emit, hv]) hs (by simp [emitB])
    rw [e.1, e.2.1, e.2.2]
    iintro #Hc #Hv HR HK
    ihave HR := xb_resP $$ HR
    icases HR with ⟨%hp, HR, #Hpv⟩
    have hA : XFr [preg k.toNat] (fun g => ∀ x, x < 16 → x ≠ preg k.toNat → (g .GPR)[x]! = (f .GPR)[x]!) :=
      fun g1 g2 h12 h1 x hx hne => by rw [h12 x hx (by simpa using hne)]; exact h1 x hx hne
    iapply xstep_movp (I := fun g => XLocOk g ls) (v := (f .GPR)[r]!) hpr hrr
      (XLocOk.fr (by intro x hx; simp at hx; rcases hpr with h | h | h | h <;> omega)) hA hj hfit
      (XRk.of_regs hr) hrip ⟨fun _ _ _ => rfl, rfl⟩ $$ Hc HR
    iintro %g %⟨hrg, hrip1, hag, hgv⟩ HR
    have hp' := XPendAt.store hp hk hpk hag hgv
    iapply HK $$ %g %⟨hrg.regs, by rw [hrip1, hb]; simp⟩
    unfold xjResP
    isplitl []; · ipureintro; exact hp'
    isplitl [HR]
    · by_cases hkb : k.toNat < s.pb
      · rw [if_pos hkb, List.take_left' (by simp; omega)]
        ihave HR := xb_res_pop (k := k.toNat) (by simp; omega) $$ HR
        rw [List.take_take, Nat.min_eq_left (by omega)]
        iexact HR
      · rw [if_neg hkb, List.take_append_of_le_length (by simp; omega), List.take_take,
          Nat.min_eq_left (by omega)]
        iexact HR
    imodintro
    iintro %j %w %⟨h1, h2⟩
    rcases Nat.lt_or_ge j k.toNat with hj | hj
    · have : (st.take k.toNat ++ [(f .GPR)[r]!])[j]? = st[j]? := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
      rw [this] at h2
      iapply Hpv $$ %j %w %⟨by split at h1 <;> omega, h2⟩
    · have hjk : j = k.toNat := by
        have := (List.getElem?_eq_some_iff.1 h2).1; simp at this; omega
      subst hjk
      rw [List.getElem?_append_right (List.length_take_le _ st), List.length_take, Nat.min_eq_left (by omega),
        Nat.sub_self] at h2
      simp at h2; subst h2
      iexact Hv

end

end SafeJIT.X86.Jit
