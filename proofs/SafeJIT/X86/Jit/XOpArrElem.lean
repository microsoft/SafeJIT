import SafeJIT.X86.Jit.XOpArrGuard

set_option linter.unusedSectionVars false

/-! `GET_ELEM`/`SET_ELEM` in x86 JIT code: the `S_ARRAY` fast paths (array and int guards on
`rax`/`rcx`, bounds check, element load/store into the opened array), combined with the generic
helper-call paths. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

theorem xo_tr_idxcmp {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    (hA : XFr [RCX] A) :
    XTr ε I q s (do MOV32 RCX RCX; ALU ALU_CMP 1 RCX T0 : JM Unit) R A
      (fun g => A g ∧ ((g .GPR)[RCX]!).toNat < 2 ^ 32 ∧
        (g .CF = 1#1 → ((g .GPR)[RCX]!).toNat < ((g .GPR)[T0]!).toNat)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RCX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_, ?_⟩ HR
  all_goals expose_names
  all_goals simp only [hcf, hgpr, gpr32]; xjget
  · simp only [BitVec.toNat_setWidth]; omega
  · rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
    simp [BitVec.usubOverflow]

theorem xo_tr_scale {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {n : Nat}
    {d : BitVec 64} (hA : XFr [T0, RCX] A) :
    XTr ε I q s (do SHIFTI SH_SHL 1 RCX 3; ALU ALU_ADD 1 T0 RCX : JM Unit) R
      (fun g => A g ∧ ((g .GPR)[RCX]!).toNat < n ∧ (g .GPR)[T0]! = d)
      (fun g => A g ∧ ∃ i, i < n ∧ (g .GPR)[T0]! = d + BitVec.ofNat 64 (8 * i)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0, RCX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, _, hAf.2.1, ?_⟩ HR
  expose_names
  simp only [hgpr]; xjget
  have h11 : (f_1 .GPR)[11]! = d := hAf.2.2
  rw [h11, show (3#8 &&& 63#8) = 3#8 by decide]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem xo_ptr_ldLenT0 {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {p : Addr} {n : Nat}
    (hR : R ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ R))
    (hA : XFr [T0] A) (hAp : ∀ g, A g → (g .GPR)[RAX]! = p) :
    XPTr ε I s (LOAD32 T0 RAX AR_LEN) R A
      (fun g => A g ∧ (g .GPR)[T0]! = (BitVec.ofNat 32 n).setWidth 64) := by
  refine ⟨[0x44, 0x8b, 0x58, 0x04], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB,
    modOf, rexOf, T0, R11, RAX, AR_LEN], by simp, fun E Φ f m hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  have h7 : (f .GPR)[0]! = p := hAp f hP
  iintro #Hc HR HK
  ihave ⟨Hal, Hcl⟩ := hR $$ HR
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xjstep Hc hj with Hal (v := BitVec.ofNat 32 n)
  case hea => rw [h7]; exact xo_canon huser (by simp)
  case h1 => rw [h7]; exact hdat.load4 hfit'
  case h2 => rw [h7]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4 (p + 4#64)]
  ihave HR := Hcl $$ Hal
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hP, ?_⟩ HR
  simp only [hgpr]; xjget

theorem xo_ptr_ldDat {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {p d : Addr}
    (hR : R ⊢ ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ R))
    (hA : XFr [T0] A) (hAp : ∀ g, A g → (g .GPR)[RAX]! = p) :
    XPTr ε I s (LOAD T0 RAX AR_DATA) R A (fun g => A g ∧ (g .GPR)[T0]! = d) := by
  refine ⟨[0x4c, 0x8b, 0x58, 0x10], by simp (config := { decide := true }) [LOAD, jexec_emit, emitB, memB,
    modOf, rexOf, T0, R11, RAX, AR_DATA], by simp, fun E Φ f m hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  have h7 : (f .GPR)[0]! = p := hAp f hP
  iintro #Hc HR HK
  ihave ⟨Hd, Hcl⟩ := hR $$ HR
  rw [ptsN_eq_bytes 8 (p + 16#64)]
  xjstep Hc hj with Hd (v := d)
  case hea => rw [h7]; exact xo_canon huser (by simp)
  case h1 => rw [h7]; exact xo_ld8 hdat hfit'
  case h2 => rw [h7]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (p + 16#64)]
  ihave HR := Hcl $$ Hd
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hP, ?_⟩ HR
  simp only [hgpr]; xjget

theorem xo_ptr_ldElem {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {vs : List (BitVec 64)}
    {d : Addr}
    (hR : ∀ i (h : i < vs.length), R ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] -∗ R))
    (hA : XFr [RAX] A) :
    XPTr ε I s (LOAD RAX T0 0) R
      (fun g => A g ∧ ∃ i, i < vs.length ∧ (g .GPR)[T0]! = d + BitVec.ofNat 64 (8 * i))
      (fun g => A g ∧ ∃ i, ∃ h : i < vs.length, (g .GPR)[RAX]! = vs[i]) := by
  refine ⟨[0x49, 0x8b, 0x03], by simp (config := { decide := true }) [LOAD, jexec_emit, emitB, memB,
    modOf, rexOf, T0, R11, RAX], by simp, fun E Φ f m hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  obtain ⟨hA0, i, hi, h11⟩ := hP
  replace h11 : (f .GPR)[11]! = d + BitVec.ofNat 64 (8 * i) := h11
  iintro #Hc HR HK
  ihave ⟨He, Hcl⟩ := hR i hi $$ HR
  rw [ptsN_eq_bytes 8 (d + _)]
  xjstep Hc hj with He (v := vs[i])
  case hea => rw [h11]; exact xo_canon huser (by simp)
  case h1 => rw [h11]; exact xo_ld8 hdat hfit'
  case h2 => rw [h11]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (d + _)]
  ihave HR := Hcl $$ He
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hA0, i, hi, ?_⟩ HR
  simp only [hgpr]; xjget

theorem xo_ptr_stElem {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {n : Nat} {d v : Addr}
    (hR : ∀ i, i < n → R ⊢ ∃ w0, ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w0 ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 v -∗ R))
    (hA : XFr [] A) :
    XPTr ε I s (STORE T0 0 RDX) R
      (fun g => A g ∧ (g .GPR)[RDX]! = v ∧ ∃ i, i < n ∧ (g .GPR)[T0]! = d + BitVec.ofNat 64 (8 * i)) A := by
  refine ⟨[0x49, 0x89, 0x13], by simp (config := { decide := true }) [STORE, jexec_emit, emitB, memB,
    modOf, rexOf, T0, R11, RDX], by simp, fun E Φ f m hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  obtain ⟨hA0, h2, i, hi, h11⟩ := hP
  replace h11 : (f .GPR)[11]! = d + BitVec.ofNat 64 (8 * i) := h11
  replace h2 : (f .GPR)[2]! = v := h2
  iintro #Hc HR HK
  ihave ⟨%w0, He, Hcl⟩ := hR i hi $$ HR
  rw [ptsN_eq_bytes 8 (d + _)]
  xjstep Hc hj with He writes (bytesOf 8 v)
  case hea => rw [h11]; exact xo_canon huser (by simp)
  case h1 => rw [h11]; exact xo_rd8 hdat hfit' rfl
  case h2 => rw [h11]; exact xo_wr8 hdat hfit' rfl
  case left => rw [h11]; simpa using writes_store _
  case left => rw [h11, h2]; exact hdat.store (n := 8) (by simp) (by decide) _
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave HR := Hcl $$ He
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (fun _ _ _ => rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hA0⟩ HR

theorem xo_tr_elemAddr {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    {p d : Addr} {n : Nat}
    (hR1 : R ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ R))
    (hR2 : R ⊢ ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ R))
    (hn : n < 2 ^ 32) (hA : XFr [T0, RCX] A) (hAp : ∀ g, A g → (g .GPR)[RAX]! = p) :
    XTr ε I q s elemAddr R A (fun g => A g ∧ ∃ i, i < n ∧ (g .GPR)[T0]! = d + BitVec.ofNat 64 (8 * i)) := by
  refine XTr.of_eq (m' := LOAD32 T0 RAX AR_LEN >>= fun _ =>
      (do MOV32 RCX RCX; ALU ALU_CMP 1 RCX T0 : JM Unit) >>= fun _ => deoptIf (some CC_AE) >>= fun _ =>
      LOAD T0 RAX AR_DATA >>= fun _ => (do SHIFTI SH_SHL 1 RCX 3; ALU ALU_ADD 1 T0 RCX : JM Unit))
    (by simp [elemAddr, jexec_bind]) ?_
  have xl : XAp (LOAD T0 RAX AR_DATA) := by unfold LOAD; xap
  have xl4 : XAp (LOAD32 T0 RAX AR_LEN) := by unfold LOAD32; xap
  refine XTr.bind xl4 (fun _ => by (try unfold LOAD); xap) (XPTr.tr (xo_ptr_ldLenT0 hR1 (hA.mono (by simp)) hAp)) ?_
  have hA1 : XFr [RCX] (fun g => A g ∧ (g .GPR)[T0]! = (BitVec.ofNat 32 n).setWidth 64) :=
    XFr.and_reg (r := T0) (p := fun w => w = _) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD); xap) (xo_tr_idxcmp hA1) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by (try unfold LOAD); xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2, h3⟩ =>
      ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hg]; exact h2, by rw [hc, hg]; exact h3⟩
  have hA2 : XFr [T0] (fun g => A g ∧ ((g .GPR)[RCX]!).toNat < n) :=
    XFr.and_reg (r := RCX) (p := fun w => w.toNat < n) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind xl (fun _ => by (try unfold LOAD); xap) (XTr.conseq (XPTr.tr (xo_ptr_ldDat (d := d) hR2 hA2
    (fun g h => hAp g h.1))) ?_ (fun _ h => h)) ?_
  · rintro g ⟨⟨⟨hAg, h11⟩, _, hc⟩, hn'⟩
    refine ⟨hAg, ?_⟩
    have := hc (xb_cf_one hn')
    rw [h11] at this
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)] using this
  exact XTr.conseq (xo_tr_scale hA) (fun g h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ h => h)

/-- An array's fields and element block (the body of `arrRaw`). -/
def xoArr (p : Addr) (vs : List (BitVec 64)) (cap : Nat) (d : Addr) (rest : List Byte) : IP :=
  iprop(⌜vs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 28⌝ ∗
    ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) ∗
    ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ anyBytes (p + 12#64) 4 ∗
    ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ mblock d (8 * cap) (wordsBytes vs ++ rest))

theorem xo_arr_len {p d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {X : IP} :
    xoArr p vs cap d rest ∗ X ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) ∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) -∗ xoArr p vs cap d rest ∗ X) := by
  unfold xoArr
  iintro ⟨⟨%hac, Hal, Hcap, Hpad, Hd, Hdm⟩, HX⟩
  iframe Hal
  iintro Hal
  iframe
  ipureintro; exact hac

theorem xo_arr_dat {p d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {X : IP} :
    xoArr p vs cap d rest ∗ X ⊢ ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗
      (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ xoArr p vs cap d rest ∗ X) := by
  unfold xoArr
  iintro ⟨⟨%hac, Hal, Hcap, Hpad, Hd, Hdm⟩, HX⟩
  iframe Hd
  iintro Hd
  iframe
  ipureintro; exact hac

theorem xo_arr_st {p d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {X : IP} {i : Nat}
    (hi : i < vs.length) (w : BitVec 64) :
    xoArr p vs cap d rest ∗ X ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ xoArr p (vs.set i w) cap d rest ∗ X) := by
  unfold xoArr mblock
  iintro ⟨⟨%hac, Hal, Hcap, Hpad, Hd, %hdm, Hdh, Hdp, Hdb⟩, HX⟩
  ihave ⟨He, Hset⟩ := arr_set vs rest i d hi $$ Hdb
  iframe He
  iintro He
  ihave Hdb := Hset $$ %w He
  have hl' : (wordsBytes (vs.set i w) ++ rest).length = 8 * cap := by
    have := hdm.2.2.2
    simp only [List.length_append, wordsBytes_length, List.length_set] at this ⊢; exact this
  rw [List.length_set]
  iframe
  isplitl []; · ipureintro; exact hac
  ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hl'⟩

theorem xo_arr_el {p d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {X : IP} {i : Nat}
    (hi : i < vs.length) :
    xoArr p vs cap d rest ∗ X ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] -∗ xoArr p vs cap d rest ∗ X) := by
  have e := xo_arr_st (p := p) (d := d) (cap := cap) (rest := rest) (X := X) hi vs[i]
  rw [List.set_getElem_self] at e
  exact e

theorem xo_arr_open {p : Addr} {W : IP} :
    rtWorld ∗ (rtWorld -∗ W) ∗ □ objAt p .arr ⊢ ∃ vs cap d rest, ⌜vs.length < 2 ^ 32⌝ ∗
      xoArr p vs cap d rest ∗ □ ([∗list] v ∈ vs, valOk v) ∗ (arrBody p -∗ W) := by
  unfold xoArr
  iintro ⟨HW, Hcl, #Ho⟩
  ihave ⟨%vs, Hraw, #Hvs, Hwc⟩ := rtWorld_arrX $$ Ho HW
  unfold arrRaw
  icases Hraw with ⟨%cap, %d, %rest, %hac, Hraw⟩
  iexists vs, cap, d, rest
  isplitr; · ipureintro; omega
  isplitl [Hraw]
  · isplitr; · ipureintro; exact hac
    iexact Hraw
  isplitl []; · imodintro; iexact Hvs
  iintro Hb; iapply Hcl; iapply Hwc $$ Hb

theorem xo_arr_close {p d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} :
    xoArr p vs cap d rest ∗ □ ([∗list] v ∈ vs, valOk v) ⊢ arrBody p := by
  unfold xoArr
  iintro ⟨HA, #Hvs⟩
  unfold arrBody arrRaw
  iexists vs
  isplitl [HA]
  · iexists cap, d, rest; iexact HA
  iexact Hvs

theorem xo_ex_GE_arr {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc = S_ARRAY) :
    (jexec (genGetElem pc d) i s).2 = (jexec ((((loadStack RAX (d - 2) >>= fun _ => loadStack RCX (d - 1)) >>=
      fun _ => guardArray RAX (d - 2)) >>= fun _ => guardInt RCX (d - 1)) >>=
      fun _ => (elemAddr >>= fun _ => LOAD RAX T0 0) >>= fun _ => storeStack RAX (d - 2) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetElem, jexec_bind, hrd]
  rw [if_neg (by simpa using h)]
  simp only [jexec_bind]

/-- The residue while an array element is read: the opened array. -/
def xoGeR (p : Addr) (W F : IP) (b : {b : List (BitVec 64) × Nat × Addr × List Byte // b.1.length < 2 ^ 32}) :
    IP :=
  iprop(xoArr p b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 ∗ (□ ([∗list] v ∈ b.1.1, valOk v) ∗ (arrBody p -∗ W) ∗ □ F))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem xo_GE_arr {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b : BitVec 64} (hst : strategy ε.i pc = S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31)
    (hs : XStW s) (hV : XVOk ε.i s (st.length + 2))
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 s ls (st ++ [a, b]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a, b]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_GE hfb, xo_ex_GE_arr hst] at hc ⊢
  have e2 : (((st ++ [a, b]).length : Nat) : Int) - 2 = ((st.length : Nat) : Int) := by simp
  have e1 : (((st ++ [a, b]).length : Nat) : Int) - 1 = ((st.length + 1 : Nat) : Int) := by simp; omega
  rw [show st.length + 1 = ((st.length : Nat) : Int).toNat + 1 by simp]
  rw [e2, e1] at hc ⊢
  have hga : (st ++ [a, b])[st.length]? = some a := by simp
  have hsa : (st ++ [a, b])[((st.length : Nat) : Int).toNat]'(by simp) = a := by simp
  have hnv : s.virt = false → (st ++ [a, b]).length ≤ s.pb := fun h => by simpa using hV.nv h
  have hpk : ((st.length : Nat) : Int).toNat < s.pkind.length := by have := hV.pk; simp; omega
  iintro #Hx HKD HKF #Hty HR HVC
  ihave ⟨#Va, HR⟩ := vsm2_resP_val (k := st.length) (by simp) $$ HR
  rw [show (st ++ [a, b])[st.length]'(by simp) = a by simp]
  ihave ⟨%kd, #HF, %hk⟩ := xo_arr_kd (k := st.length) hga $$ [Hty Va]
  · isplitl []; · iexact Hty
    iexact Va
  have tl : XTk (loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int)) :=
    XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _
  have hk' : (jexec (loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int)) ε.i s).2.stype.getD
      ((st.length : Nat) : Int).toNat 0 = AT_ARRAY → a >>> 48 = 0xFFFC#64 ∧ kd = .arr := by
    rw [xo_tk_st tl]; simpa using hk
  have xga : ∀ r k, XAp (guardArray r k) := fun r k => by unfold guardArray LOAD32; xap
  have xl : XAp (LOAD RAX T0 0) := by unfold LOAD; xap
  have xea : XAp elemAddr := by unfold elemAddr LOAD32 LOAD; xap
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  let F : IP := iprop(⌜a >>> 48 = 0xFFFC#64⌝ -∗ objAt (a &&& ptrMask) kd)
  let R0 : IP := xjRes ε Φ ls ((st ++ [a, b]).take s.pb)
  let Q1 : Regs → Prop := fun g => True ∧ (g .GPR)[RAX]! = a &&& ptrMask ∧ a >>> 48 = 0xFFFC#64 ∧ kd = .arr
  let m1 : JM Unit := ((loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int)) >>= fun _ => guardArray RAX ((st.length : Nat) : Int)) >>=
    fun _ => guardInt RCX ((st.length + 1 : Nat) : Int)
  let m2 : JM Unit := elemAddr >>= fun _ => LOAD RAX T0 0
  have hQ1 : XFr [T0, RCX] Q1 :=
    fun f g hfg ⟨h1, h2, h3⟩ => ⟨h1, (hfg RAX (by decide) (by decide)).trans h2, h3⟩
  have hAR : XFr [RCX] (fun g => True ∧ (g .GPR)[RAX]! = (st ++ [a, b])[((st.length : Nat) : Int).toNat]'(by simp)) :=
    XFr.and_reg (r := RAX) (p := fun w => w = _) T (by decide) (by decide)
  have ha1 : XAp m1 := XAp.bind (XAp.bind (XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    fun _ => xga _ _) fun _ => xap_guardInt _ _
  have hm1 : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls (st ++ [a, b])) q s m1 iprop(R0 ∗ □ F)
      (fun _ => True) Q1 := fun hN =>
    XTr.bind (XAp.bind (XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _) fun _ => xga _ _)
      (fun _ => xap_guardInt _ _)
      (XTr.bind (XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _) (fun _ => xga _ _)
        (XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
          (xf_tr_frameP (F := F) (xtr_loadStackP (s1 := s) rfl (rd := RAX) (by simp) T hnv hls
            (by omega) (by simp) hN))
          (xf_tr_frameP (F := F) (xtr_loadStackP ((xtk_loadStack RAX _).pend ε.i s) (rd := RCX) (by simp)
            hAR hnv hls (by omega) (by simp) hN)))
        (XTr.conseq (xo_tr_guardArr (v := a) (kd := kd) (A := fun _ => True) xf_res_rt T)
          (fun g hg => ⟨trivial, hg.1.2.trans hsa, hk'⟩) (fun g hg => hg)))
      (XTr.conseq (xtr_guardInt (k := ((st.length + 1 : Nat) : Int)) (Or.inr rfl) hQ1)
        (fun g hg => hg) (fun g hg => hg.1))
  have hpe1 : xbPend (jexec m1 ε.i s).2 = xbPend s :=
    XPk.bind (XPk.bind (XPk.of_tk tl) (fun _ => xpk_guardArray _ _)) (fun _ => xpk_guardInt _ _) ε.i s
  have hty : ∀ g, Q1 g → xtyOk s ls (st ++ [a, b]) ∗ □ F ⊢ xtyOk (jexec m1 ε.i s).2 ls (st ++ [a, b]) := by
    intro g ⟨_, _, hp, hkd⟩
    subst hkd
    simp only [m1]
    rw [jexec_bind, jexec_bind]
    iintro ⟨#Hty, #HF⟩
    ihave #Ho := HF $$ %hp
    ihave #Hty1 := xo_ty_guardArr (r := RAX) (i := ε.i) (k := ((st.length : Nat) : Int))
      (st := st ++ [a, b]) (tl ε.i s) (by simp) $$ [Hty Ho]
    · isplitl []; · iexact Hty
      rw [hsa]; unfold xarrV
      isplitl []; · ipureintro; exact hp
      iexact Ho
    ihave %hal := xb_ty_al $$ Hty1
    iapply (xb_ty_W (xtym_guardInt RCX (by simp) ε.i _ hal)) $$ Hty1
  have W := vsm2_wp_arr2 (B := {b : List (BitVec 64) × Nat × Addr × List Byte // b.1.length < 2 ^ 32})
    (F := F) (Rx := xoGeR (a &&& ptrMask) R0 F) (P := fun _ => True) (Q1 := Q1)
    (Q2 := fun b g => True ∧ ∃ i, ∃ h : i < b.1.1.length, (g .GPR)[RAX]! = b.1.1[i])
    (r := RAX) (t := AT_UNKNOWN) (m2 := m2)
    hm1 ha1
    (by
      intro g ⟨_, _, hp, hkd⟩
      subst hkd
      iintro ⟨HR, #HF⟩
      ihave #Ho := HF $$ %hp
      ihave ⟨HW, Hcl⟩ := xf_res_rt $$ HR
      ihave ⟨%vs, %cap, %d, %rest, %hl, HA, #Hvs, Hc⟩ := xo_arr_open $$ [HW Hcl]
      · iframe; iexact Ho
      iexists ⟨(vs, cap, d, rest), hl⟩
      unfold xoGeR
      iframe HA Hc
      isplitl []; · iexact Hvs
      iexact HF)
    (by
      intro b
      unfold xoGeR
      iintro ⟨HA, #Hvs, Hc, -⟩
      iapply Hc
      iapply xo_arr_close
      iframe HA; iexact Hvs)
    (by
      rintro ⟨⟨vs, cap, d, rest⟩, hlen⟩ _
      exact XTr.bind xea (fun _ => xl)
        (xo_tr_elemAddr (p := a &&& ptrMask) (d := d) (n := vs.length) (by unfold xoGeR; exact xo_arr_len)
          (by unfold xoGeR; exact xo_arr_dat) hlen hQ1 (fun g h => h.2.1))
        (XTr.conseq (XPTr.tr (xo_ptr_ldElem (A := fun _ => True)
          (fun i h => by unfold xoGeR; exact xo_arr_el h) T)) (fun g h => ⟨trivial, h.2⟩) (fun _ h => h)))
    (XAp.bind xea fun _ => xl) (by simp only [m2]; unfold elemAddr LOAD32 LOAD; xtk) hpe1
    (by
      rintro b g ⟨_, i, hi, he⟩
      rw [he]
      unfold xoGeR
      iintro ⟨HA, #Hvs, Hc, #HF⟩
      ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
      isplitl []; · imodintro; iexact Hvi
      iframe HA Hc
      isplitl []; · iexact Hvs
      iexact HF)
    hty
    (fun _ _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h)
    trivial (Or.inl rfl) (by omega) (by simp) hpk hnv hq hr hrip hls hs hc
  iapply W $$ Hx HKF HKD Hty HF HR HVC

theorem xo_ex_SE_arr {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc = S_ARRAY) :
    (jexec (genSetElem pc d) i s).2 = (jexec ((((loadStack RAX (d - 3) >>= fun _ => loadStack RCX (d - 2) >>=
      fun _ => loadStack RDX (d - 1)) >>= fun _ => guardArray RAX (d - 3)) >>= fun _ => guardInt RCX (d - 2)) >>=
      fun _ => (elemAddr >>= fun _ => STORE T0 0 RDX) >>= fun _ =>
      storeStack RDX (d - 3) (s.stype.getD (d - 1).toNat 0)) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  have hst : ∀ s, jexec (stypeAt (d - 1)) i s = (s.stype.getD (d - 1).toNat 0, s) := fun _ => rfl
  rw [genSetElem, jexec_bind, hst]
  dsimp only
  rw [jexec_bind, hrd]
  dsimp only
  rw [if_neg (by simpa using h)]
  simp only [jexec_bind]

/-- The residue while an array element is written: the opened array, of fixed length. -/
def xoSeR (p : Addr) (W F : IP) (v : BitVec 64) (b : {b : Nat × Nat × Addr × List Byte // b.1 < 2 ^ 32}) :
    IP :=
  iprop(∃ vs, ⌜vs.length = b.1.1⌝ ∗ xoArr p vs b.1.2.1 b.1.2.2.1 b.1.2.2.2 ∗
    (□ ([∗list] v ∈ vs, valOk v) ∗ (arrBody p -∗ W) ∗ □ F ∗ □ valOk v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem xo_SE_arr {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b v : BitVec 64} (hst : strategy ε.i pc = S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31)
    (hs : XStW s) (hV : XVOk ε.i s (st.length + 3))
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 s ls
        (st ++ [a, b, v]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b, v]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a, b, v]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_SE hfb, xo_ex_SE_arr hst] at hc ⊢
  have e3 : (((st ++ [a, b, v]).length : Nat) : Int) - 3 = ((st.length : Nat) : Int) := by simp
  have e2 : (((st ++ [a, b, v]).length : Nat) : Int) - 2 = ((st.length + 1 : Nat) : Int) := by simp; omega
  have e1 : (((st ++ [a, b, v]).length : Nat) : Int) - 1 = ((st.length + 2 : Nat) : Int) := by simp; omega
  rw [show st.length + 1 = ((st.length : Nat) : Int).toNat + 1 by simp]
  rw [e3, e2, e1] at hc ⊢
  rw [Int.toNat_natCast (st.length + 2)] at hc ⊢
  have hga : (st ++ [a, b, v])[st.length]? = some a := by simp
  have hsa : (st ++ [a, b, v])[((st.length : Nat) : Int).toNat]'(by simp) = a := by simp
  have hsv : (st ++ [a, b, v])[((st.length + 2 : Nat) : Int).toNat]'(by simp) = v := by
    simp only [Int.toNat_natCast]; simp
  have hnv : s.virt = false → (st ++ [a, b, v]).length ≤ s.pb := fun h => by simpa using hV.nv h
  have hpk : ((st.length : Nat) : Int).toNat < s.pkind.length := by have := hV.pk; simp; omega
  iintro #Hx HKD HKF #Hty HR HVC
  ihave ⟨#Va, HR⟩ := vsm2_resP_val (k := st.length) (by simp) $$ HR
  ihave ⟨#Vv, HR⟩ := vsm2_resP_val (k := st.length + 2) (by simp) $$ HR
  rw [show (st ++ [a, b, v])[st.length]'(by simp) = a by simp]
  rw [show (st ++ [a, b, v])[st.length + 2]'(by simp) = v by simp]
  ihave ⟨%kd, #HF, %hk⟩ := xo_arr_kd (k := st.length) hga $$ [Hty Va]
  · isplitl []; · iexact Hty
    iexact Va
  have tl : XTk (loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int) >>= fun _ => loadStack RDX ((st.length + 2 : Nat) : Int)) :=
    XTk.bind (xtk_loadStack _ _) fun _ => XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _
  have hk' : (jexec (loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int) >>= fun _ => loadStack RDX ((st.length + 2 : Nat) : Int))
      ε.i s).2.stype.getD ((st.length : Nat) : Int).toNat 0 = AT_ARRAY → a >>> 48 = 0xFFFC#64 ∧ kd = .arr := by
    rw [xo_tk_st tl]; simpa using hk
  have xga : ∀ r k, XAp (guardArray r k) := fun r k => by unfold guardArray LOAD32; xap
  have xst : XAp (STORE T0 0 RDX) := by unfold STORE; xap
  have xea : XAp elemAddr := by unfold elemAddr LOAD32 LOAD; xap
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  let F0 : IP := iprop(⌜a >>> 48 = 0xFFFC#64⌝ -∗ objAt (a &&& ptrMask) kd)
  let F : IP := iprop(F0 ∗ valOk v)
  let R0 : IP := xjRes ε Φ ls ((st ++ [a, b, v]).take s.pb)
  let Q1 : Regs → Prop := fun g => (g .GPR)[RDX]! = v ∧ (g .GPR)[RAX]! = a &&& ptrMask ∧
    a >>> 48 = 0xFFFC#64 ∧ kd = .arr
  let m1 : JM Unit := ((loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int) >>= fun _ => loadStack RDX ((st.length + 2 : Nat) : Int)) >>=
      fun _ => guardArray RAX ((st.length : Nat) : Int)) >>= fun _ => guardInt RCX ((st.length + 1 : Nat) : Int)
  let m2 : JM Unit := elemAddr >>= fun _ => STORE T0 0 RDX
  have hA0 : XFr [T0, RAX] (fun g => (g .GPR)[RDX]! = v) :=
    fun f g hfg h => (hfg RDX (by decide) (by decide)).trans h
  have hQ1 : XFr [T0, RCX] Q1 :=
    fun f g hfg ⟨h0, h2, h3⟩ => ⟨(hfg RDX (by decide) (by decide)).trans h0,
      (hfg RAX (by decide) (by decide)).trans h2, h3⟩
  have hQ1' : XFr [] Q1 := hQ1.mono (by simp)
  have hAR : XFr [RCX] (fun g => True ∧ (g .GPR)[RAX]! = (st ++ [a, b, v])[((st.length : Nat) : Int).toNat]'(by simp)) :=
    XFr.and_reg (r := RAX) (p := fun w => w = _) T (by decide) (by decide)
  have hAR2 : XFr [RDX] (fun g => (True ∧ (g .GPR)[RAX]! = (st ++ [a, b, v])[((st.length : Nat) : Int).toNat]'(by simp)) ∧
      (g .GPR)[RCX]! = (st ++ [a, b, v])[((st.length + 1 : Nat) : Int).toNat]'(by simp)) :=
    XFr.and_reg (r := RCX) (p := fun w => w = _)
      (XFr.and_reg (r := RAX) (p := fun w => w = _) T (by decide) (by decide)) (by decide) (by decide)
  have xl3 : XAp (loadStack RAX ((st.length : Nat) : Int) >>= fun _ =>
      loadStack RCX ((st.length + 1 : Nat) : Int) >>= fun _ => loadStack RDX ((st.length + 2 : Nat) : Int)) :=
    XAp.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
  have ha1 : XAp m1 := XAp.bind (XAp.bind xl3 fun _ => xga _ _) fun _ => xap_guardInt _ _
  have hm1 : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls (st ++ [a, b, v])) q s m1 iprop(R0 ∗ □ F)
      (fun _ => True) Q1 := fun hN =>
    XTr.bind (XAp.bind xl3 fun _ => xga _ _) (fun _ => xap_guardInt _ _)
      (XTr.bind xl3 (fun _ => xga _ _)
        (XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
          (xf_tr_frameP (F := F) (xtr_loadStackP (s1 := s) rfl (rd := RAX) (by simp) T hnv hls
            (by omega) (by simp) hN))
          (XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
            (xf_tr_frameP (F := F) (xtr_loadStackP ((xtk_loadStack RAX _).pend ε.i s) (rd := RCX) (by simp)
              hAR hnv hls (by omega) (by simp) hN))
            (xf_tr_frameP (F := F) (xtr_loadStackP (((xtk_loadStack RCX _).pend ε.i _).trans
              ((xtk_loadStack RAX _).pend ε.i s)) (rd := RDX) (by simp) hAR2 hnv hls (by omega) (by simp) hN))))
        (vsm2_tr_frameP2 (F := F0) (F2 := valOk v)
          (XTr.conseq (xo_tr_guardArr (v := a) (kd := kd) xf_res_rt hA0)
            (fun g hg => ⟨hg.2.trans hsv, hg.1.1.2.trans hsa, hk'⟩) (fun g hg => hg))))
      (XTr.conseq (xtr_guardInt (k := ((st.length + 1 : Nat) : Int)) (Or.inr rfl) hQ1)
        (fun g hg => hg) (fun g hg => hg.1))
  have hpe1 : xbPend (jexec m1 ε.i s).2 = xbPend s :=
    XPk.bind (XPk.bind (XPk.of_tk tl) (fun _ => xpk_guardArray _ _)) (fun _ => xpk_guardInt _ _) ε.i s
  have hty : ∀ g, Q1 g → xtyOk s ls (st ++ [a, b, v]) ∗ □ F ⊢ xtyOk (jexec m1 ε.i s).2 ls (st ++ [a, b, v]) := by
    intro g ⟨_, _, hp, hkd⟩
    subst hkd
    simp only [m1]
    rw [jexec_bind, jexec_bind]
    iintro ⟨#Hty, #HF, -⟩
    ihave #Ho := HF $$ %hp
    ihave #Hty1 := xo_ty_guardArr (r := RAX) (i := ε.i) (k := ((st.length : Nat) : Int))
      (st := st ++ [a, b, v]) (tl ε.i s) (by simp) $$ [Hty Ho]
    · isplitl []; · iexact Hty
      rw [hsa]; unfold xarrV
      isplitl []; · ipureintro; exact hp
      iexact Ho
    ihave %hal := xb_ty_al $$ Hty1
    iapply (xb_ty_W (xtym_guardInt RCX (by simp) ε.i _ hal)) $$ Hty1
  have W := vsm2_wp_arr2 (B := {b : Nat × Nat × Addr × List Byte // b.1 < 2 ^ 32})
    (F := F) (Rx := xoSeR (a &&& ptrMask) R0 F0 v) (P := fun _ => True) (Q1 := Q1)
    (Q2 := fun _ g => Q1 g) (r := RDX) (t := s.stype.getD (st.length + 2) 0) (m2 := m2)
    hm1 ha1
    (by
      intro g ⟨_, _, hp, hkd⟩
      subst hkd
      iintro ⟨HR, #HF, #Vv⟩
      ihave #Ho := HF $$ %hp
      ihave ⟨HW, Hcl⟩ := xf_res_rt $$ HR
      ihave ⟨%vs, %cap, %d, %rest, %hl, HA, #Hvs, Hc⟩ := xo_arr_open $$ [HW Hcl]
      · iframe; iexact Ho
      iexists ⟨(vs.length, cap, d, rest), hl⟩
      unfold xoSeR
      iexists vs
      isplitl []; · ipureintro; rfl
      iframe HA Hc
      isplitl []; · iexact Hvs
      isplitl []; · iexact HF
      iexact Vv)
    (by
      intro b
      unfold xoSeR
      iintro ⟨%vs, -, HA, #Hvs, Hc, -⟩
      iapply Hc
      iapply xo_arr_close
      iframe HA; iexact Hvs)
    (by
      rintro ⟨⟨n, cap, d, rest⟩, hlen⟩ _
      refine XTr.bind xea (fun _ => xst)
        (xo_tr_elemAddr (p := a &&& ptrMask) (d := d) (n := n) ?_ ?_ hlen hQ1 (fun g h => h.2.1))
        (XTr.conseq (XPTr.tr (xo_ptr_stElem (n := n) (d := d) (v := v) ?_ hQ1'))
          (fun g h => ⟨h.1, h.1.1, h.2⟩) (fun _ h => h))
      · unfold xoSeR
        iintro ⟨%vs, %hl, HA, HX⟩
        subst hl
        ihave ⟨H, Hc⟩ := xo_arr_len $$ [HA HX]
        · iframe
        iframe H
        iintro H
        ihave ⟨HA, HX⟩ := Hc $$ H
        iexists vs
        iframe
        ipureintro; rfl
      · unfold xoSeR
        iintro ⟨%vs, %hl, HA, HX⟩
        ihave ⟨H, Hc⟩ := xo_arr_dat $$ [HA HX]
        · iframe
        iframe H
        iintro H
        ihave ⟨HA, HX⟩ := Hc $$ H
        iexists vs
        iframe
        ipureintro; exact hl
      · intro i hi
        unfold xoSeR
        iintro ⟨%vs, %hl, HA, #Hvs, HX⟩
        subst hl
        ihave ⟨H, Hc⟩ := xo_arr_st hi v $$ [HA HX]
        · iframe
        iexists vs[i]
        iframe H
        iintro H
        ihave ⟨HA, Hc2, #HF, #Vv⟩ := Hc $$ H
        iexists (vs.set i v)
        isplitl []; · ipureintro; simp
        iframe HA Hc2
        isplitl []
        · imodintro; iapply valOks_set vs i v hi; isplitl []
          · iexact Hvs
          · iexact Vv
        isplitl []; · iexact HF
        iexact Vv)
    (XAp.bind xea fun _ => xst) (by simp only [m2]; unfold elemAddr LOAD32 LOAD STORE; xtk) hpe1
    (by
      rintro bb g ⟨he, -⟩
      rw [he]
      unfold xoSeR
      iintro ⟨%vs, %hl, HA, #Hvs, Hc, #HF, #Vv⟩
      isplitl []; · imodintro; iexact Vv
      iexists vs
      iframe HA Hc
      isplitl []; · ipureintro; exact hl
      isplitl []; · iexact Hvs
      isplitl []; · iexact HF
      iexact Vv)
    hty
    (by
      rintro bb g ⟨he, -⟩
      rw [he]
      iintro ⟨#Hty, -⟩
      unfold xtyOk
      icases Hty with ⟨-, #Hs, -⟩
      rw [show v = (st ++ [a, b, v])[st.length + 2]'(by simp) by simp]
      iapply Hs; ipureintro; simp)
    trivial (Or.inr (Or.inl rfl)) (by omega) (by simp) hpk hnv hq hr hrip hls hs hc
  iapply W $$ Hx HKF HKD Hty [] HR HVC
  imodintro; isplitl; · iexact HF
  iexact Vv

theorem vsm2_GE_gen_pb {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0)
    (hst : strategy i pc ≠ S_ARRAY) (hv : s.virt = false) :
    (jexec (genInsn pc Sep.Op.GET_ELEM d) i s).2.pb = s.pb := by
  have lp : ∀ r k s, (jexec (loadStack r k) i s).2.pb = s.pb := fun r k s => (xtk_loadStack r k).pb i s
  have lv : ∀ r k s, (jexec (loadStack r k) i s).2.virt = s.virt := fun r k s => (xtk_loadStack r k).virt i s
  rw [xo_ex_GE hfb, xo_ex_GE_gen hst]
  simp only [jexec_bind]
  rw [vsm2_storeStack_pb_nv _ _ _ _ _ (by rw [(xtk_callHelper _).virt, lv, lv, hv]),
    (xtk_callHelper _).pb, lp, lp]

theorem vsm2_SE_gen_pb {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0)
    (hst : strategy i pc ≠ S_ARRAY) (hv : s.virt = false) :
    (jexec (genInsn pc Sep.Op.SET_ELEM d) i s).2.pb = s.pb := by
  have lp : ∀ r k s, (jexec (loadStack r k) i s).2.pb = s.pb := fun r k s => (xtk_loadStack r k).pb i s
  have lv : ∀ r k s, (jexec (loadStack r k) i s).2.virt = s.virt := fun r k s => (xtk_loadStack r k).virt i s
  rw [xo_ex_SE hfb, xo_ex_SE_gen hst]
  simp only [jexec_bind]
  rw [vsm2_storeStack_pb_nv _ _ _ _ _ (by rw [(xtk_callHelper _).virt, lv, lv, lv, hv]),
    (xtk_callHelper _).pb, lp, lp, lp]
end

section
variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds rt_get_elem_spec.Stmt]
  [SafeJIT.Holds rt_set_elem_spec.Stmt]
set_option maxRecDepth 100000
spec_holds xwp_GET_ELEM := by
  by_cases hst : strategy ε.i pc = S_ARRAY
  · exact xo_GE_arr hst hfb hr hrip hls hms hq hs hV hc
  · have hv : s.virt = false := by
      cases h : s.virt
      · rfl
      · exact absurd (hvs h) hst
    have hpb : (st ++ [a, b]).length ≤ s.pb := by simpa using hV.nv hv
    have T := xo_GE_gen (Φ := Φ) hst hfb hr hrip hls hq hs hv hpb hc
    have hpb' := vsm2_GE_gen_pb (d := ((st ++ [a, b]).length : Int)) hfb hst hv
    iintro #Hx HKD HKF Hty HR HVC
    ihave HKF := xb_kfp_kf (by rw [hpb']; simp at hpb; omega) $$ HKF
    ihave HKD := xb_kdp_kd hpb $$ HKD
    ihave HR := xb_resP_res hpb $$ HR
    iapply T $$ Hx HKD HKF Hty HR HVC

spec_holds xwp_SET_ELEM := by
  by_cases hst : strategy ε.i pc = S_ARRAY
  · exact xo_SE_arr hst hfb hr hrip hls hms hq hs hV hc
  · have hv : s.virt = false := by
      cases h : s.virt
      · rfl
      · exact absurd (hvs h) hst
    have hpb : (st ++ [a, b, v]).length ≤ s.pb := by simpa using hV.nv hv
    have T := xo_SE_gen (Φ := Φ) hst hfb hr hrip hls hq hs hv hpb hc
    have hpb' := vsm2_SE_gen_pb (d := ((st ++ [a, b, v]).length : Int)) hfb hst hv
    iintro #Hx HKD HKF Hty HR HVC
    ihave HKF := xb_kfp_kf (by rw [hpb']; simp at hpb; omega) $$ HKF
    ihave HKD := xb_kdp_kd hpb $$ HKD
    ihave HR := xb_resP_res hpb $$ HR
    iapply T $$ Hx HKD HKF Hty HR HVC
end
end SafeJIT.X86.Jit
