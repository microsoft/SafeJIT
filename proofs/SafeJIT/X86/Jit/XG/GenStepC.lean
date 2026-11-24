import SafeJIT.X86.Jit.XG.GenStepB
import SafeJIT.X86.BridgeSetccMem

/-! `gen_step`, part C: accessors, the stack slots, and the code after the snapshot (`0x4114cc`):
`gen_insn`, the fall-through flag, the reset of `pb`, the flush before a following merge point,
`gen_stub` and the clearing of the operand bytes (part B). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `head`, updated in place. -/
theorem xgs_hd {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s ∧ s.buf.length < 2 ^ 29 ∧ ∀ v ∈ s.head, -1 ≤ v ∧ v < 2 ^ 31⌝ ∗
      ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
      mblock e.hdp (4 * s.head.length) (xjI32 (s.head.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∀ hd : List Int, ⌜hd.length = s.head.length ∧ (∀ v ∈ hd, -1 ≤ v ∧ v < 2 ^ 31) ∧
          ∀ v ∈ hd, v ≤ s.buf.length⌝ -∗
        ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp -∗
        mblock e.hdp (4 * hd.length) (xjI32 (hd.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        xgW e n sp { s with head := hd }) := by
  unfold xgW xgR xjLoop xjSt xjBuf
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hb, H8, H16, H20, Hg⟩, HS⟩, Hfn,
    ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact ⟨ht, hb.2, hnf.2⟩
  iframe H368 Hhd H16
  iintro %hd ⟨%h1, %h2, %h3⟩ H368 Hhd H16
  ihave HV := xjVirt_congr (e := e) (s := s) (s' := { s with head := hd }) rfl rfl rfl rfl rfl rfl rfl $$ HV
  iframe Hs Hos HS Hfn Hfb HV
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitl [H8 H16 H20 Hg]
  · isplitr; · ipureintro; exact hfx
    iexists b, cap; iframe H8 H16 H20 Hg; ipureintro; exact hb
  isplitl [H352 Hlf H360 Hnf H368 Hhd H376]
  · iexists nf, fl; iframe H352 Hlf H360 Hnf H368 Hhd H376; ipureintro; exact ⟨hnf.1, h2⟩
  ipureintro; exact ⟨t1, t2, t3, t4, h1 ▸ t5, ⟨p1, p2, p3, p4, h3⟩⟩

/-- `falls`, any value. -/
theorem xgs_fl {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ∃ fl : BitVec 8, ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl ∗
      (∀ fl' : BitVec 8, ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl' -∗ xgW e n sp s) := by
  unfold xgW xgR xjLoop
  iintro ⟨%hk, Hs, Hos, HS, Hfn, ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, HV, %ht⟩
  iexists fl
  iframe H376
  iintro %fl' H376
  iframe Hs Hos HS Hfn Hfb HV
  isplitr; · ipureintro; exact hk
  isplitl [H352 Hlf H360 Hnf H368 Hhd H376]
  · iexists nf, fl'; iframe H352 Hlf H360 Hnf H368 Hhd H376; ipureintro; exact hnf
  ipureintro; exact ht

/-- `lf[pc]`, read only. -/
theorem xgs_lf {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {pc : Nat} (h : pc < e.i.lf.length) :
    xgW e n sp s ⊢ ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗
      ptsN (e.lfp + BitVec.ofNat 64 (8 * pc)) (.own 1) rwPerm 8 e.i.lf[pc] ∗
      (ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗
        ptsN (e.lfp + BitVec.ofNat 64 (8 * pc)) (.own 1) rwPerm 8 e.i.lf[pc] -∗ xgW e n sp s) := by
  unfold xgW xgR xjLoop
  iintro ⟨%hk, Hs, Hos, HS, Hfn, ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, HV, %ht⟩
  unfold mblock
  icases Hlf with ⟨%hm, M1, M2, M3⟩
  have e := arr_elem (HG := ⟨default⟩) (dq := .own 1) (p := rwPerm) e.i.lf [] pc e.lfp h
  rw [List.append_nil] at e
  ihave ⟨Hx, Kx⟩ := e $$ M3
  iframe H352 Hx
  iintro H352 Hx
  ihave M3 := Kx $$ Hx
  iframe Hs Hos HS Hfn Hfb HV
  isplitr; · ipureintro; exact hk
  isplitl [H352 M1 M2 M3 H360 Hnf H368 Hhd H376]
  · iexists nf, fl; iframe H352 H360 Hnf H368 Hhd H376
    isplitr; · ipureintro; exact hnf
    iframe M1 M2 M3; ipureintro; exact hm
  ipureintro; exact ht


/-! ## The local slots -/

omit G in
theorem xgs_b84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

/-- A slot as two 4-byte halves. -/
theorem xgs_sl4 {a : Addr} : slots a 1 ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes, xgs_b84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length]
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe H1
  iexact H2

theorem xgs_sl4c {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢ slots a 1 := by
  have e : a + 4#64 = a + BitVec.ofNat 64 (bytesOf 4 x).length := by simp
  rw [e]
  iintro ⟨H1, H2⟩
  ihave H := (bytesQ_append (bytesOf 4 x) (bytesOf 4 y) a).2 $$ [H1 H2]
  · iframe H1; iexact H2
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 x ++ bytesOf 4 y) (by simp)
  rw [← hw]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xgs_sl8 {a : Addr} {x : BitVec 64} : bytesAt a rwPerm (bytesOf 8 x) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xgs_sl8o {a : Addr} : slots a 1 ⊢ ∃ x : BitVec 64, bytesAt a rwPerm (bytesOf 8 x) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes]
  iexists w
  iexact H

/-- `gen_step`'s five local slots (at `a = sp - 88`), with the opcode `o` in the upper half of the
second (`0xc(%rsp)`). -/
def xgsSl (a : Addr) (o : BitVec 32) : IP :=
  iprop(slots a 1 ∗ (∃ x : BitVec 32, bytesAt (a + 8#64) rwPerm (bytesOf 4 x)) ∗
    bytesAt (a + 12#64) rwPerm (bytesOf 4 o) ∗ slots (a + 16#64) 3)

theorem xgsSl_slots {a : Addr} {o : BitVec 32} : xgsSl a o ⊢ slots a 5 := by
  unfold xgsSl
  iintro ⟨S0, ⟨%x, S8⟩, S12, S16⟩
  rw [show a + 12#64 = a + 8#64 + 4#64 by bv_omega]
  ihave S1 := xgs_sl4c $$ [S8 S12]
  · iframe S8 S12
  iapply (slots_split (b := a + 8#64) 1 4 (by simp)).2
  iframe S0
  iapply (slots_split (b := a + 16#64) 1 3 (by bv_omega)).2
  iframe S1 S16

theorem xgs_sl5 {a : Addr} : slots a 5 ⊢ ∃ x y : BitVec 32, slots a 1 ∗
    bytesAt (a + 8#64) rwPerm (bytesOf 4 x) ∗ bytesAt (a + 12#64) rwPerm (bytesOf 4 y) ∗
    slots (a + 16#64) 3 := by
  iintro H
  ihave ⟨S0, H⟩ := (slots_split (b := a + 8#64) 1 4 (by simp)).1 $$ H
  ihave ⟨S1, S16⟩ := (slots_split (b := a + 16#64) 1 3 (by bv_omega)).1 $$ H
  ihave ⟨%x, %y, A, B⟩ := xgs_sl4 $$ S1
  rw [show a + 8#64 + 4#64 = a + 12#64 by bv_omega]
  iexists x, y
  iframe S0 A B S16

/-- The last three slots: the spills of `rdx` (`0x10(%rsp)`) and `r8` (`0x18(%rsp)`). -/
theorem xgs_sl3 {a : Addr} : slots a 3 ⊢ ∃ w2 w3 : BitVec 64, bytesAt a rwPerm (bytesOf 8 w2) ∗
    bytesAt (a + 8#64) rwPerm (bytesOf 8 w3) ∗ slots (a + 16#64) 1 := by
  iintro H
  ihave ⟨S2, H⟩ := (slots_split (b := a + 8#64) 1 2 (by simp)).1 $$ H
  ihave ⟨S3, S4⟩ := (slots_split (b := a + 16#64) 1 1 (by bv_omega)).1 $$ H
  ihave ⟨%w2, S2⟩ := xgs_sl8o $$ S2
  ihave ⟨%w3, S3⟩ := xgs_sl8o $$ S3
  iexists w2, w3
  iframe S2 S3 S4

theorem xgs_sl3c {a : Addr} {w2 w3 : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w2) ∗
    bytesAt (a + 8#64) rwPerm (bytesOf 8 w3) ∗ slots (a + 16#64) 1 ⊢ slots a 3 := by
  iintro ⟨S2, S3, S4⟩
  ihave S2 := xgs_sl8 $$ S2
  ihave S3 := xgs_sl8 $$ S3
  iapply (slots_split (b := a + 8#64) 1 2 (by simp)).2
  iframe S2
  iapply (slots_split (b := a + 16#64) 1 1 (by bv_omega)).2
  iframe S3 S4

omit G in
theorem xgs_shl3 (pc : Nat) : BitVec.ofNat 64 pc <<< 3#2 = BitVec.ofNat 64 (8 * pc) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', Nat.shiftLeft_eq]
  omega

/-- `pc_map`'s address, read only. -/
theorem xgs_pmp {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      (ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗ xgW e n sp s) := by
  iintro H
  ihave ⟨-, H8, Hm, K⟩ := xgs_pm $$ H
  iframe H8
  iintro H8
  iapply K $$ %s.pcMap %rfl H8 Hm

/-- `virt` (read only) and `pb`. -/
theorem xgs_vp {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜s.pb < 2 ^ 31⌝ ∗
      ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) ∗
      ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      (∀ p : Nat, ⌜p < 2 ^ 31⌝ -∗
        ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) -∗
        ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 p) -∗ xgW e n sp { s with pb := p }) := by
  iintro H
  ihave ⟨-, HV, K⟩ := xgW_virt $$ H
  unfold xjVirt
  ihave ⟨%pk, %pa, %hv, H377, H380, H384, Hpk, H392, Hpa, H400, H404, H408⟩ := HV
  isplitr; · ipureintro; exact hv.1
  iframe H377 H380
  iintro %p %hp H377 H380
  iapply K $$ %s.virt %p %s.pkind %s.parg %s.spb %s.spk %s.spa
  iexists pk, pa
  iframe H377 H380 H384 Hpk H392 Hpa H400 H404 H408
  ipureintro
  obtain ⟨_, h2⟩ := hv
  exact ⟨hp, h2⟩

theorem xgs_opSize_le (op : Nat) : opSize op ≤ 3 := by
  simp only [opSize, opArgBytes]; split <;> (try split) <;> omega

theorem xgs_fn_depthP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 64#64) .discard rwPerm 8 fi.depthP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, H, -⟩; iexact H

theorem xgs_halfs_get {a : Addr} {pm : Perm} (hs : List (BitVec 16)) (i : Nat) (h : i < hs.length) :
    bytesQ a .discard pm (halfsBytes hs) ⊢
      bytesQ (a + BitVec.ofNat 64 (2 * i)) .discard pm (bytesOf 2 hs[i]) := by
  have hsp : halfsBytes hs = halfsBytes (hs.take i) ++ bytesOf 2 hs[i] ++ halfsBytes (hs.drop (i + 1)) := by
    have e : hs = hs.take i ++ hs[i] :: hs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    calc halfsBytes hs = halfsBytes (hs.take i ++ hs[i] :: hs.drop (i + 1)) := congrArg _ e
      _ = _ := by simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hA : (halfsBytes (hs.take i)).length = 2 * i := by
    rw [hB_length]; simp; omega
  rw [hsp]
  iintro H
  ihave ⟨HA, -⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨-, HB⟩ := (bytesQ_append _ _ a).1 $$ HA
  rw [hA]
  iexact HB

theorem xgs_fn_dep {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ fi.depthP .discard rwPerm (halfsBytes fi.fc.depth) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, H, -⟩; iexact H

theorem xgs_mkfr {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {Q : Regs → IP} :
    bytesAt (sp - 8 - 8 - 8 - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[3]!) ∗
      bytesAt (sp - 8 - 8 - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[5]!) ∗
      bytesAt (sp - 8 - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[12]!) ∗ bytesAt (sp - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[13]!) ∗
      bytesAt (sp - 8 - 8) rwPerm (bytesOf 8 Gr[14]!) ∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[15]!) ∗
      bytesQ sp dq pm (qword ra) ∗ retK E Φ sp ra dq pm Gr Q ⊢ xgsFr E Φ sp ra dq pm Gr Q := by
  unfold xgsFr
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iintro ⟨P1, P2, P3, P4, P5, P6, Hr, Hk⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  iframe P1 P2 P3 P4 P5 P6 Hr Hk

theorem xgs_dep (fc : FnCode) (pc : Nat) (h : pc < fc.depth.length) (hl : pc < fc.len) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 fc.depth[pc])) =
      BitVec.ofInt 32 (fc.depthAt pc) := by
  simp only [FnCode.depthAt, hl, if_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]; rfl

theorem xgs_msb (fc : FnCode) (pc : Nat) (h0 : 0 ≤ fc.depthAt pc) :
    (BitVec.ofInt 32 (fc.depthAt pc)).msb = false := by
  have h1 : fc.depthAt pc < 2 ^ 31 := by
    unfold FnCode.depthAt; split
    · have := BitVec.toInt_lt (x := fc.depth.getD pc 0); simp at this ⊢; omega
    · omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hk, BitVec.ofInt_natCast, BitVec.msb_eq_decide]; simp; omega

/-! ## The code after `gen_insn` -/

section
variable [SafeJIT.Holds gen_stub_spec.Stmt]

/-- The state at the end: `gen_stub`, then the clearing of the operand bytes. -/
def xgsT (e : XGEnv) (pc N : Nat) (t : Jit.JS) : Jit.JS :=
  let U := (Jit.jexec (Jit.genStub pc) e.i t).2
  { U with pcMap := Jit.xgsClr U.pcMap (pc + 1) (N - 1) }

theorem xgsT_unf (e : XGEnv) (pc N : Nat) (t : Jit.JS) :
    { (Jit.jexec (Jit.genStub pc) e.i t).2 with
      pcMap := Jit.xgsClr (Jit.jexec (Jit.genStub pc) e.i t).2.pcMap (pc + 1) (N - 1) } = xgsT e pc N t := rfl

set_option maxHeartbeats 16000000 in
/-- From `0x411511` (the `gen_stub` call) to the return. -/
theorem xgs_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc N : Nat}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411511#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + N))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N)
    (hN : 1 ≤ N) (hpc : pc < e.fi.fc.len) (hd0 : 0 ≤ e.fi.fc.depthAt pc) (hpcN : pc + N ≤ e.fi.fc.len)
    (hl : t.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ slots (sp - 88) 5 -∗ xgW e (n - 11) (sp - 88) t -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes N f'⌝ ∗ xgW e n sp (xgsT e pc N t))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  have hlen := e.hlen
  generalize hG : f .GPR = G0 at *
  -- mov %ebp,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have k4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have k6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; try unfold gpr32
    rw [hG, h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have k7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have k12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact h12
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + N) := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at k3 k4 k5 k6 k7 k12 k13
  -- call gen_stub
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, P1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x41151b#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra2)
  all_goals try (rw [k4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4e : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [k4]
  have hce2 : XGC e f &gen_stub#64 := ⟨hcfg, hrip, by rw [h4e]; bv_omega, by xreg; rw [k7]⟩
  ihave HS2 := gen_stub_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f) (s := t)
    (pc := pc) hce2 (by omega) (by xreg; exact k6) hpc hd0 hl
  iapply (xgspec_call (ra := ra2) h4e (by bv_omega)) $$ HS2 HP HW P1
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3'⟩, -⟩ HW
  rw [show n - 12 + 1 = n - 11 by omega]
  ihave ⟨%htlU, HW⟩ := xgW_tl $$ HW
  subst hra2
  unfold xgsT
  iapply (xgs_clr (pc := pc) (N := N) (by omega) hcfg3 hrip3 (by rw [h43]; bv_omega) hsp hs8 hpm
    (by rw [hk3' 3 (by decide)]; xreg; rw [k3]) (by rw [hk3' 5 (by decide)]; xreg; rw [k5])
    (by rw [hk3' 13 (by decide)]; xreg; exact k13) (by rw [hk3' 12 (by decide)]; xreg; exact k12) hN
    (by rw [htlU.2.2.2.1, e.hfc]; omega) (by rw [htlU.2.2.2.1, e.hfc]; omega))
    $$ Hc Hs HW Hfr

end

section
variable [SafeJIT.Holds gen_stub_spec.Stmt] [SafeJIT.Holds flush_below_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x411502` (`nx = pc + N`): the flush before a following merge point, then `xgs_tail`. -/
theorem xgs_nx {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc N : Nat}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411502#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N)
    (hN : 1 ≤ N) (hpc : pc < e.fi.fc.len) (hd0 : 0 ≤ e.fi.fc.depthAt pc) (hpcN : pc + N ≤ e.fi.fc.len)
    (hdn : pc + N < e.fi.fc.len → 0 ≤ e.fi.fc.depthAt (pc + N) ∧ e.fi.fc.depthAt (pc + N) ≤ e.fi.fc.maxStack)
    (hl : t.buf.length + 512 < 2 ^ 29) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ slots (sp - 88) 5 -∗ xgW e (n - 11) (sp - 88) t -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes N f'⌝ ∗ xgW e n sp (xgsT e pc N
        (if pc + N < e.i.fc.len ∧ e.i.tgts.getD (pc + N) 0 ≠ 0 then
          (Jit.jexec (Jit.flushBelow (e.i.fc.depthAt (pc + N))) e.i t).2 else t)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  have hlen := e.hlen
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨hro1, -, -, htl, -⟩ := Hro
  generalize hG : f .GPR = G0 at *
  -- lea 0x0(%rbp,%r12,1),%r13d
  xstep Hc
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + N) := by
    xreg; rw [h5]; apply BitVec.eq_of_toNat_eq
    have a := congrArg BitVec.toNat h12; simp at a ⊢; omega
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have k4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have k12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact h12
  have k15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at k3 k4 k5 k12 k13 k15
  have w13 : gpr32 f 13 = BitVec.ofNat 32 (pc + N) := by
    unfold gpr32; rw [hG1, k13]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hTail : ∀ (u : Jit.JS) (f' : Regs), u.buf.length + 256 < 2 ^ 29 → Cfg f' → f' .RIP = 0x411511#64 →
      (f' .GPR)[4]! = sp - 88 → (f' .GPR)[3]! = e.j → (f' .GPR)[5]! = BitVec.ofNat 64 pc →
      (f' .GPR)[13]! = BitVec.ofNat 64 (pc + N) → (f' .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N →
      ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ slots (sp - 88) 5 -∗ xgW e (n - 11) (sp - 88) u -∗
        xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes N f'⌝ ∗ xgW e n sp (xgsT e pc N u))) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }} := by
    intro u f' hu c r a b d g k
    iintro #Hc #HP Hs HW Hfr
    iapply (xgs_tail (t := u) hn c r a hsp hs8 hal hpm b d g k hN hpc hd0 hpcN hu) $$ Hc HP Hs HW Hfr
  -- cmp %r13d,0x28(%r15); jg 0x411590
  have hfl := xgins_fn_len (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hfl
  ihave #Hfl := hfl $$ Hfn
  xstep Hc with Hfl (v := BitVec.ofNat 32 e.fi.fc.len)
  all_goals try (rw [k15])
  all_goals try pside
  have hg : f .GPR = G1 := by rw [hgpr]
  clear hgpr
  xstep Hc
  have hg2 : f .GPR = G1 := by first | rw [hgpr] | rw [hgpr, hg]
  clear hgpr hg
  simp only [w13] at hrip
  have hj := xgs_jg e.fi.fc.len (pc + N) (by omega) (by omega)
  have hlt := hfl
  split at hrip
  rotate_left
  · rename_i hc; have hc := mt hj.2 hc
    have hif : ¬ (pc + N < e.i.fc.len ∧ e.i.tgts.getD (pc + N) 0 ≠ 0) := by rw [e.hfc]; omega
    simp only [hif, if_false]
    iapply (hTail t f (by omega) hcfg hrip (by rw [hg2]; exact k4) (by rw [hg2]; exact k3)
      (by rw [hg2]; exact k5) (by rw [hg2]; exact k13) (by rw [hg2]; exact k12)) $$ Hc HP Hs HW Hfr
  rename_i hc; have hc := hj.1 hc
  obtain ⟨hdN0, hdm⟩ := hdn hc
  -- mov 0x48(%r15),%rdx
  have htp := xgins_fn_tgtP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at htp
  ihave #Htp := htp $$ Hfn
  xstep Hc with Htp (v := e.fi.tgtP)
  all_goals try (rw [hg2, k15])
  all_goals try (rw [k15])
  all_goals try pside
  have hw32 : gpr32 f 13 = BitVec.ofNat 32 (pc + N) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [k13]; apply BitVec.eq_of_toNat_eq; simp; try omega
  -- movslq %r13d,%rax
  xstep Hc
  have m0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + N) := by
    xreg; rw [hw32, cs_sext_ofNat (by omega)]
  have m2 : (f .GPR)[2]! = e.fi.tgtP := by xreg
  have m3 : (f .GPR)[3]! = e.j := by xreg; first | exact k3 | (rw [hg2]; exact k3)
  have m4 : (f .GPR)[4]! = sp - 88 := by xreg; first | exact k4 | (rw [hg2]; exact k4)
  have m5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; first | exact k5 | (rw [hg2]; exact k5)
  have m12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; first | exact k12 | (rw [hg2]; exact k12)
  have m13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + N) := by xreg; first | exact k13 | (rw [hg2]; exact k13)
  have m15 : (f .GPR)[15]! = e.fp := by xreg; first | exact k15 | (rw [hg2]; exact k15)
  clear hgpr hw32
  generalize hG3 : f .GPR = G3 at m0 m2 m3 m4 m5 m12 m13 m15
  -- cmpb $0x0,(%rdx,%rax,1); je 0x411511
  ihave #Ht := xgins_tgt_1 (i := pc + N) (by omega) $$ Hfn
  have ha1 : e.fi.tgtP + BitVec.ofNat 64 (pc + N) = G3[2]! + G3[0]! := by rw [m2, m0]
  xstep Hc with Ht (v := e.fi.tgts.getD (pc + N) 0)
  all_goals try (rw [← ha1])
  all_goals try pside
  have hg : f .GPR = G3 := by rw [hgpr]
  clear hgpr
  xstep Hc
  have hg3 : f .GPR = G3 := by first | rw [hgpr] | rw [hgpr, hg]
  clear hgpr hg
  split at hrip
  · rename_i hje
    have ht : ¬ e.i.tgts.getD (pc + N) 0 ≠ 0 := by
      rw [xgins_ob1, beq_iff_eq] at hje
      rw [e.htgts]; intro h; exact h hje
    have hif : ¬ (pc + N < e.i.fc.len ∧ e.i.tgts.getD (pc + N) 0 ≠ 0) := fun h => ht h.2
    simp only [hif, if_false]
    iapply (hTail t f (by omega) hcfg hrip (by rw [hg3]; exact m4) (by rw [hg3]; exact m3)
      (by rw [hg3]; exact m5) (by rw [hg3]; exact m13) (by rw [hg3]; exact m12)) $$ Hc HP Hs HW Hfr
  rename_i hje
  have ht : e.i.tgts.getD (pc + N) 0 ≠ 0 := by
    rw [e.htgts]; intro h; apply hje
    have h' : (e.fi.tgts.getD (pc + N) 0 == 0) = true := by simpa using h
    rw [h']; rfl
  have hif : pc + N < e.i.fc.len ∧ e.i.tgts.getD (pc + N) 0 ≠ 0 := ⟨by rw [e.hfc]; exact hc, ht⟩
  simp only [hif, if_true, and_self, ne_eq, not_false_eq_true]
  -- mov 0x40(%r15),%rdx; mov %rbx,%rdi
  have hdp := xgs_fn_depthP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hdp
  ihave #Hdp := hdp $$ Hfn
  xstep Hc with Hdp (v := e.fi.depthP)
  all_goals try (rw [hg3, m15])
  all_goals try (rw [m15])
  all_goals try pside
  xstep Hc
  -- movswl (%rdx,%rax,2),%esi
  have hdl : e.fi.fc.depth.length = e.fi.fc.len := hro1.2.2.2.2.1
  ihave #Hd := (xgs_fn_dep.trans (xgs_halfs_get (a := e.fi.depthP) (pm := rwPerm) e.fi.fc.depth (pc + N)
    (by omega))) $$ Hfn
  have ha : e.fi.depthP + BitVec.ofNat 64 (pc + N) <<< 1#2 = e.fi.depthP + BitVec.ofNat 64 (2 * (pc + N)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hd (v := e.fi.fc.depth[pc + N])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hg3, m0, ha])
  all_goals try (rw [hg3, m0, ha])
  all_goals try (rw [m0, ha])
  all_goals try pside
  have hd1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 e.fi.fc.depth[pc + N])) =
      BitVec.ofInt 32 (e.fi.fc.depthAt (pc + N)) := xgs_dep _ _ (by omega) hc
  have p3 : (f .GPR)[3]! = e.j := by xreg; first | exact m3 | (rw [hg3]; exact m3)
  have p4 : (f .GPR)[4]! = sp - 88 := by xreg; first | exact m4 | (rw [hg3]; exact m4)
  have p5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; first | exact m5 | (rw [hg3]; exact m5)
  have p6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt (pc + N)) := by xreg; exact hd1
  have p7 : (f .GPR)[7]! = e.j := by xreg; first | exact m3 | (rw [hg3]; exact m3)
  have p12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; first | exact m12 | (rw [hg3]; exact m12)
  have p13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + N) := by xreg; first | exact m13 | (rw [hg3]; exact m13)
  clear hgpr
  generalize hG4 : f .GPR = G4 at p3 p4 p5 p6 p7 p12 p13
  -- call flush_below
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, P1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4115b1#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra2)
  all_goals try (rw [p4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4e : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [p4]
  have hce2 : XGC e f &flush_below#64 := ⟨hcfg, hrip, by rw [h4e]; bv_omega, by xreg; rw [p7]⟩
  ihave HS2 := flush_below_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f) (s := t)
    (d := e.i.fc.depthAt (pc + N)) hce2 (by omega) (by rw [e.hfc]; xreg; exact p6) (by rw [e.hfc]; exact hdN0)
    (by rw [e.hfc]; exact hdm) (by omega)
  iapply (xgspec_call (ra := ra2) h4e (by bv_omega)) $$ HS2 HP HW P1
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3'⟩, -⟩ HW
  rw [show n - 12 + 1 = n - 11 by omega]
  subst hra2
  have r3 : (f3 .GPR)[3]! = e.j := by rw [hk3' 3 (by decide)]; xreg; rw [p3]
  have r5 : (f3 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk3' 5 (by decide)]; xreg; rw [p5]
  have r13 : (f3 .GPR)[13]! = BitVec.ofNat 64 (pc + N) := by rw [hk3' 13 (by decide)]; xreg; rw [p13]
  have r12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 N := by rw [hk3' 12 (by decide)]; xreg; exact p12
  -- jmp 0x411511
  generalize hG5 : f3 .GPR = G5 at h43 r3 r5 r12 r13
  xstep Hc
  have hg5 : f3 .GPR = G5 := by rw [hgpr]
  iapply (hTail _ f3 (by have := (Jit.xg_flushBelow (e.i.fc.depthAt (pc + N))).le e.i t; omega) hcfg hrip
    (by rw [hg5, h43]; bv_omega) (by rw [hg5, r3]) (by rw [hg5, r5]) (by rw [hg5, r13]) (by rw [hg5, r12]))
    $$ Hc HP Hs HW Hfr

end

/-- The depth at a point of the linear decoding. -/
theorem xgs_dwalk (fc : FnCode) (hcw : fc.CodeWF) (hWW : fc.WalkWF) {p : Nat} (hw : fc.Walk p)
    (hp : p < fc.len) : 0 ≤ fc.depthAt p ∧ fc.depthAt p ≤ fc.maxStack := by
  have h0 := (hWW p hw hp).2.2
  have := (hcw.2.2.2.2.2 p h0).2.2.2.1
  omega

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds flush_below_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x4114cc` (after the snapshot) to the return. -/
theorem xgs_post {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4114cc#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : t.buf.length + 8192 < 2 ^ 29) (hF : t.fix.length < 2 ^ 26)
    (hR : R = (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1,
      let U := (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).2
      { U with pcMap := (Jit.xgsClr U.pcMap (pc + 1)
          (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1 - 1)) })) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) -∗
      xgW e (n - 11) (sp - 88) t -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  have hlen := e.hlen
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨hcw, hWW, -, -, -⟩ := Hro
  obtain ⟨hop45, hpcop, hd0⟩ := hWW pc hw hpc
  unfold xgsSl
  icases Hs with ⟨S0, S8, S12, S16⟩
  generalize hG : f .GPR = G0 at *
  -- mov 0xc(%rsp),%edx
  xstep Hc with S12 (v := BitVec.ofNat 32 (e.fi.fc.byte pc))
  all_goals try (rw [h4])
  all_goals try pside
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; try omega
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h12
  have a14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h14
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at a2 a3 a4 a5 a12 a14 a15
  -- mov %r14d,%ecx
  xstep Hc
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    xreg; try unfold gpr32
    rw [hG1]; rw [← a14]; apply BitVec.eq_of_toNat_eq; simp
  have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact a2
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact a3
  have c4 : (f .GPR)[4]! = sp - 88 := by xreg; exact a4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact a5
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact a12
  have c15 : (f .GPR)[15]! = e.fp := by xreg; exact a15
  clear hgpr
  generalize hG1 : f .GPR = G1' at b1 c2 c3 c4 c5 c12 c15
  -- mov %ebp,%esi; mov %rbx,%rdi; and $-5,%r13d
  xstep Hc
  have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; try unfold gpr32
    rw [hG1, c5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have e1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact b1
  have e2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact c2
  have e3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have e4 : (f .GPR)[4]! = sp - 88 := by xreg; exact c4
  have e5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact c5
  have e12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact c12
  have e15 : (f .GPR)[15]! = e.fp := by xreg; exact c15
  clear hgpr
  generalize hG1x : f .GPR = G1x at b6 e1 e2 e3 e4 e5 e12 e15
  xstep Hc
  xstep Hc
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact e1
  have b2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact e2
  have b3 : (f .GPR)[3]! = e.j := by xreg; exact e3
  have b4 : (f .GPR)[4]! = sp - 88 := by xreg; exact e4
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact e5
  have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by xreg; exact b6
  have b7 : (f .GPR)[7]! = e.j := by xreg; exact e3
  have b12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact e12
  have b15 : (f .GPR)[15]! = e.fp := by xreg; exact e15
  clear hgpr
  generalize hG2 : f .GPR = G2 at b1 b2 b3 b4 b5 b6 b7 b12 b15
  -- call gen_insn
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4114e1#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [b4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [b4]
  have hce : XGC e f &gen_insn#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [b7]⟩
  ihave HS := gen_insn_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f) (s := t)
    (pc := pc) (op := e.fi.fc.byte pc) (d := e.fi.fc.depthAt pc) hce (by omega)
    (by xreg; exact b6) (by xreg; exact b2) (by xreg; exact b1)
    hpc rfl rfl hd0 hl hF
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hres⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; rw [b3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; rw [b5]
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 12 (by decide)]; xreg; exact b12
  have g15 : (f2 .GPR)[15]! = e.fp := by rw [hk2 15 (by decide)]; xreg; rw [b15]
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; bv_omega
  rw [show n - 12 + 1 = n - 11 by omega]
  clear hk2 hcfg hrip hce h4d
  subst hra1
  unfold Jit.xgsB3 at hR
  generalize hr1 : Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i t = r1 at *
  have hr1b : r1.1 ≤ 3 := by
    rw [← hr1]; rcases Jit.xgs_insn_res pc _ (e.fi.fc.depthAt pc) e.i t hop45 with h | ⟨_, h⟩
    · rw [h]; omega
    · rw [h]; exact xgs_opSize_le _
  replace hres : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r1.1 := hres
  generalize hG5 : f2 .GPR = G5 at g3 g5 g12 g15 h42 hres
  -- add %eax,%r12d
  xstep Hc
  have hos := xgs_opSize_le (e.fi.fc.byte pc)
  have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc) + r1.1) := by
    xreg; try unfold gpr32
    rw [hG5]
    apply BitVec.eq_of_toNat_eq
    have a := congrArg BitVec.toNat g12; have b := congrArg BitVec.toNat hres
    simp at a b ⊢; omega
  have k3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have k4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact h42
  have k5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact g5
  have k15 : (f2 .GPR)[15]! = e.fp := by xreg; exact g15
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at k3 k4 k5 k12 k15
  -- cmp $0x21,%r13b; setne 0x178(%rbx)
  xstep Hc
  have hg7 : f2 .GPR = G7 := by rw [hgpr]
  clear hgpr
  ihave ⟨%fl, Hf, Kf⟩ := xgs_fl $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 376#64) fl]
  xstep Hc with Hf writes (bytesOf 1
    (if BitVec.ofBool (BitVec.setWidth 8 G7[13]! - 33#8 == 0) = 0#1 then (1 : BitVec 8) else 0))
  all_goals try (rw [k3])
  all_goals try xgside4
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)
  ihave Hf := ptsN_of_bytes $$ Hf
  ihave HW := Kf $$ Hf
  have hg8 : f2 .GPR = G7 := by first | rw [hgpr] | rw [hgpr, hg7]
  clear hgpr hg7
  -- cmpb $0x0,0x179(%rbx); jne 0x411502
  ihave ⟨%hpb, H377, H380, Kv⟩ := xgs_vp $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 377#64)]
  xstep Hc with H377 (v := (if r1.2.virt then (1 : BitVec (8 * 1)) else 0))
  all_goals try (rw [hg8, k3])
  all_goals try (rw [k3])
  all_goals try pside
  rw [← ptsN_eq_bytes 1 (e.j + 377#64)]
  have hg9 : f2 .GPR = G7 := by first | rw [hgpr] | rw [hgpr, hg8]
  clear hgpr hg8
  xstep Hc
  have hg10 : f2 .GPR = G7 := by first | rw [hgpr] | rw [hgpr, hg9]
  clear hgpr hg9
  have hN1 : 1 ≤ opSize (e.fi.fc.byte pc) + r1.1 := by simp only [opSize]; omega
  have hpcN : pc + (opSize (e.fi.fc.byte pc) + r1.1) ≤ e.fi.fc.len ∧
      (pc + (opSize (e.fi.fc.byte pc) + r1.1) < e.fi.fc.len →
        0 ≤ e.fi.fc.depthAt (pc + (opSize (e.fi.fc.byte pc) + r1.1)) ∧
        e.fi.fc.depthAt (pc + (opSize (e.fi.fc.byte pc) + r1.1)) ≤ e.fi.fc.maxStack) := by
    have hw2 : e.fi.fc.Walk (pc + opSize (e.fi.fc.byte pc)) := .step hw hpc
    rcases Jit.xgs_insn_res pc _ (e.fi.fc.depthAt pc) e.i t hop45 with h | ⟨hlt, h⟩
    · rw [hr1] at h; rw [h, Nat.add_zero]
      exact ⟨hpcop, fun h => xgs_dwalk _ hcw hWW hw2 h⟩
    · rw [hr1] at h; rw [h, ← Nat.add_assoc]; rw [e.hfc] at hlt h ⊢
      have hw3 : e.fi.fc.Walk _ := .step hw2 hlt
      exact ⟨(hWW _ hw2 hlt).2.1, fun h => xgs_dwalk _ hcw hWW hw3 h⟩
  have hbl1 : r1.2.buf.length ≤ t.buf.length + 1024 := by
    rw [← hr1]; exact (Jit.xg_genInsn _ _ _).le _ _
  have hnx := fun (u : Jit.JS) (f' : Regs) (hu : u.buf.length + 512 < 2 ^ 29) (c : Cfg f')
      (r : f' .RIP = 0x411502#64) (a4 : (f' .GPR)[4]! = sp - 88) (a3 : (f' .GPR)[3]! = e.j)
      (a5 : (f' .GPR)[5]! = BitVec.ofNat 64 pc) (a15 : (f' .GPR)[15]! = e.fp)
      (a12 : (f' .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc) + r1.1)) =>
    xgs_nx (e := e) (Φ := Φ) (E := E) (t := u) (Gr := Gr) (ra := ra) (dq := dq) (pc := pc)
      (N := opSize (e.fi.fc.byte pc) + r1.1) hn c r a4 hsp hs8 hal hpm a3 a5 a15 a12 hN1 hpc hd0 hpcN.1 hpcN.2 hu
  ihave Hs := (xgsSl_slots (a := sp - 88) (o := BitVec.ofNat 32 (e.fi.fc.byte pc))) $$ [S0 S8 S12 S16]
  · unfold xgsSl; iframe S0 S8 S12 S16
  rcases Bool.eq_false_or_eq_true r1.2.virt |>.symm with hv | hv
  · simp only [hv] at hrip
    replace hrip : f2 .RIP = 0x4114f8#64 := by rw [hrip]; decide
    -- movl $0x7fffffff,0x17c(%rbx)
    rw [ptsN_eq_bytes 4 (e.j + 380#64)]
    obtain ⟨im, him⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 Jit.INT_MAX := ⟨_, rfl⟩
    xstep Hc with H380 writes (bytesOf 4 im)
    all_goals try (rw [hg10, k3])
    all_goals try (rw [k3])
    all_goals try xgside4
    all_goals try (subst him; xgside4)
    ihave H380 := ptsN_of_bytes $$ H380
    subst him
    ihave HW := Kv $$ %Jit.INT_MAX %(by decide) H377 H380
    have hg11 : f2 .GPR = G7 := by first | rw [hgpr] | rw [hgpr, hg10]
    subst hR
    dsimp only
    rw [show pc + opSize (e.fi.fc.byte pc) + r1.1 = pc + (opSize (e.fi.fc.byte pc) + r1.1) by omega, xgsT_unf]
    rw [if_pos (show (!r1.2.virt) = true by simp [hv])]
    iapply (hnx _ f2 (by simp only; omega) hcfg hrip (by rw [hg11]; exact k4) (by rw [hg11]; exact k3)
      (by rw [hg11]; exact k5) (by rw [hg11]; exact k15) (by rw [hg11]; exact k12)) $$ Hc HP Hs HW Hfr
  · simp only [hv] at hrip
    have hrip' : f2 .RIP = 0x411502#64 := by rw [hrip]; decide
    ihave HW := Kv $$ %r1.2.pb %hpb H377 H380
    ihave HW := (xgW_congr (s' := r1.2) rfl rfl) $$ HW
    subst hR
    dsimp only
    rw [show pc + opSize (e.fi.fc.byte pc) + r1.1 = pc + (opSize (e.fi.fc.byte pc) + r1.1) by omega, xgsT_unf]
    rw [if_neg (show ¬ (!r1.2.virt) = true by simp [hv])]
    iapply (hnx _ f2 (by omega) hcfg hrip' (by rw [hg10]; exact k4) (by rw [hg10]; exact k3)
      (by rw [hg10]; exact k5) (by rw [hg10]; exact k15) (by rw [hg10]; exact k12)) $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
