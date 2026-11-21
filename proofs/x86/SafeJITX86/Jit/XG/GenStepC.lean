import SafeJITX86.Jit.XG.GenStepB
import SafeJITX86.BridgeSetccMem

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

end SafeJIT.X86.Sep
