/-
`gen_prologue`: calls of `emit`/`LI` from the body (after the `call`), and the writes of
`deopt_exit`/`epilogue`.
-/
import SafeJIT.X86.Jit.XG.GenPrologueBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xpr_li_len (d : Nat) (v : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.LI d v) i s).2.buf.length ≤ s.buf.length + 14 := by
  rw [Jit.jexec_LI]
  have : (Jit.liB d v).length ≤ 14 := by
    unfold Jit.liB
    split
    · split <;> simp [SafeJIT.X86.Jit.le32]
    split
    · have := xg_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]
      simp [SafeJIT.X86.Jit.le32]; omega
    · simp [SafeJIT.X86.Jit.le32]
  simp only [List.length_append]; omega

variable [G : EngineGS]

section
variable [SafeJIT.Holds emit_os_spec.Stmt]

/-- At the entry of `emit`, called with the stack arguments `va`, `vd` at `T`, `T + 8`. -/
theorem xpr_emitC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {M : Nat} {f : Regs} {s : Jit.JS}
    {T ra : Addr} {va vd : BitVec 64} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c320#64) (h4 : (f .GPR)[4]! = T - 8) (hT : T.toNat % 16 = 0)
    (hT8 : 8 ≤ T.toNat) (h7 : (f .GPR)[7]! = e.j) (hM : 28 ≤ M)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e M (T - 8) s -∗ ptsN T (.own 1) rwPerm 8 va -∗ ptsN (T + 8) (.own 1) rwPerm 8 vd -∗
      bytesQ (T - 8) (.own 1) rwPerm (qword ra) -∗
      (∀ f', ⌜XRet (f .GPR) (T - 8) ra f'⌝ -∗ ptsN T (.own 1) rwPerm 8 va -∗
        ptsN (T + 8) (.own 1) rwPerm 8 vd -∗
        xgW e (M + 1) T (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4]; bv_omega, h7⟩
  iintro #HP HW Ha Hd Hr K
  have M := emit_g (e := e) (Φ := Φ) (E := E) (n := M) (s := s) (va := va) (vd := vd) hce hM h6 h2 h1 h8 h9
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
  ihave HM := M
  have e1 : (f .GPR)[4]! + 8#64 = T := by rw [h4]; bv_omega
  have e2 : (f .GPR)[4]! + 16#64 = T + 8 := by rw [h4]; bv_omega
  iapply (xgspecR_call (ra := ra) h4 hT8) $$ HM HP HW [Ha Hd] Hr
  · unfold emitArgs; rw [e1, e2]; iframe Ha Hd
  iintro %f' %hr ⟨Ha, Hd⟩ HW
  unfold emitArgs; rw [e1, e2]
  iapply K $$ %f' %hr Ha Hd HW

end

section
variable [SafeJIT.Holds li_spec.Stmt]

/-- At the entry of `LI`. -/
theorem xpr_liC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {M : Nat} {f : Regs} {s : Jit.JS}
    {T ra : Addr} {d : Nat} {v : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c7b0#64) (h4 : (f .GPR)[4]! = T - 8) (hT : T.toNat % 16 = 0)
    (hT8 : 8 ≤ T.toNat) (h7 : (f .GPR)[7]! = e.j) (hM : 38 ≤ M)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d) (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e M (T - 8) s -∗ bytesQ (T - 8) (.own 1) rwPerm (qword ra) -∗
      (∀ f', ⌜XRet (f .GPR) (T - 8) ra f'⌝ -∗ xgW e (M + 1) T (Jit.jexec (Jit.LI d v) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4]; bv_omega, h7⟩
  iintro #HP HW Hr K
  have M := li_g (e := e) (Φ := Φ) (E := E) (n := M) (s := s) hce hM h6 h2 hd hv1 hv2 hl
  ihave HM := M
  iapply (xgspec_call (ra := ra) h4 hT8) $$ HM HP HW Hr
  iintro %f' %⟨hr, -⟩ HW
  iapply K $$ %f' %hr HW

end

/-- `len` and `deopt_exit`; `deopt_exit := len` closes it. -/
theorem xpr_de {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∃ w, ptsN (e.j + 48#64) (.own 1) rwPerm 4 w) ∗
      (ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        xgW e n sp { s with deoptExit := s.buf.length }) := by
  unfold xgW xgR xjSt xjDE xjBuf
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hc, Hb, Hlen, Hcap, Hg⟩, Hpm, Hfx, ⟨Hde, Hep⟩, Hgd, HT, Hf⟩,
    Hfn, HL, Hfb, HV, %ht⟩
  iframe Hlen
  isplitl [Hde]
  · iexists _; iexact Hde
  iintro Hlen Hde
  ihave HV := xjVirt_congr (e := e) (s := s) (s' := { s with deoptExit := s.buf.length })
    rfl rfl rfl rfl rfl rfl rfl $$ HV
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  iframe Hs Hos Hpm Hfx Hde Hep Hgd HT Hf Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitl [Hb Hlen Hcap Hg]
  · isplitr; · ipureintro; exact hfx
    iexists b, cap; iframe Hb Hlen Hcap Hg; ipureintro; exact hc
  ipureintro; exact ⟨t1, t2, t3, t4, t5, ⟨p1, p2, Nat.le_refl _, p4, p5⟩⟩

/-- `len` and `epilogue`; `epilogue := len` closes it. -/
theorem xpr_ep {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∃ w, ptsN (e.j + 52#64) (.own 1) rwPerm 4 w) ∗
      (ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (e.j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        xgW e n sp { s with epilogue := s.buf.length }) := by
  unfold xgW xgR xjSt xjDE xjBuf
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hc, Hb, Hlen, Hcap, Hg⟩, Hpm, Hfx, ⟨Hde, Hep⟩, Hgd, HT, Hf⟩,
    Hfn, HL, Hfb, HV, %ht⟩
  iframe Hlen
  isplitl [Hep]
  · iexists _; iexact Hep
  iintro Hlen Hep
  ihave HV := xjVirt_congr (e := e) (s := s) (s' := { s with epilogue := s.buf.length })
    rfl rfl rfl rfl rfl rfl rfl $$ HV
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  iframe Hs Hos Hpm Hfx Hde Hep Hgd HT Hf Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitl [Hb Hlen Hcap Hg]
  · isplitr; · ipureintro; exact hfx
    iexists b, cap; iframe Hb Hlen Hcap Hg; ipureintro; exact hc
  ipureintro; exact ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, Nat.le_refl _, p5⟩⟩

end SafeJIT.X86.Sep
