import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_binop` (`src/x86_64/jit.c`): proof of `gen_binop_spec`. No frame: the inlined
`strategy` reads the opcode (`j->fn->code[pc]`) and the feedback (`j->fn->feedback[pc]`), then
a tail jump to `gen_binop_int`, `gen_binop_double` or `gen_binop_generic`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_binop`, `0x411070`–`0x4110fc`. -/
def xbCode : List Byte :=
  [0x4c, 0x8b, 0x17, 0x89, 0xd0, 0x89, 0xca, 0x44, 0x89, 0xc1, 0x45, 0x89, 0xc8, 0x48, 0x63, 0xf6,
   0x4d, 0x8b, 0x4a, 0x20, 0x4d, 0x8b, 0x52, 0x50, 0x45, 0x0f, 0xb6, 0x0c, 0x31, 0x41, 0x0f, 0xb6,
   0x34, 0x32, 0x85, 0xf6, 0x74, 0x10, 0x41, 0x80, 0xf9, 0x23, 0x76, 0x14, 0x41, 0x83, 0xe9, 0x27,
   0x41, 0x80, 0xf9, 0x02, 0x77, 0x4a, 0x89, 0xc6, 0xe9, 0x73, 0xf3, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0x41, 0x80, 0xf9, 0x21, 0x77, 0x3a, 0x41, 0x80, 0xf9, 0x1c, 0x74, 0x34, 0x83, 0xfe, 0x01, 0x74,
   0x34, 0x83, 0xee, 0x01, 0x83, 0xfe, 0x02, 0x77, 0xdd, 0x41, 0x80, 0xf9, 0x20, 0x77, 0xd7, 0x48,
   0xbe, 0x00, 0x0f, 0xf8, 0xcf, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x0f, 0xa3, 0xce, 0x73, 0xc7, 0x89,
   0xc6, 0xe9, 0x2a, 0xf4, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x83, 0xfe, 0x01, 0x75, 0xb1, 0x89, 0xc6, 0xe9, 0x04, 0xf8, 0xff, 0xff]

/-- `strategy` on the opcode byte `c` and the feedback byte `b`. -/
def xbStratBV (c b : BitVec 8) : BitVec 32 :=
  if b = 0 then 5
  else if c = 0x27 ∨ c = 0x28 ∨ c = 0x29 then (if b = 8 then 4 else 0)
  else if c = 0x1c ∨ c = 0x22 ∨ c = 0x23 then (if b = 4 then 3 else if b = 1 then 1 else 0)
  else if b = 1 then 1
  else if (b &&& 0xfc) = 0 ∧ (c ≤ 0x20 ∧ ((0x1cff80f00#64 >>> c.toNat) &&& 1) = 1) then 2
  else 0

set_option maxRecDepth 100000 in
private theorem xbs_l1 : ∀ n < 256, (BitVec.ofNat 8 n = 0x27 ∨ BitVec.ofNat 8 n = 0x28 ∨ BitVec.ofNat 8 n = 0x29) ↔
    (n = Sep.Op.GET_ELEM ∨ n = Sep.Op.SET_ELEM ∨ n = Sep.Op.GET_LENGTH) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xbs_l2 : ∀ n < 256, (BitVec.ofNat 8 n = 0x1c ∨ BitVec.ofNat 8 n = 0x22 ∨ BitVec.ofNat 8 n = 0x23) ↔
    (n = Sep.Op.JMP_IF_FALSE ∨ n = Sep.Op.JMP_IF_TRUE ∨ n = Jit.Op.NOT) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xbs_l3 : ∀ n < 256, (BitVec.ofNat 8 n ≤ 0x20 ∧ ((0x1cff80f00#64 >>> (BitVec.ofNat 8 n).toNat) &&& 1) = 1) ↔
    Jit.doubleOk n = true := by decide +kernel

theorem xb_strategy_bv (i : Jit.JIn) (pc : Nat) :
    BitVec.ofNat 32 (Jit.strategy i pc) = xbStratBV (i.fc.code.getD pc 0) (i.fb.getD pc 0) := by
  have hop : i.fc.byte pc = (i.fc.code.getD pc 0).toNat := rfl
  unfold Jit.strategy Jit.fbAt
  rw [hop]
  dsimp only
  generalize i.fc.code.getD pc 0 = c
  generalize i.fb.getD pc 0 = b
  have hb : ∀ k : Nat, k < 256 → (b.toNat = k ↔ b = BitVec.ofNat 8 k) := by
    intro k hk; constructor
    · rintro rfl; simp
    · rintro rfl; simp; omega
  have hm : (b.toNat &&& 0xfc = 0) ↔ (b &&& 0xfc = 0) := by
    constructor <;> intro h
    · apply BitVec.eq_of_toNat_eq; simpa using h
    · have := congrArg BitVec.toNat h; simpa using this
  simp only [Jit.FB_INT, Jit.FB_BOOL, Jit.FB_ARRAY, hb 0 (by decide), hb 1 (by decide), hb 4 (by decide),
    hb 8 (by decide), hm]
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 256 ∧ c = BitVec.ofNat 8 n := ⟨c.toNat, c.isLt, by simp⟩
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold xbStratBV
  simp only [xbs_l1 n hn, xbs_l2 n hn, xbs_l3 n hn]
  repeat' split
  all_goals first | rfl | (exfalso; simp_all)

theorem xb_strategy_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 6 := by
  unfold Jit.strategy; dsimp only
  repeat' split
  all_goals decide

theorem xb_sx {pc : Nat} (h : pc < 2 ^ 31) : (BitVec.ofNat 32 pc).signExtend 64 = BitVec.ofNat 64 pc := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

variable [G : EngineGS]

variable [SafeJIT.Holds gen_binop_int_spec.Stmt] [SafeJIT.Holds gen_binop_double_spec.Stmt]
  [SafeJIT.Holds gen_binop_generic_spec.Stmt]

theorem xbCode_code : textCode ⊢ codeAt 0x411070#64 xbCode := textCode_code (by decide +kernel)

/-- The fields of `fn` that `gen_binop` reads. -/
theorem xb_fn {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ bytesQ (fp + 32#64) .discard rwPerm (bytesOf 8 fi.codeP) ∗
      bytesQ (fp + 80#64) .discard rwPerm (bytesOf 8 fi.fbP) ∗ bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨-, -, -, -, Hc, -, -, -, -, -, Hf, Hb, -⟩
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  iframe Hc Hf Hb

/-- The `fn` field and the feedback bytes (`j->fn->feedback`). -/
theorem xgW_fb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗
      (ptsN e.j (.own 1) rwPerm 8 e.fp -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%h, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfn Hfb
  iintro Hfn Hfb
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

/-- The tail jump to a generator of specification `hS`. -/
theorem xb_fin {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hS : ⊢ XGSpec e Φ E n f s m noRes) (hsp : Gr[4]! = sp) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes (Jit.jexec m e.i s).1 f'⌝ ∗
        xgW e n sp (Jit.jexec m e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hsp
  iintro #HP HW Hr Hk
  iapply (xgspec_tail (G0 := Gr) (R := fun f' => iprop(⌜noRes (Jit.jexec m e.i s).1 f'⌝ ∗
    xgW e n Gr[4]! (Jit.jexec m e.i s).2)) h4 hcs hpm) $$ [] HP HW Hr Hk
  · iapply hS
  iintro %f' %h HW
  isplitr
  · ipureintro; exact h
  iexact HW

theorem xb_S {S : Nat} {x : BitVec 32} (h : BitVec.ofNat 32 S = x) (hS : S < 6) : S = x.toNat := by
  subst h; simp; omega

set_option hygiene false in
macro "xbfin" : tactic => `(tactic| (
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have k4 : (f .GPR)[4]! = sp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hsp
  have k7 : (f .GPR)[7]! = e.j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have k6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
  have k2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
  have kbr : XBr f 1 8 br := by
    refine ⟨?_, fun b' hb' => ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
    · exact hb1
    · exact hb2 b' hb'
  have hxc : ∀ a, f .RIP = a → XGC e f a := fun a ha => ⟨hcfg, ha, by rw [k4]; exact hal, k7⟩
  have hSl := xb_strategy_lt e.i pc
  rw [hS] at hSl
  have hS' := xb_S hst hSl
  first
  | (guard_hyp hrip : f .RIP = 0x410900#64
     have hs : xbStratBV c b = 1 := by unfold xbStratBV; bv_decide
     rw [hs] at hS'
     subst hS'
     rw [if_pos (by decide)]
     iapply (xb_fin (gen_binop_int_spec (hxc _ hrip) (by omega) k6 k2 kbr hop hd0 hd hbr' hl hF) hsp k4 hcs hpm)
       $$ HP HW Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410510#64
     have hs : xbStratBV c b = 2 := by unfold xbStratBV; bv_decide
     rw [hs] at hS'
     subst hS'
     rw [if_neg (by decide), if_pos (by decide)]
     iapply (xb_fin (gen_binop_double_spec (hxc _ hrip) (by omega) k6 k2 kbr hop hd0 hd hbr' hl hF) hsp k4 hcs hpm)
       $$ HP HW Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410420#64
     have hs : xbStratBV c b ≠ 1 ∧ xbStratBV c b ≠ 2 := by unfold xbStratBV; bv_decide
     have h1 : S ≠ Jit.S_INT := by
       intro h; rw [hS', show Jit.S_INT = 1 from rfl] at h; exact hs.1 (BitVec.eq_of_toNat_eq h)
     have h2 : S ≠ Jit.S_DOUBLE := by
       intro h; rw [hS', show Jit.S_DOUBLE = 2 from rfl] at h; exact hs.2 (BitVec.eq_of_toNat_eq h)
     rw [if_neg h1, if_neg h2]
     iapply (xb_fin (gen_binop_generic_spec (hxc _ hrip) (by omega) k6 k2 kbr hop hd0 hd hbr' hl hF) hsp k4 hcs hpm)
       $$ HP HW Hr Hk)))

set_option hygiene false in
/-- One step of `gen_binop`'s dispatch: a branch, or an instruction (with its flags and
registers in terms of the entry registers), up to the tail jumps. -/
macro "xbstep" : tactic => `(tactic| first
  | split at hrip
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x410420#64 | guard_hyp hrip : f .RIP = 0x410510#64
        | guard_hyp hrip : f .RIP = 0x410900#64)
     have hq := hgpr
     xstep Hc
     try simp (disch := decide) only [gpr32, hq, vector_set!_getElem!_self, vector_set!_getElem!_ne]
       at hgpr hzf hcf hsf hof hpf
     clear hq))

set_option maxHeartbeats 16000000 in
spec_holds gen_binop_spec := by
  have hm : Jit.jexec (Jit.genBinop pc op d br) e.i s =
      Jit.jexec (if Jit.strategy e.i pc = Jit.S_INT then Jit.genBinopInt op d br
        else if Jit.strategy e.i pc = Jit.S_DOUBLE then Jit.genBinopDouble op d br
        else Jit.genBinopGeneric op d br) e.i s := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x411070#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hlen := e.hlen
  have hfbl := e.hfbl
  have hfc := e.hfc
  obtain ⟨hb1, hb2⟩ := hbr
  have hcl : pc < e.i.fc.code.length := by rw [hfc]; exact hpc
  have hfl : pc < e.i.fb.length := by rw [hfbl]; exact hpc
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbCode_code) $$ HP
  ihave #⟨Hcp, Hfp, Hcd⟩ := (gP_fn.trans xb_fn) $$ HP
  ihave ⟨Hj, Hfb, HW⟩ := xgW_fb $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  -- mov (%rdi),%r10
  xstep Hc with Hj (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  -- mov %edx,%eax; mov %ecx,%edx; mov %r8d,%ecx; mov %r9d,%r8d; movslq %esi,%rsi
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  have e1 : gpr32 f 1 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h1
  xstep Hc
  rw [e1] at hgpr
  have e8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e8] at hgpr
  have e9 : gpr32 f 9 = Gr[9]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e9] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, xb_sx (by omega)] at hgpr
  -- mov 0x20(%r10),%r9; mov 0x50(%r10),%r10
  have h10 : (f .GPR)[10]! = e.fp := by xreg
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try (rw [h10])
  all_goals try pside
  have h10 : (f .GPR)[10]! = e.fp := by xreg
  xstep Hc with Hfp (v := e.fi.fbP)
  all_goals try (rw [h10])
  all_goals try pside
  have h9 : (f .GPR)[9]! = e.fi.codeP := by xreg
  have h6' : (f .GPR)[6]! = BitVec.ofNat 64 pc := by xreg
  have h10 : (f .GPR)[10]! = e.fi.fbP := by xreg
  -- movzbl (%r9,%rsi,1),%r9d; movzbl (%r10,%rsi,1),%esi
  xstep Hc with Hcd (v := e.fi.fc.code.getD pc 0)
  all_goals try (rw [h9, h6'])
  · exact (huser pc hpc).canonical
  · exact hdat.load1 hpc
  · have hpc' : pc < e.fi.fc.code.length := hpc
    exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  have h10 : (f .GPR)[10]! = e.fi.fbP := by xreg
  have h6' : (f .GPR)[6]! = BitVec.ofNat 64 pc := by xreg
  xstep Hc with Hfb (v := e.i.fb.getD pc 0)
  all_goals try (rw [h10, h6'])
  · exact (huser pc hfl).canonical
  · exact hdat.load1 hfl
  · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  have hcc : e.i.fc.code.getD pc 0 = e.fi.fc.code.getD pc 0 := by rw [hfc]
  have hst := xb_strategy_bv e.i pc
  rw [hcc] at hst
  generalize e.fi.fc.code.getD pc 0 = c at *
  generalize e.i.fb.getD pc 0 = b at *
  generalize hS : Jit.strategy e.i pc = S at *
  ihave HW := HW $$ Hj Hfb
  clear e1 e2 e6 e8 e9 h9 h6' h10 hcc
  repeat' xbstep
  all_goals xbfin

end SafeJIT.X86.Sep
