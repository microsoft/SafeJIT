import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_unop` (`src/x86_64/jit.c`): proof of `gen_unop_spec`. The strategy (`strategy`, inlined)
is computed from `fn->code[pc]` and `fn->feedback[pc]`, then a tail call to one of
`gen_unop_int`, `gen_unop_bool`, `gen_unop_double`, `gen_unop_generic`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_unop`, `0x410230`–`0x4102bf`. -/
def xguCode : List Byte :=
  [0x41, 0x89, 0xd0, 0x89, 0xca, 0x48, 0x8b, 0x0f, 0x48, 0x63, 0xf6, 0x48, 0x8b, 0x41, 0x20, 0x48,
   0x8b, 0x49, 0x50, 0x0f, 0xb6, 0x0c, 0x31, 0x0f, 0xb6, 0x04, 0x30, 0x85, 0xc9, 0x74, 0x0b, 0x3c,
   0x23, 0x76, 0x15, 0x83, 0xe8, 0x27, 0x3c, 0x02, 0x77, 0x4b, 0x44, 0x89, 0xc6, 0xe9, 0xfe, 0xfc,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x3c, 0x21, 0x77, 0x34, 0x3c, 0x1c, 0x74, 0x30,
   0x83, 0xf9, 0x01, 0x74, 0x35, 0x83, 0xe9, 0x01, 0x83, 0xf9, 0x02, 0x77, 0xdd, 0x3c, 0x20, 0x77,
   0xd9, 0x48, 0xb9, 0x00, 0x0f, 0xf8, 0xcf, 0x01, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xa3, 0xc1, 0x73,
   0xc9, 0x44, 0x89, 0xc6, 0xe9, 0x27, 0xfd, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x83, 0xf9, 0x04, 0x74, 0x13, 0x83, 0xf9, 0x01, 0x75, 0xb0, 0x44, 0x89, 0xc6, 0xe9, 0xbe, 0xec,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x89, 0xd6, 0xe9, 0x21, 0xeb, 0xff, 0xff]

/-- `Jit.strategy` on the code byte `c` and the feedback byte `b` (as the binary computes it). -/
def xguStratBV (c b : BitVec 8) : BitVec 32 :=
  if b = 0 then 5
  else if c = 0x27 ∨ c = 0x28 ∨ c = 0x29 then (if b = 8 then 4 else 0)
  else if c = 0x1c ∨ c = 0x22 ∨ c = 0x23 then (if b = 4 then 3 else if b = 1 then 1 else 0)
  else if b = 1 then 1
  else if (b &&& 0xfc) = 0 ∧ (c ≤ 0x20 ∧ ((0x1cff80f00#64 >>> c) &&& 1) = 1) then 2
  else 0

set_option maxRecDepth 100000 in
private theorem xgu_l1 : ∀ n < 256, (BitVec.ofNat 8 n = 0x27 ∨ BitVec.ofNat 8 n = 0x28 ∨ BitVec.ofNat 8 n = 0x29) ↔
    (n = Sep.Op.GET_ELEM ∨ n = Sep.Op.SET_ELEM ∨ n = Sep.Op.GET_LENGTH) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xgu_l2 : ∀ n < 256, (BitVec.ofNat 8 n = 0x1c ∨ BitVec.ofNat 8 n = 0x22 ∨ BitVec.ofNat 8 n = 0x23) ↔
    (n = Sep.Op.JMP_IF_FALSE ∨ n = Sep.Op.JMP_IF_TRUE ∨ n = Jit.Op.NOT) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xgu_l3 : ∀ n < 256, (BitVec.ofNat 8 n ≤ 0x20 ∧ ((0x1cff80f00#64 >>> (BitVec.ofNat 8 n)) &&& 1) = 1) ↔
    Jit.doubleOk n = true := by decide +kernel

theorem xgu_strategy_bv (i : Jit.JIn) (pc : Nat) :
    BitVec.ofNat 32 (Jit.strategy i pc) = xguStratBV (i.fc.code.getD pc 0) (i.fb.getD pc 0) := by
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
  unfold xguStratBV
  simp only [xgu_l1 n hn, xgu_l2 n hn, xgu_l3 n hn]
  repeat' split
  all_goals first | rfl | (exfalso; simp_all)

theorem xgu_strategy_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 6 := by
  unfold Jit.strategy
  dsimp only
  repeat' split
  all_goals decide

theorem xgu_strategy_of (i : Jit.JIn) (pc k : Nat) (hk : k < 6)
    (h : xguStratBV (i.fc.code.getD pc 0) (i.fb.getD pc 0) = BitVec.ofNat 32 k) : Jit.strategy i pc = k := by
  rw [← xgu_strategy_bv] at h
  have h1 := xgu_strategy_lt i pc
  have := congrArg BitVec.toNat h
  simp at this; omega

theorem xgu_m (pc op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genUnop pc op d) i s =
      Jit.jexec (if Jit.strategy i pc = 1 then Jit.genUnopInt op d else if Jit.strategy i pc = 3 then
        Jit.genUnopBool d else if Jit.strategy i pc = 2 then Jit.genUnopDouble op d
        else Jit.genUnopGeneric op d) i s := by
  simp only [Jit.genUnop, Jit.jexec_bind, Jit.jexec_read]; rfl

variable [G : EngineGS]

theorem xguCode_code : textCode ⊢ codeAt 0x410230#64 xguCode := textCode_code (by decide +kernel)

/-- The `fn` field and the feedback bytes (`fn->feedback`) in the state. -/
theorem xgW_fnfb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗
      (ptsN e.j (.own 1) rwPerm 8 e.fp -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfn Hfb
  iintro Hfn Hfb
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

theorem gP_codeP {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, Hp, -⟩
  iexact Hp

theorem gP_fbP {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, Hp, -⟩
  iexact Hp

theorem gP_code {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ bytesQ e.fi.codeP .discard rwPerm e.fi.fc.code := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hp, -⟩
  iexact Hp

variable [SafeJIT.Holds gen_unop_int_spec.Stmt] [SafeJIT.Holds gen_unop_bool_spec.Stmt]
  [SafeJIT.Holds gen_unop_double_spec.Stmt] [SafeJIT.Holds gen_unop_generic_spec.Stmt]

theorem xgu_sk {s k : Nat} (h : BitVec.ofNat 32 s = BitVec.ofNat 32 k) (hs : s < 6) (hk : k < 6) :
    s = k := by
  have := congrArg BitVec.toNat h
  simp at this; omega

theorem xgu_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM Unit} {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hT : ⊢ XGSpec e Φ E n f s m noRes) (hsp : Gr[4]! = sp) (hsp4 : (f .GPR)[4]! = Gr[4]!)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop((fun a f' => iprop(⌜noRes a f'⌝))
        (Jit.jexec m e.i s).fst f' ∗ xgW e n sp (Jit.jexec m e.i s).snd)) -∗ xgW e n sp s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP Hr Hk HW
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr) (m := m)
    (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop((fun a f' => iprop(⌜noRes a f'⌝))
        (Jit.jexec m e.i s).fst f' ∗ xgW e n sp (Jit.jexec m e.i s).snd)) hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := hT
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %h HW
  isplitr
  · ipureintro; exact h
  iexact HW

theorem xgu_cs {f : Regs} {Gr G' : Vector (BitVec 64) 16} (hg : f .GPR = G')
    (h : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
  rw [hg]; exact h

set_option hygiene false in
macro "xgu_leaf" : tactic => `(tactic| (
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := xgu_cs hgpr (by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [hsp4, hsp]; exact hal
  have h7' : (f .GPR)[7]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  first
  | (guard_hyp hrip : f .RIP = 0x40ef70#64
     have hk : Jit.strategy e.i pc = 1 :=
       xgu_sk (hS.trans (by unfold xguStratBV; bv_decide)) (xgu_strategy_lt _ _) (by decide)
     rw [if_pos hk]
     iapply (xgu_tail (gen_unop_int_spec ⟨hcfg, hrip, hal', h7'⟩ (by omega)
       (by xreg; simp) (by xreg; simp) hop hd0 hd hl) hsp hsp4 hcs hpm) $$ HP Hr Hk HW)
  | (guard_hyp hrip : f .RIP = 0x40ede0#64
     have hk : Jit.strategy e.i pc = 3 :=
       xgu_sk (hS.trans (by unfold xguStratBV; bv_decide)) (xgu_strategy_lt _ _) (by decide)
     rw [if_neg (by omega), if_pos hk]
     iapply (xgu_tail (gen_unop_bool_spec ⟨hcfg, hrip, hal', h7'⟩ (by omega)
       (by xreg; simp) hd0 hd hl) hsp hsp4 hcs hpm) $$ HP Hr Hk HW)
  | (guard_hyp hrip : f .RIP = 0x40ffc0#64
     have hk : Jit.strategy e.i pc = 2 :=
       xgu_sk (hS.trans (by unfold xguStratBV; bv_decide)) (xgu_strategy_lt _ _) (by decide)
     rw [if_neg (by omega), if_neg (by omega), if_pos hk]
     iapply (xgu_tail (gen_unop_double_spec ⟨hcfg, hrip, hal', h7'⟩ (by omega)
       (by xreg; simp) (by xreg; simp) hop hd0 hd hl) hsp hsp4 hcs hpm) $$ HP Hr Hk HW)
  | (guard_hyp hrip : f .RIP = 0x40ff60#64
     have hne : xguStratBV c b ≠ 1#32 ∧ xguStratBV c b ≠ 3#32 ∧ xguStratBV c b ≠ 2#32 := by
       unfold xguStratBV; bv_decide
     have hk1 : Jit.strategy e.i pc ≠ 1 := fun h => by rw [h] at hS; exact hne.1 hS.symm
     have hk3 : Jit.strategy e.i pc ≠ 3 := fun h => by rw [h] at hS; exact hne.2.1 hS.symm
     have hk2 : Jit.strategy e.i pc ≠ 2 := fun h => by rw [h] at hS; exact hne.2.2 hS.symm
     rw [if_neg hk1, if_neg hk3, if_neg hk2]
     iapply (xgu_tail (gen_unop_generic_spec ⟨hcfg, hrip, hal', h7'⟩ (by omega)
       (by xreg; simp) (by xreg; simp) hop hd0 hd hl) hsp hsp4 hcs hpm) $$ HP Hr Hk HW)))

set_option hygiene false in
macro "xgu_fix" : tactic => `(tactic| (
  try simp (disch := decide) only [gpr32, Functions.RAX, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  try simp (disch := decide) only [gpr32, Functions.RAX, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf
  try simp (disch := decide) only [gpr32, Functions.RAX, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hcf))

set_option hygiene false in
macro "xgu_step" : tactic => `(tactic| first
  | split at hrip
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x40ff60#64 | guard_hyp hrip : f .RIP = 0x40ffc0#64
        | guard_hyp hrip : f .RIP = 0x40ef70#64 | guard_hyp hrip : f .RIP = 0x40ede0#64)
     xstep Hc
     xgu_fix))

set_option maxHeartbeats 16000000 in
spec_holds gen_unop_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x410230#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hfbl := e.hfbl
  have hfc := e.hfc
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xguCode_code) $$ HP
  ihave #Hcp := (gP_codeP.trans (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hfp := (gP_fbP.trans (show ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP ⊢
      bytesQ (e.fp + 80#64) .discard rwPerm (bytesOf 8 e.fi.fbP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hcd := gP_code $$ HP
  ihave ⟨Hfn, Hfb, HWc⟩ := xgW_fnfb $$ HW
  -- mov %edx,%r8d; mov %ecx,%edx
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; rw [hG]; exact h2
  xstep Hc
  rw [e2] at hgpr
  have e1 : gpr32 f 1 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h1
  xstep Hc
  rw [e1] at hgpr
  -- mov (%rdi),%rcx
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  -- movslq %esi,%rsi
  have hx : BitVec.signExtend 64 (gpr32 f 6) = BitVec.ofNat 64 pc := by
    have hl := e.hlen
    unfold gpr32; xreg; rw [h6]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  xstep Hc
  rw [hx] at hgpr
  -- mov 0x20(%rcx),%rax; mov 0x50(%rcx),%rcx
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try (xreg; done)
  all_goals try pside
  xstep Hc with Hfp (v := e.fi.fbP)
  all_goals try (xreg; done)
  all_goals try pside
  -- movzbl (%rcx,%rsi,1),%ecx; movzbl (%rax,%rsi,1),%eax
  have hpF : pc < e.i.fb.length := by rw [hfbl]; exact hpc
  have hpC : pc < e.fi.fc.code.length := hpc
  xstep Hc with Hfb (v := e.i.fb.getD pc 0)
  · exact (huser pc hpF).canonical
  · exact hdat.load1 hpF
  · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  xstep Hc with Hcd (v := e.fi.fc.code.getD pc 0)
  · exact (huser pc hpC).canonical
  · exact hdat.load1 hpC
  · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  ihave HW := HWc $$ Hfn Hfb
  have hS := xgu_strategy_bv e.i pc
  rw [hfc] at hS
  generalize e.i.fb.getD pc 0 = b at *
  generalize e.fi.fc.code.getD pc 0 = c at *
  rw [xgu_m] at *
  repeat' xgu_step
  all_goals xgu_leaf

end SafeJIT.X86.Sep
