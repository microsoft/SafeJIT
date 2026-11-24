import SafeJIT.X86.Jit.XG.VirtKeepHi

/-! `virt_keep`: the tail blocks and `virt_keep_spec` (group VSBOX). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option hygiene false in
macro "vk_chi" : tactic => `(tactic| (
     first
       | (guard_hyp hrip : f .RIP = 0x40be60#64
          iapply (vsb_vk_be60 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
            ?_ ?_ ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K)
       | (guard_hyp hrip : f .RIP = 0x40bf30#64
          iapply (vsb_vk_bf30 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
            ?_ ?_ ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K)
       | (guard_hyp hrip : f .RIP = 0x40be20#64
          iapply (vsb_vk_be20 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
            ?_ ?_ ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K)
     all_goals first | vk_hcs | vk_r | vk_t))

set_option hygiene false in
macro "vk_ce04b" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40be04#64
     iapply (vsb_vk_e04 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
       ?_ ?_ ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K
     all_goals first | vk_hcs | vk_r | vk_t))

set_option maxHeartbeats 0 in
theorem vsb_vk_bd6f {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bd6f#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hcd : e.fi.fc.code.getD pc 0 = c)
    (h2 : (f .GPR)[2]! = e.fp) (h7 : (f .GPR)[7]! = e.j)
    (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k) (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k)
    (hkb : k ≤ 30001)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkBd6f (e.i.fb.getD pc 0) c (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  have hfbp := vsb_vk_fn_fbP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hfbp
  ihave #Hfbp := hfbp $$ Hfn
  have hcp := vsb_vk_fn_codeP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hcp
  ihave #Hcp := hcp $$ Hfn
  ihave #Hcb := vsb_vk_code_b (i := pc) hpc $$ Hfn
  rw [hcd]
  ihave ⟨Hfb, Hw⟩ := vsb_vk_own_fb $$ Ho
  -- mov 0x50(%rdx),%r8
  xstep Hc with Hfbp (v := e.fi.fbP)
  all_goals try rw [h2]
  all_goals try pside
  vk_fix
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try rw [h2]
  all_goals try pside
  vk_fix
  xstep Hc with Hfb (v := e.i.fb.getD pc 0)
  all_goals try rw [h1]
  all_goals try pside
  vk_fix
  ihave Ho := Hw $$ Hfb
  repeat' vk_step
  all_goals try vk_rets
  all_goals first | vk_chi | vk_cdaa | vk_ce04b

theorem vsb_vk_be1f {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be1f#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]!.setWidth 32 = T) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc with Hra (v := ra)
  · rw [h4]; exact hdat.load8 hfit
  · rw [h4]; simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    · intro i hi
      have := hcs i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact this
  iapply K $$ %f %hret [Ho] Hra
  isplitr
  · ipureintro
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
    exact h0
  · iexact Ho

set_option hygiene false in
/-- The result fact at a cut of the main spec (register vector `Gr`). -/
macro "vk_mt" : tactic => `(tactic| (
  try rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  rw [hT]
  simp only [vsb_vk_zz, vkB9, vkB00, vkTail, vkB60, vkDaa, vkE04, vkBe60, vkBf30, vkBe20, vkBd6f,
    vsbVkBV, xgStratBV]
  bv_decide))

set_option hygiene false in
macro "vk_mside" : tactic => `(tactic| first
  | vk_hcs
  | (rw [hgpr]; done)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; done)
  | vk_r
  | vk_mt)

set_option maxHeartbeats 0 in
spec_holds virt_keep_spec := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40bd40#64 := hc.rip
  have h7 := hc.r7
  have hfc := e.hfc
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro %ra %dq %pm %hpm #HP HW - Hra K
  ihave #Hc := (gP_text.trans vsb_vk_code) $$ HP
  ihave #Hfn := gP_fn $$ HP
  ihave %hro := vsb_vk_fnro $$ Hfn
  obtain ⟨hcw, htl⟩ := hro
  have hi := vsb_vk_wf hcw hd
  obtain ⟨hop45, hsz, hpop, hdm, -⟩ := hi
  rw [← hop] at hop45 hsz
  ihave ⟨%hxt, HW⟩ := xgW_tl $$ HW
  have hsl : s.stype.length = e.fi.fc.maxStack := by rw [hxt.1, hfc]
  have hms := e.hms
  ihave ⟨%ps, %h256, Hfj, Hfb, Pps, Pst, KW⟩ := vsb_vk_open (pc := pc) (k := k - 1) hpc (by omega) $$ HW
  obtain ⟨c, hcd⟩ : ∃ c, e.fi.fc.code.getD pc 0 = c := ⟨_, rfl⟩
  have hopc : op = c.toNat := by rw [hop, FnCode.byte, hcd]
  have hk1 : (c = 34#8 ∨ c = 35#8) → 1 ≤ k := by
    intro h
    have h' : op = 34 ∨ op = 35 := by rw [hopc]; rcases h with rfl | rfl <;> decide
    unfold FnCode.effect at hpop
    rw [← hop] at hpop
    rcases h' with rfl | rfl <;> simp [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL,
      Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN] at hpop <;> omega
  subst hopc
  have e2 : Gr[2]!.setWidth 32 = c.setWidth 32 := by
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp
  have e6 : Gr[6]!.setWidth 32 = BitVec.ofNat 32 pc := h6
  have e1 : Gr[1]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [h1]; apply BitVec.eq_of_toNat_eq; simp
  clear h1 h2 h6
  have hlen := hcw.2.1
  have hx6 : BitVec.signExtend 64 (BitVec.ofNat 32 pc) = BitVec.ofNat 64 pc := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have hfbp := vsb_vk_fn_fbP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hfbp
  ihave #Hfbp := hfbp $$ Hfn
  have hcp := vsb_vk_fn_codeP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hcp
  ihave #Hcp := hcp $$ Hfn
  have hln := vsb_vk_fn_len (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hln
  ihave #Hln := hln $$ Hfn
  have htp := vsb_vk_fn_tgtP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at htp
  ihave #Htp := htp $$ Hfn
  ihave #Hcb := vsb_vk_code_b (i := pc) hpc $$ Hfn
  rw [hcd]
  -- mov %edx,%eax; mov %ecx,%r10d
  xstep Hc
  vk_fix
  xstep Hc
  vk_fix
  -- mov (%rdi),%rdx
  xstep Hc with Hfj (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  vk_fix
  have hc45 : c.toNat < 45 := by simpa [Op.COUNT] using hop45
  have hc44 : c ≤ 44#8 := by rw [BitVec.le_def]; simp; omega
  have hkb : k ≤ 30001 := by omega
  have h4 := hsp
  have hcs : ∀ i ∈ calleeSaved, Gr[i]! = Gr[i]! := fun _ _ => rfl
  have h2 : Gr[2]! = Gr[2]! := rfl
  have hR := vsb_vk_bv e.i s pc c.toNat k (by rw [hfc, hcd]) hc45
    (fun _ => h256) (by omega) (by omega) (by rw [hfc]; omega)
  rw [hfc, e.htgts, hcd] at hR
  obtain ⟨T, hTd⟩ : ∃ T, BitVec.ofInt 32 (Jit.jexec (Jit.virtKeep pc c.toNat (k : Int)) e.i s).1 = T :=
    ⟨_, rfl⟩
  have hT : T = vsbVkBV c (e.i.fb.getD pc 0) (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) (BitVec.ofNat 32 k) := by
    rw [← hTd, hR]
  clear hR
  ihave K : retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜(f' .GPR)[0]!.setWidth 32 = T⌝ ∗ vkOwn e ps pc k s))
    $$ [K KW]
  · iintro %f' %hret ⟨%hT', A, B, C, D⟩ Hra
    iapply K $$ %f' %hret [KW A B C D] Hra
    isplitr
    · ipureintro; simp only; rw [hT', hTd]
    · rw [vsb_vk_snd]; iapply KW $$ A B C D
  ihave Ho : vkOwn e ps pc k s $$ [Hfj Hfb Pps Pst]
  · isplitl [Hfj]; · iexact Hfj
    isplitl [Hfb]; · iexact Hfb
    isplitl [Pps]; · iexact Pps
    iexact Pst
  ihave ⟨Hfb, Hw⟩ := vsb_vk_own_fb $$ Ho
  repeat' vk_step
  all_goals ihave Ho := Hw $$ Hfb
  all_goals first
    | (guard_hyp hrip : f .RIP = 0x40be1f#64
       iapply (vsb_vk_be1f (T := T) (sp := sp) (e := e) hcfg hrip ?_ ?_ hpm ?_) $$ HP Ho Hra K
       all_goals vk_mside)
    | (guard_hyp hrip : f .RIP = 0x40bd6f#64
       iapply (vsb_vk_bd6f (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
         ?_ ?_ hpc hcd ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K
       all_goals vk_mside)

end SafeJIT.X86.Sep
