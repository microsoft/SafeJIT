import SafeJIT.X86.Jit.XG.VirtKeepTail

/-! `virt_keep`: the blocks at `0x40bf60`, `0x40bdaa` and `0x40be04` (group VSBOX). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem vsb_vk_c64 (c : BitVec 8) : c.setWidth 64 = BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vsb_vk_c64' (c : BitVec 8) :
    ((c.setWidth 64).setWidth 32).setWidth 64 = BitVec.ofNat 64 c.toNat := by
  rw [← vsb_vk_c64]; bv_decide

set_option hygiene false in
/-- A register fact at a cut. -/
macro "vk_r" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  first | assumption | rfl | (rw [h0]; bv_decide) | (rw [h0]) | bv_decide))

set_option hygiene false in
macro "vk_hcs" : tactic => `(tactic| (
  intro i hi
  have := hcs i hi
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rw [hgpr]
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact this))

set_option hygiene false in
/-- The result fact at a cut. -/
macro "vk_t" : tactic => `(tactic| (
  try rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  vk_bv))

set_option hygiene false in
macro "vk_cb9" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40beb9#64
     iapply (vsb_vk_b9 (T := T) (sp := sp) (e := e) hcfg hrip (by vk_r) (by vk_hcs) hpm ?_) $$ HP Ho Hra K
     vk_t))

set_option hygiene false in
macro "vk_ctail" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40bf7e#64
     iapply (vsb_vk_tail (T := T) (sp := sp) (e := e) (c := c) (pc := pc) hcfg hrip ?_ ?_ hpm ?_ hc45 ?_ ?_ ?_
       hsz hlen htl ?_) $$ HP Ho Hra K
     · vk_r
     · vk_hcs
     · vk_r
     · vk_r
     · vk_r
     · vk_r
     · vk_t))

set_option hygiene false in
macro "vk_cb00" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40bf00#64
     iapply (vsb_vk_b00 (T := T) (sp := sp) (e := e) hcfg hrip (by vk_r) (by vk_hcs) hpm (by vk_r) (by vk_r) (hk1 (by bv_decide)) hkb ?_)
       $$ HP Ho Hra K
     vk_t))

macro "vk_cut1" : tactic => `(tactic| first | vk_cb9 | vk_ctail | vk_cb00)

set_option maxHeartbeats 0 in
theorem vsb_vk_b60 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf60#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkB60 ((f .GPR)[11]!.setWidth 32) c (e.fi.fc.code.getD (pc + opSize c.toNat) 0)
      (e.fi.tgts.getD (pc + opSize c.toNat) 0) (BitVec.ofNat 32 (pc + opSize c.toNat))
      (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals try vk_rets
  all_goals try vk_rets
  all_goals first | vk_cb9 | vk_cb00 | vk_ctail

set_option maxHeartbeats 0 in
theorem vsb_vk_daa {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bdaa#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64)
    (h7 : (f .GPR)[7]! = e.j) (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k)
    (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k) (hkb : k ≤ 30001)
    (hT : T = vkDaa ((f .GPR)[2]!.setWidth 32) c (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals try vk_rets
  have hc41 : c ≤ 41#8 := by
    bv_decide
  have hcn : c.toNat < 42 := by
    have := (BitVec.le_def ..).1 hc41; simp at this; omega
  ihave #Hjt := (gP_ctx.trans (vsb_vk_t1 (pm := e.pm) hcn)) $$ HP
  xstep Hc with Hjt (v := BitVec.ofNat 64 (vsbVkT1.getD c.toNat 0))
  all_goals try (rw [h0, vsb_vk_c64, vsb_vk_t1_addr (by omega)])
  · simpa using (huser 0 (by simp [qword])).canonical
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit e.hpm (n := 8) (off := 0) (by simp [qword])
  rw [vsb_vk_t1_val c hc41] at hrip
  vk_fix
  repeat' vk_step
  all_goals first | vk_rets | vk_cut1

set_option maxHeartbeats 0 in
theorem vsb_vk_e04 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be04#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h7 : (f .GPR)[7]! = e.j) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k) (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k) (hkb : k ≤ 30001)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkE04 ((f .GPR)[1]!.setWidth 32) c (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals try vk_rets
  all_goals try vk_cut1
  have hc44 : c ≤ 44#8 := by bv_decide
  have hcn : c.toNat < 45 := by
    have := (BitVec.le_def ..).1 hc44; simp at this; omega
  ihave #Hjt := (gP_ctx.trans (vsb_vk_t2 (pm := e.pm) hcn)) $$ HP
  xstep Hc with Hjt (v := BitVec.ofNat 64 (vsbVkT2.getD c.toNat 0))
  all_goals try (rw [vsb_vk_c64', vsb_vk_t2_addr (by omega)])
  · simpa using (huser 0 (by simp [qword])).canonical
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit e.hpm (n := 8) (off := 0) (by simp [qword])
  rw [vsb_vk_t2_val c hc44] at hrip
  vk_fix
  repeat' vk_step
  all_goals first | vk_rets | vk_cut1

end SafeJIT.X86.Sep
