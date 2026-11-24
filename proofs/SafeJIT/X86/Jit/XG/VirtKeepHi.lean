import SafeJIT.X86.Jit.XG.VirtKeepMid

/-! `virt_keep`: the blocks at `0x40be60`, `0x40bf30` and `0x40be20` (group VSBOX). -/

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
macro "vk_cb60" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40bf60#64
     iapply (vsb_vk_b60 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) hcfg hrip ?_ ?_ hpm ?_ hc45 ?_ ?_ ?_
       hsz hlen htl ?_) $$ HP Ho Hra K
     · vk_r
     · vk_hcs
     · vk_r
     · vk_r
     · vk_r
     · vk_r
     · vk_t))

set_option hygiene false in
macro "vk_cdaa" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40bdaa#64
     iapply (vsb_vk_daa (T := T) (sp := sp) (e := e) (c := c) (k := k) hcfg hrip ?_ ?_ hpm ?_ ?_ ?_ hk1 hkb ?_)
       $$ HP Ho Hra K
     · vk_r
     · vk_hcs
     · vk_r
     · vk_r
     · vk_r
     · vk_t))

set_option hygiene false in
macro "vk_ce04" : tactic => `(tactic| (
     guard_hyp hrip : f .RIP = 0x40be04#64
     iapply (vsb_vk_e04 (T := T) (sp := sp) (e := e) (c := c) (pc := pc) (k := k) hcfg hrip ?_ ?_ hpm ?_ hc45
       ?_ ?_ ?_ ?_ ?_ hk1 hkb hsz hlen htl ?_) $$ HP Ho Hra K
     · vk_r
     · vk_hcs
     · vk_r
     · vk_r
     · vk_r
     · vk_r
     · vk_r
     · vk_r
     · vk_t))

macro "vk_cut2" : tactic => `(tactic| first | vk_cb9 | vk_ctail | vk_cb00 | vk_cb60 | vk_cdaa | vk_ce04)

set_option maxHeartbeats 0 in
theorem vsb_vk_be60 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be60#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h7 : (f .GPR)[7]! = e.j) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k) (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k) (hkb : k ≤ 30001)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkBe60 c (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals first | vk_rets | vk_cut2

set_option maxHeartbeats 0 in
theorem vsb_vk_bf30 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf30#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h7 : (f .GPR)[7]! = e.j) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k) (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k) (hkb : k ≤ 30001)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkBf30 c
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals first | vk_rets | vk_cut2

set_option maxHeartbeats 0 in
theorem vsb_vk_be20 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be20#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = c.setWidth 64) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h7 : (f .GPR)[7]! = e.j) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k) (hk1 : c = 34#8 ∨ c = 35#8 → 1 ≤ k) (hkb : k ≤ 30001)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkBe20 ((f .GPR)[8]!.setWidth 32) c (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
      (e.fi.fc.code.getD (pc + opSize c.toNat) 0) (e.fi.tgts.getD (pc + opSize c.toNat) 0)
      (BitVec.ofNat 32 (pc + opSize c.toNat)) (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals first | vk_rets | vk_cut2

end SafeJIT.X86.Sep
