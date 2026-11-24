import SafeJIT.X86.Jit.XG.VirtKeep

/-! `virt_keep`: the block at `0x40bf7e` (group VSBOX). -/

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
macro "vk_rets" : tactic => `(tactic| first
  | (guard_hyp hrip : f .RIP = 0x40be1f#64; vk_ret)
  | (guard_hyp hrip : f .RIP = 0x40be99#64; vk_ret)
  | (guard_hyp hrip : f .RIP = 0x40bede#64; vk_ret))

set_option maxHeartbeats 0 in
theorem vsb_vk_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs} {c : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf7e#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (he0 : (f .GPR)[0]!.setWidth 32 = c.setWidth 32) (hc45 : c.toNat < 45)
    (e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]! = e.fp) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (hsz : pc + opSize c.toNat ≤ e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (htl : e.fi.tgts.length = e.fi.fc.len)
    (hT : T = vkTail ((f .GPR)[8]!.setWidth 32) c (e.fi.fc.code.getD (pc + opSize c.toNat) 0)
      (e.fi.tgts.getD (pc + opSize c.toNat) 0) (BitVec.ofNat 32 (pc + opSize c.toNat))
      (BitVec.ofNat 32 e.fi.fc.len) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  have hsxc := vsb_vk_sxc c
  have hzz : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by intro x; bv_decide
  have hsxN := vsb_vk_sx (k := pc + opSize c.toNat) (by omega)
  have hN : BitVec.setWidth 32 (Gr0[6]! + BitVec.setWidth 64 (BitVec.ofNat 32 (opArgBytes c.toNat)) + 1#64) =
      BitVec.ofNat 32 (pc + opSize c.toNat) := by
    have : ∀ y : BitVec 32, BitVec.setWidth 32 (Gr0[6]! + BitVec.setWidth 64 y + 1#64) =
        BitVec.setWidth 32 Gr0[6]! + y + 1#32 := by intro y; bv_decide
    rw [this, e6]; unfold opSize
    apply BitVec.eq_of_toNat_eq; simp; omega
  iintro #HP Ho Hra K
  vk_ctx
  have hobv : gP e Φ ⊢ _ := gP_ctx.trans (vsb_vk_ob (pm := e.pm) (op := c.toNat) hc45)
  have hoba := vsb_vk_ob_addr (k := c.toNat) (by omega)
  generalize BitVec.ofNat 64 (0x4190a0 + 4 * c.toNat) = A at hobv hoba
  generalize opArgBytes c.toNat = ob at hobv hN
  ihave #Hob := hobv $$ HP
  have hln := vsb_vk_fn_len (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hln
  ihave #Hln := hln $$ Hfn
  have htp := vsb_vk_fn_tgtP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at htp
  ihave #Htp := htp $$ Hfn
  by_cases hNl : pc + opSize c.toNat < e.fi.fc.len
  · ihave #Hnb := vsb_vk_code_b (p := e.fp) (fi := e.fi) (i := pc + opSize c.toNat) hNl $$ Hfn
    ihave #Htb := vsb_vk_tgt_b (p := e.fp) (fi := e.fi) (i := pc + opSize c.toNat) (by rw [htl]; exact hNl) $$ Hfn
    xstep Hc
    vk_fix
    repeat' (first
      | (guard_hyp hrip : f .RIP = 0x40bf8b#64
         xstep Hc with Hob (v := BitVec.ofNat 32 ob)
         all_goals try rw [hoba]
         all_goals try exact hoba
         all_goals try (simpa using (huser 0 (by simp)).canonical)
         all_goals try exact hdat.loadW hfit
         all_goals try (simpa using hdat.readable hfit e.hpm (off := 0) (by simp))
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bf99#64
         xstep Hc with Hln (v := BitVec.ofNat 32 e.fi.fc.len)
         all_goals try rw [h2]
         all_goals try pside
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bfb1#64
         xstep Hc with Hnb (v := e.fi.fc.code.getD (pc + opSize c.toNat) 0)
         all_goals try rw [h9]
         all_goals try rw [hsxN]
         all_goals try pside
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bfc2#64
         xstep Hc with Htp (v := e.fi.tgtP)
         all_goals try rw [h2]
         all_goals try pside
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bfc6#64
         xstep Hc with Htb (v := e.fi.tgts.getD (pc + opSize c.toNat) 0)
         all_goals try rw [hsxN]
         all_goals try pside
         vk_fix)
      | vk_step)
    all_goals vk_rets
  · have hLN : BitVec.ofNat 32 (pc + opSize c.toNat) = BitVec.ofNat 32 e.fi.fc.len := by
      congr 1; omega
    xstep Hc
    vk_fix
    repeat' (first
      | (guard_hyp hrip : f .RIP = 0x40bf8b#64
         xstep Hc with Hob (v := BitVec.ofNat 32 ob)
         all_goals try rw [hoba]
         all_goals try exact hoba
         all_goals try (simpa using (huser 0 (by simp)).canonical)
         all_goals try exact hdat.loadW hfit
         all_goals try (simpa using hdat.readable hfit e.hpm (off := 0) (by simp))
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bf99#64
         xstep Hc with Hln (v := BitVec.ofNat 32 e.fi.fc.len)
         all_goals try rw [h2]
         all_goals try pside
         vk_fix)
      | (guard_hyp hrip : f .RIP = 0x40bfa2#64
         exfalso
         (try simp only [hLN] at *)
         bv_decide)
      | vk_step)
    all_goals vk_rets

end SafeJIT.X86.Sep
