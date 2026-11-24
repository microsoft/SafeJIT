/-
`parse_prec_inner` (`0x402e50`): the inline `patch_jump` at the end of `&&`/`||` and `?:`
(`0x403343`/`0x4034a1` → `0x40334c` → back to the loop at `0x403295`).
-/
import SafeJIT.X86.Sep.CompPKC
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.Sep.Model.CompStmtE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

set_option hygiene false in
/-- `pside` of `LeafPtsN` (that name is ambiguous here). -/
macro "pkside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40334c`: write the jump operand at `a'` (RAX) and set `pt`, then back to the loop. -/
theorem pk_ptail2 {e : Em} {a' : Nat} (ha' : a' + 1 < e.len) (hok : ExprOk e0 (e.patch a') opn 1)
    (hbar : e.barrier = e.len)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40334c#64) (h5 : (f .GPR)[5]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h1 : (f .GPR)[1]! = s)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a')
    (h2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 e.len)) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, -⟩ := HP
  generalize hG : f .GPR = Gr at *
  subst h1
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at ha' h2
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB a' (by omega) hinv.1 $$ Bc
  rw [ptsN_eq_bytes 8 (Gr[1]! + 16#64) pc]
  xstep Hc with Hpc (v := pc)
  all_goals try mside
  have e1 := hgpr
  have hal : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 e.code.length := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [ptsN_eq_bytes 1 (pc + BitVec.ofNat 64 a') w]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 e.code.length))
  all_goals try (rw [h0])
  all_goals try (rw [h2, hal]; pkside)
  all_goals try pkside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (a' + 1) (by simp; omega) (by simp; omega) $$ Bc
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) Gr[1]!]
  xstep Hc with Hfs (v := Gr[1]!)
  all_goals try (rw [h5])
  all_goals try mside
  have e2 := hgpr
  xstep Hc with Hpc (v := pc)
  all_goals try mside
  have hal2 : BitVec.extractLsb' 8 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 (e.code.length / 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega
  rw [show pc + BitVec.ofNat 64 (a' + 1) = pc + BitVec.ofNat 64 a' + 1#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  rw [ptsN_eq_bytes 1 (pc + BitVec.ofNat 64 a' + 1#64) w2]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 (e.code.length / 256)))
  all_goals try (rw [h0])
  all_goals try (rw [h2, hal2]; pkside)
  all_goals try pkside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := KB $$ Hb
  xstep Hc with Hfs (v := Gr[1]!)
  all_goals try (rw [h5])
  all_goals try mside
  obtain ⟨one, hone⟩ : ∃ v : BitVec 8, v = 1#8 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 1 (Gr[1]! + 56#64) _]
  xstep Hc with H3 writes (bytesOf 1 one)
  all_goals try (subst hone; pkside)
  all_goals try pkside
  ihave H3 := ptsN_of_bytes $$ H3
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hpc := ptsN_of_bytes $$ Hpc
  have c5 : (f .GPR)[5]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1]; exact h5
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1]; exact h4
  clear hgpr e1 e2
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  subst hone
  iapply (pk_back hok (a := 0x403295#64) (by simp [pkBack]) hcfg hrip (by ppk c5) (by ppk c4))
    $$ HP HF Lo HW HGl HV [HT Hfs Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6 Hcs Hlc] HN
  unfold pStX emAt bufAt lvCs
  dsimp only [Em.patch, Em.len]
  unfold Em.len at hbar
  rw [hbar] at hb ⊢
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
  isplitl [HT]; · iexact HT
  isplitl [Hfs]; · iexact Hfs
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cap
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    try simp only [if_true]
    iframe
  isplitl [Hcs]; · iexact Hcs
  iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x403343`/`0x4034a1`: `label` (the barrier), then the patch at `a'` (RAX). -/
theorem pk_ptail {e : Em} {a' : Nat} (ha' : a' + 1 < e.len) (hok : ExprOk e0 (e.patch a') opn 1)
    {a : Addr} (ha : a = 0x403343#64 ∨ a = 0x4034a1#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a) (h5 : (f .GPR)[5]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h1 : (f .GPR)[1]! = s)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a') :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, -⟩ := HP
  generalize hG : f .GPR = Gr at *
  subst h1
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%hl, Hlen, ⟨%b, H6⟩, K⟩ := emAt_label $$ HE
  rw [ptsN_eq_bytes 4 (Gr[1]! + 24#64) _, ptsN_eq_bytes 4 (Gr[1]! + 24688#64) b]
  rcases ha with rfl | rfl
  all_goals
    xstep Hc with Hlen (v := BitVec.ofNat 32 e.len)
    all_goals try pside4
    have e1 := hgpr
    have hax : gpr32 f 2 = BitVec.ofNat 32 e.len := by simp [gpr32, hgpr]
    xstep Hc with H6 writes (bytesOf 4 (BitVec.ofNat 32 e.len))
    all_goals try (rw [hax]; pside4)
    all_goals try pside4
    ihave H6 := ptsN_of_bytes $$ H6
    ihave HE := K $$ Hlen H6
    have c5 : (f .GPR)[5]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1]; exact h5
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1]; exact h4
    have c1 : (f .GPR)[1]! = Gr[1]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1]
    have c0 : (f .GPR)[0]! = BitVec.ofNat 64 a' := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1]; exact h0
    have c2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 e.label.len) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
      rfl
    clear hgpr e1 hax
    ihave HPs : pStX G0[7]! src bs Gr[1]! e.label ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX lvCs; dsimp only [Em.label]; iframe
    have M := fun (f' : Regs) => pk_ptail2 (f := f') (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
      (fn := fn) (src := src) (bs := bs) (s := Gr[1]!) (e0 := e0) (opn := opn) (ls := ls) (n := n)
      (G0 := G0) (e := e.label) (a' := a') ha' hok rfl
    first
    | (iapply (M _ hcfg hrip c5 c4 c1 c0 c2) $$ HP HF Lo HW HGl HV HPs HN)
    | (xstep Hc
       iapply (M _ hcfg hrip (by ppk c5) (by ppk c4) (by ppk c1) (by ppk c0) (by ppk c2))
         $$ HP HF Lo HW HGl HV HPs HN)

end

end SafeJIT.X86.Sep
