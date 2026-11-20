/-
`guard_int`: prologue with the `stype[k] == AT_INT` test (`0x40ca50`–`0x40ca73`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGuardIntBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option hygiene false in
macro "xgipv" : tactic => `(tactic| (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 8000000 in
theorem xgi_pro {Gr : Vector (BitVec 64) 16} {f : Regs} {S j pmp : Addr} {k r : Nat} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ca50#64) (hG : f .GPR = Gr) (h4 : Gr[4]! = S) (h7 : Gr[7]! = j)
    (h6 : Gr[6]!.setWidth 32 = BitVec.ofNat 32 r) (h2 : Gr[2]!.setWidth 32 = BitVec.ofNat 32 k)
    (hr : r < 16) (hk : k < s.stype.length) :
    ⊢ codeAt 0x40ca50#64 xgiCode -∗ slots (S - 48) 6 -∗ xjSt j pmp s -∗
      (∀ f', ⌜f' .RIP = (if s.stype.getD k 0 = 1 then 0x40ca75#64 else 0x40caa8#64) ∧
          xgiR (S - 16) j k r f' ∧ (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r⌝ -∗
        bytesAt (S - 48) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (S - 40) rwPerm (bytesOf 8 Gr[5]!) -∗
        bytesAt (S - 32) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (S - 24) rwPerm (bytesOf 8 Gr[13]!) -∗
        bytesAt (S - 16) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesAt (S - 8) rwPerm (bytesOf 8 Gr[15]!) -∗
        xjSt j pmp s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG2 : f .GPR = G1 at *
  subst hG
  iintro #Hc Hs HS K
  ihave ⟨⟨%w0, P0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, P1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, P2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, P3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, P4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show S - 48 + 8 = S - 40 by bv_omega, show S - 40 + 8 = S - 32 by bv_omega,
    show S - 32 + 8 = S - 24 by bv_omega, show S - 24 + 8 = S - 16 by bv_omega, show S - 16 + 8 = S - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (S - 48) w0, ptsN_eq_bytes 8 (S - 40) w1, ptsN_eq_bytes 8 (S - 32) w2,
    ptsN_eq_bytes 8 (S - 24) w3, ptsN_eq_bytes 8 (S - 16) w4, ptsN_eq_bytes 8 (S - 8) w5]
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  -- push r15
  xstep Hc with P5 writes (bytesOf 8 G1[15]!)
  all_goals try (rw [h4])
  all_goals try mside
  -- push r14
  xstep Hc with P4 writes (bytesOf 8 G1[14]!)
  all_goals try (rw [h4, show S - 8 - 8 = S - 16 by bv_omega])
  all_goals try mside
  -- push r13
  xstep Hc with P3 writes (bytesOf 8 G1[13]!)
  all_goals try (rw [h4, show S - 8 - 8 - 8 = S - 24 by bv_omega])
  all_goals try mside
  -- movslq edx, r13
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    simp only [gpr32]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h2]
  xstep Hc
  rw [hx2, cs_sext_ofNat (by omega)] at hgpr
  -- push r12
  xstep Hc with P2 writes (bytesOf 8 G1[12]!)
  all_goals try (rw [h4, show S - 8 - 8 - 8 - 8 = S - 32 by bv_omega])
  all_goals try mside
  -- mov esi, r12d
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 r := by
    simp only [gpr32]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h6]
  xstep Hc
  rw [hx6] at hgpr
  -- push rbp
  xstep Hc with P1 writes (bytesOf 8 G1[5]!)
  all_goals try (rw [h4, show S - 8 - 8 - 8 - 8 - 8 = S - 40 by bv_omega])
  all_goals try mside
  -- push rbx
  xstep Hc with P0 writes (bytesOf 8 G1[3]!)
  all_goals try (rw [h4, show S - 8 - 8 - 8 - 8 - 8 - 8 = S - 48 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  have r7 : (f .GPR)[7]! = j := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7]
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h7])
  all_goals try mside
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk (v := ((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  all_goals try pside
  have hb : (s.stype.map (BitVec.ofNat 8))[k]! = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hT : s.stype.getD k 0 < 256 := by
    apply hT1; simp [List.getD_eq_getElem?_getD, hk]
  have hq : (BitVec.ofNat 8 (s.stype.getD k 0) - 1#8 == 0) = decide (s.stype.getD k 0 = 1) := by
    by_cases h : s.stype.getD k 0 = 1
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (s.stype.getD k 0) = 1#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hb, hq] at hzf
  xstep Hc
  have hr' : f .RIP = (if s.stype.getD k 0 = 1 then 0x40ca75#64 else 0x40caa8#64) := by
    rw [hrip]; by_cases h : s.stype.getD k 0 = 1 <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> decide
  have hF : f .RIP = (if s.stype.getD k 0 = 1 then 0x40ca75#64 else 0x40caa8#64) ∧
      xgiR (S - 16) j k r f ∧ (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r := by
    refine ⟨hr', ⟨hcfg, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · xgipv; bv_omega
    · xgipv; exact h7
    · xgipv
    · xgipv; apply BitVec.eq_of_toNat_eq; simp; omega
    · xgipv; exact h7
    · xgipv; exact h6
  ihave Ms := Kb $$ %((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)) Bk
  ihave Pps := ptsN_of_bytes $$ Pps
  have hqs : (s.stype.map (BitVec.ofNat 8)).set k (s.stype.map (BitVec.ofNat 8))[k]! = s.stype.map (BitVec.ofNat 8) := by
    rw [getElem!_pos _ k (by simp; omega)]; exact List.set_getElem_self _
  rw [hqs]
  iapply K $$ %f %hF P0 P1 P2 P3 P4 P5
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩
  iframe Pps; iframe Ppq; iframe Ppl; iframe Mq; iframe Ml
  iframe
  ipureintro; exact hms

end SafeJIT.X86.Sep
