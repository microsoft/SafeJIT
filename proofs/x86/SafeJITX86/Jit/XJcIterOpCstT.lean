import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpSst

/-! # `xji_case` for `CONST`: the tail after `emit` (`0x40fe9b`)

`j->stype[d] = t; j->ssrc[d] = -1;` (the type `t` in `r15b`), the two stack arguments popped,
then the loop's tail with `eax = nguards`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoCstTCode : List Byte :=
  [0x8b, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x94, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xbf, 0xc0,
   0x44, 0x88, 0x3c, 0x02, 0x48, 0x8b, 0x94, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xc7, 0x04, 0x82, 0xff,
   0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x59, 0x41, 0x5a, 0xe9, 0x52,
   0xed, 0xff, 0xff]

theorem xjo5_cstt_code : textCode ⊢ codeAt 0x40fe9b#64 xjoCstTCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

theorem xjo5_sx16w (d : Nat) (h : d < 2 ^ 15) :
    BitVec.signExtend 64 (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d))) = BitVec.ofNat 64 d := by
  have h1 : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d)) = BitVec.ofNat 16 d := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h1]
  have hm : (BitVec.ofNat 16 d).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 8000000 in
theorem xjo5_cstt {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d t : Nat}
    {w1 w2 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fe9b#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h15 : (f .GPR)[15]!.setWidth 8 = BitVec.ofNat 8 t) (ht : t < 256)
    (hd : d < 2 ^ 15) (hk : d < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)) -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 w1) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 w2) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ec20#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 9 → i ≠ 10 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) } -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)) -∗
        bytesAt (S - 16#64) rwPerm (bytesOf 8 w1) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 w2) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hd Hw1 Hw2 K
  ihave #Hc := (rtCtx_text.trans xjo5_cstt_code) $$ HR
  xstep Hc with Hd (v := BitVec.ofNat 32 d)
  all_goals try (rw [h4, show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  have eA := hgpr
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 432#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  xstep Hc
  have h0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo5_sx16w d hd
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ d ps (by simp; omega) $$ Ms
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 t : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, h15, xjo5_sx16w d hd])
  all_goals try mside
  all_goals try pside
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 440#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hks : d < s.ssrc.length := by omega
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ d pq (by simp; omega) $$ Mq
  have hsh : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * d) = (f .GPR)[2]! + (f .GPR)[0]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, hsh, xjo5_sx16w d hd]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w1', hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  generalize (List.map (BitVec.ofInt 32) s.ssrc)[d]! = w0
  xstep Hc with Wk writes (bytesOf 4 w1')
  all_goals try (subst hw1; xjo5_wside)
  subst hw1
  ihave Ms := Kb $$ %(BitVec.ofNat 8 t) Bk
  ihave Mq := Kw $$ %(0xffffffff#32) Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hst' : (s.stype.set d t).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set d (BitVec.ofNat 8 t) := by
    rw [List.map_set]
  have hsq' : (s.ssrc.set d (-1)).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set d 0xffffffff#32 := by
    rw [List.map_set, show BitVec.ofInt 32 (-1) = 0xffffffff#32 by decide]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ x ∈ s.stype.set d t, x < 256 := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact hT1 x h
    · omega
  have hT3' : ∀ x ∈ s.ssrc.set d (-1), -1 ≤ x ∧ x < s.ltype.length := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact hT3 x h
    · omega
  ihave HS := Hback $$ %(s.stype.set d t) %(s.ssrc.set d (-1)) %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst', hsq']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
    ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by rw [hI]; simp⟩
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 424#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  have q4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG1e, h4]
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hw1 (v := w1)
  all_goals try (rw [q4])
  all_goals try pside
  have q4' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]; bv_omega
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with Hw2 (v := w2)
  all_goals try (rw [q4'])
  all_goals try pside
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ HS Hd Hw1 Hw2
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4']
    bv_omega
  · simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e2, e1]
    apply BitVec.eq_of_toNat_eq; simp
  · intro i h0' h2' h4' h9' h10'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h10'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'), e2,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h9'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'), e1,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e]
    simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2')]

end SafeJIT.X86.Sep
