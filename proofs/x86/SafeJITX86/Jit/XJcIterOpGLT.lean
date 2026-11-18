import SafeJITX86.Jit.XJcIterOpDupT

/-! # `xji_case`: the tail of `GET_LOCAL` (`0x40c770`)

`j->stype[d] = j->ltype[l]; j->ssrc[d] = l;` then the loop's tail with `eax = nguards`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoGLTCode : List Byte :=
  [0x48, 0x8b, 0x94, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xbf, 0xc0, 0x42, 0x0f, 0xb6, 0x0c,
   0x3a, 0x48, 0x8b, 0x94, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x88, 0x0c, 0x02, 0x48, 0x8b, 0x94, 0x24,
   0xc8, 0x01, 0x00, 0x00, 0x44, 0x89, 0x14, 0x82, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48,
   0x83, 0xc4, 0x20, 0xe9, 0x78, 0xef, 0xff, 0xff]

theorem xjo5_glt_code : textCode ⊢ codeAt 0x40c770#64 xjoGLTCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
theorem xjo5_glt {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d l : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c770#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d)) (h10 : gpr32 f 10 = BitVec.ofNat 32 l)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 l) (hd2 : d < 2 ^ 15) (hl2 : l < 2 ^ 16)
    (hk : d < s.stype.length) (hl : l < s.ltype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d (s.ltype.getD l 0), ssrc := s.ssrc.set d (l : Int) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS K
  ihave #Hc := (rtCtx_text.trans xjo5_glt_code) $$ HR
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  icases Ml with ⟨%hml, Ml1, Ml2, Ml⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (rw [h4, show S - 32#64 + 464#64 = S + 0x60#64 + 336#64 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [h0, xjo5_sx16b d hd2] at hgpr
  ihave ⟨Bl, Kl⟩ := xgi_byte_at _ l pl (by simp; omega) $$ Ml
  generalize hbl : (List.map (BitVec.ofNat 8) s.ltype)[l]! = b0
  xstep Hc with Bl (v := b0)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h15])
  all_goals try mside
  all_goals try xjo5_wside
  ihave Ml := Kl $$ %b0 Bl
  rw [← hbl, xjo5_set_self _ _ (by simp; omega)]
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ d ps (by simp; omega) $$ Ms
  generalize (List.map (BitVec.ofNat 8) s.stype)[d]! = b1
  xstep Hc with Bk writes (bytesOf 1 b0)
  all_goals try mside
  all_goals try xjo5_wside
  ihave Ms := Kb $$ %b0 Bk
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 456#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ d pq (by simp; omega) $$ Mq
  generalize (List.map (BitVec.ofInt 32) s.ssrc)[d]! = w1
  rw [← xjo5_sh4 pq d hd2]
  obtain ⟨w0, hw0⟩ : ∃ w : BitVec 32, w = BitVec.ofInt 32 (l : Int) := ⟨_, rfl⟩
  have hx1 : gpr32 f 10 = w0 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hw0]; simp only [gpr32] at h10; rw [hG] at h10; rw [h10]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Wk writes (bytesOf 4 w0)
  all_goals try (rw [hx1]; xjo5_wside)
  all_goals try xjo5_wside
  ihave Mq := Kw $$ %w0 Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  ihave Ppl := ptsN_of_bytes $$ Ppl
  have hks : d < s.ssrc.length := by omega
  rw [xjo5_map_get _ _ _ 0 (by omega)] at hbl
  have hst' : (s.stype.set d (s.ltype.getD l 0)).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set d b0 := by
    rw [List.map_set, hbl]
  have hsq' : (s.ssrc.set d (l : Int)).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set d w0 := by
    rw [List.map_set, hw0]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ t ∈ s.stype.set d (s.ltype.getD l 0), t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · rw [h, xjo5_getD _ _ _ (by omega)]; exact hT2 _ (List.getElem_mem _)
  have hT3' : ∀ x ∈ s.ssrc.set d (l : Int), -1 ≤ x ∧ x < s.ltype.length := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT3 t h
    · rw [h]; omega
  ihave HS := Hback $$ %(s.stype.set d (s.ltype.getD l 0)) %(s.ssrc.set d (l : Int))
    %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml1 Ml2 Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst', hsq']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
    isplitr; · ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by rw [hI]; simp⟩
    ipureintro; exact ⟨hml.1, hml.2.1, hml.2.2.1, trivial⟩
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 440#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  xstep Hc
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K
  · ipureintro
    refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1e, h4]
      bv_omega
    · simp only [gpr32]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    · intro i h0' h1' h2' h4'
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1'),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2')]
  · iexact HS

end SafeJIT.X86.Sep
