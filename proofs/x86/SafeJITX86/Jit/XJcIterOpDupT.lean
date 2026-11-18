import SafeJITX86.Jit.XJcIterOpGG

/-! # `xji_case`: the tail of `DUP` (`0x40c8da`)

`j->stype[d] = j->stype[d - 1]; j->ssrc[d] = j->ssrc[d - 1];` then the loop's tail with
`eax = nguards`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoDupTCode : List Byte :=
  [0x48, 0x8b, 0x94, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x0f, 0xbf, 0xc0, 0x0f, 0xb6, 0x4c, 0x02,
   0xff, 0x88, 0x0c, 0x02, 0x48, 0x8b, 0x94, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x8b, 0x4c, 0x82, 0xfc,
   0x89, 0x0c, 0x82, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0xe9, 0x13,
   0xee, 0xff, 0xff]

theorem xjo5_dupt_code : textCode ⊢ codeAt 0x40c8da#64 xjoDupTCode := textCode_code (by decide +kernel)

theorem xjo5_set_self {α} [Inhabited α] (L : List α) (i : Nat) (h : i < L.length) : L.set i L[i]! = L := by
  rw [getElem!_pos L i h]; exact List.set_getElem_self h

theorem xjo5_sx16b (d : Nat) (h : d < 2 ^ 15) :
    BitVec.signExtend 64 (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d))) = BitVec.ofNat 64 d := by
  have h1 : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d)) = BitVec.ofNat 16 d := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h1]
  have hm : (BitVec.ofNat 16 d).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xjo5_am1 (p : Addr) (d : Nat) (h1 : 1 ≤ d) (h2 : d < 2 ^ 15) :
    p + BitVec.ofNat 64 d + 18446744073709551615#64 = p + BitVec.ofNat 64 (d - 1) := by
  have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]; generalize BitVec.ofNat 64 (d - 1) = y; bv_decide

theorem xjo5_am4 (p : Addr) (d : Nat) (h1 : 1 ≤ d) (h2 : d < 2 ^ 15) :
    p + BitVec.ofNat 64 d <<< 2#2 + 18446744073709551612#64 = p + BitVec.ofNat 64 (4 * (d - 1)) := by
  have e : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * (d - 1)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [e]; generalize BitVec.ofNat 64 (4 * (d - 1)) = y; bv_decide

theorem xjo5_sh4 (p : Addr) (d : Nat) (h2 : d < 2 ^ 15) :
    p + BitVec.ofNat 64 d <<< 2#2 = p + BitVec.ofNat 64 (4 * d) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem xjo5_getD {α} (L : List α) (i : Nat) (x : α) (h : i < L.length) : L.getD i x = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem xjo5_map_get {α β} [Inhabited β] (g : α → β) (L : List α) (i : Nat) (x : α) (h : i < L.length) :
    (L.map g)[i]! = g (L.getD i x) := by
  rw [getElem!_pos (L.map g) i (by simpa using h)]; rw [xjo5_getD _ _ _ h]; simp

variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
theorem xjo5_dupt {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c8da#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d)) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 15)
    (hk : d < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d (s.stype.getD (d - 1) 0), ssrc := s.ssrc.set d (s.ssrc.getD (d - 1) (-1)) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS K
  ihave #Hc := (rtCtx_text.trans xjo5_dupt_code) $$ HR
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [h0, xjo5_sx16b d hd2] at hgpr
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ (d - 1) ps (by simp; omega) $$ Ms
  generalize hb0 : (List.map (BitVec.ofNat 8) s.stype)[d - 1]! = b0
  xstep Hc with Bk (v := b0)
  all_goals try rw [xjo5_am1 ps d hd1 hd2]
  all_goals try mside
  all_goals try xjo5_wside
  ihave Ms := Kb $$ %b0 Bk
  rw [← hb0, xjo5_set_self _ _ (by simp; omega)]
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
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ (d - 1) pq (by simp; omega) $$ Mq
  generalize hw0 : (List.map (BitVec.ofInt 32) s.ssrc)[d - 1]! = w0
  xstep Hc with Wk (v := w0)
  all_goals try rw [xjo5_am4 pq d hd1 hd2]
  all_goals try mside
  all_goals try xjo5_wside
  ihave Mq := Kw $$ %w0 Wk
  rw [← hw0, xjo5_set_self _ _ (by simp; omega)]
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ d pq (by simp; omega) $$ Mq
  generalize (List.map (BitVec.ofInt 32) s.ssrc)[d]! = w1
  rw [← xjo5_sh4 pq d hd2]
  have hx1 : gpr32 f 1 = w0 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Wk writes (bytesOf 4 w0)
  all_goals try (rw [hx1]; xjo5_wside)
  all_goals try xjo5_wside
  ihave Mq := Kw $$ %w0 Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hks : d < s.ssrc.length := by omega
  rw [xjo5_map_get _ _ _ 0 (by omega)] at hb0
  rw [xjo5_map_get _ _ _ (-1) (by omega)] at hw0
  have hst' : (s.stype.set d (s.stype.getD (d - 1) 0)).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set d b0 := by
    rw [List.map_set, hb0]
  have hsq' : (s.ssrc.set d (s.ssrc.getD (d - 1) (-1))).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set d w0 := by
    rw [List.map_set, hw0]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ t ∈ s.stype.set d (s.stype.getD (d - 1) 0), t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · rw [h, xjo5_getD _ _ _ (by omega)]; exact hT1 _ (List.getElem_mem _)
  have hT3' : ∀ x ∈ s.ssrc.set d (s.ssrc.getD (d - 1) (-1)), -1 ≤ x ∧ x < s.ltype.length := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT3 t h
    · rw [h, xjo5_getD _ _ _ (by omega)]; exact hT3 _ (List.getElem_mem _)
  ihave HS := Hback $$ %(s.stype.set d (s.stype.getD (d - 1) 0)) %(s.ssrc.set d (s.ssrc.getD (d - 1) (-1)))
    %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml]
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
  all_goals sorry

end SafeJIT.X86.Sep
