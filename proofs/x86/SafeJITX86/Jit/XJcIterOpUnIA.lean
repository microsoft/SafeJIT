import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpSst

/-! # `xji_case` for the unary operators with int feedback (`S_INT`, `0x40d7a2`): code, and the
type-array tails `stype[k] = AT_INT/AT_BOOL; ssrc[k] = -1` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `0x40d7a2` … `0x40d892`: the int path's prefix and the `NOT` path. -/
def xjo14UiCode : List Byte :=
  [0x41, 0x8b, 0x40, 0x14, 0x44, 0x89, 0x54, 0x24, 0x10, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x44, 0x01,
   0xd8, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xed, 0xb0, 0xff,
   0xff, 0x8b, 0x54, 0x24, 0x18, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x31, 0xf6, 0xe8, 0x6d, 0xbd, 0xff,
   0xff, 0x5f, 0x41, 0x58, 0x41, 0x80, 0xff, 0x1d, 0x0f, 0x84, 0x8a, 0x05, 0x00, 0x00, 0x44, 0x8b,
   0x54, 0x24, 0x10, 0x0f, 0x87, 0x35, 0x05, 0x00, 0x00, 0x41, 0x80, 0xff, 0x1b, 0x0f, 0x84, 0x0e,
   0x04, 0x00, 0x00, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0xb9, 0x85, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x9e, 0xb0, 0xff, 0xff,
   0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x04, 0x00, 0x00, 0x00, 0xe8, 0x3f, 0xba, 0xff, 0xff, 0x48,
   0x8b, 0x44, 0x24, 0x70, 0x8b, 0x4c, 0x24, 0x18, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00,
   0x45, 0x31, 0xc0, 0xba, 0x01, 0x00, 0x00, 0x00, 0x03, 0x48, 0x14, 0x89, 0xc8, 0xb9, 0x89, 0x00,
   0x00, 0x00, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00,
   0xe8, 0x59, 0xb0, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x28,
   0x03, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xc7, 0x04, 0xa8, 0xff, 0xff, 0xff, 0xff,
   0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0xe9, 0x8e, 0xde, 0xff, 0xff]

/-- `0x40dc13` … `0x40ddaf`: `NEG`, `BNOT`, `INC`/`DEC`, the guards and the shared tail. -/
def xjo14UiTCode : List Byte :=
  [0x6a, 0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x45, 0x31, 0xc9, 0x6a, 0x00, 0x45, 0x31,
   0xc0, 0x31, 0xd2, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x90, 0xac, 0xff, 0xff, 0x4c, 0x63, 0xbc,
   0x24, 0xa8, 0x01, 0x00, 0x00, 0x59, 0x5e, 0x41, 0x83, 0xff, 0x40, 0x0f, 0x84, 0x5e, 0x01, 0x00,
   0x00, 0x41, 0x8d, 0x47, 0x01, 0xbe, 0x04, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0x89,
   0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0xe8, 0xf2, 0xa8, 0xff, 0xff, 0x83, 0x84, 0x24, 0x9c, 0x01,
   0x00, 0x00, 0x01, 0x42, 0x89, 0x84, 0xbc, 0x98, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x31, 0xd2, 0x45,
   0x31, 0xc9, 0x41, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x6a, 0x00, 0xb9, 0xf7, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x32, 0xac, 0xff, 0xff, 0x4c, 0x63, 0xbc, 0x24, 0xa8,
   0x01, 0x00, 0x00, 0x58, 0x5a, 0x41, 0x83, 0xff, 0x40, 0x0f, 0x84, 0xcb, 0x00, 0x00, 0x00, 0x41,
   0x8d, 0x47, 0x01, 0x31, 0xf6, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00,
   0x00, 0xe8, 0x97, 0xa8, 0xff, 0xff, 0x42, 0x89, 0x84, 0xbc, 0x98, 0x00, 0x00, 0x00, 0x83, 0x84,
   0x24, 0x9c, 0x01, 0x00, 0x00, 0x01, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0xe8, 0x2d, 0xc5, 0xff, 0xff,
   0x48, 0x8b, 0x44, 0x24, 0x60, 0x8b, 0x4c, 0x24, 0x08, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0x45, 0x31, 0xc0, 0xba, 0x01, 0x00, 0x00, 0x00, 0x03, 0x48, 0x14, 0x89, 0xc8, 0xb9, 0x89,
   0x00, 0x00, 0x00, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xba,
   0xab, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x28, 0x01, 0x48,
   0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xc7, 0x04, 0xa8, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84,
   0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x5b, 0x5d, 0xe9, 0xf0, 0xd9, 0xff, 0xff, 0x41, 0x83, 0xef,
   0x1f, 0x41, 0x80, 0xff, 0x01, 0x77, 0x8f, 0x31, 0xf6, 0x41, 0x83, 0xfa, 0x1f, 0x41, 0xb8, 0x01,
   0x00, 0x00, 0x00, 0x40, 0x0f, 0x95, 0xc6, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0x31, 0xc9, 0x31, 0xd2,
   0x8d, 0x34, 0xb6, 0xe8, 0xf5, 0xaf, 0xff, 0xff, 0x4c, 0x63, 0xbc, 0x24, 0x98, 0x01, 0x00, 0x00,
   0x41, 0x83, 0xff, 0x40, 0x0f, 0x85, 0x35, 0xff, 0xff, 0xff, 0xc6, 0x84, 0x24, 0xb8, 0x01, 0x00,
   0x00, 0x01, 0xe9, 0x4f, 0xff, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x02, 0x00,
   0x00, 0x00, 0xb9, 0xf7, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x8d, 0x7c,
   0x24, 0x70, 0xe8, 0x26, 0xab, 0xff, 0xff, 0x41, 0x5f, 0x58, 0xe9, 0x27, 0xff, 0xff, 0xff, 0xc6,
   0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x01, 0xe9, 0xbf, 0xfe, 0xff, 0xff]

theorem xjo14_ui_code : textCode ⊢ codeAt 0x40d7a2#64 xjo14UiCode := textCode_code (by decide +kernel)
theorem xjo14_uit_code : textCode ⊢ codeAt 0x40dc13#64 xjo14UiTCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

/-- Opening the type arrays for `stype[k] = t; ssrc[k] = -1`. -/
theorem xjo14_ty_open {j pmp : Addr} {s : Jit.JS} {k : Nat} (t : Nat) (hk : k < s.stype.length) (ht : t < 256) :
    xjSt j pmp s ⊢ ∃ ps pq : Addr, bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) ∗
      (∃ w : BitVec (8 * 1), bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 w)) ∗
      (∃ w : BitVec 32, bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 w)) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗ bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1))) -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 0xffffffff#32) -∗
        xjSt j pmp { s with stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) }) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (j + 320#64) ps, ptsN_eq_bytes 8 (j + 328#64) pq]
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  have hks : k < s.ssrc.length := by omega
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  iexists ps, pq
  iframe Pps; iframe Ppq
  isplitl [Bk]
  · iexists _; iexact Bk
  isplitl [Wk]
  · iexists _; iexact Wk
  iintro Pps Ppq Bk Wk
  ihave Ms := Kb $$ %(BitVec.ofNat 8 t : BitVec (8 * 1)) Bk
  ihave Mq := Kw $$ %(0xffffffff#32) Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hst' : (s.stype.set k t).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t) := by
    rw [List.map_set]
  have hsq' : (s.ssrc.set k (-1)).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set k 0xffffffff#32 := by
    rw [List.map_set, show BitVec.ofInt 32 (-1) = 0xffffffff#32 by decide]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ x ∈ s.stype.set k t, x < 256 := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact hT1 x h
    · omega
  have hT3' : ∀ x ∈ s.ssrc.set k (-1), -1 ≤ x ∧ x < s.ltype.length := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact hT3 x h
    · omega
  iapply Hback $$ %(s.stype.set k t) %(s.ssrc.set k (-1)) %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml]
  iexists ps, pq, pl
  isplitr
  · ipureintro
    exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
  iframe Pps; iframe Ppq; iframe Ppl
  simp only [List.length_set, List.length_map]
  rw [hst', hsq']
  iframe
  isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
  ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by rw [hI]; simp⟩

set_option maxHeartbeats 8000000 in
/-- `0x40d867`: `stype[k] = AT_BOOL; ssrc[k] = -1; eax = nguards; rsp += 32` → loop tail. -/
theorem xjo14_ui_stB {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d867#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 d) (hk : d < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d 3, ssrc := s.ssrc.set d (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS K
  ihave #Hc := (rtCtx_text.trans xjo14_ui_code) $$ HR
  ihave ⟨%ps, %pq, Pps, Ppq, ⟨%w0, Bk⟩, ⟨%w1, Wk⟩, Hback⟩ := xjo14_ty_open (k := d) 3 hk (by decide) $$ HS
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  have hb : ps + BitVec.ofNat 64 d = (f .GPR)[0]! + (f .GPR)[5]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have hG0e := hgpr
  generalize hG0' : f .GPR = G0' at *
  rw [hb]
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 3 : BitVec (8 * 1)))
  all_goals try xjo5_wside
  all_goals try mside
  all_goals try pside
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h4])
  all_goals try (rw [show S - 32#64 + 456#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hsh : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * d) = (f .GPR)[0]! + (f .GPR)[5]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h5, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Wk writes (bytesOf 4 w2)
  all_goals try (subst hw2; xjo5_wside)
  subst hw2
  ihave HS := Hback $$ Pps Ppq Bk Wk
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, hG0e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 440#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  xstep Hc
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K
  · ipureintro
    refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1e, hG0e, h4]
      bv_omega
    · simp only [gpr32]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    · intro i h0' h4'
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e,
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG0e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0')]
  · iexact HS


set_option maxHeartbeats 8000000 in
/-- `0x40dd06`: `stype[k] = AT_INT; ssrc[k] = -1; eax = nguards; pop r11; pop rbp` → loop tail. -/
theorem xjo14_ui_stI {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d : Nat}
    {wb wc : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dd06#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 d) (hk : d < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 5 → i ≠ 11 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d 1, ssrc := s.ssrc.set d (-1) } -∗
        bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hb Hcc K
  ihave #Hc := (rtCtx_text.trans xjo14_uit_code) $$ HR
  ihave ⟨%ps, %pq, Pps, Ppq, ⟨%w0, Bk⟩, ⟨%w1, Wk⟩, Hback⟩ := xjo14_ty_open (k := d) 1 hk (by decide) $$ HS
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 16#64 + 432#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  have hb : ps + BitVec.ofNat 64 d = (f .GPR)[0]! + (f .GPR)[5]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have hG0e := hgpr
  generalize hG0' : f .GPR = G0' at *
  rw [hb]
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 1 : BitVec (8 * 1)))
  all_goals try xjo5_wside
  all_goals try mside
  all_goals try pside
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h4])
  all_goals try (rw [show S - 16#64 + 440#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hsh : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * d) = (f .GPR)[0]! + (f .GPR)[5]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h5, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Wk writes (bytesOf 4 w2)
  all_goals try (subst hw2; xjo5_wside)
  subst hw2
  ihave HS := Hback $$ Pps Ppq Bk Wk
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, hG0e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 424#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  have hs4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG1e, hG0e, h4]
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb (v := wb)
  all_goals try (rw [hs4])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hs4, show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ HS Hb Hcc
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs4]
    bv_omega
  · simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    apply BitVec.eq_of_toNat_eq; simp
  · intro i h0' h4' h5' h11'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h11'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG0e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0')]

end SafeJIT.X86.Sep
