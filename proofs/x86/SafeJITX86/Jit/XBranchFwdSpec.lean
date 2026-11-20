/-
`branch_fwd` (`0x40ba50`, `src/x86_64/jit.c`): the main proof of `branch_fwd_spec`.
-/
import SafeJITX86.Jit.XBranchFwdMain

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xbf_arith (sp : BitVec 64) :
    (sp - 8 - 8 = sp - 16) ∧
    (sp - 8 - 8 - 8 = sp - 24) ∧
    (sp - 24 + 8#64 = sp - 16) ∧
    (sp - 24 + 8#64 + 8#64 = sp - 8) ∧
    (sp - 24 + 8#64 + 8#64 + 8#64 = sp) ∧
    (sp - 16 + 8#64 = sp - 8) ∧
    (sp - 8 + 8#64 = sp) ∧
    (sp - 24 - 152 = sp - 192 + BitVec.ofNat 64 (8 * 2)) ∧
    (sp - 24 = sp - 192 + BitVec.ofNat 64 (8 * 21)) ∧
    (sp - 16 = sp - 192 + BitVec.ofNat 64 (8 * 22)) ∧
    (sp - 8 = sp - 192 + BitVec.ofNat 64 (8 * 23)) ∧
    (sp - 24 + 8#64 + 8 = sp - 8) ∧
    (sp - 24 + 8#64 + 8 + 8 = sp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem xbf_e8 (sp a b : BitVec 64) (ha : a = 8) (hb : b = 8) : sp - 24 + a + b = sp - 8 := by
  subst ha hb; bv_omega

theorem xbf_e16 (sp a : BitVec 64) (ha : a = 16) : sp - 24 + a = sp - 8 := by
  subst ha; bv_omega

theorem xbf_e0 (sp a b c : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) : sp - 24 + a + b + c = sp := by
  subst ha hb hc; bv_omega

theorem xbf_e24 (sp a : BitVec 64) (ha : a = 24) : sp - 24 + a = sp := by
  subst ha; bv_omega

theorem xbf_r32 (sp a b c d : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) (hd : d = 8) :
    sp - 24 + a + b + c + d = sp + 8 := by
  subst ha hb hc hd; bv_omega

theorem xbf_r16 (sp a b : BitVec 64) (ha : a = 24) (hb : b = 8) : sp - 24 + a + b = sp + 8 := by
  subst ha hb; bv_omega

theorem xbf_cc (c : Nat) (hc : c < 16) :
    ((BitVec.ofNat 64 c ||| 0x80#64).setWidth 8) = BitVec.ofNat 8 (0x80 ||| c) := by
  have : ∀ c : Fin 16, ((BitVec.ofNat 64 c.val ||| 0x80#64).setWidth 8) = BitVec.ofNat 8 (0x80 ||| c.val) := by
    decide
  exact this ⟨c, hc⟩

theorem xbf_ret (L : Nat) (hL : 4 ≤ L) (hl : L < 2 ^ 29) (x : BitVec 64) (hx : x.setWidth 32 = BitVec.ofNat 32 L) :
    (x.setWidth 32 - 4#32) = BitVec.ofNat 32 (L - 4) := by
  rw [hx]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

set_option maxHeartbeats 8000000 in
/-- From `0x40ba9c` (`mov ebp, 4`) to `ret`: the zero `rel32` and the epilogue. -/
theorem xbf_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j : Addr} {bs : List Byte}
    {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ba9c#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = j)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) (hpr' : pm'.r = true)
    (hl : bs.length + 4 < 2 ^ 29) :
    ⊢ codeAt 0x40ba50#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 24 - 152) 19 -∗ slots (sp - 192) 2 -∗
      slots (sp - 24) 1 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      xjOs os -∗ xjBuf j bs -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 ((bs ++ List.replicate 4 0#8).length - 4)⌝ ∗
        slots (sp - 192) 24 ∗ xjOs os ∗ xjBuf j (bs ++ List.replicate 4 0#8))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨xe1, xe2, xe3, xe4, xe5, xe6, xe7, xc1, xc2, xc3, xc4, xe8, xe9⟩ := xbf_arith sp
  iintro #Hc #HR #HΦ Hs Hs2 Hsub S1 S0 HW HB Hra K
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  obtain ⟨G2, hG2⟩ : ∃ G2, f .GPR = G2 := ⟨_, rfl⟩
  have h42 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have h32 : G2[3]! = j := by
    rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have h52 : G2[5]! = BitVec.ofNat 64 4 := by
    rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rfl
  have hk2 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → G2[i]! = Gr[i]! := by
    intro i hi h3 h5
    rw [← hG2, hgpr, ← hk i hi h3 h5]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h3 | exact absurd rfl h5 |
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply xbf_loop 4 (Gr := G2) (pm := pm) (bs := bs) (by omega) (by omega) hcfg hrip h42 h32 h52
    (fun i _ => by rw [hG2]) (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f3 %⟨hc3, hr3, h43, h33, hk3⟩ Hs HW HB
  clear hgpr hcfg hrip
  unfold xbfK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  have hrip : f3 .RIP = 0x40bac1#64 := hr3
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 (bs ++ List.replicate 4 0#8).length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 (bs ++ List.replicate 4 0#8).length)
  all_goals try (rw [h33])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  xstep Hc
  have h4b : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43]; exact xe3
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[3]!, ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4b])
  all_goals try (rw [h43, xe3])
  all_goals try mside
  have h4c : (f3 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43, h4b]
    first | exact xe6 | exact xe4 | exact xbf_e8 sp _ _ rfl rfl | exact xbf_e16 sp _ rfl
  xstep Hc with S0 (v := Gr[5]!)
  all_goals try (rw [h4c])
  all_goals try (rw [h43, xe4])
  all_goals try (rw [h43, xe8])
  all_goals try mside
  have h4d : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43, h4c]
    first | exact xe9 | exact xe7 | exact xe5 | exact xbf_e0 sp _ _ _ rfl rfl rfl | exact xbf_e24 sp _ rfl
  have hL4 : (bs ++ List.replicate 4 0#8).length = bs.length + 4 := by simp
  have hx : gpr32 f3 0 = BitVec.ofNat 32 (bs.length + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hL4]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have hL : (bs ++ List.replicate 4 0#8).length < 2 ^ 29 := by simp; omega
  have h4e : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43]
    first | exact xe9 | exact xbf_e0 sp _ _ _ rfl rfl rfl | exact xbf_e24 sp _ rfl
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4e])
  all_goals try (rw [h43, xe9])
  all_goals try (rw [h43, xe5])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43]
      first | exact xbf_r32 sp _ _ _ _ rfl rfl rfl rfl | exact xbf_r16 sp _ _ rfl rfl | rfl
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | (rw [hk3 _ (by decide) (by decide)]; exact hk2 _ (by decide) (by decide) (by decide))
  have hr0 : (f3 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 ((bs ++ List.replicate 4 0#8).length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hx, hL4]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave Hl := slots_cat 2 19 xc1 $$ Hs2 Hs
  ihave Hl := slots_cat 21 1 xc2 $$ Hl Hsub
  ihave Hl := slots_cat 22 1 xc3 $$ Hl S1
  ihave Hs := slots_cat 23 1 xc4 $$ Hl S0
  iapply K $$ %f3 %hret [Hs HW Hpb Hlen Hcap Bc] Hra
  isplitr
  · ipureintro; exact hr0
  isplitl [Hs]
  · iexact Hs
  isplitl [HW]
  · iexact HW
  unfold xjBuf
  iexists b
  iexists cap
  isplitr
  · ipureintro; exact ⟨hc1, hL⟩
  isplitl [Hpb]
  · iexact Hpb
  isplitl [Hlen]
  · iexact Hlen
  isplitl [Hcap]
  · iexact Hcap
  iexact Bc

theorem xbf_bytesN (bs : List Byte) :
    bs ++ Jit.branchFwdB none = (bs ++ [0xe9#8]) ++ List.replicate 4 0#8 := by
  rw [List.append_assoc]; exact congrArg _ (by decide)

theorem xbf_bytesS (bs : List Byte) (c : Nat) (hc : c < 16) :
    bs ++ Jit.branchFwdB (some c) =
      (bs ++ [0xf#8] ++ [(BitVec.ofNat 64 c ||| 0x80#64).setWidth 8]) ++ List.replicate 4 0#8 := by
  rw [xbf_cc c hc, List.append_assoc, List.append_assoc]
  exact congrArg _ (by simp [Jit.branchFwdB, Jit.le32])

theorem xbf_c64 (c : Nat) (hc : c < 16) (x : BitVec 64) (h : x.setWidth 32 = BitVec.ofNat 32 c) :
    (x.setWidth 32).setWidth 64 = BitVec.ofNat 64 c := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 8000000 in
spec_holds branch_fwd_spec := by
  replace hrip : f .RIP = 0x40ba50#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  obtain ⟨xe1, xe2, xe3, xe4, xe5, xe6, xe7, xc1, xc2, xc3, xc4, xe8, xe9⟩ := xbf_arith sp
  iintro #HR #HΦ Hs HW HB Hra K
  ihave #Hc := (rtCtx_text.trans xbf_code) $$ HR
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 24) 21 3 xc2).1 $$ Hs
  ihave ⟨Hsub, Hs3⟩ := (slots_split (b := sp - 16) 1 2 (by clear h6 hcc hl; bv_omega)).1 $$ Hs3
  ihave ⟨⟨%w1, S1⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by clear h6 hcc hl; bv_omega) $$ Hs3
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs3
  ihave ⟨Hs2, Hs⟩ := (slots_split (b := sp - 24 - 152) 2 19 xc1).1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with S0 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have h4a : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h3a : (f .GPR)[3]! = Gr[3]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try (rw [h3a])
  all_goals try (rw [xe1])
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  have h7a : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h7a])
  all_goals try (rw [h7])
  all_goals try pside
  have h7b : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h7b])
  all_goals try (rw [h7])
  all_goals try pside
  have h7c : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h7c])
  all_goals try (rw [h7])
  all_goals try mside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hpb := ptsN_of_bytes $$ Hpb
  have hx6 : gpr32 f 6 = Gr[6]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [hx6] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    first | exact xe2 | rfl
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hk6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hkk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h3 | exact absurd rfl h5 |
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  cases cc with
  | none =>
    have h6' : Gr[6]!.setWidth 32 = 0xffffffff#32 := h6
    simp only [h6'] at hrip
    rw [if_pos (by decide)] at hrip
    rw [xbf_bytesN]
    obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
    iapply xbf_s3 (Gr := G1) (pm := pm) (bs := bs) (b := b) (cap := cap) hcfg hrip hk4 (by rw [← hG1, hk3]) hk7 hk2 hk0
      hc1 hle (fun i _ => by rw [hG1]) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f1 %⟨hc1', hr1, h41, hk1⟩ Hs HW HB
    unfold xpK at hk1
    clear hcfg hrip
    have hrip : f1 .RIP = 0x40bb76#64 := hr1
    have hcfg := hc1'
    generalize hG2 : f1 .GPR = G2 at *
    xstep Hc
    iapply xbf_tail (Gr := Gr) (pm := pm) (bs := bs ++ [0xe9#8]) (j := j) hcfg hrip
      (by first | (rw [hgpr]; exact h41) | exact h41)
      (by first | (rw [hgpr, hk1 3 (by decide), ← hG1, hk3]) | (rw [hk1 3 (by decide), ← hG1, hk3]))
      (fun i hi h3 h5 => by
        first | (rw [hgpr, hk1 i hi, ← hG1, hkk i hi h3 h5]) | (rw [hk1 i hi, ← hG1, hkk i hi h3 h5]))
      hpr' (by simp; omega) $$ Hc HR HΦ Hs Hs2 Hsub S1 S0 HW HB Hra K
  | some c =>
    have hc16 := hcc c rfl
    have h6' : Gr[6]!.setWidth 32 = BitVec.ofNat 32 c := h6
    have hrip' : f .RIP = 0x40ba6d#64 := by
      rw [hrip]; simp only [h6']
      have e1 : ∀ c : Fin 16, (BitVec.ofNat 32 c.val - 0xffffffff#32 == 0) = false := by decide
      have e2 : ∀ c : Fin 16, (0xffffffff#32 - BitVec.ofNat 32 c.val == 0) = false := by decide
      first | (simp only [e1 ⟨c, hc16⟩]; rfl) | (simp only [e2 ⟨c, hc16⟩]; rfl) | (split <;> simp_all)
    clear hrip
    have hrip := hrip'
    xstep Hc
    obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
    have h51 : G1[5]! = BitVec.ofNat 64 c := by
      rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      first | exact xbf_c64 c hc16 _ (by rw [hk6]; exact h6) | (simp only [gpr32, hk6]; exact xbf_c64 c hc16 _ h6)
    have hs1 : (f .GPR)[4]! = sp - 24 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]
    have hs3 : G1[3]! = j := by rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk3]
    have hs7 : (f .GPR)[7]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7]
    have hs2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2]
    have hs0 : (f .GPR)[0]! = BitVec.ofNat 64 cap := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk0]
    have hsk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → G1[i]! = Gr[i]! := by
      intro i hi h3 h5
      rw [← hG1, hgpr, ← hkk i hi h3 h5]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h3 | exact absurd rfl h5 |
        simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [xbf_bytesS bs c hc16, ← h51]
    iapply xbf_s1 (Gr := G1) (pm := pm) (bs := bs) (b := b) (cap := cap) hcfg hrip hs1 hs3 hs7 hs2 hs0
      hc1 hle (fun i _ => by rw [hG1]) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f1 %⟨hc1', hr1, h41, hk1⟩ Hs HW HB
    have hj' : (xbfG G1)[3]! = j := by
      unfold xbfG; simp (disch := decide) only [vector_set!_getElem!_ne, hs3]
    iapply xbf_s2 (Gr := xbfG G1) (pm := pm) (bs := bs ++ [0xf#8]) hc1' hr1 h41 hj' hk1
      (by simp; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %⟨hc2', hr2, h42, hk2'⟩ Hs HW HB
    have hb5 : (xbfG G1)[5]! = G1[5]! ||| 0x80#64 := by
      unfold xbfG; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hb5]
    iapply xbf_tail (Gr := Gr) (pm := pm) (bs := bs ++ [0xf#8] ++ [(G1[5]! ||| 0x80#64).setWidth 8]) (j := j)
      hc2' hr2 h42 ((hk2' 3 (by decide)).trans hj')
      (fun i hi h3 h5 => by
        rw [hk2' i hi, ← hsk i hi h3 h5]; unfold xbfG; exact vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5))
      hpr' (by simp; omega) $$ Hc HR HΦ Hs Hs2 Hsub S1 S0 HW HB Hra K

end SafeJIT.X86.Sep
