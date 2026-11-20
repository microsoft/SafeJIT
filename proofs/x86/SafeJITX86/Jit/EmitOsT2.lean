import SafeJITX86.Jit.EmitOsT

/-! `emit` (`0x40bdc0`): the tails of the displacement loop and of the opcode byte. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
macro "xeo_norm" : tactic => `(tactic| (try simp only [gpr32] at hgpr; try simp (disch := decide) only [*, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr))

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The join point `0x40c0d7` of the displacement loop: append the byte of `r13`, step `ebp`. -/
theorem xeo12_tD32 {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap k : Nat} {bs : List Byte}
    {v13 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c0d7#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (h13 : Gr[13]! = v13) (hk : k < 4)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (hlt : bs.length < cap)
    (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost (Gr.set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s (fun r => r = 0x40c0e4#64) f'⌝ -∗
        xjBuf j (bs ++ [v13.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5f : (f .GPR)[5]! = BitVec.ofNat 64 (8 * k) := (hr 5 (by decide)).trans h5
  have h13f : (f .GPR)[13]! = v13 := (hr 13 (by decide)).trans h13
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5f]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  xstep Hc
  rw [hx5] at hgpr
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (v13.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2, h13f])
  all_goals try pside
  have hpost : xpPost (Gr.set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s (fun r => r = 0x40c0e4#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
      apply BitVec.eq_of_toNat_eq; simp; omega
  subst hl1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xp_byte bs]
  iapply K $$ %f %hpost
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [v13.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- The join point `0x40be25` of the opcode byte: compute the ModRM base `(reg % 8) << 3 | rm % 8` in
`ebp`, `r13 := rm % 8`, append `opc % 256`. -/
theorem xeo12_tO {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    {v5 v13 v15 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be25#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = v5) (h13 : Gr[13]! = v13) (h15 : Gr[15]! = v15)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (hlt : bs.length < cap)
    (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (BitVec.setWidth 64 (v13.setWidth 32 &&& 7#32))).set! 5
          (BitVec.setWidth 64 ((v5.setWidth 32 <<< 3 &&& 0x38#32) ||| (v13.setWidth 32 &&& 7#32))))
          s (fun r => r = 0x40be3c#64) f'⌝ -∗
        xjBuf j (bs ++ [v15.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5f : (f .GPR)[5]! = v5 := (hr 5 (by decide)).trans h5
  have h13f : (f .GPR)[13]! = v13 := (hr 13 (by decide)).trans h13
  have h15f : (f .GPR)[15]! = v15 := (hr 15 (by decide)).trans h15
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  xeo_norm
  xstep Hc
  xeo_norm
  xstep Hc
  xeo_norm
  xstep Hc
  xeo_norm
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xeo_norm
  xstep Hc
  xeo_norm
  xstep Hc with Hb writes (bytesOf 1 (v15.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2, h15f])
  all_goals try pside
  have hpost : xpPost ((Gr.set! 13 (BitVec.setWidth 64 (v13.setWidth 32 &&& 7#32))).set! 5
          (BitVec.setWidth 64 ((v5.setWidth 32 <<< 3 &&& 0x38#32) ||| (v13.setWidth 32 &&& 7#32))))
          s (fun r => r = 0x40be3c#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
      all_goals bv_decide
  subst hl1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xp_byte bs]
  iapply K $$ %f %hpost
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show ∀ y : Byte, (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
