/-
`emit` (`0x40bdc0`): the tails (`len++; buf[len] = y`) of the inlined `put8` sites.
-/
import SafeJITX86.Jit.EmitOsGx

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

set_option maxHeartbeats 8000000 in
theorem xeo12_tS {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf24#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf2e#64) f'⌝ -∗
        xjBuf j (bs ++ [(0x24#8 : BitVec 8)]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 ((0x24#8 : BitVec 8)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])

  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40bf2e#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [(0x24#8 : BitVec 8)]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tD8 {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf49#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf53#64) f'⌝ -∗
        xjBuf j (bs ++ [Gr[12]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (Gr[12]!.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [hr 12 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40bf53#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [Gr[12]!.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tM0 {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c029#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40c033#64) f'⌝ -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (Gr[5]!.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40c033#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [Gr[5]!.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tM1a {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be6a#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40be74#64) f'⌝ -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (Gr[5]!.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40be74#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [Gr[5]!.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tM1b {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40beff#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf09#64) f'⌝ -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (Gr[5]!.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40bf09#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [Gr[5]!.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tH {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte} {u1 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bfab#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (hq1 : gpr32 f 1 = u1)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bfb4#64) f'⌝ -∗
        xjBuf j (bs ++ [u1.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq1
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (u1.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [← hq1, BitVec.setWidth_setWidth_of_le _ (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40bfb4#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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

set_option maxHeartbeats 8000000 in
theorem xeo12_tP {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte} {u10 u2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c004#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (hq10 : gpr32 f 10 = u10) (hq2 : gpr32 f 2 = u2)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40c00e#64) f' ∧ gpr32 f' 2 = u2⌝ -∗
        xjBuf j (bs ++ [u10.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq10 hq2
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (u10.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [← hq10, BitVec.setWidth_setWidth_of_le _ (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40c00e#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
  have hpost2 : gpr32 f 2 = u2 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne] <;> first | exact hq2 | rfl
  subst hl1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xp_byte bs]
  iapply K $$ %f %⟨hpost, hpost2⟩
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show ∀ y : Byte, (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_tX {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap : Nat} {bs : List Byte} {u2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf79#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (hq2 : gpr32 f 2 = u2)
    (hlt : bs.length < cap) (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf87#64) f'⌝ -∗
        xjBuf j (bs ++ [(u2 ||| 0x40#32).setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq2
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  have hv0 : gpr32 f 2 = u2 := by
    rw [← hq2]; simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne]
  xstep Hc
  have hv1 : gpr32 f 0 = u2 := by
    show BitVec.setWidth 32 (f .GPR)[0]! = u2
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hv0]; bv_decide
  xstep Hc
  xstep Hc with Hb writes (bytesOf 1 ((u2 ||| 0x40#32).setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2])
  all_goals try (rw [hv1, show BitVec.setWidth 8 (BitVec.setWidth 64 (u2 ||| 64#32)) = BitVec.setWidth 8 (u2 ||| 64#32) by bv_decide])
  all_goals try pside
  have hpost : xpPost Gr s (fun r => r = 0x40bf87#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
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
  rw [show (bs ++ [(u2 ||| 0x40#32).setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
