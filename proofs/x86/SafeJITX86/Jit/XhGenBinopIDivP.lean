/-
`gen_binop`, integer path, DIV: the pieces of the two inlined `put8`s (`0x48`, `0x99`): the
`xrealloc` calls of the grow paths and the stores.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `lea edx, [rax+1]; mov [rbx+0x10], edx; mov byte [rdi+rax], 0x48` (`0x40ab49` → `0x40ab53`). -/
theorem xgbi10_Ds {f : Regs} {j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ab49#64) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 code.length) (h7 : (f .GPR)[7]! = b)
    (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ab53#64 ∧ ∀ i, i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x48#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length)]
  xstep Hc
  have e1 := hgpr
  have hl : gpr32 f 2 = BitVec.ofNat 32 (code.length + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try (rw [hl])
  all_goals try pside
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x48#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h0, h7])
  all_goals try (rw [show BitVec.ofNat 64 code.length + b = b + BitVec.ofNat 64 code.length from BitVec.add_comm _ _])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %⟨hcfg, hrip, fun i hi => by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩ Hlen Bc

set_option maxHeartbeats 8000000 in
/-- `lea ecx, [rax+1]; xor r9d, r9d; mov r8d, 7; xor esi, esi; mov [rbx+0x10], ecx; mov rdi, rbx;
mov ecx, 0xf7; mov byte [rdx+rax], 0x99` (`0x40ab64` → `0x40ab81`). -/
theorem xgbi10_Es {f : Regs} {j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ab64#64) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 code.length) (h2 : (f .GPR)[2]! = b)
    (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ab81#64 ∧
          (∀ i, i ≠ 1 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7 ∧ (f' .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 ∧
          (f' .GPR)[9]!.setWidth 8 = (if false then 1#8 else 0#8)⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x99#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length)]
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  have hl : gpr32 f 1 = BitVec.ofNat 32 (code.length + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x99#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne, h0, h2])
  all_goals try (rw [show BitVec.ofNat 64 code.length + b = b + BitVec.ofNat 64 code.length from BitVec.add_comm _ _])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %⟨hcfg, hrip, fun i h1 h6 h7 h8 h9 => by
    simp (disch := omega) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne],
    by simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h3],
    by simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl,
    by simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl,
    by simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl,
    by simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl⟩
    Hlen Bc

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `call xrealloc` of a grow path (`0x40ab39`, `0x40b1fc`), pool empty. -/
theorem xgbi10_xr {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {cap nc : Nat}
    {a : BitVec 64} (ha : a = 0x40ab39#64 ∨ a = 0x40b1fc#64)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = a) (h7 : (f .GPR)[7]! = b)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (hn : bs.length ≤ nc) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗ gbuf b cap bs -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = a + 5#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboPool sp [] -∗ xjOs os -∗ gbuf (f' .GPR)[0]! nc bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hp Hos Bc K
  iapply xgbo_cl (l := []) (a := a) (t := 0x4061b0#64) 18
    (by rcases ha with rfl | rfl <;> simp [xgboCS]) hR hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := a + 5#64) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (cap := cap) (n := nc) (bs := bs) hcfg2 hrip2 rfl (by rw [hk2 6 (by decide), h6]) hn hn0
    (by omega)
  rw [hk2 7 (by decide), h7] at M
  rw [show BitVec.ofNat 64 (8 * 18) = 144#64 by rfl]
  iapply M $$ HR HΦ Hs Hos Bc Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, Bc⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  obtain ⟨-, h4, h3⟩ := hR
  have hk : ∀ k ∈ calleeSaved, (f3 .GPR)[k]! = (f .GPR)[k]! := by
    intro k hk
    have : k ≠ 4 := by simp [calleeSaved] at hk; omega
    rw [hk3 k hk, hk2 k this]
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; (try simp) <;> bv_omega, by rw [hk 3 (by decide), h3]⟩,
    hrip3, hk⟩ Hp Hos Bc

end SafeJIT.X86.Sep
