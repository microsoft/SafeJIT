/-
`gen_binop`, integer path, MOD: `CQO` (two inlined `put8`s with grow paths) and `IDIV rcx`
(`0x40dde6` → `0x40de3f`), adapted from the DIV versions (`xgbi10_*`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivR

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `lea ecx, [rax+1]; mov [rbx+0x10], ecx; mov byte [rdx+rax], 0x48` (`0x40ddf9` → `0x40de03`). -/
theorem xgbi14m_Ds {f : Regs} {j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ddf9#64) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 code.length) (h2 : (f .GPR)[2]! = b)
    (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40de03#64 ∧ ∀ i, i ≠ 1 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x48#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length)]
  xstep Hc
  have e1 := hgpr
  have hl : gpr32 f 1 = BitVec.ofNat 32 (code.length + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try (rw [hl])
  all_goals try pside
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x48#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h0, h2])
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
mov ecx, 0xf7; mov byte [rdx+rax], 0x99` (`0x40de14` → `0x40de31`). -/
theorem xgbi14m_Es {f : Regs} {j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40de14#64) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 code.length) (h2 : (f .GPR)[2]! = b)
    (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40de31#64 ∧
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

set_option maxHeartbeats 8000000 in
/-- From the store of the first `put8` (`0x40ddf9`) to `0x40de03`. -/
theorem xgbi14m_Dt {f : Regs} {sp j p pmp b : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ddf9#64) (h4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0))
    (h3 : (f .GPR)[3]! = j) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length) (h2 : (f .GPR)[2]! = b)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (s.buf.length + 1)))
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ xjOs os -∗
      (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40de03#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ [0x48#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc K
  iapply xgbi14m_Ds (E := E) (Φ := Φ) hcfg hrip h3 h0 h2 hlt (by omega) $$ Hc Hlen Bc
  iintro %f' %⟨c', r', hk'⟩ Hlen Bc
  ihave HS := xgbi10_close (pmp := pmp) hlt hcap hl $$ Kb Hpb Hlen Hcap Bc
  iapply K $$ %f' %⟨⟨c', by rw [hk' 4 (by decide), h4], by rw [hk' 3 (by decide), h3]⟩, r',
    fun k hk => hk' k (by simp [calleeSaved] at hk; omega)⟩
  unfold xgboF; iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `call xrealloc` of a grow path (`0x40e728`, `0x40e754`), pool empty. -/
theorem xgbi14m_xr {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {cap nc : Nat}
    {a : BitVec 64} (ha : a = 0x40e728#64 ∨ a = 0x40e754#64)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = a) (h7 : (f .GPR)[7]! = b)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (hn : bs.length ≤ nc) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗ gbuf b cap bs -∗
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

set_option maxHeartbeats 8000000 in
/-- The grow path of the second `put8` (`0x40e711` → `0x40de14`). -/
theorem xgbi14m_Eg {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {wc : BitVec 32}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e711#64)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 bs.length) (hl : bs.length < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b bs.length bs -∗
      (∀ f' (b' : Addr), ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40de14#64 ∧ (f' .GPR)[0]! = BitVec.ofNat 64 bs.length ∧
          (f' .GPR)[2]! = b' ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboPool sp [] -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)) -∗
        gbuf b' (xgbi10Nc bs.length) bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hp Hos Hpb Hlen Hcap Bc K
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have e4 := hgpr
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (xgbi10Nc bs.length) := by
    simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    unfold xgbi10Nc
    by_cases hz : bs.length = 0
    · simp [hz]
    · rw [if_neg hz, if_pos]
      · apply BitVec.eq_of_toNat_eq; simp; omega
      · have : (BitVec.setWidth 32 (BitVec.ofNat 64 bs.length) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [this]; rfl
  have hn1 : bs.length < xgbi10Nc bs.length := by unfold xgbi10Nc; split <;> omega
  have hn2 : xgbi10Nc bs.length < 2 ^ 31 := by unfold xgbi10Nc; split <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have hf7 : (f .GPR)[7]! = b := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hx0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (xgbi10Nc bs.length) := hx
  clear e1 e2 e3 e4
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (j + 20#64) wc]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)))
  all_goals try (rw [hf3])
  all_goals try (rw [hx])
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have eS := hgpr
  xstep Hc
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    have : i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk1 i hi
  iapply xgbi14m_xr (j := j) (sp := sp) (a := 0x40e728#64) (Or.inl rfl)
    ⟨hcfg, by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf4, h4],
      by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf3]⟩ hrip
    (by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf7])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, eS]; rw [hx0]; exact cs_sext_ofNat hn2)
    (by omega) (by unfold xgbi10Nc; split <;> omega) hn2 $$ Hc HR HΦ Hp Hos Bc
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ Hp Hos Bc
  simp only [BitVec.reduceAdd] at hrip2
  generalize hG2 : f2 .GPR = G2 at *
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  have e1 := hgpr
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h32])
  all_goals try pside
  xstep Hc
  have e2 := hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  subst hb2
  iapply K $$ %f %(G2[0]!) %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h42],
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h32]⟩, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega),
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, vector_set!_getElem!_self],
    fun k hk => by
      have : k ≠ 0 ∧ k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e2, e1]
      rw [hk2 k hk, hkc k hk]⟩
    Hp Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- The grow path of the first `put8` (`0x40e73d` → `0x40ddf9`). -/
theorem xgbi14m_Dg {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {wc : BitVec 32}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e73d#64)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 bs.length) (hl : bs.length < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b bs.length bs -∗
      (∀ f' (b' : Addr), ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40ddf9#64 ∧ (f' .GPR)[0]! = BitVec.ofNat 64 bs.length ∧
          (f' .GPR)[2]! = b' ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboPool sp [] -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)) -∗
        gbuf b' (xgbi10Nc bs.length) bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hp Hos Hpb Hlen Hcap Bc K
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have e4 := hgpr
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (xgbi10Nc bs.length) := by
    simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    unfold xgbi10Nc
    by_cases hz : bs.length = 0
    · simp [hz]
    · rw [if_neg hz, if_pos]
      · apply BitVec.eq_of_toNat_eq; simp; omega
      · have : (BitVec.setWidth 32 (BitVec.ofNat 64 bs.length) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [this]; rfl
  have hn1 : bs.length < xgbi10Nc bs.length := by unfold xgbi10Nc; split <;> omega
  have hn2 : xgbi10Nc bs.length < 2 ^ 31 := by unfold xgbi10Nc; split <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have hf7 : (f .GPR)[7]! = b := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hx0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (xgbi10Nc bs.length) := hx
  clear e1 e2 e3 e4
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (j + 20#64) wc]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)))
  all_goals try (rw [hf3])
  all_goals try (rw [hx])
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have eS := hgpr
  xstep Hc
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    have : i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk1 i hi
  iapply xgbi14m_xr (j := j) (sp := sp) (a := 0x40e754#64) (Or.inr rfl)
    ⟨hcfg, by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf4, h4],
      by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf3]⟩ hrip
    (by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf7])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, eS]; rw [hx0]; exact cs_sext_ofNat hn2)
    (by omega) (by unfold xgbi10Nc; split <;> omega) hn2 $$ Hc HR HΦ Hp Hos Bc
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ Hp Hos Bc
  simp only [BitVec.reduceAdd] at hrip2
  generalize hG2 : f2 .GPR = G2 at *
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  have e1 := hgpr
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h32])
  all_goals try pside
  xstep Hc
  have e2 := hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  subst hb2
  iapply K $$ %f %(G2[0]!) %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h42],
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h32]⟩, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega),
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, vector_set!_getElem!_self],
    fun k hk => by
      have : k ≠ 0 ∧ k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e2, e1]
      rw [hk2 k hk, hkc k hk]⟩
    Hp Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- `pop rcx; movslq rax, [rbx+0x10]; pop rsi` and the first `put8(j, 0x48)` (`0x40dde6` → `0x40de03`). -/
theorem xgbi14m_D {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {va vd : BitVec 64} (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40dde6#64) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40de03#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ [0x48#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([vd].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := va)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %va Hw
  have e0 := hgpr
  generalize hG0' : f .GPR = G0' at *
  have g4 : G0'[4]! = sp - 64 := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have g3 : G0'[3]! = j := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [g3])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4' : G1[4]! = sp - 64 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  have g3' : G1[3]! = j := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  have g0' : G1[0]! = BitVec.ofNat 64 s.buf.length := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega)
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := vd)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %vd Hw
  have e2 := hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g0']
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e2, vector_set!_getElem!_ne, g3'])
  all_goals try pside
  rw [hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    simp (disch := decide) only [hgpr, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; bv_omega
  have hk3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e2, vector_set!_getElem!_ne, g3']
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length := by
    simp (disch := decide) only [hgpr, e2, vector_set!_getElem!_ne, g0']
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e2, e1, e0, vector_set!_getElem!_ne]
  clear hgpr e0 e1 e2
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xgbi14m_Dg (E := E) (Φ := Φ) (pm := pm) (os := os) ⟨hcfg, hk4, hk3⟩ hrip hk0 (by omega)
      $$ Hc HR HΦ Hp Hos Hpb Hlen Hcap Bc
    iintro %f2 %b2 %⟨⟨c2, r42, r32⟩, rip2, r02, r22, hk2⟩ Hp Hos Hpb Hlen Hcap Bc
    iapply xgbi14m_Dt (E := E) (Φ := Φ) (cap := xgbi10Nc s.buf.length) c2 rip2 r42 r32 r02 r22
      (by unfold xgbi10Nc; split <;> omega) (by unfold xgbi10Nc; split <;> omega) hl
      $$ Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by rw [hk3' k hk, hk2 k hk, hkr k hk]⟩
    iframe
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xgbi14m_Dt (E := E) (Φ := Φ) (cap := cap) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by omega) (by omega) hl $$ Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by
      have : k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hk3' k hk, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr k hk⟩
    iframe

section emit
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `mov edx, 1; push 0; push 1; call emit` (`0x40de31` → `0x40de3f`): `IDIV rcx`. -/
theorem xgbi14m_Ee {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40de31#64)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7) (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7)
    (h9 : (f .GPR)[9]!.setWidth 8 = (if false then 1#8 else 0#8))
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40de3f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: []) { s with buf := s.buf ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 0) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  xstep Hc
  have e0 := hgpr
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (simp (disch := decide) only [hgpr, e0, vector_set!_getElem!_ne, h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 1#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i, i ≠ 4 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h4 h2
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  iapply (xgbo_ec (l := []) (va := 1#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0xf7) (reg := 7)
    (rm := 1) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, by rw [rk 3 (by decide) (by decide), h3]⟩ hrip
    (by simp) hal hsl (by rw [rk 7 (by decide) (by decide), h7]) (by rw [rk 6 (by decide) (by decide), h6]) r2
    (by rw [rk 1 (by decide) (by decide), h1]) (by rw [rk 8 (by decide) (by decide), h8])
    (by rw [rk 9 (by decide) (by decide), h9])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by
    rw [hk' k hk, rk k (by simp [calleeSaved] at hk; omega) (by simp [calleeSaved] at hk; omega)]⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- From the store of the second `put8` (`0x40de14`) to after `call emit` (`0x40de3f`). -/
theorem xgbi14m_Et {f : Regs} {pm : Perm} {sp j p pmp b : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40de14#64) (h4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0))
    (h3 : (f .GPR)[3]! = j) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length) (h2 : (f .GPR)[2]! = b)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (s.buf.length + 1)))
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 17 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ xjOs os -∗
      (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40de3f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [])
          { s with buf := s.buf ++ [0x99#8] ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc K
  iapply xgbi14m_Es (E := E) (Φ := Φ) hcfg hrip h3 h0 h2 hlt (by omega) $$ Hc Hlen Bc
  iintro %f' %⟨c', r', hk', r7, r6, r1, r8, r9⟩ Hlen Bc
  ihave HS := xgbi10_close (pmp := pmp) hlt hcap (by omega) $$ Kb Hpb Hlen Hcap Bc
  iapply xgbi14m_Ee (E := E) (Φ := Φ) (pm := pm) (s := { s with buf := s.buf ++ [0x99#8] })
    ⟨c', by rw [hk' 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
      by rw [hk' 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]⟩ r' r7 r6 r1 r8 r9 hal hsl
    (by simp; omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, rip2, hk2⟩ HF
  iapply K $$ %f2 %⟨hR2, rip2, fun k hk => by
    have : k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 := by simp [calleeSaved] at hk; omega
    rw [hk2 k hk, hk' k this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2]⟩ HF

set_option maxHeartbeats 8000000 in
/-- The second `put8(j, 0x99)` and `IDIV rcx` (`0x40de03` → `0x40de3f`). -/
theorem xgbi14m_E {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40de03#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 17 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40de3f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [])
          { s with buf := s.buf ++ [0x99#8] ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  have hk3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3]
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  clear hgpr e1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xgbi14m_Eg (E := E) (Φ := Φ) (pm := pm) (os := os) ⟨hcfg, by rw [hk4, h4], hk3⟩ hrip hk0 (by omega)
      $$ Hc HR HΦ Hp Hos Hpb Hlen Hcap Bc
    iintro %f2 %b2 %⟨⟨c2, r42, r32⟩, rip2, r02, r22, hk2⟩ Hp Hos Hpb Hlen Hcap Bc
    iapply xgbi14m_Et (E := E) (Φ := Φ) (cap := xgbi10Nc s.buf.length) c2 rip2 r42 r32 r02 r22
      (by unfold xgbi10Nc; split <;> omega) (by unfold xgbi10Nc; split <;> omega) hal hsl hl
      $$ Hc HR HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by rw [hk3' k hk, hk2 k hk, hkr k hk]⟩
    iframe
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xgbi14m_Et (E := E) (Φ := Φ) (cap := cap) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by omega) (by omega) hal hsl hl $$ Hc HR HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by
      have : k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hk3' k hk, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr k hk⟩
    iframe


set_option maxHeartbeats 8000000 in
/-- MOD: `CQO; IDIV rcx` (`0x40dde6` → `0x40de3f`). -/
theorem xgbi14m_seg {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {va vd : BitVec 64} (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40dde6#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 18 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40de3f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [])
          { s with buf := s.buf ++ [0x48#8] ++ [0x99#8] ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ HF K
  iapply xgbi14m_D (E := E) (Φ := Φ) (pm := pm) hR hrip (by omega) $$ Hc HR HΦ HF
  iintro %f1 %⟨hR1, rip1, hk1⟩ HF
  iapply xgbi14m_E (E := E) (Φ := Φ) (pm := pm) (s := { s with buf := s.buf ++ [0x48#8] }) hR1 rip1 hal hsl
    (by simp; omega) $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, rip2, hk2⟩ HF
  iapply K $$ %f2 %⟨hR2, rip2, fun k hk => by rw [hk2 k hk, hk1 k hk]⟩ HF

end emit

end SafeJIT.X86.Sep
