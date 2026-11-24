/-
`primary_postfix` (`0x402620`): a generic call from the body (the return address on the callees'
stack below the frame).
-/
import SafeJIT.X86.Sep.CompPPA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The calls in `primary_postfix`'s body: (call instruction, target). -/
def ppCalls : List (Addr × Addr) :=
  [(0x402660#64, 0x402180#64), (0x402676#64, 0x401f20#64), (0x4026b0#64, 0x402180#64),
   (0x4026c5#64, 0x402180#64), (0x4026df#64, 0x401f20#64), (0x40273c#64, 0x401430#64),
   (0x40277a#64, 0x4023e0#64), (0x402782#64, 0x401d70#64), (0x4027b3#64, 0x401430#64),
   (0x4027f5#64, 0x4023e0#64), (0x402827#64, 0x402e50#64), (0x402855#64, 0x401350#64),
   (0x402899#64, 0x401430#64), (0x4028e4#64, 0x401a80#64), (0x4028f6#64, 0x4019c0#64),
   (0x402940#64, 0x401430#64), (0x40299b#64, 0x401430#64), (0x4029da#64, 0x4023e0#64),
   (0x402a01#64, 0x402e50#64), (0x402a2b#64, 0x401350#64), (0x402a68#64, 0x401430#64),
   (0x402abc#64, 0x401430#64), (0x402aee#64, 0x4062c0#64), (0x402af9#64, 0x401f20#64),
   (0x402b2c#64, 0x401430#64), (0x402b5e#64, 0x4061e0#64), (0x402b69#64, 0x401f20#64),
   (0x402b80#64, 0x401f20#64), (0x402b92#64, 0x402180#64), (0x402ba3#64, 0x402180#64),
   (0x402bca#64, 0x402e50#64), (0x402bde#64, 0x402330#64), (0x402bef#64, 0x401350#64),
   (0x402c01#64, 0x401f20#64), (0x402c16#64, 0x402180#64), (0x402c4a#64, 0x402e50#64),
   (0x402c5e#64, 0x402180#64), (0x402c89#64, 0x402330#64), (0x402c9e#64, 0x401a80#64),
   (0x402cae#64, 0x4019c0#64), (0x402cc0#64, 0x4019c0#64), (0x402cd2#64, 0x402180#64),
   (0x402cf6#64, 0x401350#64), (0x402d02#64, 0x401350#64), (0x402d2c#64, 0x40adc0#64),
   (0x402d3f#64, 0x40ae30#64), (0x402d5b#64, 0x40ae30#64), (0x402d6b#64, 0x401350#64),
   (0x402d8a#64, 0x401430#64), (0x402df0#64, 0x40ae30#64), (0x402e25#64, 0x406160#64),
   (0x402e33#64, 0x40acc0#64), (0x402e40#64, 0x405290#64)]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {n : Nat} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- After a call's push: the callee runs with `m` words of stack below its return address. -/
abbrev ppCallK (E : CoPset) (Φ : Byte → IP) (n m : Nat) (G0 : Vector (BitVec 64) 16)
    (Gr : Vector (BitVec 64) 16) (a t : Addr) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = t ∧ (f' .GPR)[4]! = G0[4]! - 128 ∧
      ∀ j, j ≠ 4 → (f' .GPR)[j]! = Gr[j]!⌝ -∗
    slots (G0[4]! - 128 - BitVec.ofNat 64 (8 * m)) m -∗ bytesAt (G0[4]! - 128) rwPerm (qword (a + 5)) -∗
    (slots (G0[4]! - 128 - BitVec.ofNat 64 (8 * m)) m -∗
      bytesAt (G0[4]! - 128) rwPerm (qword (a + 5)) -∗ ppLo G0 n) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- A call from the body of `primary_postfix` (RSP `G0[4] - 120`). -/
theorem pp_call (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (m : Nat)
    (hm : m ≤ ppS n - 32) {a t : Addr} (hc : (a, t) ∈ ppCalls) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ ppLo G0 n -∗ ppCallK E Φ n m G0 (f .GPR) a t -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Lo K
  ihave ⟨Hb, Hsp, S1⟩ := pl_open m hn hm hsl rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 128) w0]
  generalize hG : f .GPR = Gr at *
  have hs : Gr[4]! - (8 : BitVec 64) = G0[4]! - 128 := by rw [h4]; bv_omega
  simp only [ppCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, _root_.or_false] at hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5 := ⟨_, rfl⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    subst hra1
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hsp S0 [Hb]
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hs]
    · intro j hj; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)]
    iintro Hsp S0
    ihave S0 := p_slot_of_qword $$ S0
    iapply pl_close m hn hm hsl rfl $$ Hb Hsp S0

/-- The locals: two words, the scratch token at `RSP + 16`, one word. -/
theorem pp_loc_open {G0 : Vector (BitVec 64) 16} : slots (G0[4]! - 120) 9 ⊣⊢
    slots (G0[4]! - 120) 2 ∗ slots (G0[4]! - 104) 6 ∗ slots (G0[4]! - 56) 1 := by
  exact (slots_split (b := G0[4]! - 104) 2 7 (by bv_omega)).trans
    (sep_congr .rfl (slots_split (b := G0[4]! - 56) 6 1 (by bv_omega)))

/-- An advance's view of the tokens: the lexer, the next token's bytes (copied to `cur`), `cur`'s
old bytes, and how `next`'s bytes make a token anywhere. -/
theorem adv_open {c src : Addr} {bs : List Byte} : cTkX c src bs ⊢ ∃ o ln t2,
    ∃ v0 v1 v2 u0 u1 u2 : BitVec (8 * 16), lxAt c src bs o ln ∗
    bytesAt (c + 80#64) rwPerm (bytesOf 16 v0) ∗ bytesAt (c + 80#64 + 16#64) rwPerm (bytesOf 16 v1) ∗
    bytesAt (c + 80#64 + 32#64) rwPerm (bytesOf 16 v2) ∗
    bytesAt (c + 32#64) rwPerm (bytesOf 16 u0) ∗ bytesAt (c + 32#64 + 16#64) rwPerm (bytesOf 16 u1) ∗
    bytesAt (c + 32#64 + 32#64) rwPerm (bytesOf 16 u2) ∗
    (∀ b, bytesAt b rwPerm (bytesOf 16 v0 ++ (bytesOf 16 v1 ++ bytesOf 16 v2)) -∗ tokAtX b src bs t2) := by
  iintro HT
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  iexists o, ln, t2, v0, v1, v2, u0, u1, u2
  iframe HL C0 C1 C2 D0 D1 D2
  rw [← hv]
  iexact W2

/-- A token from its three 16-byte words. -/
theorem adv_tok {a src : Addr} {bs : List Byte} {t : Tok} {v0 v1 v2 : BitVec (8 * 16)} :
    ⊢ bytesAt a rwPerm (bytesOf 16 v0) -∗ bytesAt (a + 16#64) rwPerm (bytesOf 16 v1) -∗
      bytesAt (a + 32#64) rwPerm (bytesOf 16 v2) -∗
      (∀ b, bytesAt b rwPerm (bytesOf 16 v0 ++ (bytesOf 16 v1 ++ bytesOf 16 v2)) -∗ tokAtX b src bs t) -∗
      tokAtX a src bs t := by
  iintro D0 D1 D2 W
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  iapply W $$ B

/-- A token as three 16-byte words. -/
theorem adv_tok_open {a src : Addr} {bs : List Byte} {t : Tok} : tokAtX a src bs t ⊢
    ∃ u0 u1 u2 : BitVec (8 * 16), bytesAt a rwPerm (bytesOf 16 u0) ∗
      bytesAt (a + 16#64) rwPerm (bytesOf 16 u1) ∗ bytesAt (a + 32#64) rwPerm (bytesOf 16 u2) ∗
      (∀ b, bytesAt b rwPerm (bytesOf 16 u0 ++ (bytesOf 16 u1 ++ bytesOf 16 u2)) -∗ tokAtX b src bs t) := by
  iintro T
  ihave ⟨%L, %hL, B, W⟩ := tkX_open $$ T
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL $$ B
  iexists u0, u1, u2
  iframe E0 E1 E2
  rw [← hu]
  iexact W

/-- Three 16-byte words as six stack words. -/
theorem adv_slots {a : Addr} {u0 u1 u2 : BitVec (8 * 16)} :
    ⊢ bytesAt a rwPerm (bytesOf 16 u0) -∗ bytesAt (a + 16#64) rwPerm (bytesOf 16 u1) -∗
      bytesAt (a + 32#64) rwPerm (bytesOf 16 u2) -∗ slots a 6 := by
  iintro D0 D1 D2
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  ihave Htw := tokW_close (by simp) $$ B
  iapply (slots_tokW _).2 $$ Htw

/-- A token's line (at offset 20). -/
theorem tok_line {a src : Addr} {bs : List Byte} {t : Tok} : tokAtX a src bs t ⊢
    bytesAt (a + 20#64) rwPerm (bytesOf 4 t.line) ∗
      (bytesAt (a + 20#64) rwPerm (bytesOf 4 t.line) -∗ tokAtX a src bs t) := by
  iintro T
  ihave ⟨%hb, K, P, X, N, L, M, S, Q, P2, #D⟩ := tokAtX_eq.1 $$ T
  rw [ptsN_eq_bytes 4 (a + 20#64)]
  iframe L
  iintro L
  ihave L := ptsN_of_bytes $$ L
  iapply tkX_close hb $$ K P X N L M S Q P2 D

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `lex(&tmp, c)` from the body, the scratch token at `RSP + 16`. -/
theorem pp_lex {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {o : Nat}
    {ln : BitVec 32} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {a : Addr}
    (hc : (a, 0x401430#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[4]! - 104)
    (h6 : (f .GPR)[6]! = G0[7]!) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗ slots (G0[4]! - 104) 6 -∗ cpVarsF fa -∗ rtWorld -∗ lxAt G0[7]! src bs o ln -∗
      (∀ f2 o' ln' tk, ⌜Cfg f2 ∧ f2 .RIP = a + 5 ∧ (f2 .GPR)[4]! = G0[4]! - 120 ∧
          ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = (f .GPR)[j]!⌝ -∗
        ppLo G0 n -∗ tokAtX (G0[4]! - 104) src bs tk -∗ cpVarsF fa -∗ rtWorld -∗
        lxAt G0[7]! src bs o' ln' -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo Hb HV HW HL K
  have hp0 := ppS_ge n
  have hp1 := ppS_le n
  have hm : 236 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG : 2008 ≤ G0[4]!.toNat := by omega
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 236 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := lex_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg' hrip' rfl
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hbs
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7, h6] at M
  ihave Htw := (slots_tokW _).1 $$ Hb
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1888) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hsrc Hsp Htw HV HW HL Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%-, Hsp, HV, HW, %o', %ln', %tk, HL, HT⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 236)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %o' %ln' %tk %⟨hcfg2, hrip2, ?_, ?_⟩ Lo HT HV HW HL
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end

end SafeJIT.X86.Sep
