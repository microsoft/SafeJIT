/-
`guard_array`: the calls to `emit` (with two stacked arguments) and the `xrealloc` growth
blocks of the inlined `put8`s.
-/
import SafeJITX86.Jit.XhGuardArrayBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- A `call emit` of the body, with `rsp = sp - 56` and the two stacked arguments at
`sp - 56` / `sp - 48`. -/
theorem xga_ec {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte} {a : BitVec 64}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int} {va vd : BitVec 64}
    (ha : a = 0x40d19c#64 ∨ a = 0x40d1da#64 ∨ a = 0x40d24b#64 ∨ a = 0x40d2fc#64 ∨ a = 0x40d31a#64)
    (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = sp - 56)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 35 -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 va -∗ ptsN (sp - 48) (.own 1) rwPerm 8 vd -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = sp - 56 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 336) 35 -∗ ptsN (sp - 56) (.own 1) rwPerm 8 va -∗ ptsN (sp - 48) (.own 1) rwPerm 8 vd -∗
        xjOs os -∗ xjBuf j (bs ++ Jit.emitB pfx w opc reg mem rm disp) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Pa Pd Hos HB K
  ihave ⟨Hs, S64⟩ := (slots_split (b := sp - 64) 34 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 288) 6 28 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S64
  rw [ptsN_eq_bytes 8 (sp - 64) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> (
  simp only [BitVec.reduceAdd] at hra1
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4, show sp - 56 - 8 = sp - 64 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (j := j) (bs := bs) (pfx := pfx) (w := w)
    (opc := opc) (reg := reg) (rm := rm) (mem := mem) (disp := disp) hcfg hrip rfl rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h9)
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
  rw [h4c, show sp - 64 - 224 = sp - 288 by bv_omega, show sp - 64 + 8#64 = sp - 56 by bv_omega,
    show sp - 64 + 16#64 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos HB H0 Pa Pd
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HB, Pa, Pd⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 6 28 (by bv_omega) $$ Hs6 Hs
  ihave Hs := slots_cat 34 1 (by bv_omega) $$ Hs H0
  iapply K $$ %f2 %⟨hcfg2, by rw [hrip2]; rfl, by rw [h42]; bv_omega, fun i hi => by
      rw [hk2 i hi, hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩
    Hs Pa Pd Hos HB)

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The common `xrealloc` tail of a `put8` growth path (`rsp = sp - 40`, new capacity `nc` in
`edx`/`rsi`), jumping back to the store at `t`. -/
theorem xga_xr {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {code : List Byte} {nc : Nat} {wc : BitVec 32}
    {a t : BitVec 64}
    (ha : (a = 0x40d3de#64 ∧ t = 0x40d1b4#64) ∨ (a = 0x40d3b6#64 ∧ t = 0x40d1f2#64) ∨
      (a = 0x40d459#64 ∧ t = 0x40d334#64))
    (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = sp - 40) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hn : code.length < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜Cfg f' ∧ f' .RIP = t ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[0]! = b' ∧
          (f' .GPR)[2]! = BitVec.ofNat 64 code.length ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 336) 37 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc code -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, S48⟩ := (slots_split (b := sp - 48) 36 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs18, Hs⟩ := (slots_split (b := sp - 192) 18 18 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ S48
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (sp - 48) w1]
  have hx : gpr32 f 2 = BitVec.ofNat 32 nc := by simp only [gpr32, hG]; exact h2
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 12#64 := ⟨_, rfl⟩
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  simp only [BitVec.reduceAdd] at hra1
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have e1 := hgpr
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = b := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne])
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 48 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 18 (by bv_omega) $$ Hs18 Hs
  ihave Hs := slots_cat 36 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  subst hb2
  iapply K $$ %f %(G2[0]!) %⟨hcfg, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne],
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega),
    fun i hi => by
      rw [hgpr]
      have := hk2 i hi; have := hk1 i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> simp_all⟩
    Hs HW Hpb Hlen Hcap Bc)

end SafeJIT.X86.Sep
