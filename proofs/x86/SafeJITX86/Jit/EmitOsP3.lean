import SafeJITX86.Jit.EmitOsP2

/-! `emit` (`0x4088c0`): the opcode byte and the prefix bytes. -/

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

theorem xeo_x5 (a c : BitVec 64) (reg rm : Nat) (ha : a.setWidth 32 = BitVec.ofNat 32 reg)
    (hc : c.setWidth 32 = BitVec.ofNat 32 rm) (hreg : reg < 16) (hrm : rm < 16) :
    (BitVec.setWidth 64 ((a.setWidth 32 <<< 3 &&& 0x38#32) ||| (c.setWidth 32 &&& 7#32))).setWidth 8 =
      BitVec.ofNat 8 ((reg % 8) <<< 3 ||| rm % 8) := by
  rw [ha, hc]
  have key : ∀ r, r < 16 → ∀ m, m < 16 →
      (BitVec.setWidth 64 (BitVec.ofNat 32 r <<< 3 &&& 56#32 ||| BitVec.ofNat 32 m &&& 7#32)).setWidth 8 =
        BitVec.ofNat 8 ((r % 8) <<< 3 ||| m % 8) := by decide
  exact key reg hreg rm hrm

theorem xeo_x5_lt (reg rm : Nat) : (reg % 8) <<< 3 ||| rm % 8 < 64 := by
  have h1 : (reg % 8) <<< 3 < 2 ^ 6 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h1 (by omega)

theorem xeo_r8 (c : BitVec 64) (rm : Nat) (hc : c.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16) :
    (BitVec.setWidth 64 (c.setWidth 32 &&& 7#32)).setWidth 32 = BitVec.ofNat 32 (rm % 8) := by
  rw [show (BitVec.setWidth 64 (c.setWidth 32 &&& 7#32)).setWidth 32 = c.setWidth 32 &&& 7#32 by bv_decide, hc]
  have key : ∀ m, m < 16 → BitVec.ofNat 32 m &&& 7#32 = BitVec.ofNat 32 (m % 8) := by decide
  exact key rm hrm

theorem xeo_opc8 (x : BitVec 64) (opc : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 opc) :
    x.setWidth 8 = BitVec.ofNat 8 (opc % 256) := by
  rw [show x.setWidth 8 = (x.setWidth 32).setWidth 8 by bv_decide, h]
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 8000000 in
/-- The opcode byte (`0x408914` / `0x408ab4`) and the r/m operand. -/
theorem xeo12_pO {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {opc reg rm : Nat} {disp : Int} {mem : Bool}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408914#64 ∨ f .RIP = 0x408ab4#64) (h4 : (f .GPR)[4]! = s)
    (hj : Gr[3]! = j) (hr : xpK Gr f)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc)
    (hl : bs.length + 7 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ BitVec.ofNat 8 (opc % 256) ::
        xeoPM mem ((reg % 8) <<< 3 ||| rm % 8) (rm % 8) disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  rcases hrip with hrip | hrip
  · ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
    ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
    rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    all_goals try pside
    xeo_norm
    xstep Hc with Hpb (v := b)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    xeo_norm
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave Hlen := ptsN_of_bytes $$ Hlen
    iapply xeo12_sO1 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact cs_sext_ofNat (by omega))
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (fun i hi => by
        rw [← hr i hi]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
      (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
    iapply xeo12_pMem (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hc2 hr2 h42
      (by simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk2
      (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact xeo_x5 _ _ _ _ h5 h13 hreg hrm) (xeo_x5_lt reg rm)
      (by simp (disch := decide) only [vector_set!_getElem!_ne, h12]) hd1 hd2
      (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact xeo_r8 _ _ h13 hrm) (Nat.mod_lt _ (by decide))
      (by simp (disch := decide) only [vector_set!_getElem!_ne, h14])
      (by simp; omega) $$ Hc HR HΦ Hs HW HB
    rw [xeo_opc8 _ _ h15, List.append_assoc, List.singleton_append]
    iexact K
  · ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
    ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
    rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    all_goals try pside
    xeo_norm
    xstep Hc with Hpb (v := b)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    xeo_norm
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave Hlen := ptsN_of_bytes $$ Hlen
    iapply xeo12_sO2 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact cs_sext_ofNat (by omega))
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (fun i hi => by
        rw [← hr i hi]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
      (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
    iapply xeo12_pMem (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hc2 hr2 h42
      (by simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk2
      (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact xeo_x5 _ _ _ _ h5 h13 hreg hrm) (xeo_x5_lt reg rm)
      (by simp (disch := decide) only [vector_set!_getElem!_ne, h12]) hd1 hd2
      (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact xeo_r8 _ _ h13 hrm) (Nat.mod_lt _ (by decide))
      (by simp (disch := decide) only [vector_set!_getElem!_ne, h14])
      (by simp; omega) $$ Hc HR HΦ Hs HW HB
    rw [xeo_opc8 _ _ h15, List.append_assoc, List.singleton_append]
    iexact K

end SafeJIT.X86.Sep
