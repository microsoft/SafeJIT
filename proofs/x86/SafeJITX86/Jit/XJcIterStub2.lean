import SafeJITX86.Jit.XJcIterStub1
import SafeJITX86.Jit.PutBase

/-! # One iteration of `jit_compile`'s main loop: the deopt stub, part 2

`0x40bd47` → `0x40bd6e`: `LI(j, RAX, pc)` and `LI(j, RCX, fn->depth[pc])`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xji_halfs_get {a : Addr} {pm : Perm} (hs : List (BitVec 16)) (i : Nat) (h : i < hs.length) :
    bytesQ a .discard pm (halfsBytes hs) ⊢
      bytesQ (a + BitVec.ofNat 64 (2 * i)) .discard pm (bytesOf 2 hs[i]) := by
  have hsp : halfsBytes hs = halfsBytes (hs.take i) ++ bytesOf 2 hs[i] ++ halfsBytes (hs.drop (i + 1)) := by
    have e : hs = hs.take i ++ hs[i] :: hs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    calc halfsBytes hs = halfsBytes (hs.take i ++ hs[i] :: hs.drop (i + 1)) := congrArg _ e
      _ = _ := by simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hA : (halfsBytes (hs.take i)).length = 2 * i := by
    rw [hB_length]; simp; omega
  rw [hsp]
  iintro H
  ihave ⟨HA, -⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨-, HB⟩ := (bytesQ_append _ _ a).1 $$ HA
  rw [hA]
  iexact HB

theorem xji_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB
  split
  · split <;> simp [SafeJIT.X86.Jit.le32]
  split
  · have := xp_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]
    simp [SafeJIT.X86.Jit.le32]; omega
  · simp [SafeJIT.X86.Jit.le32]

omit G in
theorem xji_sext16 (w : BitVec 16) : BitVec.signExtend 64 w = BitVec.ofInt 64 w.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have := BitVec.toInt_lt (x := w); have := BitVec.le_toInt (x := w)
  rw [Int.bmod_eq_of_le] <;> simp at * <;> omega

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- The second `LI` call (`0x40bd69`). -/
theorem xji_licall {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S : Addr}
    {bs : List Byte} {d : Nat} {v : Int} {w0 : BitVec (8 * 8)}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bd69#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h7 : (g .GPR)[7]! = S + 0x60#64)
    (h6 : (g .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d) (h2 : (g .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x40bce0#64 xjiStCode -∗ slots (S - 312#64) 38 -∗
      bytesQ (S - 8#64) (.own 1) rwPerm (bytesOf 8 w0) -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bd6e#64 ∧ (g' .GPR)[4]! = S ∧
          ∀ i ∈ calleeSaved, (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗ xjBuf (S + 0x60#64) (bs ++ Jit.liB d v) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs38 H0 Hos Hbuf K
  generalize hG : g .GPR = G0 at *
  have hs8 : G0[4]! - 8 = S - 8#64 := by rw [h4]; rfl
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40bd6e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have M := li_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := bs) (d := d) (v := v) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2])
    hd hv1 hv2 hl
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 8#64 - 304 = S - 312#64 by bv_omega] at M
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs38 Hos Hbuf H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3'⟩ ⟨Hs38, Hos, Hbuf⟩ H0
  subst hra2
  ihave H0 := xji_slot $$ H0
  iapply K $$ %f3 %⟨hcfg3, hrip3, by rw [h43]; bv_omega, fun i hi => (hk3' i hi).trans (hk i hi)⟩ [Hs38 H0] Hos Hbuf
  iapply (slots_split (b := S - 8#64) 38 1 (by bv_omega)).2
  iframe

set_option maxHeartbeats 8000000 in
/-- The stub's two `LI`s (`0x40bd47` → `0x40bd6e`). -/
theorem xji_st2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p : Addr}
    {fi : FnInfo} {bs : List Byte} {pc : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bd47#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h14 : (g .GPR)[14]! = p)
    (hpc : pc < fi.fc.len) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ codeAt 0x40bce0#64 xjiStCode -∗ slots (S - 312#64) 39 -∗
      xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bd6e#64 ∧ (g' .GPR)[4]! = S ∧
          ∀ i ∈ calleeSaved, (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.liB 0 pc ++ Jit.liB 1 (fi.fc.depthAt pc)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn #Hc Hs Hos Hbuf K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, -, -, -, #Hdp, -, -, -, -, #Hdep, -⟩
  have hdl : fi.fc.depth.length = fi.fc.len := hwf.1.2.2.2.2.1
  have hlen : fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave #Hd := xji_halfs_get (a := fi.depthP) (pm := rwPerm) fi.fc.depth pc (by omega) $$ Hdep
  ihave ⟨Hs38, Hs1⟩ := (slots_split (b := S - 8#64) 38 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bd56#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := li_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := bs) (d := 0) (v := (pc : Int)) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
        rw [BitVec.ofInt_natCast])
    (by decide) (by omega) (by omega) (by omega)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 8#64 - 304 = S - 312#64 by bv_omega] at M
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs38 Hos Hbuf H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs38, Hos, Hbuf⟩ H0
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have h13' : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hk2' 13 (by simp [calleeSaved]), h13]
  have h14' : (f2 .GPR)[14]! = p := by
    rw [hk2' 14 (by simp [calleeSaved]), h14]
  clear hk2 hk1 h4c hs8 e1 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (p + 64#64) fi.depthP]
  xstep Hc with Hdp (v := fi.depthP)
  all_goals try rw [h14']
  all_goals try pside
  xstep Hc
  xstep Hc
  have e3 := hgpr
  have hpc2 : pc < fi.fc.depth.length := by omega
  have ha : fi.depthP + BitVec.ofNat 64 (2 * pc) = fi.depthP + BitVec.ofNat 64 pc <<< 1#2 := by
    rw [BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [ha]
  xstep Hc with Hd (v := fi.fc.depth[pc])
  all_goals try rw [h13']
  · have := (huser 0 (by simp [bytesOf])).canonical
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact hdat.loadW hfit
  · have := hdat.readable hfit rfl (n := 2) (off := 0) (by simp [bytesOf])
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hd : (fi.fc.depthAt pc) = fi.fc.depth[pc].toInt := by
    unfold FnCode.depthAt; rw [if_pos hpc]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc2]
  have hl2 := xji_liB_len 0 pc
  have hk3 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact this
  rw [← bytesOf_qword]
  iapply xji_licall (d := 1) (v := fi.fc.depthAt pc) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']) hS hsl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hd, xji_sext16])
    (by decide)
    (by rw [hd]; have := BitVec.le_toInt (x := fi.fc.depth[pc]); simp at this; omega)
    (by rw [hd]; have := BitVec.toInt_lt (x := fi.fc.depth[pc]); simp at this; omega)
    (by simp only [List.length_append]; omega) $$ HR HΦ Hc Hs38 H0 Hos Hbuf
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3'⟩ Hs Hos Hbuf
  iapply K $$ %f3 %⟨hcfg3, hrip3, h43, fun i hi => (hk3' i hi).trans (hk3 i hi)⟩ Hs Hos Hbuf
end

end SafeJIT.X86.Sep
