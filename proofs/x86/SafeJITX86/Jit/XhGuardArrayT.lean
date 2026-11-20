/-
`guard_array`: the type-tag guard's `mov r11d, [rdi]; cmp r11d, 1` block (`0x40d2e0`–`0x40d33e`).
-/
import SafeJITX86.Jit.XhGuardArraySh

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
/-- The second `call emit` of the tag block (`0x40d31a`), with `rsp = sp - 72` (the first call's
arguments are still on the stack). -/
theorem xga_ec2 {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte} {a : BitVec 64}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int} {va vd : BitVec 64}
    (ha : a = 0x40d31a#64)
    (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 33 -∗
      ptsN (sp - 72) (.own 1) rwPerm 8 va -∗ ptsN (sp - 64) (.own 1) rwPerm 8 vd -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = sp - 72 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 336) 33 -∗ ptsN (sp - 72) (.own 1) rwPerm 8 va -∗ ptsN (sp - 64) (.own 1) rwPerm 8 vd -∗
        xjOs os -∗ xjBuf j (bs ++ Jit.emitB pfx w opc reg mem rm disp) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Pa Pd Hos HB K
  ihave ⟨Hs, S64⟩ := (slots_split (b := sp - 80) 32 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 304) 4 28 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S64
  rw [ptsN_eq_bytes 8 (sp - 80) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  subst ha; (
  simp only [BitVec.reduceAdd] at hra1
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4, show sp - 72 - 8 = sp - 80 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 80 := by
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
  rw [h4c, show sp - 80 - 224 = sp - 304 by bv_omega, show sp - 80 + 8#64 = sp - 72 by bv_omega,
    show sp - 80 + 16#64 = sp - 64 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos HB H0 Pa Pd
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HB, Pa, Pd⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 4 28 (by bv_omega) $$ Hs6 Hs
  ihave Hs := slots_cat 32 1 (by bv_omega) $$ Hs H0
  iapply K $$ %f2 %⟨hcfg2, by rw [hrip2]; rfl, by rw [h42]; bv_omega, fun i hi => by
      rw [hk2 i hi, hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩
    Hs Pa Pd Hos HB)

/-- After the tag block (`0x40d33e`). -/
def xgaJ3 (sp j : Addr) (G0 : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x40d33e#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧
    ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!

set_option maxHeartbeats 4000000 in
theorem xga_j3 {G0 : Vector (BitVec 64) 16} {f : Regs} {sp j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d334#64) (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xgaJ3 sp j G0 f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [1#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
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
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try (rw [hl])
  all_goals try pside
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (1#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h0, h2])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  have hJ : xgaJ3 sp j G0 f := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h4]
    · simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3]
    intro i hi
    rw [← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  iapply K $$ %f %hJ Hlen Bc


variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The `put8(j, 1)` (`0x40d31f`, after the second `emit` returned; pops both calls' arguments). -/
theorem xga_s3 {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d31f#64) (h4 : (f .GPR)[4]! = sp - 72) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaJ3 sp j G0 f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ [1#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  have e3 := hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 40 := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := (fun i hi => by
      rw [← hk i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne])
  clear hgpr e1 e2 e3
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    have hgo : ∀ (f' : Regs) (nc : Nat), Cfg f' → f' .RIP = 0x40d459#64 → (f' .GPR)[4]! = sp - 40 →
        (f' .GPR)[3]! = j → (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nc → (f' .GPR)[6]! = BitVec.ofNat 64 nc →
        (∀ i ∈ calleeSaved, (f' .GPR)[i]! = G0[i]!) → bs.length < nc → nc ≤ max 4096 (2 * (bs.length + 1)) →
        nc < 2 ^ 31 →
        ⊢ □ codeAt (4234336#64) xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
          slots (sp - 336) 37 -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
          ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
          ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗ gbuf b bs.length bs -∗
          (∀ f', ⌜xgaJ3 sp j G0 f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ [1#8]) -∗
            WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }} := by
      intro f' nc c1 r1 q4 q3 q2 q6 qk qn qn2 qn3
      iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
      iapply xga_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (code := bs) (nc := nc)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) c1 r1 q4 hsl q3 q2 q6 qn qn3 $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
      iintro %f2 %b2 %⟨c2, r2, q42, q02, q22, qk2⟩ Hs HW Hpb Hlen Hcap Bc
      ihave K := (xp_close_grow (P := xgaJ3 sp j G0)
        (Ψ := fun f' => iprop(WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})) (y := 1#8) (nc := nc) qn2 hl) $$ K
      iapply xga_j3 (G0 := G0) (b := b2) (cap := nc) (code := bs) c2 r2 q42
        (by rw [qk2 3 (by decide), q3]) q02 q22 (fun i hi => by rw [qk2 i hi, qk i hi]) qn qn3 $$ Hc Hlen Bc
      iintro %f3 %hJ Hlen Bc
      iapply K $$ %f3 %b2 %hJ Hs HW Hpb Hlen Hcap Bc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply hgo f 4096 hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    · have h' : (BitVec.ofNat 32 bs.length == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [h'] at hrip
      rw [if_neg (by decide)] at hrip
      have hx3 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by unfold gpr32 at hx ⊢; rw [hgpr]; exact hx
      xstep Hc
      rw [hx3] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply hgo f (2 * bs.length) hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xgaJ3 sp j G0)
      (Ψ := fun f' => iprop(WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}))
      (y := 1#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xga_j3 (G0 := G0) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [← hkr i hi]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
      (by omega) (by omega) $$ Hc Hlen Bc K

end SafeJIT.X86.Sep
