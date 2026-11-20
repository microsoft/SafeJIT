/-
`guard_int`: the tail (`0x40ca75`–`0x40caa1`): `emit(movsxd r, r)` and the epilogue.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGuardIntC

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

theorem xgi_sw {r : Nat} (hr : r < 16) : BitVec.setWidth 32 (BitVec.ofNat 64 r) = BitVec.ofNat 32 r := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 8000000 in
theorem xgi_tl {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {S j ra : Addr} {dq' : DFrac} {pm' : Perm}
    {os : OS} {bs : List Byte} {k r : Nat}
    (hf : xgiR (S - 16) j k r f) (hrip : f .RIP = 0x40ca75#64) (hal : (S - 16).toNat % 16 = 8)
    (hsl : 344 ≤ (S - 16).toNat) (hr : r < 16) (hl : bs.length + 16 < 2 ^ 29) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40ca50#64 xgiCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 16 - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesAt (S - 48) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (S - 40) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (S - 32) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (S - 24) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (S - 16) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesAt (S - 8) rwPerm (bytesOf 8 Gr[15]!) -∗
      bytesQ S dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr S ra f'⌝ -∗ slots (S - 16 - 336) 37 -∗ slots (S - 48) 6 -∗ xjOs os -∗
        xjBuf j (bs ++ xgiMB r) -∗ bytesQ S dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h13, h12⟩ := hf
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB S0 S1 S2 S3 S4 S5 Hra K
  ihave ⟨Hs, Sa, Sd⟩ := (xgi_open (S - 16) (S - 16 - 56) 35 1 rfl (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%v0, Pa⟩, -⟩ := slots_succ.1 $$ Sa
  ihave ⟨⟨%v1, Pd⟩, -⟩ := slots_succ.1 $$ Sd
  rw [ptsN_eq_bytes 8 (S - 16 - 48) v1, ptsN_eq_bytes 8 (S - 16 - 56) v0]
  xstep Hc with Pd writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4, show S - 16 - 40 - 8 = S - 16 - 48 by bv_omega])
  all_goals try mside
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 r := by
    simp only [gpr32]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12]
    exact xgi_sw hr
  xstep Hc
  rw [hx12] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc with Pa writes (bytesOf 8 G0[12]!)
  all_goals try (rw [h4, show S - 16 - 40 - 8 - 8 = S - 16 - 56 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  iapply xgi_ec (E := E) (Φ := Φ) (pm := pm) (os := os) (pfx := 0) (w := 1) (opc := 0x63) (reg := r)
    (rm := r) (mem := false) (disp := 0) (Or.inl rfl) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)
    hal hsl
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [h12]; exact xgi_sw hr) (by decide)
    (by omega) (by omega) (by omega) hr hr (by omega) (by omega) hl
    $$ Hc HR HΦ Hs Pa Pd HW HB
  iintro %f3 %⟨c3, r3, q43, -⟩ Hs Pa Pd HW HB
  have r3' : f3 .RIP = 0x40ca93#64 := by rw [r3]; rfl
  clear hgpr hcfg hrip r3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc with S0 (v := Gr[3]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 = S - 48 by bv_omega])
  all_goals try mside
  xstep Hc with S1 (v := Gr[5]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 = S - 40 by bv_omega])
  all_goals try mside
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 + 8 = S - 32 by bv_omega])
  all_goals try mside
  xstep Hc with S3 (v := Gr[13]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 + 8 + 8 = S - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S4 (v := Gr[14]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 + 8 + 8 + 8 = S - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S5 (v := Gr[15]!)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 + 8 + 8 + 8 + 8 = S - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [q43, show S - 16 - 56 + 24#64 + 8 + 8 + 8 + 8 + 8 + 8 = S by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr S ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q43]; bv_omega
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave Pa := slots_of_ptsN $$ Pa
  ihave Pd := slots_of_ptsN $$ Pd
  ihave P2 := slots_cat 1 1 (by bv_omega) $$ Pa Pd
  ihave Hs := slots_cat 35 2 (by bv_omega) $$ Hs P2
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave SS := slots_cat 1 1 (b := S - 40) (by bv_omega) $$ S0 S1
  ihave SS := slots_cat 2 1 (b := S - 32) (by bv_omega) $$ SS S2
  ihave SS := slots_cat 3 1 (b := S - 24) (by bv_omega) $$ SS S3
  ihave SS := slots_cat 4 1 (b := S - 16) (by bv_omega) $$ SS S4
  ihave SS := slots_cat 5 1 (b := S - 8) (by bv_omega) $$ SS S5
  ihave HB := xea_cv (P := xjBuf j (bs ++ Jit.emitB 0 1 0x63 r false r 0)) (Q := xjBuf j (bs ++ xgiMB r)) rfl $$ HB
  iapply K $$ %f %hret Hs SS HW HB Hra

end SafeJIT.X86.Sep
