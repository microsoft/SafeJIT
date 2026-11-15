import SafeJITX86.Sep.Free
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def callocCode : List Byte :=
  [0x48, 0x85, 0xf6, 0x74, 0x08, 0x48, 0x89, 0xf0, 0x48, 0xf7, 0xe7, 0x70, 0x09, 0x48, 0x0f, 0xaf,
   0xfe, 0xe9, 0x2a, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0xc3]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

omit G in
theorem MRet_mono {G Gr : Vector (BitVec 64) 16} {sp ra : Addr} {f' : Regs} {v : Addr}
    (h : MRet G sp ra f' v) (hg : ∀ i ∈ [3, 5, 12, 13, 14, 15], G[i]! = Gr[i]!) :
    MRet Gr sp ra f' v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi => (h.2.2.2.2 i hi).trans (hg i hi)⟩

set_option maxHeartbeats 4000000 in
/-- `calloc`'s tail (`0x40f9bd`): RDI *= RSI and jump to `malloc`. -/
theorem calloc_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {os : OS} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40f9bd#64) (hpr' : pm'.r = true)
    (hr : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x40f9b0#64 callocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗ allocInv -∗ osIs os -∗
      errno -∗ slots (Gr[4]! - 32) 4 -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
      mallocK E Φ Gr[4]! ra (Gr[7]! * Gr[6]!).toNat os dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h4 := hr 4 (by decide) (by decide)
  have h6 := hr 6 (by decide) (by decide)
  have h7 := hr 7 (by decide) (by decide)
  generalize hG : f .GPR = G at *
  iintro #Hc #Hm #Hz #Hy HA Hos He Hs Hr K
  xstep Hc; xstep Hc
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra) (dq' := dq') hcfg hrip hpr'
  have e4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have e7 : (f .GPR)[7]! = Gr[7]! * Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h7, h6]
  rw [e4, e7] at M
  iapply M $$ Hm Hz Hy HA Hos He Hs Hr
  iintro %f' %v %hret Hv HA Hs Hos He Hr
  iapply K $$ %f' %v %(MRet_mono hret ?_) Hv HA Hs Hos He Hr
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;>
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact hr _ (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`calloc(n, m)`** (`0x40f9b0`): `malloc(n * m)`, or `0` on overflow. -/
theorem calloc_spec {f : Regs} {os : OS} (hcfg : Cfg f) (hrip : f .RIP = 0x40f9b0#64)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40f9b0#64 callocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗ allocInv -∗ osIs os -∗
      errno -∗ slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      mallocK E Φ (f .GPR)[4]! ra ((f .GPR)[7]!.toNat * (f .GPR)[6]!.toNat) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Hm #Hz #Hy HA Hos He Hs Hr K
  xstep Hc; xstep Hc
  by_cases hm : Gr[6]! = 0
  · rw [if_pos (by rw [hm]; decide)] at hrip
    have e : (Gr[7]! * Gr[6]!).toNat = Gr[7]!.toNat * Gr[6]!.toNat := by rw [hm]; simp
    iapply (calloc_tail hcfg hrip hpr' (fun i _ _ => by rw [hgpr])) $$ Hc Hm Hz Hy HA Hos He Hs Hr
    rw [e]; iexact K
  rw [if_neg (by rw [show (Gr[6]! == 0) = false by simpa using hm]; decide)] at hrip
  xstep Hc; xstep Hc; xstep Hc
  by_cases hov : BitVec.extractLsb' 64 64 (BitVec.setWidth 128 Gr[6]! * BitVec.setWidth 128 Gr[7]!) = 0
  · rw [if_pos hov, if_neg (by decide)] at hrip
    iapply (calloc_tail hcfg hrip hpr' (fun i a b => by
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne])) $$ Hc Hm Hz Hy HA Hos He Hs Hr
    have e : (Gr[7]! * Gr[6]!).toNat = Gr[7]!.toNat * Gr[6]!.toNat := by
      rw [BitVec.mul_comm, mulhu_zero hov, Nat.mul_comm]
    rw [e]; iexact K
  rw [if_neg hov, if_pos rfl] at hrip
  xstep Hc
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %0 %⟨hcfg, hrip, ?_, ?_, ?_⟩ [] HA Hs Hos He Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  · ileft; ipureintro; rfl
end
end SafeJIT.X86.Sep
