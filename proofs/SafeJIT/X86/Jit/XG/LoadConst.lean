import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `load_const` (`src/x86_64/jit.c`): proof of `load_const_spec`. No frame: `rdx` becomes
`constVal v` (re-boxing a boxed int from its low 32 bits), then a tail call to `LI`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_const`, `0x40cad0`–`0x40caf3`. -/
def xlcCode : List Byte :=
  [0x48, 0x89, 0xd0, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x75, 0x0f, 0x48,
   0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf9, 0xff, 0x89, 0xd2, 0x48, 0x09, 0xc2, 0xe9, 0xbd,
   0xfc, 0xff, 0xff]

variable [G : EngineGS]

theorem xlcCode_code : textCode ⊢ codeAt 0x40cad0#64 xlcCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds load_const_spec := by
  have hm : Jit.jexec (Jit.loadConst rd v) e.i s = Jit.jexec (Jit.LI rd (Jit.constVal v).toInt) e.i s := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cad0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xlcCode_code) $$ HP
  -- mov %rdx,%rax; shr $0x30,%rax; cmp $0xfff9,%rax; jne
  xstep Hc
  xstep Hc
  xstep Hc
  have hA : (Gr.set! 0 (Gr[2]! >>> (48#8 &&& 63#8)))[Functions.RAX]! = v >>> 48 := by
    rw [show Functions.RAX = 0 from rfl]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; rfl
  rw [hA] at hzf hcf
  generalize hGx : f .GPR = Gx at *
  have x2 : Gx[2]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h2
  have x4 : Gx[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have x6 : Gx[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have x7 : Gx[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have xk : ∀ i ∈ calleeSaved, Gx[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  xstep Hc
  -- the tail call, with `rdx = constVal v`
  have tail : ∀ (f2 : Regs), Cfg f2 → f2 .RIP = &LI#64 → (f2 .GPR)[4]! = Gr[4]! →
      (f2 .GPR)[6]! = Gr[6]! → (f2 .GPR)[7]! = Gr[7]! → (f2 .GPR)[2]! = Jit.constVal v →
      (∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]!) →
      ⊢ gP e Φ -∗ xgW e n Gr[4]! s -∗ bytesQ Gr[4]! dq pm (qword ra) -∗
        retK E Φ Gr[4]! ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
          xgW e n Gr[4]! (Jit.jexec (Jit.LI rd (Jit.constVal v).toInt) e.i s).2)) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro f2 hcfg2 hrip2 h42 h62 h72 h22 hcs
    iintro #HP HW Hr Hk
    have hce : XGC e f2 &LI#64 := ⟨hcfg2, hrip2, by rw [h42]; exact hal, by rw [h72]; exact h7⟩
    ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s) (d := rd)
      (v := (Jit.constVal v).toInt) hce (by omega) (by rw [h62]; exact h6)
      (by rw [h22, BitVec.ofInt_toInt]) hrd
      (by have := @BitVec.le_toInt 64 (Jit.constVal v); simpa using this)
      (by have := @BitVec.toInt_lt 64 (Jit.constVal v); simpa using this) (by omega)
    iapply (xgspec_tail (G0 := Gr) (ra := ra) (dq' := dq) (pm' := pm) h42 hcs hpm) $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  split at hrip
  · -- not a boxed int
    rename_i hz
    have hv : ¬ v >>> 48 = 0xFFF9#64 := by
      revert hz; generalize v >>> 48 = x; bv_decide
    have hcv : Jit.constVal v = v := by rw [Jit.constVal, if_neg hv]
    xstep Hc
    iapply (tail f hcfg hrip (by rw [hgpr]; exact x4) (by rw [hgpr]; exact x6) (by rw [hgpr]; exact x7)
      (by rw [hgpr, x2, hcv]) (fun i hi => by rw [hgpr]; exact xk i hi)) $$ HP HW Hr Hk
  · rename_i hz
    have hv : v >>> 48 = 0xFFF9#64 := by
      revert hz; generalize v >>> 48 = x; bv_decide
    xstep Hc
    have e2 : gpr32 f 2 = v.setWidth 32 := by
      unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [x2]
    xstep Hc
    rw [e2] at hgpr
    xstep Hc
    xstep Hc
    have hcv : Jit.constVal v = BitVec.setWidth 64 (BitVec.setWidth 32 v) ||| 18444773748872577024#64 := by
      rw [Jit.constVal, if_pos hv, Jit.INT_BOX, BitVec.or_comm]; rfl
    iapply (tail f hcfg hrip (by xreg; exact x4) (by xreg; exact x6) (by xreg; exact x7)
      (by xreg; exact hcv.symm)
      (fun i hi => by
        have hx : i ≠ 0 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi)) $$ HP HW Hr Hk

end SafeJIT.X86.Sep
