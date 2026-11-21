import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `gen_const` (`src/x86_64/jit.c`): proof of `gen_const_spec`. Three paths compute the
type tag (`r12d`) and the value to load (`rdx`), then join at `0x40cce9` (`xgc_join`): an `LI`
call followed by a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_const`, `0x40ccc0`–`0x40cd4a`. -/
def xgcCode : List Byte :=
  [0x48, 0x89, 0xf0, 0x41, 0x54, 0x48, 0xc1, 0xe8, 0x30, 0x55, 0x89, 0xd5, 0x53, 0x48, 0x89, 0xfb,
   0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x58, 0x41, 0xbc, 0x02, 0x00, 0x00, 0x00, 0x48, 0x3d,
   0xf8, 0xff, 0x00, 0x00, 0x77, 0x2a, 0x48, 0x89, 0xf2, 0x48, 0x89, 0xdf, 0xbe, 0x0b, 0x00, 0x00,
   0x00, 0xe8, 0x8a, 0xf9, 0xff, 0xff, 0x44, 0x89, 0xe1, 0x89, 0xea, 0x48, 0x89, 0xdf, 0xbe, 0x0b,
   0x00, 0x00, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0xe9, 0x54, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x48, 0x01, 0xf0, 0x48, 0x83, 0xf8,
   0x02, 0x45, 0x19, 0xe4, 0x41, 0x83, 0xe4, 0x03, 0xeb, 0xbc, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x89, 0xf6, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xf9, 0xff, 0x48, 0x89, 0xf2, 0x48, 0x09, 0xc2, 0xeb, 0x9f]

theorem xg_li_len (d : Nat) (v : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.LI d v) i s).2.buf.length ≤ s.buf.length + 14 := by
  rw [Jit.jexec_LI]
  have := xg_emitB_len 0 1 0xc7 0 false d 0
  simp only [Jit.liB, List.length_append]
  repeat' split
  all_goals simp_all [Jit.le32]
  all_goals omega

variable [G : EngineGS]

theorem xgcCode_code : textCode ⊢ codeAt 0x40ccc0#64 xgcCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The join point `0x40cce9`: `rdx` holds the value, `r12d` the type, `rbx`/`rbp`/`r12` are
saved at `sp-24`/`sp-16`/`sp-8`. -/
theorem xgc_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {v : BitVec 64} {d : Int} {t : Nat}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40cce9#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h2 : (f .GPR)[2]! = Jit.constVal v) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t)
    (ht : t < 256) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 d)
    (hd0 : 0 ≤ d) (hd : d < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ccc0#64 xgcCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack 11 d t) e.i (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov %rbx,%rdi; mov $0xb,%esi
  xstep Hc
  xstep Hc
  -- call LI
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ccf6#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (d := 11)
    (v := (Jit.constVal v).toInt) hce (by omega) (by xreg; rfl) (by xreg; rw [h2, BitVec.ofInt_toInt])
    (by decide) (by have := @BitVec.le_toInt 64 (Jit.constVal v); simpa using this)
    (by have := @BitVec.toInt_lt 64 (Jit.constVal v); simpa using this) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 d := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hk2 12 (by decide)]; xreg; exact h12
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi h3' h5' h12'
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) e.i s).2 = s1 at *
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 t := by unfold gpr32; exact g12
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %r12d,%ecx; mov %ebp,%edx; mov %rbx,%rdi; mov $0xb,%esi
  xstep Hc
  rw [e12] at hgpr
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact g5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- pop rbx; pop rbp; pop r12
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!, ptsN_eq_bytes 8 (sp - 16) Gr[5]!, ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [h42])
  all_goals try mside
  have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (simp only [h42, hpa])
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (simp only [h42, hpa, hpb])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by xreg; rw [h42, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact gk _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f2 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  rw [show n - 4 + 1 = n - 3 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 3 (by omega) (by omega) $$ [HW P1 P2 P3]
  · rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpa]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [hpb]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
    (m := Jit.storeStack 11 d t) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 11 d t) e.i s1).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1) (rs := 11) (k := d) (t := t)
    hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 d = x; bv_omega)
    (by xreg; generalize BitVec.ofNat 32 t = x; bv_omega) (by decide) hd0 hd ht
    (by have := xg_li_len 11 (Jit.constVal v).toInt e.i s; rw [hs1] at this; omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

set_option maxHeartbeats 16000000 in
spec_holds gen_const_spec := by
  have hm : Jit.jexec (Jit.genConst v d) e.i s =
      Jit.jexec (Jit.storeStack 11 d (if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
        else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN)) e.i
        (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ccc0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgcCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- mov %rsi,%rax
  xstep Hc
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- shr $0x30,%rax
  xstep Hc
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %edx,%ebp
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; cmp $0xfff9,%rax; je
  xstep Hc
  xstep Hc
  have hA : (((Vector.set! Gr 0 Gr[6]!).set! 4 (sp - 8)).set! 0 (Gr[6]! >>> (48#8 &&& 63#8)))[Functions.RAX]! =
      v >>> 48 := by
    rw [show Functions.RAX = 0 from rfl]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; rfl
  rw [hA] at hzf hcf
  generalize hGx : f .GPR = Gx at *
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have x4 : Gx[4]! = sp - 24 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have x3 : Gx[3]! = e.j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h7
  have x5 : Gx[5]!.setWidth 32 = BitVec.ofInt 32 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    generalize BitVec.ofInt 32 d = x; bv_omega
  have x6 : Gx[6]! = v := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h6
  have x0 : Gx[0]! = v >>> 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h6]; rfl
  have x12 : Gx[12]! = Gr[12]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have xk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → Gx[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hx : i ≠ 0 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  xstep Hc
  split at hrip
  · -- `je` taken: an int
    rename_i hz
    have hv : v >>> 48 = 0xFFF9#64 := by
      revert hz; generalize v >>> 48 = x; bv_decide
    rw [show (if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
        else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN) = 1 by rw [if_pos hv]; rfl]
    have e6 : gpr32 f 6 = v.setWidth 32 := by unfold gpr32; rw [hgpr, x6]
    xstep Hc
    rw [e6] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hcv : Jit.constVal v = BitVec.setWidth 64 (BitVec.setWidth 32 v) ||| 18444773748872577024#64 := by
      rw [Jit.constVal, if_pos hv, Jit.INT_BOX, BitVec.or_comm]; rfl
    iapply (xgc_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
      (dq := dq) (pm := pm) (v := v) (d := d) (t := 1) hn hcfg hrip (by xreg; exact x4) hsp hal
      (by rw [← hsp]; exact hn8) (by xreg; exact x3) (by xreg; exact hcv.symm) (by xreg; rfl) (by decide)
      (by xreg; exact x5) hd0 hd hl
      (fun i hi h3 h5 h12 => by
        have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 12 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi h3 h5) hpm)
      $$ Hc HP HW P1 P2 P3 Hr Hk
  · rename_i hz
    have hv : ¬ v >>> 48 = 0xFFF9#64 := by
      intro h; apply hz; rw [h]; rfl
    -- mov $0x2,%r12d; cmp $0xfff8,%rax; ja
    xstep Hc
    xstep Hc
    simp only [show Functions.RAX = 0 from rfl] at hzf hcf
    rw [x0] at hzf hcf
    xstep Hc
    split at hrip
    · -- `ja` taken: a boolean or other NaN-boxed value
      rename_i hja
      have hlt : ¬ v >>> 48 < 0xFFF9#64 := by revert hja hv; generalize v >>> 48 = x; bv_decide
      have hcv : Jit.constVal v = v := by rw [Jit.constVal, if_neg hv]
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
      have e12 : gpr32 f 12 = 0#32 - BitVec.setWidth 32 (BitVec.ofBool ((1688849860263936#64 + v).usubOverflow 2#64)) := by
        unfold gpr32; xreg; rw [x6, BitVec.sub_self]; generalize BitVec.ofBool _ = b; bv_decide
      xstep Hc
      rw [e12] at hgpr
      xstep Hc
      xstep Hc
      by_cases hb : v = Jit.V_TRUE ∨ v = Jit.V_FALSE
      · rw [show (if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
        else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN) = 3 by rw [if_neg hv, if_neg hlt, if_pos hb]; rfl]
        iapply (xgc_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
          (dq := dq) (pm := pm) (v := v) (d := d) (t := 3) hn hcfg hrip (by xreg; exact x4) hsp hal
          (by rw [← hsp]; exact hn8) (by xreg; exact x3) (by xreg; rw [x6, hcv]) (by xreg; unfold Jit.V_TRUE Jit.V_FALSE at hb; revert hb; bv_decide) (by decide)
          (by xreg; exact x5) hd0 hd hl
          (fun i hi h3 h5 h12 => by
            have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 12 := by simp [calleeSaved] at hi; omega
            rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi h3 h5) hpm)
          $$ Hc HP HW P1 P2 P3 Hr Hk
      · rw [show (if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
        else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN) = 0 by rw [if_neg hv, if_neg hlt, if_neg hb]; rfl]
        iapply (xgc_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
          (dq := dq) (pm := pm) (v := v) (d := d) (t := 0) hn hcfg hrip (by xreg; exact x4) hsp hal
          (by rw [← hsp]; exact hn8) (by xreg; exact x3) (by xreg; rw [x6, hcv]) (by xreg; unfold Jit.V_TRUE Jit.V_FALSE at hb; revert hb hlt hv; bv_decide) (by decide)
          (by xreg; exact x5) hd0 hd hl
          (fun i hi h3 h5 h12 => by
            have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 12 := by simp [calleeSaved] at hi; omega
            rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi h3 h5) hpm)
          $$ Hc HP HW P1 P2 P3 Hr Hk

    · -- a double
      rename_i hja
      have hlt : v >>> 48 < 0xFFF9#64 := by revert hja; generalize v >>> 48 = x; bv_decide
      rw [show (if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
        else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN) = 2 by rw [if_neg hv, if_pos hlt]; rfl]
      have hcv : Jit.constVal v = v := by rw [Jit.constVal, if_neg hv]
      xstep Hc
      iapply (xgc_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
        (dq := dq) (pm := pm) (v := v) (d := d) (t := 2) hn hcfg hrip (by xreg; exact x4) hsp hal
        (by rw [← hsp]; exact hn8) (by xreg; exact x3) (by xreg; rw [x6, hcv]) (by xreg; rfl) (by decide)
        (by xreg; exact x5) hd0 hd hl
        (fun i hi h3 h5 h12 => by
          have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 12 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi h3 h5) hpm)
        $$ Hc HP HW P1 P2 P3 Hr Hk

end SafeJIT.X86.Sep
