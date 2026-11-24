import SafeJIT.X86.Jit.XG.IcCheckE
import SafeJIT.X86.Jit.XG.Q5IcCheckRet
import SafeJIT.X86.Sep.PrintfBase

/-! `gen_ic_check` (`src/x86_64/jit.c`): proof of `gen_ic_check_spec`. The prologue saves the
callee-saved registers and spills `ic` to the frame, then `tag_of` is called and the segments
`xicc_c1` … `xicc_c7` (with the inlined `put32` loop and `put8` sites) run; the epilogue stores the
third miss branch and returns `3`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `Jit.genIcCheck` after `tagOf`, in the form produced by the segments. -/
def xiccRest (obj ic : Nat) (i : Jit.JIn) (T1 : Jit.JS) : List Nat × Jit.JS :=
  let T2 := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i T1).2
  let T3 : Jit.JS := { T2 with buf := T2.buf ++ Jit.le32 0xfffc#32 }
  let B1 := Jit.jexec (Jit.branchFwd (some 5)) i T3
  let T5 := (Jit.jexec (Jit.emit 0 1 0xc1 4 false 11 0) i (Jit.jexec (Jit.emit 0 1 0x89 obj false 11 0) i B1.2).2).2
  let T6 : Jit.JS := { T5 with buf := T5.buf ++ [0x10#8] }
  let T7 := (Jit.jexec (Jit.emit 0 1 0xc1 5 false 11 0) i T6).2
  let T8 : Jit.JS := { T7 with buf := T7.buf ++ [0x10#8] }
  let T10 := (Jit.jexec (Jit.emit 0 0 0x83 7 false 10 0) i (Jit.jexec (Jit.emit 0 0 0x8b 10 true 11 0) i T8).2).2
  let T11 : Jit.JS := { T10 with buf := T10.buf ++ [0x04#8] }
  let B2 := Jit.jexec (Jit.branchFwd (some 5)) i T11
  let T12 := (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 8) i B2.2).2
  let T13 := (Jit.jexec (Jit.emit 0 1 0x8b 1 true ic 0) i T12).2
  let B3 := Jit.jexec (Jit.branchFwd (some 5)) i (Jit.jexec (Jit.emit 0 1 0x39 1 false 10 0) i T13).2
  ([B1.1, B2.1, B3.1], B3.2)

theorem xicc_hm (obj ic : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genIcCheck obj ic) i s = xiccRest obj ic i (Jit.jexec (Jit.tagOf obj) i s).2 := by
  have hA : Jit.ALUI 7 0 11 Jit.TAG_OBJ =
      (do Jit.emit 0 0 0x81 7 false 11 0; Jit.put32 0xfffc#32) := by
    simp [Jit.ALUI, Jit.TAG_OBJ]
  have hB : Jit.ALUI 7 0 10 Jit.OBJ_OBJECT =
      (do Jit.emit 0 0 0x83 7 false 10 0; Jit.put8 0x04#8) := by
    simp [Jit.ALUI, Jit.OBJ_OBJECT]
  simp only [Jit.genIcCheck, hA, hB, Jit.jexec_bind, Jit.SHIFTI, Jit.LOAD32, Jit.LOAD, Jit.ALU, Jit.MOV,
    Jit.jexec_put8, Jit.jexec_put32, Jit.jexec_pure, xiccRest, Jit.CC_NE, Jit.T0, Jit.T1, Jit.R10, Jit.R11, Jit.RCX,
    Jit.SH_SHL, Jit.SH_SHR, Jit.AR_TYPE, Jit.OB_SHAPE, Jit.IC_SHAPE, Jit.ALU_CMP]
  rfl


variable [G : EngineGS]

theorem xicc_miss_open {miss : Addr} :
    anyBytes miss 12 ⊢ ∃ w0 w1 w2 : BitVec 32, ptsN miss (.own 1) rwPerm 4 w0 ∗
      ptsN (miss + 4#64) (.own 1) rwPerm 4 w1 ∗ ptsN (miss + 8#64) (.own 1) rwPerm 4 w2 := by
  unfold anyBytes
  iintro ⟨%bs, %hl, H⟩
  obtain ⟨w0, h0⟩ := bytesOf_surj (n := 4) (bs := bs.take 4) (by simp [hl])
  obtain ⟨w1, h1⟩ := bytesOf_surj (n := 4) (bs := (bs.drop 4).take 4) (by simp [hl])
  obtain ⟨w2, h2⟩ := bytesOf_surj (n := 4) (bs := bs.drop 8) (by simp [hl])
  have hb : bs = bytesOf 4 w0 ++ (bytesOf 4 w1 ++ bytesOf 4 w2) := by
    have e : List.drop 4 bs = List.take 4 (List.drop 4 bs) ++ List.drop 8 bs := by
      rw [show (8 : Nat) = 4 + 4 from rfl, ← List.drop_drop]; exact (List.take_append_drop _ _).symm
    rw [h0, h1, h2, ← e]; exact (List.take_append_drop _ _).symm
  rw [hb]
  ihave ⟨H0, H⟩ := (bytesQ_append _ _ miss).1 $$ H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  iexists w0, w1, w2
  simp only [ptsN_eq_bytes, bytesOf_length]
  rw [show miss + 4#64 + 4#64 = miss + 8#64 by bv_omega]
  iframe

theorem xicc_miss_close {miss : Addr} {a b c : BitVec 32} :
    ptsN miss (.own 1) rwPerm 4 a ∗ ptsN (miss + 4#64) (.own 1) rwPerm 4 b ∗
      ptsN (miss + 8#64) (.own 1) rwPerm 4 c ⊢ bytesAt miss rwPerm (xjI32 [a, b, c]) := by
  iintro ⟨H0, H1, H2⟩
  have hx : xjI32 [a, b, c] = bytesOf 4 a ++ (bytesOf 4 b ++ bytesOf 4 c) := by simp [xjI32]
  rw [hx]
  simp only [ptsN_eq_bytes]
  iapply (bytesQ_append _ _ miss).2
  simp only [bytesOf_length]
  isplitl [H0]
  · iexact H0
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length]
  rw [show miss + 4#64 + 4#64 = miss + 8#64 by bv_omega]
  iframe

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds tag_of_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]

theorem q5ic_o1 (x : BitVec 64) : x - 48 + 8 = x - 40 := by bv_omega
theorem q5ic_o2 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem q5ic_o3 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem q5ic_o4 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem q5ic_o5 (x : BitVec 64) : x - 16 + 8 = x - 8 := by bv_omega
theorem q5ic_o6 (x : BitVec 64) : x - 72 - 16 = x - 88 := by bv_omega
theorem q5ic_o7 (x : BitVec 64) : x - 72 + 12#64 = x - 64 + 4 := by bv_omega
theorem q5ic_o8 (x : BitVec 64) : x - 72 + 8 = x - 64 := by bv_omega
theorem q5ic_o9 (x : BitVec 64) : x - 64 + 8 = x - 56 := by bv_omega
theorem q5ic_o10 (x : BitVec 64) : x - 56 + 8 = x - 48 := by bv_omega

set_option maxHeartbeats 32000000 in
spec_holds gen_ic_check_spec := by
  unfold XGSpecR
  rw [xicc_hm]
  dsimp only [xiccRest]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40e0a0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW Hmiss Hr Hk
  ihave #Hc := (gP_text.trans xiccCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  ihave ⟨Hf, HW⟩ := xgW_push 9 (by omega) $$ HW
  ihave ⟨⟨%w0, P0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, P7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, P8⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 by rfl, show sp - 72 + 8 = sp - 64 by bv_omega,
    show sp - 64 + 8 = sp - 56 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r15; mov $0xfffc,%r15d
  rw [ptsN_eq_bytes 8 (sp - 8) w8]
  xstep Hc with P8 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  -- push %r14; xor %r14d,%r14d
  rw [ptsN_eq_bytes 8 (sp - 16) w7, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P7 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push %r13; push %r12
  rw [ptsN_eq_bytes 8 (sp - 24) w6, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P6 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w5, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %esi,%r12d
  have e6 : gpr32 f 6 = BitVec.ofNat 32 obj := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %rbp; mov %rcx,%rbp
  rw [ptsN_eq_bytes 8 (sp - 40) w4, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push %rbx; mov %rdi,%rbx; sub $0x18,%rsp
  rw [ptsN_eq_bytes 8 (sp - 48) w3, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  -- mov %edx,0xc(%rsp)
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 - 24#64 = sp - 72 by bv_omega] at hgpr
  have g4 : (f .GPR)[4]! = sp - 72 := by xreg
  have e2 : gpr32 f 2 = BitVec.ofNat 32 ic := by unfold gpr32; xreg; exact h2
  ihave ⟨P1a, P1b⟩ := (ptsN8_split (dq := .own 1) (p := rwPerm) (sp - 64) w1).1 $$ P1
  rw [show sp - 64 + 4 = sp - 72 + 12#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (sp - 72 + 12#64) _]
  xstep Hc with P1b writes (bytesOf 4 (BitVec.ofNat 32 ic))
  all_goals try (first | rw [g4] | (xreg; rw [g4]))
  all_goals try (rw [e2])
  all_goals try pside
  ihave P1b := ptsN_of_bytes $$ P1b
  -- call tag_of
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e0c9#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [g4] | (xreg; rw [g4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; try rw [g4]
  have hce : XGC e f &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have g3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have g5 : (f .GPR)[5]! = miss := by xreg; exact h1
  have g12 : (f .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 obj) := by xreg
  have g14 : (f .GPR)[14]! = BitVec.ofNat 64 (8 * 0) := by xreg; try simp
  have g15 : (f .GPR)[15]! = (0xfffc#32).setWidth 64 := by xreg; rfl
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (r := obj)
    hce (by omega) (by xreg; exact h6) hobj (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, -⟩ HW
  subst hra1
  rw [show n - 10 + 1 = n - 9 by omega]
  have hl1 := Jit.xgrow_tagOf obj e.i s
  generalize hT1 : (Jit.jexec (Jit.tagOf obj) e.i s).2 = T1 at *
  have hc0 : (sp - 72).toNat % 16 = 0 := by bv_omega
  -- the `ALUI` emit
  iapply (xicc_c1 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f .GPR) (by omega) hcfg1 hrip1
    (by rw [h41]; bv_omega) hc0 hk1 g3 (by omega)) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW
  have hl2 := xg_emit_len 0 0 0x81 7 false 11 0 e.i T1
  generalize hT2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i T1).2 = T2 at *
  -- the `put32` loop
  have hL : xiccL (sp - 72) e.j miss (f .GPR)[12]! 0xfffc#32 0 f2 :=
    ⟨hcfg2, by rw [hrip2]; rfl, h42, by rw [hk2 3 (by decide), g3], by rw [hk2 5 (by decide), g5],
      hk2 12 (by decide), by rw [hk2 14 (by decide), g14], by rw [hk2 15 (by decide), g15]⟩
  iapply (xicc_loop (e := e) (Φ := Φ) (E := E) (m := n - 9) (c := sp - 72) (a5 := miss)
    (a12 := (f .GPR)[12]!) (v := 0xfffc#32) (by omega) 4 0 T2 f2 rfl hL (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hcfg3, hrip3, h43, h33, h53, h123, -, -⟩ HW
  rw [xnaBs_zero]
  have hl3 : ({ T2 with buf := T2.buf ++ Jit.le32 0xfffc#32 } : Jit.JS).buf.length = T2.buf.length + 4 := by
    simp [Jit.le32]
  generalize hT3 : ({ T2 with buf := T2.buf ++ Jit.le32 0xfffc#32 } : Jit.JS) = T3 at *
  have o12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 obj := by
    rw [h123, g12]; generalize BitVec.ofNat 32 obj = x; bv_omega
  ihave ⟨%m0, %m1, %m2, Hm0, Hm1, Hm2⟩ := xicc_miss_open $$ Hmiss
  -- `branch_fwd`, `MOV`, `SHIFTI`
  iapply (xicc_c2 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg3
    (by rw [hrip3]; rfl) h43 hc0 (fun _ _ => rfl) h33 h53 o12 hobj (by omega)) $$ Hc HP HW Hm0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hm0 HW
  have hb1 := Jit.xgrow_branchFwd (some 5) e.i T3
  generalize hB1 : Jit.jexec (Jit.branchFwd (some 5)) e.i T3 = B1 at *
  have hl4 := xg_emit_len 0 1 0x89 obj false 11 0 e.i B1.2
  have hl5 := xg_emit_len 0 1 0xc1 4 false 11 0 e.i (Jit.jexec (Jit.emit 0 1 0x89 obj false 11 0) e.i B1.2).2
  generalize hT5 : (Jit.jexec (Jit.emit 0 1 0xc1 4 false 11 0) e.i
    (Jit.jexec (Jit.emit 0 1 0x89 obj false 11 0) e.i B1.2).2).2 = T5 at *
  iapply (xicc_s1 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg4 hrip4 h44 hk4 h33
    (by omega)) $$ Hc HP HW
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, hR5⟩ HW
  have hl6 : ({ T5 with buf := T5.buf ++ [0x10#8] } : Jit.JS).buf.length = T5.buf.length + 1 := by simp
  generalize hT6 : ({ T5 with buf := T5.buf ++ [0x10#8] } : Jit.JS) = T6 at *
  iapply (xicc_c3 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg5 hrip5 h45 hc0 hk5 h33
    hR5 (by omega)) $$ Hc HP HW
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ HW
  have hl7 := xg_emit_len 0 1 0xc1 5 false 11 0 e.i T6
  generalize hT7 : (Jit.jexec (Jit.emit 0 1 0xc1 5 false 11 0) e.i T6).2 = T7 at *
  iapply (xicc_s2 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg6 hrip6 h46 hk6 h33
    (by omega)) $$ Hc HP HW
  iintro %f7 %⟨⟨hcfg7, hrip7, h47, hk7⟩, hR7⟩ HW
  have hl8 : ({ T7 with buf := T7.buf ++ [0x10#8] } : Jit.JS).buf.length = T7.buf.length + 1 := by simp
  generalize hT8 : ({ T7 with buf := T7.buf ++ [0x10#8] } : Jit.JS) = T8 at *
  iapply (xicc_c4 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg7 hrip7 h47 hc0 hk7 h33
    hR7 (by omega)) $$ Hc HP HW
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8⟩ HW
  have hl9 := xg_emit_len 0 0 0x8b 10 true 11 0 e.i T8
  have hl10 := xg_emit_len 0 0 0x83 7 false 10 0 e.i (Jit.jexec (Jit.emit 0 0 0x8b 10 true 11 0) e.i T8).2
  generalize hT10 : (Jit.jexec (Jit.emit 0 0 0x83 7 false 10 0) e.i
    (Jit.jexec (Jit.emit 0 0 0x8b 10 true 11 0) e.i T8).2).2 = T10 at *
  iapply (xicc_s3 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg8 hrip8 h48 hk8 h33
    (by omega)) $$ Hc HP HW
  iintro %f9 %⟨⟨hcfg9, hrip9, h49, hk9⟩, hR9⟩ HW
  have hl11 : ({ T10 with buf := T10.buf ++ [0x04#8] } : Jit.JS).buf.length = T10.buf.length + 1 := by simp
  generalize hT11 : ({ T10 with buf := T10.buf ++ [0x04#8] } : Jit.JS) = T11 at *
  -- `branch_fwd`, `LOAD`
  iapply (xicc_c5 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg9 hrip9 h49 hc0 hk9 h33
    h53 hR9 (by omega)) $$ Hc HP HW Hm1
  iintro %f10 %⟨hcfg10, hrip10, h410, hk10⟩ Hm1 HW
  have hb2 := Jit.xgrow_branchFwd (some 5) e.i T11
  generalize hB2 : Jit.jexec (Jit.branchFwd (some 5)) e.i T11 = B2 at *
  have hl12 := xg_emit_len 0 1 0x8b 10 true 11 8 e.i B2.2
  generalize hT12 : (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 8) e.i B2.2).2 = T12 at *
  -- `LOAD RCX ic`
  iapply (xicc_c6 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (ic := ic) (by omega) hcfg10 hrip10 h410
    hc0 hk10 h33 hic (by omega)) $$ Hc HP HW P1b
  iintro %f11 %⟨hcfg11, hrip11, h411, hk11⟩ P1b HW
  have hl13 := xg_emit_len 0 1 0x8b 1 true ic 0 e.i T12
  generalize hT13 : (Jit.jexec (Jit.emit 0 1 0x8b 1 true ic 0) e.i T12).2 = T13 at *
  -- `ALU CMP`, `branch_fwd`
  iapply (xicc_c7 (e := e) (Φ := Φ) (E := E) (m := n - 9) (G0 := f3 .GPR) (by omega) hcfg11 hrip11 h411
    hc0 hk11 h33 (by omega)) $$ Hc HP HW
  iintro %f12 %⟨⟨hcfg12, hrip12, h412, hk12⟩, hr12⟩ HW
  generalize hB3 : Jit.jexec (Jit.branchFwd (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x39 1 false 10 0) e.i T13).2 = B3 at *
  have k5 : (f12 .GPR)[5]! = miss := by rw [hk12 5 (by decide), h53]
  have hr12' : (f12 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 B3.1 := hr12
  clear hgpr
  generalize hG12 : f12 .GPR = G12 at *
  -- mov %eax,0x8(%rbp)
  have g0' : gpr32 f12 0 = BitVec.ofNat 32 B3.1 := by unfold gpr32; rw [hG12]; exact hr12'
  rw [ptsN_eq_bytes 4 (miss + 8#64) m2]
  xstep Hc with Hm2 writes (bytesOf 4 (BitVec.ofNat 32 B3.1))
  all_goals try (first | rw [k5] | (xreg; rw [k5]))
  all_goals try (rw [g0'])
  all_goals try pside
  ihave Hm2 := ptsN_of_bytes $$ Hm2
  -- add $0x28,%rsp; mov $3,%eax; restore; ret
  have hpa : sp - 48 + 8 = sp - 40 := q5ic_o1 sp
  have hpb : sp - 40 + 8 = sp - 32 := q5ic_o2 sp
  have hpc : sp - 32 + 8 = sp - 24 := q5ic_o3 sp
  have hpd : sp - 24 + 8 = sp - 16 := q5ic_o4 sp
  have hpe : sp - 16 + 8 = sp - 8 := q5ic_o5 sp
  have h4r : (f12 .GPR)[4]! = sp - 88 := by
    first | (rw [hgpr, h412]; exact q5ic_o6 sp) | (rw [h412]; exact q5ic_o6 sp) | (xreg; rw [h412]; exact q5ic_o6 sp)
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  ihave P7 := ptsN_of_bytes $$ P7
  ihave P8 := ptsN_of_bytes $$ P8
  iapply (q5ic_ret (Φ := Φ) (E := E) (Gr := Gr) hcfg hrip h4r hsp hpm) $$ Hc [P3 P4 P5 P6 P7 P8] Hr
  · isplitl [P3]; iexact P3; isplitl [P4]; iexact P4; isplitl [P5]; iexact P5
    isplitl [P6]; iexact P6; isplitl [P7]; iexact P7; iexact P8
  iintro %f13 %⟨hret, hres0⟩ ⟨P3, P4, P5, P6, P7, P8⟩ Hr
  have hres : eaxRes 3 f13 ∧ [B1.1, B2.1, B3.1].length = 3 := ⟨hres0, rfl⟩
  rw [show sp - 72 + 12#64 = sp - 64 + 4 from q5ic_o7 sp]
  ihave P1 := ptsN8_join (dq := .own 1) (p := rwPerm) (sp - 64) _ _ $$ [P1a P1b]
  · iframe
  iapply Hk $$ %f13 %hret [HW P0 P1 P2 P3 P4 P5 P6 P7 P8 Hm0 Hm1 Hm2] Hr
  isplitl [Hm0 Hm1 Hm2]
  · isplitr
    · ipureintro; exact hres
    simp only [List.map]
    iapply xicc_miss_close
    iframe
  iapply (xgW_pop (e := e) (sp := sp) (n := n) 9 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [P0]
  · iexists _; iexact P0
  rw [show sp - 72 + 8 = sp - 64 from q5ic_o8 sp]
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 64 + 8 = sp - 56 from q5ic_o9 sp]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [show sp - 56 + 8 = sp - 48 from q5ic_o10 sp]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [hpa]
  iapply slots_succ.2
  isplitl [P4]
  · iexists _; iexact P4
  rw [hpb]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [hpc]
  iapply slots_succ.2
  isplitl [P6]
  · iexists _; iexact P6
  rw [hpd]
  iapply slots_succ.2
  isplitl [P7]
  · iexists _; iexact P7
  rw [hpe]
  iapply slots_succ.2
  isplitl [P8]
  · iexists _; iexact P8
  iapply slots_zero

end SafeJIT.X86.Sep
