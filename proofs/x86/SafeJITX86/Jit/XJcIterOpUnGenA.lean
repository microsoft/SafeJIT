import SafeJITX86.Jit.XJcIterOpUnIA
import SafeJITX86.Jit.XJcIterOpCst

/-! # `xji_case`, unary operators without typed feedback (`0x40d66a`): code, the model, and the
type-array tail `stype[k] = t; ssrc[k] = -1` (`0x40d726`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `genUnop` without typed feedback: `LI(RDI, op)`, `loadStack(RSI, k)`, `call [r13 + 8]`,
`storeStack(RAX, k, op = NOT ? AT_BOOL : AT_UNKNOWN)`. -/
theorem xjo5u_genUnop_gen (pc op d : Nat) (i : JIn) (s : JS) (hd : 1 ≤ d)
    (h1 : strategy i pc ≠ 1) (h3 : strategy i pc ≠ 3) (h2 : strategy i pc ≠ 2) :
    (jexec (genUnop pc op d) i s).2 =
      (jexec (storeStack 0 ((d - 1 : Nat) : Int) (if op = 28 then 3 else 0)) i
        (jexec (emit 0 0 0xff 2 true 13 8) i
          (jexec (emit 0 1 0x8b 6 true 3 (((i.fc.nlocals + (d - 1) : Nat) : Int) * 8)) i
            (jexec (LI 7 op) i s).2).2).2).2 := by
  have hk : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  simp only [genUnop, jexec_bind, jexec_read, S_INT, S_BOOL, S_DOUBLE, h1, h2, h3, if_false, hk,
    loadStack, LOAD, stackOff, callHelper, CALL_M, R_HELPERS, R13, H_UNOP, RDI, RSI, RAX, R_SLOTS, RBX,
    Op.NOT, AT_BOOL, AT_UNKNOWN]
  rw [show ((i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) = ((i.fc.nlocals + (d - 1) : Nat) : Int) by omega]
  simp [jexec_bind]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `0x40d66a` … `0x40d74f`. -/
def xjo5uGenCode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0x41, 0x0f, 0xb6, 0xd7, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x44, 0x89,
   0x54, 0x24, 0x10, 0xe8, 0x4e, 0xb7, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x8b, 0x4c, 0x24,
   0x08, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x06, 0x00, 0x00, 0x00, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x03, 0x48, 0x14, 0x89, 0xc8, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xc1, 0xe0,
   0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x08, 0xb2, 0xff, 0xff, 0x6a, 0x08,
   0x31, 0xd2, 0x31, 0xf6, 0x6a, 0x0d, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x02, 0x00,
   0x00, 0x00, 0xb9, 0xff, 0x00, 0x00, 0x00, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8,
   0xe2, 0xb1, 0xff, 0xff, 0x44, 0x8b, 0x54, 0x24, 0x30, 0x48, 0x83, 0xc4, 0x20, 0x48, 0x8b, 0x44,
   0x24, 0x60, 0x8b, 0x4c, 0x24, 0x08, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00,
   0x00, 0x41, 0x83, 0xfa, 0x1c, 0x41, 0x0f, 0x94, 0xc7, 0x03, 0x48, 0x14, 0x31, 0xf6, 0x45, 0x31,
   0xc0, 0x89, 0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x47, 0x8d, 0x3c, 0x7f, 0xc1, 0xe0, 0x03, 0x50,
   0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x9a, 0xb1, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24,
   0xb0, 0x01, 0x00, 0x00, 0x44, 0x88, 0x3c, 0x28, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00,
   0xc7, 0x04, 0xa8, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x5e, 0x5f,
   0xe9, 0xd1, 0xdf, 0xff, 0xff]

theorem xjo5u_gen_code : textCode ⊢ codeAt 0x40d66a#64 xjo5uGenCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x40d726`: `stype[k] = r15b; ssrc[k] = -1; eax = nguards; pop rsi; pop rdi` → loop tail. -/
theorem xjo5u_stG {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {d t : Nat}
    {wb wc : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d726#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 d) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 t) (ht : t < 256)
    (hk : d < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 6 → i ≠ 7 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) } -∗
        bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hb Hcc K
  ihave #Hc := (rtCtx_text.trans xjo5u_gen_code) $$ HR
  ihave ⟨%ps, %pq, Pps, Ppq, ⟨%w0, Bk⟩, ⟨%w1, Wk⟩, Hback⟩ := xjo14_ty_open (k := d) t hk ht $$ HS
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 16#64 + 432#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  have hb : ps + BitVec.ofNat 64 d = (f .GPR)[0]! + (f .GPR)[5]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have hG0e := hgpr
  generalize hG0' : f .GPR = G0' at *
  rw [hb]
  have h15w : (BitVec.setWidth 8 G0'[15]! : BitVec (8 * 1)) = BitVec.ofNat 8 t := by
    rw [hG0e]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1)))
  all_goals try (rw [h15w]; xjo5_wside)
  all_goals try xjo5_wside
  all_goals try mside
  all_goals try pside
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h4])
  all_goals try (rw [show S - 16#64 + 440#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hsh : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * d) = (f .GPR)[0]! + (f .GPR)[5]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h5, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Wk writes (bytesOf 4 w2)
  all_goals try (subst hw2; xjo5_wside)
  subst hw2
  ihave HS := Hback $$ Pps Ppq Bk Wk
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, hG0e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 424#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  have hs4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG1e, hG0e, h4]
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb (v := wb)
  all_goals try (rw [hs4])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hs4, show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ HS Hb Hcc
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs4]
    bv_omega
  · simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    apply BitVec.eq_of_toNat_eq; simp
  · intro i h0' h4' h6' h7'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h6'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG0e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0')]

end

end SafeJIT.X86.Sep
