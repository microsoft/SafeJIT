import SafeJITX86.Jit.XJcIterOpBin2
import SafeJITX86.Jit.XJcIterOpCondM
import SafeJITX86.Jit.XhGuardIntBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo14CjCode : List Byte :=
  [0x4c, 0x8b, 0x44, 0x24, 0x60, 0x8b, 0x14, 0x24, 0x44, 0x89, 0x54, 0x24, 0x10, 0x83, 0xed, 0x01,
   0x45, 0x0f, 0xb7, 0x3b, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x8b, 0x70, 0x50, 0x49, 0x8b,
   0x78, 0x20, 0xe8, 0x23, 0xc6, 0xff, 0xff, 0x41, 0x8b, 0x50, 0x14, 0x31, 0xf6, 0xb9, 0x8b, 0x00,
   0x00, 0x00, 0x89, 0x44, 0x24, 0x08, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x01, 0xea, 0xc1, 0xe2,
   0x03, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x07,
   0xca, 0xff, 0xff, 0x5f, 0x41, 0x58, 0x48, 0x63, 0xd5, 0x8b, 0x44, 0x24, 0x08, 0x44, 0x8b, 0x54,
   0x24, 0x10, 0x83, 0xf8, 0x03, 0x0f, 0x84, 0x89, 0x13, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0,
   0x01, 0x00, 0x00, 0x80, 0x3c, 0x11, 0x03, 0x0f, 0x84, 0xa0, 0x13, 0x00, 0x00, 0x44, 0x89, 0x54,
   0x24, 0x08, 0x83, 0xf8, 0x01, 0x0f, 0x84, 0x1c, 0x17, 0x00, 0x00, 0x48, 0x8d, 0x7c, 0x24, 0x60,
   0xbe, 0x10, 0x00, 0x00, 0x00, 0xe8, 0x60, 0xc8, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45,
   0x31, 0xc0, 0x6a, 0x00, 0xb9, 0xb6, 0x0f, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x8d, 0x7c,
   0x24, 0x70, 0xe8, 0xa3, 0xc9, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x6a,
   0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00,
   0x00, 0x00, 0xe8, 0x83, 0xc9, 0xff, 0xff, 0x44, 0x8b, 0x54, 0x24, 0x28, 0x48, 0x83, 0xc4, 0x20,
   0x31, 0xf6, 0x41, 0x83, 0xfa, 0x23, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0x44, 0x89, 0xfa, 0x40, 0x0f,
   0x94, 0xc6, 0x83, 0xc6, 0x04, 0xe8, 0x70, 0xc7, 0xff, 0xff, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00,
   0x00, 0xe9, 0xb4, 0xf7, 0xff, 0xff]

def xjo14CjBCode : List Byte :=
  [0x48, 0x8b, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x80, 0x3c, 0x10, 0x03, 0x74, 0x1b, 0x89, 0xea,
   0xbe, 0x07, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0x44, 0x89, 0x54, 0x24, 0x08, 0xe8,
   0xa2, 0xc5, 0xff, 0xff, 0x44, 0x8b, 0x54, 0x24, 0x08, 0x44, 0x89, 0x54, 0x24, 0x08, 0x45, 0x31,
   0xc9, 0x41, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0xb9, 0x39, 0x00, 0x00, 0x00, 0x6a, 0x00, 0xba, 0x01,
   0x00, 0x00, 0x00, 0x6a, 0x07, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x31, 0xf6, 0xe8, 0x15, 0xb6, 0xff,
   0xff, 0x59, 0x5e, 0x44, 0x8b, 0x54, 0x24, 0x08, 0xe9, 0x8f, 0xec, 0xff, 0xff]

def xjo14CjICode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0x89, 0xea, 0xbe, 0x07, 0x00, 0x00, 0x00, 0xe8, 0x32, 0xbf, 0xff,
   0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x6a, 0x07, 0xb9, 0x85,
   0x00, 0x00, 0x00, 0x31, 0xd2, 0xe9, 0x68, 0xfc, 0xff, 0xff]

theorem xjo14_cj_code : textCode ⊢ codeAt 0x40f366#64 xjo14CjCode := textCode_code (by decide +kernel)
theorem xjo14_cjb_code : textCode ⊢ codeAt 0x41075a#64 xjo14CjBCode := textCode_code (by decide +kernel)
theorem xjo14_cji_code : textCode ⊢ codeAt 0x410b0d#64 xjo14CjICode := textCode_code (by decide +kernel)

/-- `jit_compile`'s frame with the spill slot at `S + 8` holding `v` (the opcode, across calls). -/
def xjo14Fr8 (S : Addr) (f : Regs) (p : Addr) (v : BitVec 32) : IP :=
  iprop(bytesAt (S + 8#64) rwPerm (bytesOf 4 v) ∗
    (∃ y : BitVec 32, bytesAt (S + 8#64 + 4#64) rwPerm (bytesOf 4 y)) ∗ slots (S + 16#64) 10 ∗ xjcFr1 S f p)

theorem xjo14_fr8_close {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} :
    xjo14Fr8 S f p v ⊢ xjcFr0 S f p := by
  unfold xjo14Fr8 xjcFr0
  iintro ⟨H1, ⟨%y, H2⟩, H3, H4⟩
  ihave H := xji_sl4c (a := S + 8#64) (x := v) (y := y) $$ [H1 H2]
  · iframe H1; iexact H2
  ihave H := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).2 $$ [H H3]
  · iframe H; iexact H3
  iframe

/-- Opening `xjo14Fr8`: `j.fn`, the spill at `S + 8` and `m` slots below `S`. -/
theorem xjo14_fr8_open {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} (m : Nat) (hm : m ≤ 257) :
    xjo14Fr8 S f p v ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) ∗
      slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) -∗
        slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjo14Fr8 S f p v) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  unfold xjo14Fr8 xjcFr1
  iintro ⟨H8, Hy, H16, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp H8
  iintro Hp H8 Hs2
  iframe H8 Hy H16
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

/-- Opening `jit_compile`'s frame with both spill slots at `S + 8` and `S + 16`. -/
theorem xjo14_fr_open2 {S : Addr} {f : Regs} {p : Addr} (m : Nat) (hm : m ≤ 257) :
    xjcFr0 S f p ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ slots (S + 8#64) 1 ∗ slots (S + 16#64) 1 ∗
      slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (∀ v : BitVec 32, bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) -∗
        (∃ y : BitVec 32, bytesAt (S + 8#64 + 4#64) rwPerm (bytesOf 4 y)) -∗ slots (S + 16#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjo14Fr8 S f p v) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e2 := slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)
  have e3 := slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)
  unfold xjcFr0 xjcFr1
  iintro ⟨Ha, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨Ha1, Ha2⟩ := e2.1 $$ Ha
  ihave ⟨Ha2, Ha3⟩ := e3.1 $$ Ha2
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp Ha1 Ha2
  iintro %v Hp H8 Hy H16 Hs2
  unfold xjo14Fr8 xjcFr1
  iframe H8 Hy
  isplitl [H16 Ha3]
  · iapply e3.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  rw [ptsN_eq_bytes]
  iframe

/-- The type byte `stype[k]` of the compiler state. -/
theorem xjo14_sty {j pmp : Addr} {s : Jit.JS} {k : Nat} (hk : k < s.stype.length) :
    xjSt j pmp s ⊢ ∃ ps : Addr, ⌜s.stype.getD k 0 < 256⌝ ∗ bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1))) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1))) -∗
        xjSt j pmp s) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  have hb : (s.stype.map (BitVec.ofNat 8))[k]! = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hT : s.stype.getD k 0 < 256 := by
    apply hinv.2.2.2.2.1; simp [List.getD_eq_getElem?_getD, hk]
  have hqs : (s.stype.map (BitVec.ofNat 8)).set k (s.stype.map (BitVec.ofNat 8))[k]! =
      s.stype.map (BitVec.ofNat 8) := by
    rw [getElem!_pos _ k (by simp; omega)]; exact List.set_getElem_self _
  rw [hb] at hqs
  rw [hb]
  iexists ps
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  iframe Pps Bk
  isplitr
  · ipureintro; exact hT
  iintro Pps Bk
  ihave Ms := Kb $$ %(BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1)) Bk
  rw [hqs]
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  iframe Pps; iframe Ppq; iframe Ppl; iframe Mq; iframe Ml
  iframe
  ipureintro; exact hms

section
variable [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The final `jump_to_pc_if(j, op == JMP_IF_TRUE ? CC_NE : CC_E, target)` (`0x40f446`). -/
theorem xjo14_cjT {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op t : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f446#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 t)
    (hop : op = 34 ∨ op = 35) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op s
      (0, (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb) s).2) := by
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_cj_code) $$ HR
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 t := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    exact xjo14_sw t (by omega)
  xstep Hc
  have g6a : gprAt f 6 = 0#64 := by
    simp only [gprAt]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc
  have g6 : gpr32 f 6 = BitVec.ofNat 32 (if op = 35 then 1 else 0) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g6a, g10]; rcases hop with rfl | rfl <;> decide
  xstep Hc
  have e1 := hgpr
  ihave ⟨Hs, Hfr⟩ := xjo5_fr_borrow 33 (by decide) $$ Hfr
  ihave ⟨Hs32, Hs1⟩ := (slots_split (b := S - 8#64) 32 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f460#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if op = 35 then 5 else 4) := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g6]; split <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g15]; apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_jump_to_pc_if_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (cc := some (if op = 35 then 5 else 4)) (t := t) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by intro c hc; cases hc; split <;> omega)
    ht ht' hF hl
  rw [h4c, show S - 8#64 - 256 = S - BitVec.ofNat 64 (8 * 33) by bv_omega] at M
  iapply M $$ HR HΦ Hs32 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs32, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c hs8 e1 hcfg hrip h42 M
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := BitVec.ofNat 32 (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t)
    (xjcIn fi fb) s).2.guards.length)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  have hf : ∀ i, i ≠ 0 → (f .GPR)[i]! = G2[i]! := by
    intro i h0
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    rw [hf i (by rintro rfl; simp [calleeSaved] at hi), this]
  have q4 : (f .GPR)[4]! = S := by rw [hf 4 (by decide), h4']
  have g0 : gpr32 f 0 = BitVec.ofNat 32
      (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb) s).2.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hst := Hst $$ Hn
  ihave Hs := (slots_split (a := S - BitVec.ofNat 64 (8 * 33)) (b := S - 8#64) 32 1 (by bv_omega)).2 $$ [Hs32 H0]
  · iframe
  ihave Hfr := Hfr $$ Hs
  simp only [Nat.add_zero]
  iapply K $$ %f %⟨hcfg, q4, (hcs 14 (by simp [calleeSaved])).trans h14,
    (hcs 13 (by simp [calleeSaved])).trans h13, (hcs 3 (by simp [calleeSaved])).trans h3,
    (hcs 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip, g0⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
