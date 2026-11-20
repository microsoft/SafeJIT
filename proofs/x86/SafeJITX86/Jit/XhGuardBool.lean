import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhElemAddr

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

/-- The bytes of `guard_bool.part.0`, `0x40cd20`–`0x40ce4f`. -/
def xgbCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xf0, 0x45, 0x31, 0xc9, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x55, 0x31, 0xf6,
   0x89, 0xd5, 0xba, 0x01, 0x00, 0x00, 0x00, 0x53, 0x48, 0x89, 0xfb, 0x6a, 0x00, 0x6a, 0x0b, 0xe8,
   0x7c, 0xf0, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0x6a,
   0x0b, 0xb9, 0x31, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf,
   0xe8, 0x5b, 0xf0, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0xb9, 0x83, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00,
   0x6a, 0x0b, 0x48, 0x89, 0xdf, 0xe8, 0x36, 0xf0, 0xff, 0xff, 0x58, 0x48, 0x63, 0x53, 0x10, 0x59,
   0x3b, 0x53, 0x14, 0x0f, 0x84, 0x7f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01,
   0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x02, 0x4c, 0x63, 0xa3, 0x38, 0x01, 0x00, 0x00, 0x41, 0x83,
   0xfc, 0x40, 0x74, 0x54, 0x41, 0x8d, 0x44, 0x24, 0x01, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0x89, 0x83, 0x38, 0x01, 0x00, 0x00, 0xe8, 0x84, 0xec, 0xff, 0xff, 0x42, 0x89, 0x44, 0xa3,
   0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0x48, 0x8b, 0x93, 0x40, 0x01, 0x00, 0x00, 0x48,
   0x63, 0xc5, 0xc6, 0x04, 0x02, 0x03, 0x48, 0x8b, 0x93, 0x48, 0x01, 0x00, 0x00, 0x48, 0x63, 0x04,
   0x82, 0x85, 0xc0, 0x78, 0x0b, 0x48, 0x8b, 0x93, 0x50, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x02, 0x03,
   0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x00, 0xc6, 0x83, 0x58, 0x01, 0x00, 0x00, 0x01, 0xeb,
   0xc7, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x7e, 0x93,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x5e, 0xff, 0xff, 0xff, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem xgb_code : textCode ⊢ codeAt 0x40cd20#64 xgbCode := textCode_code (by decide +kernel)

def xgbE1 (r : Nat) := Jit.emitB 0 1 0x89 r false 11 0
def xgbE2 := Jit.emitB 0 1 0x31 15 false 11 0
def xgbE3 := Jit.emitB 0 1 0x83 7 false 11 0

/-- `refine k AT_BOOL`. -/
def xgbRef (k : Nat) (s : Jit.JS) : Jit.JS :=
  if 0 ≤ s.ssrc.getD k (-1) then
    { s with stype := s.stype.set k 3, ltype := s.ltype.set (s.ssrc.getD k (-1)).toNat 3 }
  else { s with stype := s.stype.set k 3 }

theorem xgb_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem xgb_jexec (r k : Nat) (i : Jit.JIn) (s : Jit.JS) (hb : s.stype.getD k 0 ≠ Jit.AT_BOOL) :
    (Jit.jexec (Jit.guardBool r (k : Int)) i s).2 =
      xgbRef k (xeaDeopt 3 { s with buf := s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3 ++ [2#8] }) := by
  have hb' : ¬ s.stype.getD k 0 = Jit.AT_BOOL := hb
  simp only [Jit.guardBool, Jit.stypeAt, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, Int.toNat_natCast, hb',
    if_false, Jit.MOV, Jit.ALU, Jit.ALUI, Jit.jexec_emit, xea_deoptIf, Jit.jexec_put8, Jit.refine, xgb_modify, Jit.jexec_bind]
  simp [xgbRef, xgbE1, xgbE2, xgbE3, Jit.T0, Jit.R_FALSE, Jit.ALU_XOR, Jit.ALU_CMP, Jit.CC_AE, Jit.R15,
    Jit.AT_BOOL, xgb_modify, Jit.R11, Jit.jexec_bind, Jit.jexec_emit, Jit.jexec_put8]
  split
  · simp_all [xgbRef, xgb_modify]
  · simp_all [xgbRef, xgb_modify]


section call
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xgb_call {f : Regs} {pm : Perm} {c j a : Addr} {os : OS} {bs : List Byte} {va vd : BitVec 64}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = a)
    (ha : a = 0x40cd3f#64 ∨ a = 0x40cd60#64 ∨ a = 0x40cd85#64)
    (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0) (hsl : 272 ≤ c.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (c - 232) 29 -∗ xjOs os -∗ xjBuf j bs -∗
      ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (c - 232) 29 -∗ xjOs os -∗ xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) -∗
        ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hos HB Pa Pd K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 28 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  rcases ha with rfl | rfl | rfl
  all_goals
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (rw [h4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = c - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    have hk : ∀ i ∈ [1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (j := j) (bs := bs) (pfx := pfx) (w := w)
      (opc := opc) (reg := reg) (rm := rm) (mem := mem) (disp := disp) hcfg hrip rfl rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
      (by rw [hk 7 (by simp)]; exact h7) (by rw [hk 6 (by simp)]; exact h6)
      (by rw [hk 2 (by simp)]; exact h2) (by rw [hk 1 (by simp)]; exact h1)
      (by rw [hk 8 (by simp)]; exact h8) (by rw [hk 9 (by simp)]; exact h9)
      hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
    rw [h4c, show c - 8 - 224 = c - 232 by bv_omega, show c - 8 + 8#64 = c by bv_omega,
      show c - 8 + 16#64 = c + 8#64 by bv_omega] at M
    iapply M $$ HR HΦ Hs Hos HB H0 Pa Pd
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HB, Pa, Pd⟩ H0
    subst hra1
    ihave H0 := xeb_slot $$ H0
    ihave Hs := slots_cat 28 1 (b := c - 8) (by bv_omega) $$ Hs H0
    iapply K $$ %f2 %⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => by
      rw [hk2 i hi, hk i (by simp at hi ⊢; omega)]⟩ Hs Hos HB Pa Pd
end call

theorem xgb_split1 (L : List Byte) (k : Nat) (h : k < L.length) (a : Addr) :
    bytesAt a rwPerm L ⊢ bytesAt a rwPerm (L.take k) ∗
      (∃ w : BitVec (8 * 1), ptsN (a + BitVec.ofNat 64 k) (.own 1) rwPerm 1 w) ∗
      bytesAt (a + BitVec.ofNat 64 (k + 1)) rwPerm (L.drop (k + 1)) := by
  iintro H
  ihave ⟨H1, H2, H3⟩ := (bytes_word L k 1 a (by omega)).1 $$ H
  iframe H1
  iframe H3
  iexists _
  iexact H2

theorem xgb_set1 (L : List Byte) (k : Nat) (h : k < L.length) (b : BitVec 8) :
    L.set k b = L.take k ++ bytesOf 1 (b : BitVec (8 * 1)) ++ L.drop (k + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [h, bytesOf]

theorem xgb_mset {p : Addr} {n : Nat} {L : List Byte} {k : Nat} (h : k < L.length) (b : BitVec 8) :
    mblock p n L ⊢ (∃ w : BitVec (8 * 1), ptsN (p + BitVec.ofNat 64 k) (.own 1) rwPerm 1 w) ∗
      (ptsN (p + BitVec.ofNat 64 k) (.own 1) rwPerm 1 (b : BitVec (8 * 1)) -∗ mblock p n (L.set k b)) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, H3⟩
  ihave ⟨A, ⟨%w, P⟩, C⟩ := xgb_split1 L k h p $$ H3
  isplitl [P]
  · iexists w; iexact P
  iintro P
  isplitr
  · ipureintro; simp only [List.length_set]; exact hm
  iframe H1
  iframe H2
  rw [xgb_set1 L k h b]
  iapply (bytesQ_set_word L k 1 p (b : BitVec (8 * 1)) (by omega)).1
  iframe

theorem xgb_i32_get (vs : List (BitVec 32)) (n : Nat) (h : n < vs.length) :
    xjI32 vs = (xjI32 vs).take (4 * n) ++ bytesOf 4 vs[n] ++ (xjI32 vs).drop (4 * n + 4) := by
  have := xea_i32_set vs n vs[n] h
  rwa [List.set_getElem_self] at this

theorem xgb_mrd32 {p : Addr} {n : Nat} {vs : List (BitVec 32)} {k : Nat} (h : k < vs.length) :
    mblock p n (xjI32 vs) ⊢ ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 vs[k] ∗
      (ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 vs[k] -∗ mblock p n (xjI32 vs)) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, H3⟩
  have hl : 4 * k + 4 ≤ (xjI32 vs).length := by rw [xea_i32_len]; omega
  have E := (bytesQ_set_word (dq := .own 1) (p := rwPerm) (xjI32 vs) (4 * k) 4 p vs[k] hl).symm
  rw [← xgb_i32_get vs k h] at E
  ihave ⟨A, P, C⟩ := E.1 $$ H3
  iframe P
  iintro P
  isplitr
  · ipureintro; exact hm
  iframe H1
  iframe H2
  iapply E.2
  iframe

theorem xgb_closeT {j : Addr} (ps pq pl : Addr) {st lt : List Nat} {ss : List Int} (hinv : xjTyInv st ss lt) :
    ⊢ ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ mblock ps st.length (st.map (BitVec.ofNat 8)) -∗
      mblock pq (4 * ss.length) (xjI32 (ss.map (BitVec.ofInt 32))) -∗
      mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗ xjTypes j st ss lt := by
  iintro A B C D E F
  unfold xjTypes
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv
  iframe

theorem xgb_openT {j : Addr} {st lt : List Nat} {ss : List Int} :
    xjTypes j st ss lt ⊢ ∃ ps pq pl : Addr, ⌜xjTyInv st ss lt⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗ mblock ps st.length (st.map (BitVec.ofNat 8)) ∗
      mblock pq (4 * ss.length) (xjI32 (ss.map (BitVec.ofInt 32))) ∗
      mblock pl lt.length (lt.map (BitVec.ofNat 8)) := by
  unfold xjTypes; exact .rfl

/-- The `ltype` list after `refine k AT_BOOL`. -/
def xgbLt (k : Nat) (ss : List Int) (lt : List Nat) : List Nat :=
  if 0 ≤ ss.getD k (-1) then lt.set (ss.getD k (-1)).toNat 3 else lt

theorem xgb_inv {st lt : List Nat} {ss : List Int} {k : Nat} (h : xjTyInv st ss lt) :
    xjTyInv (st.set k 3) ss (xgbLt k ss lt) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hl : (xgbLt k ss lt).length = lt.length := by unfold xgbLt; split <;> simp
  refine ⟨by simp [h1], by simp [h2], by omega, by omega, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h5 t ht
    · decide
  · unfold xgbLt; split
    · intro t ht
      rcases List.mem_or_eq_of_mem_set ht with ht | rfl
      · exact h6 t ht
      · decide
    · exact h6
  · intro x hx; rw [hl]; exact h7 x hx

section fin
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 4000000 in
theorem xgb_ep {Gr0 : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ce00#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hk : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr0[i]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗
      bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr0[3]!) -∗ bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr0[5]!) -∗
      bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr0[12]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr0 sp ra f'⌝ -∗ slots (sp - 24) 3 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S24 S16 S8 Hra K
  xstep Hc with S24 (v := Gr0[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 16 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S16 (v := Gr0[5]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 8 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S8 (v := Gr0[12]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e3 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g4])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr0 sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3, e2, e1] <;>
        first | rfl | exact hk _ (by simp)
  ihave S24 := ptsN_of_bytes $$ S24
  ihave S24 := slots_of_ptsN $$ S24
  ihave S16 := ptsN_of_bytes $$ S16
  ihave S16 := slots_of_ptsN $$ S16
  ihave S8 := ptsN_of_bytes $$ S8
  ihave S8 := slots_of_ptsN $$ S8
  ihave Hs := slots_cat (b := sp - 16) 1 1 (by bv_omega) $$ S24 S16
  ihave Hs := slots_cat (b := sp - 8) 2 1 (by bv_omega) $$ Hs S8
  iapply K $$ %f %hret Hs Hra

set_option maxHeartbeats 8000000 in
theorem xgb_fin {Gr0 : Vector (BitVec 64) 16} {f : Regs} {sp j ra : Addr} {st lt : List Nat} {ss : List Int}
    {k : Nat} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cdd8#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 k) (hk : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr0[i]!)
    (hkl : k < st.length) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗ xjTypes j st ss lt -∗
      bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr0[3]!) -∗ bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr0[5]!) -∗
      bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr0[12]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr0 sp ra f'⌝ -∗ xjTypes j (st.set k 3) ss (xgbLt k ss lt) -∗ slots (sp - 24) 3 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HT S24 S16 S8 Hra K
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := xgb_openT $$ HT
  have hinv' := xgb_inv (k := k) hinv
  obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h3])
  all_goals try pside
  have e5 : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  have a0 : (f .GPR)[0]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e5]; exact hk32
  have a2 : (f .GPR)[2]! = ps := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have a3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have a4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have ak : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr0[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk _ (by simp))
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w1, Pk⟩, Ms⟩ := xgb_mset (b := 3#8) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) w1]
  xstep Hc with Pk writes (bytesOf 1 ((3#8 : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a2, a0])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [ptsN_eq_bytes 8 (j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [a3])
  all_goals try pside
  have hssk : k < ss.length := by omega
  ihave ⟨Pq, Mq⟩ := xgb_mrd32 (p := pq) (k := k) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * k)) _]
  have hadr : pq + G1[0]! <<< 2#2 = pq + BitVec.ofNat 64 (4 * k) := by
    rw [a0]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  xstep Hc with Pq (v := (ss.map (BitVec.ofInt 32))[k]'(by simp; omega))
  all_goals try (rw [hadr])
  all_goals try xeaside4
  ihave Mq := Mq $$ Pq
  have hx : (ss.map (BitVec.ofInt 32))[k]'(by simp; omega) = BitVec.ofInt 32 (ss[k]'hssk) := by simp
  have hxb := hss _ (List.getElem_mem hssk)
  have e0 : gpr32 f 0 = BitVec.ofInt 32 (ss[k]'hssk) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hx]
    generalize BitVec.ofInt 32 _ = v; bv_decide
  xstep Hc
  xstep Hc
  rw [e0] at hrip
  have b3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a3]
  have b4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a4]
  have bk : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr0[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact ak _ (by simp))
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps st.length ((st.map (BitVec.ofNat 8)).set k 3#8) =
      mblock ps (st.set k 3).length ((st.set k 3).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xea_cv hMs $$ Ms
  by_cases hneg : 0 ≤ ss[k]'hssk
  · obtain ⟨t, ht⟩ : ∃ t : Nat, (t : Int) = ss[k]'hssk := ⟨(ss[k]'hssk).toNat, by omega⟩
    have htl : t < lt.length := by omega
    have hm : (BitVec.ofInt 32 (ss[k]'hssk)).msb = false := by
      rw [← ht, BitVec.msb_eq_decide]; simp; omega
    simp only [hm] at hrip
    simp at hrip
    have hLt : xgbLt k ss lt = lt.set t 3 := by
      have : ss.getD k (-1) = ss[k]'hssk := by simp [List.getD_eq_getElem?_getD, hssk]
      simp only [xgbLt, this, ← ht, Int.toNat_natCast]; exact if_pos (by omega)
    rw [ptsN_eq_bytes 8 (j + 336#64) pl]
    xstep Hc with Ppl (v := pl)
    all_goals try (rw [b3])
    all_goals try (rw [a3])
    all_goals try pside
    have c0 : BitVec.signExtend 64 ((ss.map (BitVec.ofInt 32))[k]'(by simp; omega)) = BitVec.ofNat 64 t := by
      rw [hx, ← ht]; simp only [BitVec.ofInt_natCast]; exact cs_sext_ofNat (by omega)
    ihave ⟨⟨%w2, Pt⟩, Ml⟩ := xgb_mset (b := 3#8) (k := t) (by simp; omega) $$ Ml
    rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 t) w2]
    xstep Hc with Pt writes (bytesOf 1 ((3#8 : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [c0])
    all_goals try pside
    ihave Pt := ptsN_of_bytes $$ Pt
    ihave Ml := Ml $$ Pt
    ihave Ppl := ptsN_of_bytes $$ Ppl
    have hMl : mblock pl lt.length ((lt.map (BitVec.ofNat 8)).set t 3#8) =
        mblock pl (xgbLt k ss lt).length ((xgbLt k ss lt).map (BitVec.ofNat 8)) := by
      rw [hLt]; simp [List.map_set]
    ihave Ml := xea_cv hMl $$ Ml
    ihave HT := xgb_closeT (j := j) ps pq pl hinv' $$ Pps Ppq Ppl Ms Mq Ml
    iapply xgb_ep (Gr0 := Gr0) hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a4])
      (fun i hi => by
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl <;>
          (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact ak _ (by simp)))
      hpr' $$ Hc S24 S16 S8 Hra
    iintro %f' %hret Hs Hra
    iapply K $$ %f' %hret HT Hs Hra
  · have hm1 : ss[k]'hssk = -1 := by omega
    have hm : (BitVec.ofInt 32 (ss[k]'hssk)).msb = true := by rw [hm1]; decide
    simp only [hm] at hrip
    simp at hrip
    have hLt : xgbLt k ss lt = lt := by
      have : ss.getD k (-1) = ss[k]'hssk := by simp [List.getD_eq_getElem?_getD, hssk]
      simp only [xgbLt, this, hneg, if_false]
    ihave Ml := xea_cv (Q := mblock pl (xgbLt k ss lt).length ((xgbLt k ss lt).map (BitVec.ofNat 8)))
      (by rw [hLt]) $$ Ml
    ihave HT := xgb_closeT (j := j) ps pq pl hinv' $$ Pps Ppq Ppl Ms Mq Ml
    iapply xgb_ep (Gr0 := Gr0) hcfg hrip b4 bk hpr' $$ Hc S24 S16 S8 Hra
    iintro %f' %hret Hs Hra
    iapply K $$ %f' %hret HT Hs Hra
end fin

section site
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}

set_option maxHeartbeats 8000000 in
theorem xgb_t1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cd9d#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40cda7#64) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x2#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (0x2#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc

set_option maxHeartbeats 8000000 in
theorem xgb_g1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ce26#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40cda7#64) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0x2#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ce32#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xgb_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn hN $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xgb_s1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {w : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cd8b#64) (h4 : (f .GPR)[4]! = s - 8) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 18 -∗ ptsN (s - 8) (.own 1) rwPerm 8 w -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s ((· = 0x40cda7#64)) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0x2#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : ((· = 0x40cda7#64)) = Np at *
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Pw HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  rw [ptsN_eq_bytes 8 (s - 8) w]
  xstep Hc with Pw (v := w)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4])
  all_goals try mside
  ihave Pw := ptsN_of_bytes $$ Pw
  ihave Pw := slots_of_ptsN $$ Pw
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs Pw
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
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
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x2#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xgb_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x2#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xgb_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xpPost Gr s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x2#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xgb_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end site

section deopt
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xgb_deopt {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cda7#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = j)
    (hk : ∀ i ∈ [5, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 328 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40cd20#64 xgbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 224) 25 -∗ xjOs os -∗
      xjBuf j s.buf -∗ xjGuards j s.guards s.nguardsTotal -∗ xjFailed j s.failed -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40cdd8#64 ∧ (f' .GPR)[4]! = sp - 24 ∧ (f' .GPR)[3]! = j ∧
          ∀ i ∈ [5, 13, 14, 15], (f' .GPR)[i]! = Gr[i]!⌝ -∗
        slots (sp - 224) 25 -∗ xjOs os -∗ xjBuf j (xeaDeopt 3 s).buf -∗
        xjGuards j (xeaDeopt 3 s).guards (xeaDeopt 3 s).nguardsTotal -∗ xjFailed j (xeaDeopt 3 s).failed -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hos HB HGd HF K
  ihave ⟨%vs, %⟨hg1, hg2, hg3⟩, Hv, Hn, Ht⟩ := xea_G.1 $$ HGd
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try pside
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  have hr12 : gpr32 f 12 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have q3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have q4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have q12 : (f .GPR)[12]! = BitVec.ofNat 64 s.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have qk : ∀ i ∈ [5, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk _ (by simp))
  generalize hG1 : f .GPR = G1 at *
  replace q3 : (G1 : Vector (BitVec 64) 16)[3]! = j := q3
  replace q4 : (G1 : Vector (BitVec 64) 16)[4]! = sp - 24 := q4
  replace q12 : (G1 : Vector (BitVec 64) 16)[12]! = BitVec.ofNat 64 s.guards.length := q12
  replace qk : ∀ i ∈ [5, 13, 14, 15], (G1 : Vector (BitVec 64) 16)[i]! = Gr[i]! := qk
  xstep Hc
  xstep Hc
  rw [hr12] at hrip
  clear hr12 hk h4 h3
  by_cases hfull : s.guards.length = 64
  · have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = true := by rw [hfull]; decide
    simp only [hz] at hrip
    simp at hrip
    ihave HF := xea_F.1 $$ HF
    rw [ptsN_eq_bytes 1 (j + 344#64) _]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (rw [hgpr])
    all_goals try (rw [q3])
    all_goals try pside
    ihave HF := ptsN_of_bytes $$ HF
    ihave HF := xea_F1 $$ HF
    xstep Hc
    have hd : xeaDeopt 3 s = { s with failed := true } := by simp [xeaDeopt, hfull]
    rw [hd]
    ihave Hn := ptsN_of_bytes $$ Hn
    ihave HGd := xea_closeG (j := j) s.guards s.nguardsTotal vs hg1 hg2 hg3 $$ Hv Hn Ht
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact q4, by rw [hgpr]; exact q3,
      fun i hi => by rw [hgpr]; exact qk i hi⟩ Hs Hos HB HGd HF
  · have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hfull
      have h' := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at h'; omega
    simp only [hz] at hrip
    simp at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q12]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Hn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3])
    all_goals try (rw [q3])
    all_goals try (rw [hx])
    all_goals try pside
    ihave Hn := ptsN_of_bytes $$ Hn
    ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 32) 24 1 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ Hs1
    rw [ptsN_eq_bytes 8 (sp - 32) w2]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cdcc#64 := ⟨_, rfl⟩
    have h4b : (f .GPR)[4]! - 8 = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]; bv_omega
    have h4b' : (G1 : Vector (BitVec 64) 16)[4]! - 8 = sp - 32 := by rw [q4]; bv_omega
    xstep Hc with P2 writes (bytesOf 8 ra1)
    all_goals try (rw [h4b])
    all_goals try (rw [h4b'])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; exact h4b'
    have h7c : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, q3]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 3 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
    have hkc : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G1[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
      (pm := pm) (j := j) (bs := s.buf) (cc := some 3) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; bv_omega) h7c h6c (by intro c hc; cases hc; decide) (by omega)
    rw [h4c, show sp - 32 - 192 = sp - 224 by bv_omega] at M
    iapply M $$ HR HΦ Hs Hos HB P2
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs, Hos, HB⟩ P2
    subst hra1
    ihave P2 := xeb_slot $$ P2
    have g3 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by decide), hkc 3 (by simp)]; exact q3
    have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 s.guards.length := by
      rw [hk2 12 (by decide), hkc 12 (by simp)]; exact q12
    have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
    have gk : ∀ i ∈ [5, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := fun i hi => by
      rw [hk2 i (by simp at hi ⊢; omega), hkc i (by simp at hi ⊢; omega)]; exact qk i hi
    have hx2 : gpr32 f2 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
      simp only [gpr32]; rw [hax]; simp only [List.length_append, xea_bf_len]; congr 1
    clear hk2 hkc M
    have hn : s.guards.length < vs.length := by omega
    ihave ⟨Hv1, ⟨%w3, Hw⟩, Hv3⟩ := xea_split vs s.guards.length hn (j + 56#64) $$ Hv
    rw [ptsN_eq_bytes 4 _ w3]
    have hadr : (f2 .GPR)[3]! + (f2 .GPR)[12]! <<< 2#2 + 56#64 =
        j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      rw [g3, g12]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
    xstep Hc with Hw writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx2])
    all_goals try pside
    ihave Hw := ptsN_of_bytes $$ Hw
    ihave Hv := xea_join vs s.guards.length hn (j + 56#64) _ $$ Hv1 Hw Hv3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    have g3' : (f2 .GPR)[3]! + 316#64 = j + 316#64 := by rw [g3]
    xstep Hc with Ht writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [hgpr])
    all_goals try (rw [g3'])
    all_goals try xeaside4
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    ihave Ht := ptsN_of_bytes $$ Ht
    have hd : xeaDeopt 3 s = { s with
        buf := s.buf ++ Jit.branchFwdB (some 3)
        guards := s.guards ++ [s.buf.length + 2]
        nguardsTotal := s.nguardsTotal + 1 } := by simp [xeaDeopt, hfull]
    rw [hd]
    have C := xea_closeG (j := j) (s.guards ++ [s.buf.length + 2]) (s.nguardsTotal + 1)
      (vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))) (by simp; omega) (by simp [hg2])
      (by rw [List.length_append, List.length_singleton, xea_take_set _ _ _ hn, hg3]; simp)
    simp only [List.length_append, List.length_singleton] at C
    ihave HGd := C $$ Hv Hn Ht
    ihave Hs := slots_cat 24 1 (b := sp - 32) (by bv_omega) $$ Hs P2
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact g4, by rw [hgpr]; exact g3,
      fun i hi => by rw [hgpr]; exact gk i hi⟩ Hs Hos HB HGd HF
end deopt

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xgb_refE (k : Nat) (u : Jit.JS) :
    xgbRef k u = { u with stype := u.stype.set k 3, ltype := xgbLt k u.ssrc u.ltype } := by
  unfold xgbRef xgbLt; split <;> simp_all

theorem xgb_close {j pmp : Addr} {k : Nat} {s u : Jit.JS} (h1 : u.fix = s.fix) (h2 : u.pcMap = s.pcMap)
    (h3 : u.deoptExit = s.deoptExit) (h4 : u.epilogue = s.epilogue) (h5 : u.stype = s.stype)
    (h6 : u.ssrc = s.ssrc) (h7 : u.ltype = s.ltype) (hpF : ∀ x ∈ s.fix, x.2 < s.pcMap.length) :
    ⊢ xjBuf j u.buf -∗ xjPcMap j pmp s.pcMap -∗ xjFix j s.fix -∗ xjDE j s.deoptExit s.epilogue -∗
      xjGuards j u.guards u.nguardsTotal -∗ xjTypes j (s.stype.set k 3) s.ssrc (xgbLt k s.ssrc s.ltype) -∗
      xjFailed j u.failed -∗ xjSt j pmp (xgbRef k u) := by
  rw [xgb_refE]
  unfold xjSt
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7]
  iintro HB HP HF HD HG HT HFl
  isplitr
  · ipureintro; exact hpF
  iframe


theorem xgb_kk {A B C : Vector (BitVec 64) 16} (h1 : ∀ i ∈ calleeSaved, A[i]! = B[i]!)
    (h2 : ∀ i ∈ [3, 5, 13, 14, 15], B[i]! = C[i]!) : ∀ i ∈ [3, 5, 13, 14, 15], A[i]! = C[i]! :=
  fun i hi => (h1 i (by simp [calleeSaved] at hi ⊢; omega)).trans (h2 i hi)

set_option hygiene false in
macro "xgbkk" : tactic => `(tactic| (intro i hi; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])))

set_option hygiene false in
macro "xgbr" : tactic => `(tactic| first
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, c2, c3, c6, c7, c8, c9]; done)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, c2, c3, c6, c7, c8, c9] <;> rfl)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; done)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, kk 3 (by simp), c3]; done)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, c3, c8, c9]; done)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, c3, c8, c9]; rfl)
  | (simp (disch := decide) [hgpr, e1, e2, e0, vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]; done)
  | (simp (disch := decide) only [hgpr, e1, e2, e0, vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]; rfl))

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xh_guard_bool_spec := by
  replace hrip : f .RIP = 0x40cd20#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ Hs Hos HS Hra K
  ihave #Hc := (rtCtx_text.trans xgb_code) $$ HR
  rw [xgb_jexec r k i s hb]
  ihave HS := xea_unSt $$ HS
  icases HS with ⟨%hpF, HB, HP, HF, HD, HGd, HT, HFl⟩
  ihave ⟨Hs, Hs5⟩ := (slots_split (b := sp - 40) 35 5 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w40, P40⟩, Hs5⟩ := slots_succ.1 $$ Hs5
  ihave Hs5 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs5
  ihave ⟨⟨%w32, P32⟩, Hs5⟩ := slots_succ.1 $$ Hs5
  ihave Hs5 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs5
  ihave ⟨⟨%w24, S24⟩, Hs5⟩ := slots_succ.1 $$ Hs5
  ihave Hs5 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs5
  ihave ⟨⟨%w16, S16⟩, Hs5⟩ := slots_succ.1 $$ Hs5
  ihave Hs5 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs5
  ihave ⟨⟨%w8, S8⟩, -⟩ := slots_succ.1 $$ Hs5
  rw [ptsN_eq_bytes 8 (sp - 8) w8, ptsN_eq_bytes 8 (sp - 16) w16, ptsN_eq_bytes 8 (sp - 24) w24,
    ptsN_eq_bytes 8 (sp - 32) w32, ptsN_eq_bytes 8 (sp - 40) w40]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  xstep Hc with S8 writes (bytesOf 8 b12)
  all_goals try (rw [show Gr[4]! - 8 = sp - 8 by rw [hsp]])
  all_goals try (subst hb12; mside)
  have q6 : gpr32 f 6 = BitVec.ofNat 32 r := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 := hgpr
  generalize hG0 : f .GPR = G0 at *
  have g0 : G0[4]! = sp - 8 := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = G0[5]! := ⟨_, rfl⟩
  have hb5' : G0[5]! = Gr[5]! := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc with S16 writes (bytesOf 8 b5)
  all_goals try (rw [g0, show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try (subst hb5; mside)
  xstep Hc
  have q2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  xstep Hc
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 16 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0]; bv_omega
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = G2[3]! := ⟨_, rfl⟩
  have hb3' : G2[3]! = Gr[3]! := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc with S24 writes (bytesOf 8 b3)
  all_goals try (rw [g2, show sp - 16 - 8 = sp - 24 by bv_omega])
  all_goals try (subst hb3; mside)
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have c4 : G1[4]! = sp - 24 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  have c3 : G1[3]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h7]
  have c5 : G1[5]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [q2]; apply BitVec.eq_of_toNat_eq; simp
  have c8 : G1[8]!.setWidth 32 = BitVec.ofNat 32 r := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [q6]; apply BitVec.eq_of_toNat_eq; simp
  have c9 : G1[9]!.setWidth 8 = 0#8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
  have c7 : G1[7]! = j := by
    rw [e1, e2, e0]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h7]
  have c6 : G1[6]!.setWidth 32 = 0#32 := by
    rw [e1, e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne] <;> rfl
  have c2 : G1[2]!.setWidth 32 = 1#32 := by
    rw [e1, e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne] <;> rfl
  have ck : ∀ i ∈ [13, 14, 15], G1[i]! = Gr[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have kk : ∀ i ∈ [3, 5, 13, 14, 15], G1[i]! = G1[i]! := fun _ _ => rfl
  -- call 1
  xstep Hc with P32 writes (bytesOf 8 (0#64))
  all_goals try (rw [c4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with P40 writes (bytesOf 8 (0xb#64))
  all_goals try (rw [c4, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have C := xgb_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os) (bs := s.buf) (va := 0xb#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x89) (reg := r) (rm := 11) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4] <;> bv_omega)
    (by bv_omega) (by bv_omega) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr)
    rfl rfl (by decide) (by decide) (by decide) hr (by decide) (by decide) (by decide) (by omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  have kk0 : ∀ i ∈ [3, 5, 13, 14, 15], (f .GPR)[i]! = G1[i]! := by xgbkk
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs Hos HB P40 P32
  have kk1 := xgb_kk hk1 kk0
  clear hk1 kk0 hgpr kk
  replace hr1 : f1 .RIP = 0x40cd44#64 := hr1
  generalize hG3 : f1 .GPR = G3 at *
  have kk := kk1
  have g4 : (G3 : Vector (BitVec 64) 16)[4]! = sp - 40 := h41
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 56) 33 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w56, P56⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 48) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w48, P48⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w48, ptsN_eq_bytes 8 (sp - 56) w56]
  xstep Hc with P48 writes (bytesOf 8 (0#64))
  all_goals try (rw [g4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with P56 writes (bytesOf 8 (0xb#64))
  all_goals try (rw [g4, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave P56 := ptsN_of_bytes $$ P56
  ihave P48 := ptsN_of_bytes $$ P48
  ihave ⟨Hs4, Hs⟩ := (slots_split (b := sp - 288) 4 29 (by bv_omega)).1 $$ Hs
  have C := xgb_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 56) (j := j) (os := os)
    (bs := s.buf ++ SafeJIT.X86.Jit.emitB 0 1 0x89 r false 11 0) (va := 0xb#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x31) (reg := 15) (rm := 11) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [g4]; bv_omega)
    (by bv_omega) (by bv_omega) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by have := xp_emitB_len 0 1 0x89 r false 11 0; simp only [List.length_append]; omega)
  rw [show sp - 56 - 232 = sp - 288 by bv_omega, show sp - 56 + 8#64 = sp - 48 by bv_omega] at C
  have kk0 : ∀ i ∈ [3, 5, 13, 14, 15], (f1 .GPR)[i]! = G1[i]! := by
    intro i hi; rw [← kk i hi]; revert i hi; xgbkk
  iapply C $$ Hc HR HΦ Hs Hos HB P56 P48
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs Hos HB P56 P48
  have kk2 := xgb_kk hk2 kk0
  clear hk2 kk0 hgpr kk kk1
  replace hr2 : f2 .RIP = 0x40cd65#64 := hr2
  generalize hG4 : f2 .GPR = G4 at *
  have kk := kk2
  have g4 : (G4 : Vector (BitVec 64) 16)[4]! = sp - 56 := h42
  ihave P56 := slots_of_ptsN $$ P56
  ihave P48 := slots_of_ptsN $$ P48
  ihave Hs := slots_cat (b := sp - 288) 4 29 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat (b := sp - 56) 33 1 (by bv_omega) $$ Hs P56
  ihave Hs := slots_cat (b := sp - 48) 34 1 (by bv_omega) $$ Hs P48
  rw [ptsN_eq_bytes 8 (sp - 40) (0xb#64), ptsN_eq_bytes 8 (sp - 32) (0#64)]
  xstep Hc
  have e5 := hgpr
  generalize hG5 : f2 .GPR = G5 at *
  have g5 : G5[4]! = sp - 24 := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have kk5 : ∀ i ∈ [3, 5, 13, 14, 15], G5[i]! = G1[i]! := by
    intro i hi; rw [← kk i hi]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne])
  clear kk
  have kk := kk5
  xstep Hc
  xstep Hc
  xstep Hc with P32 writes (bytesOf 8 (0#64))
  all_goals try (rw [g5, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with P40 writes (bytesOf 8 (0xb#64))
  all_goals try (rw [g5, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  xstep Hc
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have C := xgb_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os)
    (bs := s.buf ++ SafeJIT.X86.Jit.emitB 0 1 0x89 r false 11 0 ++ SafeJIT.X86.Jit.emitB 0 1 0x31 15 false 11 0) (va := 0xb#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [g5]; bv_omega)
    (by bv_omega) (by bv_omega) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr) (by xgbr)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by have := xp_emitB_len 0 1 0x89 r false 11 0; have := xp_emitB_len 0 1 0x31 15 false 11 0
        simp only [List.length_append]; omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  have kk0 : ∀ i ∈ [3, 5, 13, 14, 15], (f2 .GPR)[i]! = G1[i]! := by
    intro i hi; rw [← kk i hi]; revert i hi; xgbkk
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs Hos HB P40 P32
  have kk3 := xgb_kk hk3 kk0
  clear hk3 kk0 hgpr kk kk2 kk5
  replace hr3 : f3 .RIP = 0x40cd8a#64 := hr3
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  generalize hG6 : f3 .GPR = G6 at *
  have g6 : (G6 : Vector (BitVec 64) 16)[4]! = sp - 40 := h43
  rw [ptsN_eq_bytes 8 (sp - 40) (0xb#64)]
  xstep Hc with P40 (v := 0xb#64)
  all_goals try (rw [g6])
  all_goals try mside
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P40 := slots_of_ptsN $$ P40
  ihave Hs := slots_cat (b := sp - 40) 35 1 (by bv_omega) $$ Hs P40
  ihave ⟨Hs18, Hs⟩ := (slots_split (b := sp - 176) 18 18 (by bv_omega)).1 $$ Hs
  have kk4 : ∀ i ∈ [3, 5, 13, 14, 15], (f3 .GPR)[i]! = G1[i]! := by
    intro i hi; rw [← kk3 i hi]; revert i hi; xgbkk
  have hl1 : (s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3).length + 1 < 2 ^ 29 := by
    have := xp_emitB_len 0 1 0x89 r false 11 0; have := xp_emitB_len 0 1 0x31 15 false 11 0
    have := xp_emitB_len 0 1 0x83 7 false 11 0
    simp only [List.length_append, xgbE1, xgbE2, xgbE3]; omega
  ihave HB := xea_cv (P := xjBuf j (s.buf ++ SafeJIT.X86.Jit.emitB 0 1 0x89 r false 11 0 ++ SafeJIT.X86.Jit.emitB 0 1 0x31 15 false 11 0 ++ SafeJIT.X86.Jit.emitB 0 1 0x83 7 false 11 0))
    (Q := xjBuf j (s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3)) rfl $$ HB
  ihave Hs := slots_mv (a := sp - 176) (b := sp - 24 - 152) (by bv_omega) $$ Hs
  ihave P32 := (show iprop(ptsN (sp - 32) (.own 1) rwPerm 8 (0#64)) ⊢ ptsN (sp - 24 - 8) (.own 1) rwPerm 8 (0#64) from
    (show sp - 32 = sp - 24 - 8 by bv_omega) ▸ .rfl) $$ P32
  iapply xgb_s1 (Gr := f3 .GPR) (s := sp - 24) (j := j) hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g6]; bv_omega)
    ((kk4 3 (by simp)).trans c3) (fun _ _ => rfl) hl1 $$ Hc HR HΦ Hs P32 Hos HB
  iintro %f4 %⟨hc4, hr4, h44, hk4⟩ Hs Hos HB
  replace hr4 : f4 .RIP = 0x40cda7#64 := hr4
  have q4 : ∀ i ∈ [3, 5, 13, 14, 15], (f4 .GPR)[i]! = G1[i]! := fun i hi =>
    (hk4 i (by simp [calleeSaved] at hi ⊢; omega)).trans (kk4 i hi)
  ihave Hs := slots_cat (a := sp - 320) (b := sp - 24 - 152) 18 19 (by bv_omega) $$ Hs18 Hs
  ihave ⟨Hs12, Hs⟩ := (slots_split (a := sp - 320) (b := sp - 224) 12 25 (by bv_omega)).1 $$ Hs
  have hl2 : (s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3 ++ [2#8]).length + 16 < 2 ^ 29 := by
    have := xp_emitB_len 0 1 0x89 r false 11 0; have := xp_emitB_len 0 1 0x31 15 false 11 0
    have := xp_emitB_len 0 1 0x83 7 false 11 0
    simp only [List.length_append, List.length_singleton, xgbE1, xgbE2, xgbE3]; omega
  have D := xgb_deopt (E := E) (Φ := Φ) (pm := pm) (os := os) (Gr := G1)
    (s := { s with buf := s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3 ++ [2#8] }) hc4 hr4 h44
    ((q4 3 (by simp)).trans c3) (fun i hi => q4 i (by simp at hi ⊢; omega)) hal hsl hl2
  dsimp only at D
  iapply D $$ Hc HR HΦ Hs Hos HB HGd HFl
  iintro %f5 %⟨hc5, hr5, h45, h35, hk5⟩ Hs Hos HB HGd HFl
  ihave Hs := slots_cat (a := sp - 320) (b := sp - 224) 12 25 (by bv_omega) $$ Hs12 Hs
  rw [hb3'] at hb3; rw [hb5'] at hb5
  subst hb3 hb5 hb12
  iapply xgb_fin (Gr0 := Gr) (k := k) hc5 hr5 h45 h35 (by rw [hk5 5 (by decide)]; exact c5)
    (fun i hi => (hk5 i (by simp at hi ⊢; omega)).trans (ck i hi)) hk hpr' $$ Hc HT S24 S16 S8 Hra
  iintro %f6 %hret HT Hs3 Hra
  ihave Hs := slots_cat (a := sp - 320) (b := sp - 24) 37 3 (by bv_omega) $$ Hs Hs3
  have hd := xea_dfield 3 { s with buf := s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3 ++ [2#8] }
  iapply K $$ %f6 %hret [Hs Hos HB HP HF HD HGd HT HFl] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [Hos]
  · iexact Hos
  have Cl := xgb_close (j := j) (pmp := pmp) (k := k) (s := s)
    (u := xeaDeopt 3 { s with buf := s.buf ++ xgbE1 r ++ xgbE2 ++ xgbE3 ++ [2#8] })
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2 hpF
  iapply Cl $$ HB HP HF HD HGd HT HFl
end main

end SafeJIT.X86.Sep
