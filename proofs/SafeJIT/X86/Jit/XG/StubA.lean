import SafeJIT.X86.Jit.XG.ApplyFixups
import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.BridgeW7

/-! `gen_stub` (`src/x86_64/jit.c`), part 1: the model of the stub and the byte-patch loops. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- `patchAll` of guards to `M`. -/
def xstPA (bs : List Byte) (M : Nat) : List Nat → List Byte
  | [] => bs
  | g :: gs => xstPA (xafSet4 bs g (Jit.relTo g M)) M gs

theorem xstPA_length (M : Nat) : ∀ (gs : List Nat) (bs : List Byte), (xstPA bs M gs).length = bs.length
  | [], _ => rfl
  | g :: gs, bs => by rw [xstPA, xstPA_length M gs, xaf_set4_length]

theorem xst_patchTo (a t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.patchTo a t) i s = ((), { s with buf := xafSet4 s.buf a (Jit.relTo a t) }) := rfl

theorem xst_patchAll (i : Jit.JIn) : ∀ (gs : List Nat) (s : Jit.JS),
    Jit.jexec (Jit.patchAll gs) i s = ((), { s with buf := xstPA s.buf s.buf.length gs })
  | [], s => rfl
  | g :: gs, s => by
    rw [Jit.patchAll, Jit.jexec_bind]
    have : Jit.jexec (Jit.patchHere g) i s = ((), { s with buf := xafSet4 s.buf g (Jit.relTo g s.buf.length) }) := rfl
    rw [this]; dsimp only
    rw [xst_patchAll i gs, xaf_set4_length]; rfl

/-- The bytes `materialize k kind a` appends. -/
def vsarith_matB (i : Jit.JIn) (k : Int) (kind : Nat) (a : BitVec 64) : List Byte :=
  if kind = Jit.P_REG then Jit.stB Jit.R_SLOTS ((i.fc.nlocals + k) * 8) (Jit.preg k.toNat)
  else if kind = Jit.P_LOCAL ∧ a.toNat < Jit.NLREG then
    Jit.stB Jit.R_SLOTS ((i.fc.nlocals + k) * 8) (Jit.locReg a.toNat)
  else
    (if kind = Jit.P_LOCAL then Jit.ldB Jit.T1 Jit.R_SLOTS (Jit.localOff a.toNat)
     else Jit.liB Jit.T1 (Jit.constVal a).toInt) ++ Jit.stB Jit.R_SLOTS ((i.fc.nlocals + k) * 8) Jit.T1

theorem vsarith_jexec_mat (k : Int) (kind : Nat) (a : BitVec 64) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.materialize k kind a) i s = ((), { s with buf := s.buf ++ vsarith_matB i k kind a }) := by
  unfold Jit.materialize Jit.stackOff vsarith_matB Jit.loadConst
  split
  · rename_i h; simp [h, Jit.jexec_bind]
  split
  · rename_i h h'; simp [h, h', Jit.jexec_bind]
  split
  · rename_i h h' h''; simp [h, h', h'', Jit.jexec_bind, List.append_assoc]
  · rename_i h h' h''; simp [h, h', h'', Jit.jexec_bind, Jit.jexec_LI, List.append_assoc]

/-- The bytes `stubN k c` appends (from the snapshot `spb`/`spk`/`spa`). -/
def vsarith_stubB (i : Jit.JIn) (spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) : Nat → Nat → List Byte
  | _, 0 => []
  | k, c + 1 => vsarith_matB i k (spk.getD (k - spb) 0) (spa.getD (k - spb) 0) ++
      vsarith_stubB i spb spk spa (k + 1) c

theorem vsarith_jexec_stubN (i : Jit.JIn) : ∀ (c k : Nat) (s : Jit.JS),
    Jit.jexec (Jit.stubN k c) i s = ((), { s with buf := s.buf ++ vsarith_stubB i s.spb s.spk s.spa k c })
  | 0, k, s => by simp [Jit.stubN, vsarith_stubB]
  | c + 1, k, s => by
    rw [Jit.stubN, Jit.jexec_bind, Jit.jexec_get]; dsimp only
    rw [Jit.jexec_bind, vsarith_jexec_mat]; dsimp only
    rw [vsarith_jexec_stubN i c]
    simp [vsarith_stubB, List.append_assoc]

theorem vsarith_stubB_snoc (i : Jit.JIn) (spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) :
    ∀ (c k : Nat), vsarith_stubB i spb spk spa k (c + 1) = vsarith_stubB i spb spk spa k c ++
      vsarith_matB i ((k + c : Nat) : Int) (spk.getD (k + c - spb) 0) (spa.getD (k + c - spb) 0)
  | 0, k => by simp [vsarith_stubB]
  | c + 1, k => by
    rw [vsarith_stubB, vsarith_stubB_snoc i spb spk spa c (k + 1), vsarith_stubB, List.append_assoc,
      show k + 1 + c = k + (c + 1) by omega]

theorem vsarith_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [Jit.emitB, Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    Jit.le32] <;> (repeat' split) <;> omega

theorem vsarith_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB
  split
  · split <;> simp [Jit.le32]
  split
  · have := vsarith_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]
    simp [Jit.le32]; omega
  · simp [Jit.le32]

theorem vsarith_matB_len (i : Jit.JIn) (k : Int) (kind : Nat) (a : BitVec 64) :
    (vsarith_matB i k kind a).length ≤ 24 := by
  have h1 := vsarith_emitB_len 0 1 0x89 Jit.T1 true Jit.R_SLOTS ((i.fc.nlocals + k) * 8)
  have h2 := vsarith_emitB_len 0 1 0x8b Jit.T1 true Jit.R_SLOTS (Jit.localOff a.toNat)
  have h3 := vsarith_liB_len Jit.T1 (Jit.constVal a).toInt
  have h4 := vsarith_emitB_len 0 1 0x89 (Jit.preg k.toNat) true Jit.R_SLOTS ((i.fc.nlocals + k) * 8)
  have h5 := vsarith_emitB_len 0 1 0x89 (Jit.locReg a.toNat) true Jit.R_SLOTS ((i.fc.nlocals + k) * 8)
  unfold vsarith_matB Jit.stB Jit.ldB
  split
  · exact Nat.le_trans h4 (by omega)
  split
  · exact Nat.le_trans h5 (by omega)
  split <;> simp only [List.length_append] <;> omega

theorem vsarith_stubB_len (i : Jit.JIn) (spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) :
    ∀ (c k : Nat), (vsarith_stubB i spb spk spa k c).length ≤ 24 * c
  | 0, k => by simp [vsarith_stubB]
  | c + 1, k => by
    rw [vsarith_stubB, List.length_append]
    have := vsarith_matB_len i k (spk.getD (k - spb) 0) (spa.getD (k - spb) 0)
    have := vsarith_stubB_len i spb spk spa c (k + 1)
    omega

/-- The number of snapshot slots the stub materializes. -/
abbrev vsarith_stC (i : Jit.JIn) (s : Jit.JS) (pc : Nat) : Nat := min (i.fc.depthAt pc - s.spb).toNat Jit.NPOOL

/-- The code after the stub. -/
def xstBuf (i : Jit.JIn) (s : Jit.JS) (pc : Nat) : List Byte :=
  let L1 := s.buf ++ Jit.branchFwdB none
  let L2 := xstPA L1 L1.length s.guards ++ vsarith_stubB i s.spb s.spk s.spa s.spb (vsarith_stC i s pc)
  let L3 := L2 ++ Jit.liB 0 pc ++ Jit.liB 1 (i.fc.depthAt pc) ++ Jit.branchFwdB none
  let L4 := xafSet4 L3 (L3.length - 4) (Jit.relTo (L3.length - 4) s.deoptExit)
  xafSet4 L4 (L1.length - 4) (Jit.relTo (L1.length - 4) L3.length)

theorem xst_model (i : Jit.JIn) (s : Jit.JS) (pc : Nat) (hg : s.guards ≠ []) :
    Jit.jexec (Jit.genStub pc) i s = ((), { s with buf := xstBuf i s pc }) := by
  have hg' : s.guards.length ≠ 0 := by simpa using hg
  simp only [Jit.genStub, Jit.jexec_bind, Jit.jexec_get, hg', if_true, ne_eq, not_false_eq_true]
  rw [show Jit.jumpFwd = Jit.branchFwd none from rfl, Jit.jexec_branchFwdB]; dsimp only
  rw [xst_patchAll]; dsimp only
  simp only [Jit.jexec_get, Jit.jexec_read]
  rw [vsarith_jexec_stubN]; dsimp only
  rw [Jit.jexec_LI]; dsimp only
  rw [Jit.jexec_LI]; dsimp only
  rw [Jit.jumpBack, Jit.jexec_bind, show Jit.jumpFwd = Jit.branchFwd none from rfl, Jit.jexec_branchFwdB]; dsimp only
  rw [xst_patchTo]; dsimp only
  rw [show ∀ (a : Nat) (s : Jit.JS), Jit.jexec (Jit.patchHere a) i s =
    ((), { s with buf := xafSet4 s.buf a (Jit.relTo a s.buf.length) }) from fun _ _ => rfl]
  simp only [xstBuf, xaf_set4_length, List.length_append]
  rfl

open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

/-- The bytes of `gen_stub`, `0x40d010`–`0x40d165`. -/
def xstCode : List Byte :=
  [0x8b, 0x97, 0x38, 0x01, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x06, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x41, 0x56, 0x41, 0x55, 0x4c, 0x63, 0xee, 0xbe, 0xff, 0xff, 0xff, 0xff, 0x41, 0x54, 0x55, 0x53,
   0x48, 0x89, 0xfb, 0xe8, 0xe8, 0xef, 0xff, 0xff, 0x45, 0x31, 0xc0, 0x48, 0x63, 0xe8, 0x8b, 0x83,
   0x38, 0x01, 0x00, 0x00, 0x85, 0xc0, 0x7e, 0x3c, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x4a, 0x63, 0x44, 0x83, 0x38, 0x8b, 0x7b, 0x10, 0x31, 0xc9, 0x8d, 0x50, 0x04, 0x29, 0xd7, 0x48,
   0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x34, 0x02, 0x48, 0x83,
   0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x49, 0x83, 0xc0, 0x01, 0x44, 0x39, 0x83, 0x38, 0x01,
   0x00, 0x00, 0x7f, 0xcc, 0x48, 0x8b, 0x03, 0x8b, 0xb3, 0x90, 0x01, 0x00, 0x00, 0x41, 0xbe, 0x04,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0x40, 0x40, 0x42, 0x0f, 0xbf, 0x04, 0x68, 0x29, 0xf0, 0x44, 0x39,
   0xf0, 0x44, 0x0f, 0x4e, 0xf0, 0x45, 0x31, 0xe4, 0x85, 0xc0, 0x7e, 0x34, 0x4a, 0x8b, 0x8c, 0xe3,
   0x98, 0x01, 0x00, 0x00, 0x44, 0x01, 0xe6, 0x48, 0x89, 0xdf, 0x42, 0x0f, 0xb6, 0x94, 0x23, 0x94,
   0x01, 0x00, 0x00, 0x49, 0x83, 0xc4, 0x01, 0xe8, 0xf4, 0xfd, 0xff, 0xff, 0x45, 0x39, 0xe6, 0x7e,
   0x0f, 0x8b, 0xb3, 0x90, 0x01, 0x00, 0x00, 0xeb, 0xd3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x4c, 0x89, 0xea, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xc3, 0xf6, 0xff, 0xff, 0x48, 0x8b, 0x03,
   0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x48, 0x8b, 0x40, 0x40, 0x4a, 0x0f, 0xbf, 0x14,
   0x68, 0xe8, 0xaa, 0xf6, 0xff, 0xff, 0x44, 0x8b, 0x63, 0x30, 0x48, 0x89, 0xdf, 0xbe, 0xff, 0xff,
   0xff, 0xff, 0xe8, 0x09, 0xef, 0xff, 0xff, 0x31, 0xc9, 0x8d, 0x50, 0x04, 0x44, 0x89, 0xe7, 0x48,
   0x98, 0x29, 0xd7, 0x48, 0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88,
   0x34, 0x02, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x8b, 0x73, 0x10, 0x8d, 0x45,
   0x04, 0x31, 0xc9, 0x29, 0xc6, 0x48, 0x8b, 0x43, 0x08, 0x89, 0xf2, 0xd3, 0xea, 0x83, 0xc1, 0x08,
   0x88, 0x14, 0x28, 0x48, 0x83, 0xc5, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe9, 0x5b, 0x5d, 0x41, 0x5c,
   0x41, 0x5d, 0x41, 0x5e, 0xc3]

theorem xstCode_code : textCode ⊢ codeAt 0x40d010#64 xstCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40d05f`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteA {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d05f#64) (h3 : (g .GPR)[3]! = j)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h7 : gpr32 g 7 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40d077#64 else 0x40d05f#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h7
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v7] at hgpr
  have v6 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v6, h1] at hgpr
  have c0 : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [c0] at hgpr
  have hv8 : BitVec.setWidth 8 (BitVec.setWidth 64 (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8))) =
      (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)) := by rw [xaf_sw, xaf_byteval D hk]
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  xstep Hc with Hw writes (bytesOf 1 (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)))
  all_goals try (rw [h0])
  all_goals try (rw [hv8])
  all_goals try pside
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hb := Kb $$ %_ Hw
  xstep Hc
  have c1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r7
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40d077#64 else 0x40d05f#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r0,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r7,
    fun i a0 a1 a2 a6 => by rw [hgpr]; exact rk i a0 a1 a2 a6⟩ Hp Hb

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40d123`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d123#64) (h3 : (g .GPR)[3]! = j)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h7 : gpr32 g 7 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40d13b#64 else 0x40d123#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h7
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v7] at hgpr
  have v6 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v6, h1] at hgpr
  have c0 : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [c0] at hgpr
  have hv8 : BitVec.setWidth 8 (BitVec.setWidth 64 (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8))) =
      (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)) := by rw [xaf_sw, xaf_byteval D hk]
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  xstep Hc with Hw writes (bytesOf 1 (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)))
  all_goals try (rw [h0])
  all_goals try (rw [hv8])
  all_goals try pside
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hb := Kb $$ %_ Hw
  xstep Hc
  have c1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r7
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40d13b#64 else 0x40d123#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r0,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r7,
    fun i a0 a1 a2 a6 => by rw [hgpr]; exact rk i a0 a1 a2 a6⟩ Hp Hb

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40d145`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteC {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d145#64) (h3 : (g .GPR)[3]! = j)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h6 : gpr32 g 6 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40d15c#64 else 0x40d145#64) ∧
          (g' .GPR)[5]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 6 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h6
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v6 : gpr32 f 6 = D := by
    rw [← h6]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v6] at hgpr
  have v2 : gpr32 f 2 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v2, h1] at hgpr
  have c0 : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [c0] at hgpr
  have hv8 : BitVec.setWidth 8 (BitVec.setWidth 64 (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8))) =
      (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)) := by rw [xaf_sw, xaf_byteval D hk]
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  xstep Hc with Hw writes (bytesOf 1 (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)))
  all_goals try (rw [h5])
  all_goals try (rw [hv8])
  all_goals try pside
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hb := Kb $$ %_ Hw
  xstep Hc
  have c1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r6 : gpr32 f 6 = D := by
    rw [← h6]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a5; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r6
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40d15c#64 else 0x40d145#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r5,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r6,
    fun i a0 a1 a2 a5 => by rw [hgpr]; exact rk i a0 a1 a2 a5⟩ Hp Hb

/-- The whole loop at `0x40d05f`: `buf[a .. a + 3] = D`. -/
theorem xst_p4A {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d05f#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40d077#64 ∧ (g' .GPR)[0]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteA (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteA (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteA (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteA (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- The whole loop at `0x40d123`: `buf[a .. a + 3] = D`. -/
theorem xst_p4B {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d123#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40d13b#64 ∧ (g' .GPR)[0]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteB (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteB (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteB (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- The whole loop at `0x40d145`: `buf[a .. a + 3] = D`. -/
theorem xst_p4C {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d145#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[5]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 6 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40d15c#64 ∧ (g' .GPR)[5]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteC (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteC (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteC (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteC (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- Open `xgW` for the stub: the code buffer, the guards and `deopt_exit`; a new code of the
same length closes it again. -/
theorem xst_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ∃ (b : Addr) (cap : Nat) (vs : List (BitVec 32)),
      ⌜s.buf.length ≤ cap ∧ s.buf.length < 2 ^ 29 ∧ s.guards.length ≤ 64 ∧ vs.length = 64 ∧
        vs.take s.guards.length = s.guards.map (BitVec.ofNat 32) ∧ XTL e.i s⌝ ∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗ gbuf b cap s.buf ∗
      bytesAt (e.j + 56#64) rwPerm (xjI32 vs) ∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) ∗
      (∀ bs, ⌜bs.length = s.buf.length⌝ -∗ ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b cap bs -∗
        bytesAt (e.j + 56#64) rwPerm (xjI32 vs) -∗
        ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) -∗
        ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) -∗
        xgW e n sp { s with buf := bs }) := by
  unfold xgW xgR xjSt xjBuf xjGuards xjDE
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %⟨hc1, hc2⟩, Hb8, Hl, Hcap, Hb⟩, Hpm, Hfx, ⟨Hde, Hep⟩,
    ⟨%vs, %⟨hv1, hv2, hv3⟩, Hv, Hng, Hnt⟩, HT, Hf⟩, Hfn, HL, Hfb, HV, %ht⟩
  ihave ⟨%hbc, Hb⟩ := xaf_gbuf_len $$ Hb
  iexists b, cap, vs
  isplitr; · ipureintro; exact ⟨hbc, hc2, hv1, hv2, hv3, ht⟩
  iframe Hb8 Hl Hb Hv Hng Hde
  iintro %bs %hbs Hb8 Hl Hb Hv Hng Hde
  rw [hbs]
  iframe Hs Hos Hb8 Hl Hcap Hb Hpm Hfx Hde Hep Hv Hng Hnt HT Hf Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact ⟨hfx, ⟨hc1, hc2⟩, hv1, hv2, hv3⟩
  ipureintro; exact ht.mono (by omega)

end SafeJIT.X86.Sep
