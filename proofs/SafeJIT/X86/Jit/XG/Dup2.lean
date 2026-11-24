import SafeJIT.X86.Jit.XG.Dup

/-! `gen_dup2` (`src/x86_64/jit.c`): proof of `gen_dup2_spec`.  The loop body (two iterations,
`k = d, d + 1`): `load_stack(preg(k), k - 2)`, slot `k` becomes pending `P_REG`, and its
type/source are copied from `k - 2`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_dup2`, `0x40ebb0`–`0x40ec51`. -/
def vslD2Code : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xfc, 0x55, 0x53, 0x48, 0x63, 0xde, 0x48, 0x89, 0xdd, 0x4c,
   0x8d, 0x6b, 0x02, 0x48, 0x83, 0xec, 0x08, 0x89, 0xea, 0x8d, 0x4d, 0xfe, 0x4c, 0x89, 0xe7, 0xc1,
   0xfa, 0x1f, 0xc1, 0xea, 0x1e, 0x8d, 0x44, 0x15, 0x00, 0x83, 0xe0, 0x03, 0x29, 0xd0, 0x89, 0xca,
   0x48, 0x98, 0x8b, 0x34, 0x85, 0xd0, 0x9d, 0x41, 0x00, 0xe8, 0x82, 0xfe, 0xff, 0xff, 0x49, 0x8b,
   0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x18, 0x01, 0x49, 0x8b, 0x84, 0x24, 0x88, 0x01,
   0x00, 0x00, 0x48, 0xc7, 0x04, 0xd8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x3b, 0xac, 0x24, 0x7c, 0x01,
   0x00, 0x00, 0x7d, 0x08, 0x41, 0x89, 0xac, 0x24, 0x7c, 0x01, 0x00, 0x00, 0x49, 0x8b, 0x84, 0x24,
   0x40, 0x01, 0x00, 0x00, 0x83, 0xc5, 0x01, 0x0f, 0xb6, 0x54, 0x18, 0xfe, 0x88, 0x14, 0x18, 0x49,
   0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x8b, 0x54, 0x98, 0xf8, 0x89, 0x14, 0x98, 0x48, 0x83,
   0xc3, 0x01, 0x4c, 0x39, 0xeb, 0x75, 0x80, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41,
   0x5d, 0xc3]

/-- Slot `k` pending in `preg k`, its type/source copied from `k - 2`. -/
def vslD2Post (s1 : Jit.JS) (k : Nat) : Jit.JS :=
  { s1 with pkind := s1.pkind.set k Jit.P_REG, parg := s1.parg.set k 0,
            pb := if k < s1.pb then k else s1.pb,
            stype := s1.stype.set k (s1.stype.getD (k - 2) 0),
            ssrc := s1.ssrc.set k (s1.ssrc.getD (k - 2) (-1)) }

/-- One iteration of `gen_dup2`. -/
def vslD2St (i : Jit.JIn) (s : Jit.JS) (k : Nat) : Jit.JS :=
  vslD2Post (Jit.jexec (Jit.loadStack (Jit.preg k) ((k : Int) - 2)) i s).2 k

theorem vsl_dup2_jexec (d : Nat) (hd : 2 ≤ d) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genDup2 d) i s = ((), vslD2St i (vslD2St i s d) (d + 1)) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  have h1 : ((d : Int) - 2).toNat = d - 2 := by omega
  have h4 : ((d : Int) - 1) = ((d + 1 : Nat) : Int) - 2 := by omega
  have h6 : ((d : Int) + 1) = ((d + 1 : Nat) : Int) := by omega
  have h7 : (((d + 1 : Nat) : Int) - 2).toNat = d + 1 - 2 := by omega
  simp only [Jit.genDup2, h4, h6, Int.toNat_natCast, h1, h7]
  simp only [Jit.setPending, Jit.jexec_bind, hm, Int.toNat_natCast, Int.ofNat_lt, vslD2St, vslD2Post]

theorem vsl_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [Jit.emitB, Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    Jit.le32] <;> (repeat' split) <;> omega

theorem vsl_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 10 := by
  unfold Jit.liB
  (repeat' split) <;> simp [Jit.emitB, Jit.le32] <;> (repeat' split) <;> simp

/-- `loadStack` appends at most 10 bytes. -/
theorem vsl_loadStack_len (rd : Nat) (k : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.loadStack rd k) i s).2.buf.length ≤ s.buf.length + 10 := by
  unfold Jit.loadStack Jit.loadLocal Jit.loadConst Jit.stackOff
  simp only [Jit.jexec_bind, Jit.jexec_get]
  (repeat' split) <;>
    simp only [Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, Jit.jexec_LOAD, Jit.jexec_LI, Jit.MOV,
      Jit.jexec_emit, List.length_append] <;>
    first
    | exact Nat.add_le_add_left (vsl_emitB_len ..) _
    | exact Nat.add_le_add_left (vsl_liB_len ..) _

theorem vsl_d2St_len (i : Jit.JIn) (s : Jit.JS) (k : Nat) :
    (vslD2St i s k).buf.length ≤ s.buf.length + 10 :=
  vsl_loadStack_len _ _ i s

theorem vsl_sw (k : Nat) : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vsl_inc32 {k : Nat} (hk : k + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 k + 1#32).setWidth 64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem vsl_inc64 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vsl_add2 (k : Nat) : BitVec.ofNat 64 k + 2#64 = BitVec.ofNat 64 (k + 2) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vsl_b1 (ps : BitVec 64) {k : Nat} (hk : 2 ≤ k) :
    ps + BitVec.ofNat 64 k + 18446744073709551614#64 = ps + BitVec.ofNat 64 (k - 2) := by
  rw [show BitVec.ofNat 64 k = BitVec.ofNat 64 (k - 2) + 2#64 by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  bv_omega

theorem vsl_b4 (pq : BitVec 64) {k : Nat} (hk : 2 ≤ k) (hk' : k < 2 ^ 31) :
    pq + BitVec.ofNat 64 k <<< 2#2 + 18446744073709551608#64 = pq + BitVec.ofNat 64 (4 * (k - 2)) := by
  have : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * (k - 2)) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
    omega
  rw [this]; bv_omega

theorem vsl_dec2 (k : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k + 18446744073709551614#64))) =
      BitVec.ofInt 32 ((k : Int) - 2) := by
  have key : ∀ y : BitVec 64, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (y + 18446744073709551614#64))) = y.setWidth 32 - 2#32 := by
    intro y; bv_decide
  rw [key, vsl_sw k, show (k : Int) - 2 = k + (-2) by omega, BitVec.ofInt_add]
  rw [show BitVec.ofInt 32 (-2) = -2#32 from rfl, BitVec.sub_eq_add_neg]; simp

theorem vsl_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == (0 : BitVec 64)) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ (0 : BitVec 64) := by
      intro h'; apply h
      have := congrArg BitVec.toNat h'; simp at this; omega
    rw [beq_eq_false_iff_ne.mpr this]; simp [h]

theorem vsl_u1 (x : BitVec 64) : x - 40 - 8 + 8 = x - 40 := by bv_omega
theorem vsl_u2 (x : BitVec 64) : x - 24 = x - 8 - 8 - 8 := by bv_omega
theorem vsl_u3 (x : BitVec 64) : x - 32 = x - 8 - 8 - 8 - 8 := by bv_omega
theorem vsl_u4 (x : BitVec 64) : x - 8 - 8 - 8 - 8 - 8 = x - 40 := by bv_omega
theorem vsl_u5 (x : BitVec 64) : x - 40 + 8 = x - 8 - 8 - 8 - 8 := by bv_omega
theorem vsl_u6 (x : BitVec 64) : x - 8 - 8 - 8 - 8 + 8 = x - 8 - 8 - 8 := by bv_omega
theorem vsl_u7 (x : BitVec 64) : x - 8 - 8 - 8 + 8 = x - 8 - 8 := by bv_omega
theorem vsl_u8 (x : BitVec 64) : x - 8 - 8 + 8 = x - 8 := by bv_omega
theorem vsl_u9 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem vsl_u10 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem vsl_u11 (x : BitVec 64) : x - 32 = x - 40 + BitVec.ofNat 64 (8 * 1) := by bv_omega
theorem vsl_u12 (x : BitVec 64) : x - 24 = x - 32 + BitVec.ofNat 64 (8 * 1) := by bv_omega

/-- The registers kept by an iteration of `gen_dup2`. -/
def vslD2R (e : XGEnv) (sp : Addr) (Gr : Vector (BitVec 64) 16) (d : Nat) (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 40 ∧ G[12]! = e.j ∧ G[13]! = BitVec.ofNat 64 (d + 2) ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

/-- The registers at the loop head (`0x40ebc7`) of iteration `k`. -/
def vslD2H (e : XGEnv) (sp : Addr) (Gr : Vector (BitVec 64) 16) (d k : Nat) (G : Vector (BitVec 64) 16) : Prop :=
  vslD2R e sp Gr d G ∧ G[3]! = BitVec.ofNat 64 k ∧ G[5]! = BitVec.ofNat 64 k

variable [G : EngineGS]

theorem vslD2Code_code : textCode ⊢ codeAt 0x40ebb0#64 vslD2Code := textCode_code (by decide +kernel)

variable [SafeJIT.Holds load_stack_spec.Stmt]

set_option hygiene false in
/-- `vslD2R` survives a step that writes neither of its registers. -/
local macro "vsl_keep" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vslD2R, vector_set!_getElem!_ne]; exact hR))

set_option hygiene false in
/-- The common tail of an iteration (from `0x40ec1c`). -/
local macro "vsl_d2_tail" : tactic => `(tactic| (
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave Ppa := ptsN_of_bytes $$ Ppa
    have hMk : mblock pk s1.pkind.length ((s1.pkind.map (BitVec.ofNat 8)).set k 1#8) =
        mblock pk (s1.pkind.set k Jit.P_REG).length ((s1.pkind.set k Jit.P_REG).map (BitVec.ofNat 8)) := by
      simp [List.map_set, Jit.P_REG]
    ihave Mk := xg_cv hMk $$ Mk
    have hMa : mblock pa (8 * s1.parg.length) (wordsBytes (s1.parg.set k 0#64)) =
        mblock pa (8 * (s1.parg.set k 0#64).length) (wordsBytes (s1.parg.set k 0#64)) := by
      simp
    ihave Ma := xg_cv hMa $$ Ma
    have hvi2 := vsl_sp_inv (k := k) (kind := Jit.P_REG) (a := 0#64) hvi (by decide)
      (fun h => absurd h (by decide)) hk31
    ihave HW := KV $$ %s1.virt %(if k < s1.pb then k else s1.pb) %(s1.pkind.set k Jit.P_REG)
      %(s1.parg.set k 0#64) %s1.spb %s1.spk %s1.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi2
      iframe
    ihave ⟨%htl2, HT, KT⟩ := xgW_types $$ HW
    unfold xjTypes
    ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
    dsimp only at hinv htl2 ⊢
    have hinv0 := hinv
    obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv0
    -- mov 0x140(%r12),%rax
    rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
    xstep Hc with Pps (v := ps)
    all_goals try (rw [hR.2.1])
    all_goals try pside
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have i0 : (f .GPR)[0]! = ps := by xreg
    have i3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact g3
    have i5 : gpr32 f 5 = BitVec.ofNat 32 k := by simp only [gpr32]; xreg; rw [g5]; exact vsl_sw k
    clear hgpr
    generalize hG7 : f .GPR = G7 at *
    -- add $1,%ebp
    xstep Hc
    rw [i5] at hgpr
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have j0 : (f .GPR)[0]! = ps := by xreg; exact i0
    have j3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact i3
    have j5 : (f .GPR)[5]! = BitVec.ofNat 64 (k + 1) := by xreg; exact vsl_inc32 (by omega)
    clear hgpr
    generalize hG8 : f .GPR = G8 at *
    -- movzbl -2(%rax,%rbx,1),%edx
    ihave ⟨Pt, Ms⟩ := xg_mset8 (k := k - 2) (by simp; exact hds2) $$ Ms
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 (k - 2)) _]
    xstep Hc with Pt (v := (s1.stype.map (BitVec.ofNat 8))[k - 2]'(by simp; exact hds2))
    all_goals try (rw [j0, j3, vsl_b1 _ hk2])
    all_goals try pside
    ihave Pt := ptsN_of_bytes $$ Pt
    ihave Ms := Ms $$ Pt
    rw [List.set_getElem_self]
    have hsv : (s1.stype.map (BitVec.ofNat 8))[k - 2]'(by simp; exact hds2) =
        BitVec.ofNat 8 (s1.stype.getD (k - 2) 0) := by
      simp [List.getD_eq_getElem?_getD, hds2]
    rw [hsv] at hgpr
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have l2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 (s1.stype.getD (k - 2) 0)) := by xreg
    have l0 : (f .GPR)[0]! = ps := by xreg; exact j0
    have l3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact j3
    have l5 : (f .GPR)[5]! = BitVec.ofNat 64 (k + 1) := by xreg; exact j5
    clear hgpr
    generalize hG9 : f .GPR = G9 at *
    -- mov %dl,(%rax,%rbx,1)
    ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) (by simp; exact hds) $$ Ms
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
    have hcl : BitVec.setWidth 8 G9[2]! = BitVec.ofNat 8 (s1.stype.getD (k - 2) 0) := by
      rw [l2, BitVec.setWidth_setWidth_of_le _ (by decide)]; simp
    xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s1.stype.getD (k - 2) 0) : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [l0, l3])
    all_goals try (rw [hcl])
    all_goals try pside
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Ms := Ms $$ Pk
    -- mov 0x148(%r12),%rax
    rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
    xstep Hc with Ppq (v := pq)
    all_goals try (rw [hgpr, hR.2.1])
    all_goals try (rw [hR.2.1])
    all_goals try pside
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have m0 : (f .GPR)[0]! = pq := by xreg
    have m3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact l3
    have m5 : (f .GPR)[5]! = BitVec.ofNat 64 (k + 1) := by xreg; exact l5
    clear hgpr
    generalize hG10 : f .GPR = G10 at *
    -- mov -8(%rax,%rbx,4),%edx
    ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s1.ssrc.map (BitVec.ofInt 32)) (k := k - 2)
      (by simp; exact hdq2) $$ Mq
    rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * (k - 2))) _]
    xstep Hc with Pq (v := (s1.ssrc.map (BitVec.ofInt 32))[k - 2]'(by simp; exact hdq2))
    all_goals try (rw [m0, m3, vsl_b4 _ hk2 hk31])
    all_goals try xgside4
    ihave Pq := ptsN_of_bytes $$ Pq
    ihave Mq := Mq $$ Pq
    rw [List.set_getElem_self]
    have hqv : (s1.ssrc.map (BitVec.ofInt 32))[k - 2]'(by simp; exact hdq2) =
        BitVec.ofInt 32 (s1.ssrc.getD (k - 2) (-1)) := by
      simp [List.getD_eq_getElem?_getD, hdq2]
    rw [hqv] at hgpr
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have n2 : gpr32 f 2 = BitVec.ofInt 32 (s1.ssrc.getD (k - 2) (-1)) := by
      simp only [gpr32]; xreg; simp
    have n0 : (f .GPR)[0]! = pq := by xreg; exact m0
    have n3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact m3
    have n5 : (f .GPR)[5]! = BitVec.ofNat 64 (k + 1) := by xreg; exact m5
    clear hgpr
    generalize hG11 : f .GPR = G11 at *
    -- mov %edx,(%rax,%rbx,4)
    ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s1.ssrc.map (BitVec.ofInt 32)) (k := k) (by simp; exact hdq) $$ Mq
    rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * k)) _]
    have hadr4 : pq + BitVec.ofNat 64 k <<< 2#2 = pq + BitVec.ofNat 64 (4 * k) :=
      vsl_sh pq k 2 (by decide)
    xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (s1.ssrc.getD (k - 2) (-1))))
    all_goals try (rw [n0, n3, hadr4])
    all_goals try (rw [n2])
    all_goals try xgside4
    ihave Pq := ptsN_of_bytes $$ Pq
    ihave Mq := Mq $$ Pq
    -- add $1,%rbx
    xstep Hc
    have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
    have o3 : (f .GPR)[3]! = BitVec.ofNat 64 (k + 1) := by xreg; rw [n3]; exact vsl_inc64 k
    have o5 : (f .GPR)[5]! = BitVec.ofNat 64 (k + 1) := by xreg; exact n5
    clear hgpr
    generalize hG12 : f .GPR = G12 at *
    -- cmp %r13,%rbx; jne
    xstep Hc
    rw [o3, hR.2.2.1, vsl_beq (by omega) (by omega)] at hzf
    xstep Hc
    have hH'' : vslD2H e sp Gr d (k + 1) (f .GPR) := by rw [hgpr]; exact ⟨hR, o3, o5⟩
    -- close the types
    ihave Pps := ptsN_of_bytes $$ Pps
    ihave Ppq := ptsN_of_bytes $$ Ppq
    have hMs : mblock ps s1.stype.length ((s1.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 (s1.stype.getD (k - 2) 0))) =
        mblock ps (s1.stype.set k (s1.stype.getD (k - 2) 0)).length
          ((s1.stype.set k (s1.stype.getD (k - 2) 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
    ihave Ms := xg_cv hMs $$ Ms
    have hMq : mblock pq (4 * s1.ssrc.length)
          (xjI32 ((s1.ssrc.map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 (s1.ssrc.getD (k - 2) (-1))))) =
        mblock pq (4 * (s1.ssrc.set k (s1.ssrc.getD (k - 2) (-1))).length)
          (xjI32 ((s1.ssrc.set k (s1.ssrc.getD (k - 2) (-1))).map (BitVec.ofInt 32))) := by
      simp [List.map_set]
    ihave Mq := xg_cv hMq $$ Mq
    have hinv' : xjTyInv (s1.stype.set k (s1.stype.getD (k - 2) 0))
        (s1.ssrc.set k (s1.ssrc.getD (k - 2) (-1))) s1.ltype := by
      refine ⟨by simp [hsl], by simp [hstl], hl1, hlt, ?_, hlt', ?_⟩
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hst x hx
        · exact hst _ (by simp [List.getD_eq_getElem?_getD, hds2])
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hss x hx
        · exact hss _ (by simp [List.getD_eq_getElem?_getD, hdq2])
    ihave HW := KT $$ %(s1.stype.set k (s1.stype.getD (k - 2) 0)) %(s1.ssrc.set k (s1.ssrc.getD (k - 2) (-1)))
      %s1.ltype [] [Pps Ppq Ppl Ms Mq Ml]
    · ipureintro; simp
    · iexists ps, pq, pl
      isplitr
      · ipureintro; exact hinv'
      iframe
    have hrip' : f .RIP = (if k + 1 = d + 2 then 0x40ec47#64 else 0x40ebc7#64) := by
      rw [hrip]
      by_cases hkd2 : k = d + 1
      · subst hkd2; simp
      · rw [if_neg (show ¬k + 1 = d + 2 by omega)]; simp [hkd2]
    iapply K $$ %f %⟨hcfg, hrip', hH''⟩
    iapply xgW_congr rfl rfl
    iexact HW
))

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop of `gen_dup2`, from its head `0x40ebc7` to the `jne`. -/
theorem vsl_d2_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {Gr : Vector (BitVec 64) 16} {d k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ebc7#64) (hH : vslD2H e sp Gr d k (f .GPR))
    (hk2 : 2 ≤ k) (hkd : k ≤ d + 1) (hd31 : d + 2 < 2 ^ 31) (hkm : k < e.fi.fc.maxStack) (hm : 40 ≤ m)
    (hal : (sp - 40 - 8).toNat % 16 = 8) (h8 : 8 ≤ (sp - 40).toNat)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40ebb0#64 vslD2Code -∗ gP e Φ -∗ xgW e (m + 1) (sp - 40) s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if k + 1 = d + 2 then 0x40ec47#64 else 0x40ebc7#64) ∧
          vslD2H e sp Gr d (k + 1) (f' .GPR)⌝ -∗ xgW e (m + 1) (sp - 40) (vslD2St e.i s k) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  unfold vslD2St vslD2Post
  have hms := e.hms
  have hnl := e.hnl
  have hfc := e.hfc
  have hk31 : k < 2 ^ 31 := by omega
  generalize hG : f .GPR = G0 at *
  obtain ⟨hR, h3, h5⟩ := hH
  have h4 := hR.1
  have h12 := hR.2.1
  -- mov %ebp,%edx
  have g5 : gpr32 f 5 = BitVec.ofNat 32 k := by simp only [gpr32]; rw [hG, h5]; exact vsl_sw k
  xstep Hc
  rw [g5] at hgpr
  -- lea -2(%rbp),%ecx; mov %r12,%rdi
  xstep Hc
  xstep Hc
  -- sar $31,%edx
  have q2 : gpr32 f 2 = BitVec.ofNat 32 k := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q2, vsl_sar31 hk31] at hgpr
  have q2s : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; simp
  -- shr $30,%edx; lea 0(%rbp,%rdx,1),%eax
  xstep Hc
  rw [q2s] at hgpr
  have q2' : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; simp
  xstep Hc
  try rw [q2'] at hgpr
  -- and $3,%eax
  have q0 : gpr32 f 0 = BitVec.ofNat 32 k := by
    simp only [gpr32]; xreg; rw [h5]; simp
  xstep Hc
  rw [q0, vsl_and3] at hgpr
  -- sub %edx,%eax
  have q0' : gpr32 f 0 = BitVec.ofNat 32 (k % 4) := by simp only [gpr32]; xreg; simp
  have q2'' : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q0', q2''] at hgpr
  -- mov %ecx,%edx
  have q1 : gpr32 f 1 = BitVec.ofInt 32 ((k : Int) - 2) := by
    simp only [gpr32]; xreg; rw [h5]; exact vsl_dec2 k
  xstep Hc
  rw [q1] at hgpr
  -- cltq
  have q0'' : gpr32 f 0 = BitVec.ofNat 32 (k % 4) := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q0'', cs_sext_ofNat (by omega)] at hgpr
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (k % 4) := by xreg
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 ((k : Int) - 2) := by xreg; simp
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact h3
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by xreg; exact h5
  have r7 : (f .GPR)[7]! = e.j := by xreg; exact h12
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x419dd0(,%rax,4),%esi
  ihave #Hpool := (gP_ctx.trans (vsl_pool_ro (pm := e.pm) (k := k % 4) (by omega))) $$ HP
  xstep Hc with Hpool (v := BitVec.ofNat 32 (Jit.pool.getD (k % 4) 0))
  all_goals try (rw [r0, vsl_sib4 _ (by omega)])
  all_goals try (rw [vsl_sib4 _ (by omega)])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  rw [← vsl_preg] at hgpr
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have s6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.preg k) := by xreg; simp
  have s2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 ((k : Int) - 2) := by xreg; exact r2
  have s3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact r3
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by xreg; exact r5
  have s7 : (f .GPR)[7]! = e.j := by xreg; exact r7
  clear hgpr
  generalize hG1' : f .GPR = G1' at *
  -- call load_stack
  ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) wc]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ebee#64 := ⟨_, rfl⟩
  xstep Hc with Pc writes (bytesOf 8 ra1)
  all_goals try (rw [hR.1])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [hR.1]
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; exact hal, by xreg; rw [s7]⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := m) (f := f) (s := s)
    (rd := Jit.preg k) (k := (k : Int) - 2) hce hm (by xreg; exact s6) (by xreg; exact s2)
    (vsl_preg_lt k) (by omega) (by omega) (fun _ _ => by omega) hl
  iapply (xgspec_call (ra := ra1) h4d h8) $$ HS HP HW Pc
  iintro %f %⟨⟨hcfg, hrip, h42, hk2'⟩, -⟩ HW
  subst hra1
  have t3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by rw [hk2' 3 (by decide)]; xreg; exact s3
  have t5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by rw [hk2' 5 (by decide)]; xreg; exact s5
  have hR : vslD2R e sp Gr d (f .GPR) := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hR
    refine ⟨by rw [h42]; exact vsl_u1 sp, ?_, ?_, ?_, ?_⟩
    · rw [hk2' 12 (by decide)]; xreg; exact a2
    · rw [hk2' 13 (by decide)]; xreg; exact a3
    · rw [hk2' 14 (by decide)]; xreg; exact a4
    · rw [hk2' 15 (by decide)]; xreg; exact a5
  clear hgpr hk2' hce h4d
  generalize hs1 : (Jit.jexec (Jit.loadStack (Jit.preg k) ((k : Int) - 2)) e.i s).2 = s1 at *
  generalize hG2 : f .GPR = G2 at *
  ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  have hvi' := hvi
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hvi'
  have hdk : k < s1.pkind.length := by rw [hv3, hfc]; omega
  have hda : k < s1.parg.length := by rw [hv4, hfc]; omega
  -- mov 0x180(%r12),%rax
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Ppk (v := pk)
  all_goals try (rw [hR.2.1])
  all_goals try pside
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have a0 : (f .GPR)[0]! = pk := by xreg
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact t3
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by xreg; exact t5
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- movb $1,(%rax,%rbx,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := k) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 k) _]
  xstep Hc with Pk writes (bytesOf 1 (1#8 : BitVec (8 * 1)))
  all_goals try (rw [a0, a3])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  -- mov 0x188(%r12),%rax
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Ppa (v := pa)
  all_goals try (rw [hgpr, hR.2.1])
  all_goals try (rw [hR.2.1])
  all_goals try pside
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have b0 : (f .GPR)[0]! = pa := by xreg
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg; exact a3
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by xreg; exact a5
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- movq $0,(%rax,%rbx,8)
  ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s1.parg) (k := k) hda $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * k)) _]
  have hadr : pa + BitVec.ofNat 64 k <<< 3#2 = pa + BitVec.ofNat 64 (8 * k) :=
    vsl_sh pa k 3 (by decide)
  xstep Hc with Pa writes (bytesOf 8 (0#64))
  all_goals try (rw [b0, b3, hadr])
  all_goals try mside
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ma $$ Pa
  -- cmp 0x17c(%r12),%ebp; jge
  have c5 : gpr32 f 5 = BitVec.ofNat 32 k := by simp only [gpr32]; rw [hgpr, b5]; exact vsl_sw k
  have c12 : (f .GPR)[12]! = e.j := by rw [hgpr, hR.2.1]
  rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
  xstep Hc with Vpb (v := BitVec.ofNat 32 s1.pb)
  all_goals try (rw [c12])
  all_goals try (rw [hR.2.1])
  all_goals try pside
  all_goals try xgside4
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have d3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by rw [hgpr, b3]
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by rw [hgpr, b5]
  have hdpb := c5
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  xstep Hc
  rw [hdpb] at hrip
  simp only [vsl_ge hk31 hv1] at hrip
  have hR : vslD2R e sp Gr d (f .GPR) := by vsl_keep
  have g3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by rw [hgpr, d3]
  have g5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by rw [hgpr, d5]
  have g5' : gpr32 f 5 = BitVec.ofNat 32 k := by simp only [gpr32]; rw [hgpr, d5]; exact vsl_sw k
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  have hds : k < s1.stype.length := by rw [htl.1, hfc]; omega
  have hdq : k < s1.ssrc.length := by rw [htl.2.1, hfc]; omega
  have hds2 : k - 2 < s1.stype.length := Nat.lt_of_le_of_lt (Nat.sub_le k 2) hds
  have hdq2 : k - 2 < s1.ssrc.length := Nat.lt_of_le_of_lt (Nat.sub_le k 2) hdq
  by_cases hge : s1.pb ≤ k
  · rw [if_pos hge] at hrip
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 s1.pb)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if k < s1.pb then k else s1.pb))) (by rw [if_neg (by omega), ptsN_eq_bytes]) $$ Vpb
    vsl_d2_tail
  · rw [if_neg hge] at hrip
    xstep Hc with Vpb writes (bytesOf 4 (BitVec.ofNat 32 k))
    all_goals try (rw [hR.2.1])
    all_goals try (rw [g5'])
    all_goals try pside
    all_goals try xgside4
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if k < s1.pb then k else s1.pb))) (by rw [if_pos (by omega), ptsN_eq_bytes]) $$ Vpb
    clear hG6
    have hG6 := hgpr
    clear hgpr
    vsl_d2_tail

set_option maxHeartbeats 16000000 in
spec_holds gen_dup2_spec := by
  obtain ⟨d, rfl⟩ : ∃ d' : Nat, d = d' := ⟨d.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [vsl_dup2_jexec d (by omega)]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ebb0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hd31 : d + 1 < 2 ^ 31 := by omega
  have hl2 := vsl_d2St_len e.i s d
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  have hp1 : 5 ≤ n := by omega
  have hp3 : n - 6 + 1 = n - 5 := by omega
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vslD2Code_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hp2 : 8 * 5 ≤ sp.toNat := by omega
  have hal2 : (sp - 40 - 8).toNat % 16 = 8 := by bv_omega
  have h8 : 8 ≤ (sp - 40).toNat := by bv_omega
  ihave ⟨Hf, HW⟩ := xgW_push 5 hp1 $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [vsl_u9 sp, vsl_u10 sp, vsl_s1 sp, vsl_s2 sp]
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with P0 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 16) w1, vsl_s4 sp]
  xstep Hc with P1 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov %rdi,%r12
  xstep Hc
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 24) w2, vsl_u2 sp]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 32) w3, vsl_u3 sp]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- movslq %esi,%rbx
  have g6 : gpr32 f 6 = BitVec.ofNat 32 d := by simp only [gpr32]; xreg; rw [h6]; simp
  xstep Hc
  rw [g6, cs_sext_ofNat (by omega)] at hgpr
  -- mov %rbx,%rbp; lea 2(%rbx),%r13; sub $8,%rsp
  xstep Hc
  xstep Hc
  xstep Hc
  have hH : vslD2H e sp Gr d d (f .GPR) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · xreg; rw [hsp]; exact vsl_u4 sp
    · xreg; exact h7
    · xreg; exact vsl_add2 d
    · xreg
    · xreg
    · xreg
    · xreg
  clear hgpr
  rw [← hp3]
  iapply (vsl_d2_it (k := d) hcfg hrip hH (by omega) (by omega) (by omega) (by omega) (by omega) hal2 h8 (by omega)) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, hH2⟩ HW
  rw [if_neg (by omega)] at hrip2
  iapply (vsl_d2_it (k := d + 1) hcfg2 hrip2 hH2 (by omega) (by omega) (by omega) (by omega) (by omega) hal2 h8
    (by omega)) $$ Hc HP HW
  iintro %f %⟨hcfg, hrip, hH3⟩ HW
  rw [if_pos rfl] at hrip
  generalize hs2 : vslD2St e.i (vslD2St e.i s d) (d + 1) = s2 at *
  obtain ⟨⟨v4, v12, v13, v14, v15⟩, v3, v5⟩ := hH3
  generalize hG3 : f .GPR = G3 at *
  -- add $8,%rsp
  xstep Hc
  have o4 : (f .GPR)[4]! = sp - 8 - 8 - 8 - 8 := by xreg; rw [v4]; exact vsl_u5 sp
  have o14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact v14
  have o15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact v15
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- pop %rbx
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [o4])
  all_goals try mside
  have p4 : (f .GPR)[4]! = sp - 8 - 8 - 8 := by xreg; rw [o4]; exact vsl_u6 sp
  have p3 : (f .GPR)[3]! = Gr[3]! := by xreg
  have p14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact o14
  have p15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact o15
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- pop %rbp
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (rw [p4])
  all_goals try mside
  have q4 : (f .GPR)[4]! = sp - 8 - 8 := by xreg; rw [p4]; exact vsl_u7 sp
  have q3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact p3
  have q5 : (f .GPR)[5]! = Gr[5]! := by xreg
  have q14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact p14
  have q15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact p15
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- pop %r12
  xstep Hc with P1 (v := Gr[12]!)
  all_goals try (rw [q4])
  all_goals try mside
  have r4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [q4]; exact vsl_u8 sp
  have r3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact q3
  have r5 : (f .GPR)[5]! = Gr[5]! := by xreg; exact q5
  have r12 : (f .GPR)[12]! = Gr[12]! := by xreg
  have r14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact q14
  have r15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact q15
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  -- pop %r13
  xstep Hc with P0 (v := Gr[13]!)
  all_goals try (rw [r4])
  all_goals try mside
  have t4 : (f .GPR)[4]! = sp := by xreg; rw [r4]; exact vsl_s3 sp
  have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · xreg; exact r3
    · xreg; exact r5
    · xreg; exact r12
    · xreg
    · xreg; exact r14
    · xreg; exact r15
  clear hgpr
  generalize hG8 : f .GPR = G8 at *
  -- ret
  xstep Hc with Hr (v := ra)
  all_goals try (rw [t4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), tk i hi]
  ihave P0 := ptsN_of_bytes $$ P0
  ihave P0 := slots_of_ptsN $$ P0
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P1 := slots_of_ptsN $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P2 := slots_of_ptsN $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P3 := slots_of_ptsN $$ P3
  ihave P4 := slots_of_ptsN $$ P4
  iapply Hk $$ %f %hret [-Hr] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) (sp := sp) (n := n) 5 hp1 hp2)
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl, hp3]
  rw [← vsl_u3 sp, ← vsl_u2 sp, ← vsl_s4 sp]
  isplitl [P0 P1 P2 P3 P4]
  · iapply (slots_split (a := sp - 40) (b := sp - 32) 1 4 (vsl_u11 sp)).2
    iframe P4
    iapply (slots_split (a := sp - 32) (b := sp - 24) 1 3 (vsl_u12 sp)).2
    iframe P3
    iapply (slots_split (a := sp - 24) (b := sp - 16) 1 2 (vsl_s5 sp)).2
    iframe P2
    iapply (slots_split (a := sp - 16) (b := sp - 8) 1 1 (vsl_s6 sp)).2
    iframe P1 P0
  iapply xgW_congr rfl rfl
  iexact HW

end SafeJIT.X86.Sep
