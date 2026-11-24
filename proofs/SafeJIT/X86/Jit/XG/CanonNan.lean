import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.BoxInt
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `canon_nan` (`src/x86_64/jit.c`): proof of `canon_nan_spec`. `LI T0, INT_BOX`, the `cmp`
(`emit`), `branch_fwd(CC_B)`, `LI r, CANON_NAN` and the inlined `patch_here` loop. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `canon_nan`, `0x40cb50`–`0x40cbdf`. -/
def vsbCnCode : List Byte := [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf9, 0xff, 0x41, 0x54, 0x41, 0x89, 0xf4, 0xbe,
   0x0b, 0x00, 0x00, 0x00, 0x55, 0x48, 0x89, 0xfd, 0x53, 0xe8, 0x42, 0xfc, 0xff, 0xff, 0x6a, 0x00,
   0xb9, 0x39, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x41, 0x54, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xef, 0xe8, 0x91, 0xf7, 0xff, 0xff, 0xbe,
   0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xef, 0xe8, 0x84, 0xf4, 0xff, 0xff, 0x48, 0x89, 0xef, 0x44,
   0x89, 0xe6, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf8, 0x7f, 0x89, 0xc3, 0xe8, 0xfd,
   0xfb, 0xff, 0xff, 0x8b, 0x7d, 0x10, 0x8d, 0x43, 0x04, 0x5a, 0x59, 0x31, 0xc9, 0x29, 0xc7, 0x48,
   0x63, 0xc3, 0x48, 0x8b, 0x55, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x34,
   0x02, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

variable [G : EngineGS]

theorem vsbCnCode_code : textCode ⊢ codeAt 0x40cb50#64 vsbCnCode := textCode_code (by decide +kernel)

/-- The buffer after the first `i` bytes of the patch. -/
def vsbPB (bs : List Byte) (a : Nat) (v : BitVec 32) : Nat → List Byte
  | 0 => bs
  | i + 1 => (vsbPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8)

theorem vsbPB_length (bs : List Byte) (a : Nat) (v : BitVec 32) (i : Nat) :
    (vsbPB bs a v i).length = bs.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [vsbPB, ih]

/-- The registers at the head of iteration `i` of the patch loop (`0x40cbc2`; after it `0x40cbda`). -/
def vsbPL (V : Vector (BitVec 64) 16) (v : BitVec 32) (a i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then 0x40cbc2#64 else 0x40cbda#64) ∧ (f .GPR)[1]! = BitVec.ofNat 64 (8 * i) ∧
    (f .GPR)[0]! = BitVec.ofNat 64 (a + i) ∧ gpr32 f 7 = v ∧
    ∀ k ∈ [3, 4, 5, 12, 13, 14, 15], (f .GPR)[k]! = V[k]!

theorem vsb_cn_byte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | (apply BitVec.eq_of_getElem_eq; intro k hk; simp <;> omega)

theorem vsb_cn_n8 (i : Nat) (hi : i < 4) :
    (BitVec.ofNat 64 (8 * i)).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
  obtain _ | _ | _ | _ | i := i <;> first | decide | omega

set_option maxHeartbeats 16000000 in
/-- One iteration of the patch loop at `0x40cbc2`. -/
theorem vsb_cn_pi {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a i : Nat} {E : CoPset} {Φ : Byte → IP}
    (hi : i < 4) (hn : a + i < bs.length) (hc : bs.length ≤ cap) (hL : vsbPL V v a i f) (h5 : V[5]! = j) :
    ⊢ codeAt 0x40cb50#64 vsbCnCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜vsbPL V v a (i + 1) f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h1, h0, h7, hk⟩ := hL
  rw [if_pos hi] at hrip
  simp only [gpr32] at h7
  have h5' : (f .GPR)[5]! = j := by rw [hk 5 (by simp), h5]
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%w, %⟨ha1, ha2, ha3⟩, Hb, Kb⟩ := gbuf_set (p := b) (a + i) 1 (by omega) (by omega) hc $$ Bc
  -- mov 0x8(%rbp),%rdx
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h5'] | (xreg; rw [h5']))
  all_goals try mside
  -- mov %edi,%esi
  have hx7 : gpr32 f 7 = v := by simp only [gpr32]; xreg; exact h7
  xstep Hc
  rw [hx7] at hgpr
  -- shr %cl,%esi
  have hx6 : gpr32 f 6 = v := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  have hx1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * i) := by xreg; exact h1
  xstep Hc
  rw [hx6, h1, vsb_cn_n8 i hi] at hgpr
  -- add $8,%ecx
  have hx1b : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; xreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1b] at hgpr
  -- mov %sil,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + i)) w]
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact vsb_cn_byte v i hi)
  all_goals try pside
  all_goals try (rw [vsb_cn_byte v i hi]; pside)
  -- add $0x1,%rax; cmp $0x20,%ecx; jne
  xstep Hc
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1'] at hzf
  xstep Hc
  have hr' : f .RIP = if i + 1 < 4 then 0x40cbc2#64 else 0x40cbda#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kb $$ Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  · intro k hk'
    rw [hgpr, ← hk k hk']
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xg_set1 bs (a + i) hn]
    iexact Bc

/-- The patch loop from iteration `i` (`k = 4 - i` left) to `0x40cbda`. -/
theorem vsb_cn_ploop {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a : Nat} {E : CoPset} {Φ : Byte → IP}
    (hn : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) (h5 : V[5]! = j) :
    ∀ (k i : Nat) (f : Regs), i + k = 4 → vsbPL V v a i f →
      ⊢ codeAt 0x40cb50#64 vsbCnCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (vsbPB bs a v i) -∗
        (∀ f', ⌜vsbPL V v a 4 f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (vsbPB bs a v 4) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i f hik hL
    obtain rfl : i = 4 := by omega
    iintro #Hc Hpb Bc K
    iapply K $$ %f %hL Hpb Bc
  | succ k ih =>
    intro i f hik hL
    iintro #Hc Hpb Bc K
    iapply vsb_cn_pi (bs := vsbPB bs a v i) (by omega) (by rw [vsbPB_length]; omega)
      (by rw [vsbPB_length]; omega) hL h5 $$ Hc Hpb Bc
    iintro %f' %hL' Hpb Bc
    rw [show (vsbPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8) = vsbPB bs a v (i + 1) from rfl]
    iapply ih (i + 1) f' (by omega) hL' $$ Hc Hpb Bc K

/-- The state after `LI r, CANON_NAN` and `patch_here` from `s2` (after `branch_fwd`). -/
def vsbCnF (s2 : Jit.JS) (r : Nat) : Jit.JS :=
  { s2 with buf := (vsbPB (s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt) (s2.buf.length - 4)
    (Jit.relTo (s2.buf.length - 4) (s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt).length) 4) }

theorem vsb_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem vsb_cn_jexec (r : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.canonNan r) i s =
      ((), vsbCnF (Jit.jexec (Jit.branchFwd (some Jit.CC_B)) i
        (Jit.jexec (Jit.emit 0 1 0x39 11 false r 0) i (Jit.jexec (Jit.LI 11 Jit.INT_BOX.toInt) i s).2).2).2 r) := by
  simp only [Jit.canonNan, Jit.ALU, Jit.ALU_CMP, Jit.T0, Jit.R11, Jit.jexec_bind]
  rw [show (7 <<< 3 ||| 1 : Nat) = 0x39 from rfl]
  generalize (Jit.jexec (Jit.emit 0 1 0x39 11 false r 0) i (Jit.jexec (Jit.LI 11 Jit.INT_BOX.toInt) i s).2).2 = s1
  rw [Jit.jexec_branchFwdB]
  dsimp only
  simp only [Jit.jexec_LI, Jit.patchHere, Jit.patchTo, Jit.len, Jit.jexec_bind, Jit.jexec_map_get,
    vsb_jexec_modify, Jit.jexec_get, Jit.jexec_pure]
  simp only [vsbCnF, vsbPB, List.append_assoc, List.length_append]
  rfl

theorem vsb_cn_a2 (L L3 : Nat) (h1 : 4 ≤ L) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 L3 - BitVec.ofNat 32 L)) =
    Jit.relTo (L - 4) L3 := by
  unfold Jit.relTo
  have : ((L3 : Int) - (((L - 4 : Nat) : Int) + 4)) = (L3 : Int) - (L : Int) := by omega
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem vsb_cn_a3 (L : Nat) (h1 : 4 ≤ L) (h2 : L < 2 ^ 29) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (L - 4)) = BitVec.ofNat 64 (L - 4 + 0) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem vsb_cn_liLen (r : Nat) : (Jit.liB r Jit.CANON_NAN.toInt).length = 10 := by
  unfold Jit.liB; rw [if_neg (by decide), if_neg (by decide)]; simp [Jit.le32]

theorem vsb_s4048 (x : BitVec 64) : x - 40 - 8 + 8 = x - 40 := by bv_omega

variable [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x40cb9c` (back from `branch_fwd`): `LI(j, r, CANON_NAN)`, the patch loop and the return. -/
theorem vsb_cn_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40cb9c#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h5 : (f .GPR)[5]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 r) (hr : r < 16)
    (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (s2.buf.length - 4))
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true) (h4l : 4 ≤ s2.buf.length) (hl : s2.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40cb50#64 vsbCnCode -∗ gP e Φ -∗ xgW e (n - 6 + 1) (sp - 40) s2 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 (BitVec.ofNat 64 r) -∗ ptsN (sp - 32) (.own 1) rwPerm 8 (0 : BitVec 64) -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (vsbCnF s2 r))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW T1 T2 P3 P5 P12 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov %rbp,%rdi; mov %r12d,%esi; movabs; mov %eax,%ebx
  xstep Hc
  have e12 : gpr32 f 12 = BitVec.ofNat 32 r := by
    simp only [gpr32]; xreg; rw [h12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (s2.buf.length - 4) := by simp only [gpr32]; xreg; exact h0
  xstep Hc
  rw [e0] at hgpr
  -- call LI
  ihave ⟨⟨%u0, R0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) u0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cbb3#64 := ⟨_, rfl⟩
  xstep Hc with R0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h5⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s2) (d := r)
    (v := Jit.CANON_NAN.toInt) hce (by omega) (by xreg; simp) (by xreg; rw [BitVec.ofInt_toInt]; rfl)
    hr (by decide) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW R0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (s2.buf.length - 4) := by
    rw [hk2 3 (by decide)]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g13 : (f2 .GPR)[13]! = Gr[13]! := by rw [hk2 13 (by decide)]; xreg; exact h13
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact h14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact h15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42, vsb_s4048]
  subst hra1
  clear hgpr hk2 hcfg hrip hce h4d
  rw [Jit.jexec_LI]
  dsimp only
  generalize hb3 : s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt = b3
  have hb3l : b3.length < 2 ^ 29 := by
    subst hb3; simp only [List.length_append, vsb_cn_liLen]; omega
  have hb3L : s2.buf.length - 4 + 4 ≤ b3.length := by subst hb3; simp; omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov 0x10(%rbp),%edi
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 6 + 1) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 b3.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 b3.length)
  all_goals try (first | rw [g5] | (xreg; rw [g5]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- lea 0x4(%rbx),%eax
  xstep Hc
  -- pop %rdx; pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 40) (BitVec.ofNat 64 r)]
  xstep Hc with T1 (v := BitVec.ofNat 64 r)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) (0 : BitVec 64)]
  xstep Hc with T2 (v := (0 : BitVec 64))
  all_goals try (first | (xreg; rw [h42, vsb_s40]) | rw [h42, vsb_s40])
  all_goals try mside
  -- xor %ecx,%ecx; sub %eax,%edi; movslq %ebx,%rax
  xstep Hc
  have e7 : gpr32 f2 7 = BitVec.ofNat 32 b3.length := by simp only [gpr32]; xreg; simp
  have e0'' : gpr32 f2 0 = BitVec.ofNat 32 s2.buf.length := by
    simp only [gpr32]; xreg; rw [g3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e7, e0''] at hgpr
  have e3 : gpr32 f2 3 = BitVec.ofNat 32 (s2.buf.length - 4) := by
    simp only [gpr32]; xreg; rw [g3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e3] at hgpr
  have q7 : gpr32 f2 7 = Jit.relTo (s2.buf.length - 4) b3.length := by
    simp only [gpr32]; xreg; exact vsb_cn_a2 _ _ h4l
  have q0 : (f2 .GPR)[0]! = BitVec.ofNat 64 (s2.buf.length - 4 + 0) := by
    xreg; exact vsb_cn_a3 _ h4l (by omega)
  have q1 : (f2 .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by
    xreg <;> first | rfl | simp | (apply BitVec.eq_of_toNat_eq; simp)
  have q4 : (f2 .GPR)[4]! = sp - 24 := by xreg; first | rw [h42, vsb_s40, vsb_s32] | bv_omega
  have q5 : (f2 .GPR)[5]! = e.j := by xreg; exact g5
  have q13 : (f2 .GPR)[13]! = Gr[13]! := by xreg; exact g13
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have hPL : vsbPL (f2 .GPR) (Jit.relTo (s2.buf.length - 4) b3.length) (s2.buf.length - 4) 0 f2 :=
    ⟨hcfg, by simpa using hrip, q1, q0, q7, fun _ _ => rfl⟩
  dsimp only at hc1 hc2 ⊢
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hP := vsb_cn_ploop (E := E) (Φ := Φ) (b := b) hb3L hle q5 4 0 f2 rfl hPL
  rw [show vsbPB b3 (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) b3.length) 0 = b3 from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f3 %⟨hcfg3, hrip3, -, -, -, hk3⟩ Hpb Bc
  have hLe : BitVec.ofNat 32 b3.length = BitVec.ofNat 32
      (vsbPB b3 (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) b3.length) 4).length := by
    rw [vsbPB_length]
  rw [hLe]
  ihave HB := xg8_close_buf (by rw [vsbPB_length]; exact hc1) (by rw [vsbPB_length]; exact hc2) $$
    Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %_ %(by rw [vsbPB_length]; exact Nat.le_refl _) Hs Hos HB
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  rw [show n - 6 + 1 = n - 3 - 2 by omega]
  ihave HW := xgW_pop (e := e) (n := n - 3) (sp := sp - 24) 2 (by omega) (by bv_omega) $$ [HW T1 T2]
  · rw [vsb_s2416]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [vsb_s40]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    iapply slots_zero
  have r4 : (f3 .GPR)[4]! = sp - 24 := by rw [hk3 4 (by decide), q4]
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · rw [hk3 13 (by decide), q13]
    · rw [hk3 14 (by decide), q14]
    · rw [hk3 15 (by decide), q15]
  have hcfg := hcfg3
  have hrip : f3 .RIP = 0x40cbda#64 := by simpa using hrip3
  clear hgpr hk3 hPL hP hcfg3 hrip3
  subst hb3
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %rbx; pop %rbp; pop %r12; ret
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [r4])
  all_goals try mside
  have g1 : (f3 .GPR)[4]! = sp - 16 := by xreg; rw [r4, vsb_s24]
  have gka : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h5 h12
    by_cases h3 : i = 3
    · subst h3; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact rk i hi h3 h5 h12
  clear hgpr
  generalize hG4 : f3 .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [g1])
  all_goals try mside
  have g2 : (f3 .GPR)[4]! = sp - 8 := by xreg; rw [g1, vsb_s16]
  have gkb : ∀ i ∈ calleeSaved, i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h12
    by_cases h5 : i = 5
    · subst h5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gka i hi h5 h12
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (rw [g2])
  all_goals try mside
  have g4 : (f3 .GPR)[4]! = sp := by xreg; rw [g2, vsb_s8]
  have gk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h12 : i = 12
    · subst h12; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h12), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gkb i hi h12
  clear hgpr
  generalize hG6 : f3 .GPR = G6 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [g4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4, hsp]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  unfold vsbCnF
  iapply Hk $$ %f3 %hret [HW P3 P5 P12] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [vsb_s24]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [vsb_s16]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  iapply slots_zero

theorem vsb_s2488 (x : BitVec 64) : x - 24 - 8 + 8 = x - 24 := by bv_omega

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds canon_nan_spec := by
  unfold XGSpec XGSpecR
  rw [vsb_cn_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cb50#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsbCnCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hs8 : 8 * n ≤ sp.toNat := hn8
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a12, S12⟩, -⟩ := slots_succ.1 $$ Hf
  rw [vsb_s24, vsb_s16]
  have hz : (BitVec.ofNat 32 r).setWidth 64 = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  -- movabs rdx; push r12
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8) a12]
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; rw [hsp]; done)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov %esi,%r12d; mov $0xb,%esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  -- push rbp; mov rdi,rbp; push rbx
  rw [ptsN_eq_bytes 8 (sp - 16) a5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; rw [hsp]; done)
  all_goals try (rw [hsp])
  all_goals try (first | (xreg; done) | (xreg; rw [hsp]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) a3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; rw [hsp]; done)
  all_goals try (rw [hsp])
  all_goals try (first | (xreg; done) | (xreg; rw [hsp]))
  all_goals try mside
  -- call LI
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cb6e#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hsp])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1, show sp - 8 - 8 - 8 - 8 = sp - 24 - 8 by bv_omega]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [hsp]; bv_omega
  have f5 : (f .GPR)[5]! = e.j := by xreg; exact h7
  have f12 : (f .GPR)[12]! = BitVec.ofNat 64 r := by xreg
  have f13 : (f .GPR)[13]! = Gr[13]! := by xreg
  have f14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (d := 11)
    (v := Jit.INT_BOX.toInt) hce (by omega) (by xreg; rfl) (by xreg; rw [vsb_intbox])
    (by decide) (by decide) (by decide) (by omega)
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide), f5]
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 r := by rw [hk2 12 (by decide), f12]
  have g13 : (f2 .GPR)[13]! = Gr[13]! := by rw [hk2 13 (by decide), f13]
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide), f14]
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide), f15]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; (try rw [h4d]); exact vsb_s2488 _
  clear hgpr hcfg hrip hce h4d hk2 f5 f12 f13 f14 f15
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.LI 11 Jit.INT_BOX.toInt) e.i s).2 = s1 at *
  have hl1 : s1.buf.length + 192 < 2 ^ 29 := by
    have := vsb_li_len 11 Jit.INT_BOX.toInt e.i s; rw [hs1] at this; omega
  -- push $0; ...; push %r12; ...; call emit
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [vsb_s2416, show n - 4 + 1 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [vsb_s40]
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (BitVec.ofNat 64 r))
  all_goals try (rw [g12])
  all_goals try (first | (xreg; rw [g12]) | rw [g12])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) v0]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40cb8f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have f5 : (f2 .GPR)[5]! = e.j := by xreg; exact g5
  have f12 : (f2 .GPR)[12]! = BitVec.ofNat 64 r := by xreg; exact g12
  have f13 : (f2 .GPR)[13]! = Gr[13]! := by xreg; exact g13
  have f14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have f15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g5⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s1) (va := BitVec.ofNat 64 r) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 11) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have g5 : (f3 .GPR)[5]! = e.j := by rw [hk3 5 (by decide), f5]
  have g12 : (f3 .GPR)[12]! = BitVec.ofNat 64 r := by rw [hk3 12 (by decide), f12]
  have g13 : (f3 .GPR)[13]! = Gr[13]! := by rw [hk3 13 (by decide), f13]
  have g14 : (f3 .GPR)[14]! = Gr[14]! := by rw [hk3 14 (by decide), f14]
  have g15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide), f15]
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; (try rw [h4d]); exact vsb_s4048 _
  clear hgpr hcfg hrip hce h4d hk3 f5 f12 f13 f14 f15 M
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x39 11 false r 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length + 128 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x39 11 false r 0 e.i s1; rw [hs2] at this; omega
  -- mov $2,%esi; mov %rbp,%rdi; call branch_fwd
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  ihave ⟨⟨%u0, R0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) u0]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40cb9c#64 := ⟨_, rfl⟩
  xstep Hc with R0 writes (bytesOf 8 ra3)
  all_goals try (rw [h43])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f3 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h43]
  have f5 : (f3 .GPR)[5]! = e.j := by xreg; exact g5
  have f12 : (f3 .GPR)[12]! = BitVec.ofNat 64 r := by xreg; exact g12
  have f13 : (f3 .GPR)[13]! = Gr[13]! := by xreg; exact g13
  have f14 : (f3 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have f15 : (f3 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have hce : XGC e f3 &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g5⟩
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f3) (s := s2)
    (cc := some Jit.CC_B) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; decide) (by omega)
  iapply (xgspec_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW R0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hres⟩ HW
  rw [Jit.jexec_branchFwdB] at hres
  rw [Jit.jexec_branchFwdB]
  dsimp only at hres ⊢
  subst hra3
  iapply (vsb_cn_tail (s2 := { s2 with buf := s2.buf ++ Jit.branchFwdB (some Jit.CC_B) }) (Gr := Gr) hn hcfg4
    hrip4 (by rw [h44]; (try rw [h4d]); exact vsb_s4048 _) hsp hal hs8 (by rw [hk4 5 (by decide), f5])
    (by rw [hk4 12 (by decide), f12]) hr hres (by rw [hk4 13 (by decide), f13])
    (by rw [hk4 14 (by decide), f14]) (by rw [hk4 15 (by decide), f15]) hpm
    (by simp [Jit.branchFwdB, Jit.le32]) (by simp [Jit.branchFwdB, Jit.le32]; omega)) $$ Hc HP HW Q1 Q2 [S3] [S5] [S12] Hr Hk
  · iapply ptsN_of_bytes; iexact S3
  · iapply ptsN_of_bytes; iexact S5
  · iapply ptsN_of_bytes; iexact S12

end SafeJIT.X86.Sep
