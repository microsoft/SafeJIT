import SafeJIT.X86.Jit.XOpCall
import SafeJIT.X86.Jit.XOpSimple
import SafeJIT.X86.Jit.XOpMem
import SafeJIT.X86.Jit.Intf.XOps2
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Sep.LeafPtsN

set_option linter.unusedSectionVars false

/-! # x86 JIT: `CALL`

The code of `CALL argc` moves the frame, the callee's slot and `argc` into the argument registers,
spills the register locals and calls the helper `rt_call` (proved here, `xo_rt_call`), which tail-calls `vm_call`; that call
is justified by `▷ VC`, and the code continues in the heap epoch `vm_call` returns in. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_CALL {pc : Nat} {i : JIn} {s : JS} {st args : List (BitVec 64)} {c : BitVec 64}
    (hb : i.fc.byte (pc + 1) = args.length) :
    (jexec (genInsn pc Sep.Op.CALL ((st ++ c :: args).length : Int)) i s).2 =
      (jexec (MOV RDI R_FRAME >>= fun _ => LI RSI ((i.fc.nlocals : Int) + st.length) >>= fun _ =>
        LI RDX (args.length : Int) >>= fun _ =>
        callHelper H_CALL >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genInsn, genCall, jexec_bind, hrd]
  simp +decide [hb, jexec_bind, jexec_map]
  rw [show (st.length : Int) + ((args.length : Int) + 1) - 1 - args.length = st.length by omega]

section
variable [G : EngineGS]

theorem xo_ptr_LI32 {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {rd : Nat} {v : Int}
    (hrd : rd = RSI ∨ rd = RDX) (hI : XFr [rd] I) (hv : 0 ≤ v ∧ v ≤ 0xffffffff) (hA : XFr [rd] A) :
    XPTr ε I s (LI rd v) R A (fun g => A g ∧ (g .GPR)[rd]! = BitVec.ofNat 64 v.toNat) := by
  rcases hrd with rfl | rfl
  · refine ⟨[0xbe, (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
        (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8],
      by simp [LI, hv, RSI, jexec_bind, le32], by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  · refine ⟨[0xba, (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
        (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8],
      by simp [LI, hv, RDX, jexec_bind, le32], by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega

theorem xo_ptr_MOV_RDI_FR {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} (hI : XFr [RDI] I)
    (hA : XFr [RDI] A) :
    XPTr ε I s (MOV RDI R_FRAME) R A (fun g => A g ∧ (g .GPR)[RDI]! = ε.fr) := by
  refine ⟨[0x48, 0x89, 0xef], by simp [MOV, emit, rexOf, RDI, R_FRAME, RBP, jexec_bind], by simp,
    fun E Φ f n hj hfit hr hrip hAf => ?_⟩
  have hcfg := hr.1.1
  iintro #Hc HR HK
  xjstep Hc hj
  obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget
  exact hr.1.2.2.2

/-- The bytes of `rt_call`, `0x405db0`–`0x405dcd`. -/
def xoRtCallCode : List Byte :=
  [0x48, 0x8b, 0x4f, 0x08, 0x48, 0x63, 0xf6, 0x48, 0x8d, 0x04, 0xf5, 0x08, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x7c, 0x01, 0xf8, 0x48, 0x8d, 0x34, 0x01, 0xe9, 0xa3, 0xf5, 0xff, 0xff]

theorem xo_rt_call_code : textCode ⊢ codeAt 0x405db0#64 xoRtCallCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `rt_call(fr, slot, argc)` (`0x405db0`): load the callee `fr->slots[slot]` and tail-call
`vm_call(callee, &fr->slots[slot + 1], argc)`. -/
theorem xo_rt_call {E : CoPset} {Φ : Byte → IP} {f : Regs} {fr a c : Addr} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &rt_call#64) (h7 : (f .GPR)[7]! = fr)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 k) (hk : k < 2 ^ 31) :
    ⊢ textCode -∗ ptsN (fr + 8) (.own 1) rwPerm 8 a -∗ ptsN (a + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 c -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = &vm_call#64 ∧ (g .GPR)[7]! = c ∧ (g .GPR)[6]! = a + BitVec.ofNat 64 (8 * (k + 1)) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → (g .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (fr + 8) (.own 1) rwPerm 8 a -∗ ptsN (a + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 c -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  replace hrip : f .RIP = 0x405db0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht F8 Hc0 K
  ihave #Hc := xo_rt_call_code $$ Ht
  rw [ptsN_eq_bytes 8 (fr + 8), ptsN_eq_bytes 8 (a + _)]
  xstep Hc with F8 (v := a)
  all_goals try (rw [h7])
  all_goals try pside
  have g1 : ∀ i, i ≠ 1 → (f .GPR)[i]! = Gr[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m1 : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  have m6 : (f .GPR)[6]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [gpr32, hF1, g1 6 (by decide), h6]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k by
      apply BitVec.eq_of_toNat_eq; simp]
    have : (BitVec.ofNat 32 k).msb = false := by
      simp [BitVec.msb_eq_decide]; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false this]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have g2 : ∀ i, i ≠ 1 → i ≠ 6 → (f .GPR)[i]! = Gr[i]! := by
    intro i h h' ; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g1 i h
  have m1' : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m1
  clear hgpr hF1 g1 m1
  generalize hF2 : f .GPR = F2 at *
  xstep Hc
  have m0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [m6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have g3 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h h' ; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g2 i h h'
  have m1 : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m1'
  have e : a + BitVec.ofNat 64 (8 * k + 8) + 18446744073709551608#64 = a + BitVec.ofNat 64 (8 * k) := by
    rw [BitVec.ofNat_add]; bv_omega
  clear hgpr hF2 g2 m1' m6
  generalize hF3 : f .GPR = F3 at *
  xstep Hc with Hc0 (v := c)
  all_goals try (rw [m1, m0, e])
  all_goals try pside
  have g4 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h6 h7 ; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g3 i h0 h1 h6
  have m7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have m1' : (f .GPR)[1]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m1
  have m0' : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m0
  clear hgpr hF3 g3 m1 m0
  generalize hF4 : f .GPR = F4 at *
  xstep Hc
  have n7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m7
  have n6 : (f .GPR)[6]! = a + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [m1', m0', show 8 * (k + 1) = 8 * k + 8 by omega]
  have g5 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h6 h7 ; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g4 i h0 h1 h6 h7
  clear hgpr hF4 g4 m7 m1' m0'
  generalize hF5 : f .GPR = F5 at *
  xstep Hc
  rw [← hgpr] at n7 n6 g5
  iapply K $$ %f %⟨hcfg, hrip, n7, n6, g5⟩ F8 Hc0

section
variable [HG : HeapGS]

theorem xo_tyV_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {t : Nat} {v : BitVec 64} (hv : v ∈ R) :
    epT HG HG1 R ⊢ xtyV (HG := HG) t v -∗ xtyV (HG := HG1) t v := by
  unfold xtyV
  split
  · unfold xarrV
    iintro #T ⟨⟨%h1, Ho⟩, %h2⟩
    isplitl [Ho]
    · isplitr; · ipureintro; exact h1
      iapply epT_objAt (HG := HG) (HG' := HG1) ⟨v, hv, h1, rfl⟩ $$ T Ho
    · ipureintro; exact h2
  · iintro #T ⟨-, %h2⟩
    isplitl []; · iempintro
    ipureintro; exact h2

theorem xo_tyOk_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {s : JS} {ls st : List (BitVec 64)}
    (h : ∀ v ∈ ls ++ st, v ∈ R) :
    epT HG HG1 R ⊢ xtyOk (HG := HG) s ls st -∗ xtyOk (HG := HG1) s ls st := by
  unfold xtyOk
  iintro #T ⟨%h0, #Hs, #Hl⟩
  isplitl []; · ipureintro; exact h0
  isplitl []
  · iintro !> %k %v %hk
    ihave H := Hs $$ %k %v %hk
    iapply xo_tyV_epoch (HG := HG) (HG1 := HG1) (h v (List.mem_append_right _ (List.mem_of_getElem? hk)))
      $$ T H
  · iintro !> %j %v %hj
    ihave H := Hl $$ %j %v %hj
    iapply xo_tyV_epoch (HG := HG) (HG1 := HG1) (h v (List.mem_append_left _ (List.mem_of_getElem? hj)))
      $$ T H

theorem xo_kont_epoch {HG1 : HeapGS} {ε : XJEnv} {Φ : Byte → IP} {R : List (BitVec 64)}
    (h : ∀ v ∈ ε.rs, v ∈ R) :
    epT HG HG1 R ⊢ xjKont (HG := HG) ε Φ -∗ xjKont (HG := HG1) ε Φ := by
  unfold xjKont
  iintro #T HK %HG' %f' %hc #T' Hl Hs HW Hr Hra
  iapply HK $$ %HG' %f' %hc [] Hl Hs HW Hr Hra
  iapply epT_trans (HG := HG) (HG' := HG1) (HG'' := HG') $$ [] T'
  iapply epT_mono (HG := HG) (HG' := HG1) h $$ T

theorem xo_ctx_epoch {HG1 : HeapGS} {R : List (BitVec 64)} {ε : XJEnv} {Φ : Byte → IP} :
    epT HG HG1 R ⊢ xjCtx (HG := HG) ε Φ -∗ xjCtx (HG := HG1) ε Φ := by
  unfold xjCtx
  iintro #T ⟨%h, #Hc, #Ho, #HC, #HΦ, #HR⟩
  isplitl []; · ipureintro; exact h
  iframe Hc HC HΦ HR
  iapply epT_fn (HG := HG) (HG' := HG1) $$ T Ho

/-- Open `xjRes` for a call: the callee `c` and the arguments `args` on top of the operand
stack, the values below, the free words above, `vcW` words of native stack and the
return-address slot, the world and the continuation. They close up again in any heap epoch. -/
theorem xo_res_call {ε : XJEnv} {Φ : Byte → IP} {ls st args : List (BitVec 64)} {c : BitVec 64} :
    xjResM ε Φ ls (st ++ c :: args) ⊢ ⌜ls.length + st.length + 1 + args.length ≤ ε.N⌝ ∗
      ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗
      ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 c ∗ □ valOk c ∗
      vstk ε.a (ls ++ st) ∗
      vstk (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) args ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + BitVec.ofNat 64 (8 * args.length))
        (ε.N - (ls.length + st.length + 1 + args.length)) ∗
      slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)) ∗
      slots (ε.sp - 64#64) 1 ∗ vmWorld ε.nj (ε.d + 1) ∗ xjKontR ε Φ ∗
      (∀ HG1 : HeapGS, ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)) -∗
        slots (ε.sp - 64#64) 1 -∗
        vstk (HG := HG1) ε.a (ls ++ st) -∗ vmWorld (HG := HG1) ε.nj (ε.d + 1) -∗
        xjKontR (HG := HG1) ε Φ -∗ xjResM (HG := HG1) ε Φ ls st) := by
  unfold xjResM xjRes0 xjStk
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, HW, HK⟩, F24⟩
  have hW : vcW ε.nj (ε.d + 1) + 8 ≤ xjW ε := by unfold xjW jeW; omega
  generalize vcW ε.nj (ε.d + 1) = W at hW ⊢
  generalize xjW ε = M at hW ⊢
  have e : M - 7 = (M - 8 - W) + (W + 1) := by omega
  have hsp := ε.sp.isLt
  have a1 : ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) =
      ε.sp - BitVec.ofNat 64 (8 * M) + BitVec.ofNat 64 (8 * (M - 8 - W)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a2 : ε.sp - 64#64 = ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * W) := by
    bv_omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (M - 8 - W) (W + 1) a1).1 $$ Hs
  ihave ⟨Hs2, Hs3⟩ := (slots_split W 1 a2).1 $$ Hs2
  rw [← List.append_assoc]
  ihave ⟨Hv, Ha⟩ := (vstk_split (ls ++ st) (c :: args) (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp)).1 $$ Hv
  simp only [vstk]
  icases Ha with ⟨Hc, #Hok, Ha⟩
  simp only [List.length_append, List.length_cons] at hN ⊢
  isplitl []; · ipureintro; omega
  iframe F8 Hc Hok Hs2 Hs3 HW Hv HK
  isplitl [Ha]
  · rw [show ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) by
      rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc]; rfl]
    iexact Ha
  isplitl [Hsl]
  · rw [show ε.N - (ls.length + (st.length + (args.length + 1))) = ε.N - (ls.length + st.length + 1 + args.length)
      by omega]
    iapply (slots_mv (by
      rw [show 8 * (ls.length + (st.length + (args.length + 1))) = 8 * (ls.length + st.length + 1) +
        8 * args.length by omega, BitVec.ofNat_add, BitVec.add_assoc])) $$ Hsl
  iintro %HG1 F8 Hsl Hs2 Hs3 Hv HW HK
  ihave Hs2 := (slots_split W 1 a2).2 $$ [Hs2 Hs3]
  · isplitl [Hs2]; · iexact Hs2
    iexact Hs3
  ihave Hs := (slots_split (M - 8 - W) (W + 1) a1).2 $$ [Hs1 Hs2]
  · isplitl [Hs1]; · iexact Hs1
    iexact Hs2
  isplitr [F24]
  · isplitl []; · ipureintro; omega
    iframe
  · iexact F24

/-- The frame in memory holds all locals: a `xjRes`. -/
theorem xo_resM_res {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjResM ε Φ ls st ⊢ xjRes ε Φ ls st := by
  unfold xjRes xjResM xjRes0
  iintro ⟨⟨%hN, Hra, Hsv, Hs0, Hstk, P0, P8, P16, Hv, Hsl, HW, HK⟩, F32⟩
  ihave ⟨Hv, #Hok⟩ := vstk_valOk (ls ++ st) ε.a $$ Hv
  iexists ls
  isplitl []; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitr []
  · iframe
    ipureintro; exact hN
  imodintro
  iintro %j %v %hj
  have hj' : j < ls.length := (List.getElem?_eq_some_iff.1 hj).1
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v)
    (by rw [List.getElem?_append_left hj']; exact hj)) $$ Hok

end


section
variable [HG : HeapGS]

theorem xo_wp_callN {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n h W : Nat} {Q : IP} {Q2 : Regs → IP}
    (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 7))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 7)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XPin ε f) (hrip : f .RIP = jpc ε.B n) (hs : JSeg (compile ε.i).buf n (xjCallB h)) :
    ⊢ xjCtx ε Φ -∗ ▷ Q -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗
      ▷ (∀ f', ⌜XPin ε f' ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + 7)⌝ -∗ Q2 f' -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xjCtx
  iintro ⟨%hc, #Hc, -, #HC, #HΦ, -⟩ HQ Hl Hra K
  obtain ⟨-, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  have h4 : (f .GPR)[4]! = ε.sp - 56#64 := hr.2.1
  have e64 : (f .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) hh hs hfit hr.1 hrip hpm) $$ Hc Ht Hra
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl] [Hra]
  · rw [hg4]; iexact Hl
  · rw [hg4, ← e64]; iexact Hra
  iintro %f' %hret ⟨HQ2, Hl⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XPin ε f' := by
    obtain ⟨-, -, h3, h5⟩ := hr
    refine ⟨hc', ?_, ?_, ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
  iapply K $$ %f' %⟨hr', hcs', hrip'⟩ HQ2 [Hl] [Hra]
  · rw [hg4]; iexact Hl
  · iapply (slots_of_ptsN (w := jpc ε.B (n + 7)))
    rw [← hg4]; iapply xj_pts_qword.2 $$ Hra

theorem xo_ctx_call {ε : XJEnv} {Φ : Byte → IP} :
    xjCtx ε Φ ⊢ ⌜ε.a.toNat % 8 = 0 ∧ ε.d < 20000⌝ ∗ □ vmRo ε.Ee ε.ob := by
  unfold xjCtx
  iintro ⟨%h, -, -, -, -, #Hr⟩
  isplitr
  · ipureintro; exact ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  iexact Hr

theorem xo_kontR_open {ε : XJEnv} {Φ : Byte → IP} :
    xjKontR ε Φ ⊢ ⌜ε.Bl.toNat % 8 = 0 ∧ ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧
      ε.Bl.toNat + 0x800000 = ε.Ee.toNat⌝ ∗ vstk ε.Bl ε.rs ∗ xjKont ε Φ := by
  unfold xjKontR; iintro H; iexact H

theorem xo_kontR_close {ε : XJEnv} {Φ : Byte → IP} (h : ε.Bl.toNat % 8 = 0 ∧
      ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧ ε.Bl.toNat + 0x800000 = ε.Ee.toNat) :
    vstk ε.Bl ε.rs ∗ xjKont ε Φ ⊢ xjKontR ε Φ := by
  unfold xjKontR; iintro ⟨H1, H2⟩; isplitr
  · ipureintro; exact h
  iframe

/-- What `rt_call` needs besides the native stack: `VC`, the frame's VM-stack pointer, the
callee, the roots below it and the arguments with the free words above them. -/
abbrev xoCallQ (ε : XJEnv) (ls st args : List (BitVec 64)) (c : BitVec 64) (n : Nat) : IP := iprop(
  VC (G := G) (J := x86Jit) ∗ □ vmRo ε.Ee ε.ob ∗ ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗
  ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 c ∗ □ valOk c ∗
  vstk ε.Bl ε.rs ∗ vstk ε.a (ls ++ st) ∗
  vstk (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) args ∗
  slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + BitVec.ofNat 64 (8 * args.length)) n ∗
  vmWorld ε.nj (ε.d + 1))

/-- What `rt_call` hands back, in a later heap epoch. -/
abbrev xoCallQ2 (ε : XJEnv) (ls st args : List (BitVec 64)) (c : BitVec 64) (n : Nat) (f' : Regs) : IP :=
  iprop(ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ ∃ HG1 : HeapGS,
    epT HG HG1 ((ε.rs ++ (ls ++ st)) ++ [c]) ∗ □ valOk (HG := HG1) (f' .GPR)[0]! ∗
    vstk (HG := HG1) ε.Bl ((ε.rs ++ (ls ++ st)) ++ [c]) ∗
    slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (args.length + n) ∗
    vmWorld (HG := HG1) ε.nj (ε.d + 1))

set_option maxRecDepth 100000 in
theorem xo_call_hspec {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st args : List (BitVec 64)}
    {c : BitVec 64} {n m : Nat}
    (hD : (f .GPR)[RDI]! = ε.fr) (hS : (f .GPR)[RSI]! = BitVec.ofNat 64 (ls.length + st.length))
    (hA : (f .GPR)[RDX]! = BitVec.ofNat 64 args.length) (hd : ε.d < 20000) (hal : args.length < 2 ^ 31)
    (hm : ls.length + st.length + 1 + args.length + m = ε.N) (hk31 : ls.length + st.length < 2 ^ 31)
    (ha : ε.a.toNat % 8 = 0) (haE : ε.a.toNat + 8 * ε.N = ε.Ee.toNat)
    (hB : ε.Bl.toNat % 8 = 0 ∧ ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧
      ε.Bl.toNat + 0x800000 = ε.Ee.toNat) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_CALL → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * vcW ε.nj (ε.d + 1) ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ xoCallQ ε ls st args c m -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)) -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 7))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 7)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          xoCallQ2 ε ls st args c m f' ∗
          slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)))) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal16 hsl hnj
  have g7 : (g .GPR)[7]! = ε.fr := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hD
  have g6 : (g .GPR)[6]! = BitVec.ofNat 64 (ls.length + st.length) := by
    rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hS
  have g2 : (g .GPR)[2]! = BitVec.ofNat 64 args.length := by
    rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hA
  have hEl := ε.Ee.isLt
  have hcA : ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := rfl
  have hrA : (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))).toNat =
      ε.a.toNat + 8 * (ls.length + st.length + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iintro #HC #HΦ ⟨#HV, #Hro, F8, Hc0, #Hok, HB, Hv, Ha, Hsl, HW⟩ Hs Hra HK
  ihave Hvr := (vstk_roots ε.rs (ls ++ st) hB.2.1).1 $$ [HB Hv]
  · iframe
  ihave #Ht := rtCtx_text $$ HC
  iapply (xo_rt_call (k := ls.length + st.length) hcfg hrip g7 g6 hk31) $$ Ht F8 Hc0
  iintro %g' %⟨hc', hr', h7', h6', hgs⟩ F8 Hc0
  ihave Hvr := vstk_push (a := ε.Bl) (vs := ε.rs ++ (ls ++ st)) (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append]
      omega) $$ [Hvr Hc0]
  · iframe Hvr Hc0; iexact Hok
  have g4' : (g' .GPR)[4]! = (g .GPR)[4]! := hgs 4 (by decide) (by decide) (by decide) (by decide)
  have g2' : (g' .GPR)[2]! = (g .GPR)[2]! := hgs 2 (by decide) (by decide) (by decide) (by decide)
  simp only [VCAt]
  have hpre : VcPre g' ε.nj (ε.d + 1) m ε.Ee ε.Bl args ((ε.rs ++ (ls ++ st)) ++ [c]) ∧
      g' .RIP = &vm_call#64 ∧ rwPerm.r = true := by
    refine ⟨⟨hc', by rw [g4']; exact hal16, by rw [g4']; exact hsl, hnj, by omega, by rw [g2', g2],
      hal, by rw [h6', hrA]; omega, by rw [h6', hrA]; omega, hB.1, by rw [h6', hrA]; simp; omega,
      by simp; omega⟩, hr', rfl⟩
  ihave HV2 := HV $$ %HG %ε.msk %Φ %(jpc ε.B (n + 7)) %(DFrac.own 1) %rwPerm %g' %ε.nj %(ε.d + 1) %m %ε.pm
    %ε.Ee %ε.ob %args %((ε.rs ++ (ls ++ st)) ++ [c]) %ε.Bl %hpre
  iapply HV2 $$ HC HΦ Hro [] Hvr [Ha] [Hsl] [Hs] HW [Hra]
  · rw [h7']; iexact Hok
  · rw [h6']; iexact Ha
  · rw [h6']; iexact Hsl
  · rw [g4']; iexact Hs
  · rw [g4']; iexact Hra
  rw [g4', h6']
  iintro %f' %hret Hq Hra
  iapply HK $$ %f' %(hret.mono fun i hi => hgs i (by simp [calleeSaved] at hi; omega)
    (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
    (by simp [calleeSaved] at hi; omega)) [Hq F8] Hra
  simp only [vcQ]
  icases Hq with ⟨%HG1, #T, #Hv0, HR, Hsl, Hs, HW⟩
  isplitr [Hs]
  · isplitl [F8]; · iexact F8
    iexists HG1; iframe T Hv0 HR Hsl HW
  · iexact Hs

end

section
set_option maxRecDepth 100000
spec_holds xwp_CALL := by
  rw [xo_ex_CALL hb] at hc ⊢
  iintro #Hx HK Hty HR #HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hx2, #Hro⟩ := xo_ctx_call $$ Hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hle : ls.length + st.length + 1 + args.length ≤ ε.N := by rw [hfc] at hls hms; omega
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  -- the code
  obtain ⟨bs1, he1, hne1, hst1⟩ := xo_ptr_MOV_RDI_FR (ε := ε) (I := fun g => XLocOk g ls) (s := s)
    (R := xjRes ε Φ ls (st ++ c :: args)) (A := fun _ => True) (XLocOk.fr (by decide)) (fun _ _ _ h => h)
  obtain ⟨c1, c2⟩ := XCF.bind (xap_MOV _ _) (fun _ => XAp.bind (xap_LI _ _) fun _ =>
    XAp.bind (xap_LI _ _) fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  have k1 : xbTys (jexec (MOV RDI R_FRAME) ε.i s).2 = xbTys s :=
    (xtk_emit _ _ _ _ _ _ _ : XTk (MOV RDI R_FRAME)) ε.i s
  have v1 : (jexec (MOV RDI R_FRAME) ε.i s).2.virt = s.virt :=
    (xtk_emit _ _ _ _ _ _ _ : XTk (MOV RDI R_FRAME)).virt ε.i s
  have x1 := xap_MOV RDI R_FRAME ε.i s
  have hj1 : JSeg (compile ε.i).buf s.buf.length bs1 :=
    c1.seg (by rw [he1]) (by rw [he1]) (by rw [he1]) hs.stB hne1
  generalize hs1 : (jexec (MOV RDI R_FRAME) ε.i s).2 = s1 at c2 he1 k1 v1 x1 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hl1 : s1.buf.length = s.buf.length + bs1.length := by rw [he1]; simp
  obtain ⟨c2, c3⟩ := XCF.bind (xap_LI _ _) (fun _ =>
    XAp.bind (xap_LI _ _) fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) c2
  rw [jexec_bind]
  have hv2 : 0 ≤ ((ε.i.fc.nlocals : Int) + st.length) ∧ ((ε.i.fc.nlocals : Int) + st.length) ≤ 0xffffffff := by
    rw [hfc] at hls ⊢; omega
  obtain ⟨bs2, he2, hne2, hst2⟩ := xo_ptr_LI32 (ε := ε) (I := fun g => XLocOk g ls) (s := s1) (rd := RSI)
    (R := xjRes ε Φ ls (st ++ c :: args)) (A := fun g => (g .GPR)[RDI]! = ε.fr) (Or.inl rfl) (XLocOk.fr (by decide)) hv2
    (fun f g hfg hA => (hfg RDI (by decide) (by decide)).trans hA)
  have k2 : xbTys (jexec (LI RSI ((ε.i.fc.nlocals : Int) + st.length)) ε.i s1).2 = xbTys s1 := xtk_LI _ _ ε.i s1
  have v2 : (jexec (LI RSI ((ε.i.fc.nlocals : Int) + st.length)) ε.i s1).2.virt = s1.virt :=
    (xtk_LI _ _).virt ε.i s1
  have x2 := xap_LI RSI ((ε.i.fc.nlocals : Int) + st.length) ε.i s1
  have hj2 : JSeg (compile ε.i).buf s1.buf.length bs2 := c2.seg (by rw [he2]) (by rw [he2]) (by rw [he2]) hs1B hne2
  generalize hs2 : (jexec (LI RSI ((ε.i.fc.nlocals : Int) + st.length)) ε.i s1).2 = s2 at c3 he2 k2 v2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  have hl2 : s2.buf.length = s1.buf.length + bs2.length := by rw [he2]; simp
  obtain ⟨c3, c4⟩ := XCF.bind (xap_LI _ _) (fun _ =>
    XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) c3
  rw [jexec_bind]
  have hv3 : 0 ≤ (args.length : Int) ∧ (args.length : Int) ≤ 0xffffffff := by omega
  obtain ⟨bs3, he3, hne3, hst3⟩ := xo_ptr_LI32 (ε := ε) (I := fun g => XLocOk g ls) (s := s2) (rd := RDX)
    (R := xjRes ε Φ ls (st ++ c :: args))
    (A := fun g => (g .GPR)[RDI]! = ε.fr ∧ (g .GPR)[RSI]! = BitVec.ofNat 64 ((ε.i.fc.nlocals : Int) + st.length).toNat)
    (Or.inr rfl) (XLocOk.fr (by decide)) hv3
    (fun f g hfg hA => ⟨(hfg RDI (by decide) (by decide)).trans hA.1, (hfg RSI (by decide) (by decide)).trans hA.2⟩)
  have k3 : xbTys (jexec (LI RDX (args.length : Int)) ε.i s2).2 = xbTys s2 := xtk_LI _ _ ε.i s2
  have v3 : (jexec (LI RDX (args.length : Int)) ε.i s2).2.virt = s2.virt := (xtk_LI _ _).virt ε.i s2
  have x3 := xap_LI RDX (args.length : Int) ε.i s2
  have hj3 : JSeg (compile ε.i).buf s2.buf.length bs3 := c3.seg (by rw [he3]) (by rw [he3]) (by rw [he3]) hs2B hne3
  generalize hs3 : (jexec (LI RDX (args.length : Int)) ε.i s2).2 = s3 at c4 he3 k3 v3 x3 ⊢
  have hs3B : XStB s3 := x3.stB hs2B
  have hl3 : s3.buf.length = s2.buf.length + bs3.length := by rw [he3]; simp
  obtain ⟨c4, c5⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) c4
  rw [jexec_bind]
  have e4 : (jexec (callHelper H_CALL) ε.i s3).2 = { s3 with buf := s3.buf ++ xjHelperB ε.i H_CALL } :=
    congrArg Prod.snd (jexec_callHelper H_CALL ε.i hin.2.2.2.1 s3)
  have k4 : xbTys (jexec (callHelper H_CALL) ε.i s3).2 = xbTys s3 := xtk_callHelper _ ε.i s3
  have x4 := xap_callHelper H_CALL ε.i s3
  generalize hs4 : (jexec (callHelper H_CALL) ε.i s3).2 = s4 at c4 c5 e4 k4 x4 ⊢
  have hs4B : XStB s4 := x4.stB hs3B
  have hj4 : JSeg (compile ε.i).buf s3.buf.length (xjHelperB ε.i H_CALL) :=
    c4.seg (by rw [e4]) (by rw [e4]) (by rw [e4]) hs3B (List.ne_nil_of_length_pos (by simp [xjHelperB]))
  have hl4 : s4.buf.length = s3.buf.length + (xjHelperB ε.i H_CALL).length := by rw [e4]; simp
  have hv4 : s4.virt = false := by rw [e4, v3, v2, v1, hvf]
  have he5 : (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s4).2 = { s4 with
      buf := s4.buf ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) RAX,
      stype := s4.stype.set st.length AT_UNKNOWN, ssrc := s4.ssrc.set st.length (-1) } := by
    simp [storeStack, stackOff, jexec_bind, hv4]
  -- the moves
  iapply (hst1 ε.msk Φ f s.buf.length hj1 hfit (XRk.of_regs hr) hrip trivial) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, -, hD1⟩ HR
  iapply (hst2 ε.msk Φ f1 s1.buf.length hj2 hfit hr1 (by rw [hrip1, hl1]) hD1) $$ Hc HR
  iintro %f2 %⟨hr2, hrip2, hD2, hS2⟩ HR
  iapply (hst3 ε.msk Φ f2 s2.buf.length hj3 hfit hr2 (by rw [hrip2, hl2]) ⟨hD2, hS2⟩) $$ Hc HR
  iintro %f3 %⟨hr3, hrip3, ⟨hD3, hS3⟩, hA3⟩ HR
  have hS3' : (f3 .GPR)[RSI]! = BitVec.ofNat 64 (ls.length + st.length) := by
    rw [hS3, hls]; congr 1 <;> omega
  have hA3' : (f3 .GPR)[RDX]! = BitVec.ofNat 64 args.length := by rw [hA3]; simp
  -- the types
  ihave Hty := xb_ty_pop st.length $$ Hty
  rw [List.take_left' rfl]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k3.trans (k2.trans (k1.trans rfl)))) $$ Hty
  -- the spills
  iapply (xwp_spill hr3.regs hls (by rw [hrip3, hl3]) hj4.left) $$ Hx HR
  iintro %f3' %hf3 HR #Hl
  obtain ⟨hcf, hripS, hgS, -⟩ := hf3
  have hp : XPin ε f3' := ⟨hcf, by rw [hgS]; exact hr3.1.2.1, by rw [hgS]; exact hr3.1.2.2.1,
    by rw [hgS]; exact hr3.1.2.2.2⟩
  -- the call
  ihave ⟨%hle', F8, Hc0, #Hok, Hv, Ha, Hsl, HW8, Hra1, HWd, HKR, Hcl⟩ := xo_res_call $$ HR
  ihave ⟨%hB, HB, HKont⟩ := xo_kontR_open $$ HKR
  iapply (xo_wp_callN (h := H_CALL) (W := vcW ε.nj (ε.d + 1))
    (Q := xoCallQ ε ls st args c (ε.N - (ls.length + st.length + 1 + args.length)))
    (Q2 := xoCallQ2 ε ls st args c (ε.N - (ls.length + st.length + 1 + args.length)))
    (by decide) (by unfold xjW jeW; omega)
    (xo_call_hspec (by rw [hgS]; exact hD3) (by rw [hgS]; exact hS3') (by rw [hgS]; exact hA3') hx2.2
      (by omega) (by omega) (by omega) hx2.1 hEe hB)
    hp hripS hj4.right) $$ Hx [HB Hv Ha Hsl HWd F8 Hc0] HW8 Hra1
  · iintro !>
    simp only [xoCallQ]
    iframe
    isplitl []; · iexact HVC
    isplitl []; · iexact Hro
    iexact Hok
  iintro !> %f4 %⟨hp4, hcs4, hrip4⟩ HQ2 HW8 Hra1
  have hr4 : XRegsOk ε f4 ls := ⟨hp4, hr3.regs.2.agree fun r h1 h2 => by
    rw [hcs4 r (by simp [calleeSaved]; omega), hgS]⟩
  have hrip4' : f4 .RIP = jpc ε.B s4.buf.length := by
    rw [hrip4, hl4]; congr 1; simp [xjHelperB]; omega
  simp only [xoCallQ2]
  icases HQ2 with ⟨F8, %HG1, #T, #Hv0, HRR, Hsl, HWd⟩
  have hlt : ls.length + st.length < ε.N := by omega
  have hEl := ε.Ee.isLt
  ihave ⟨HRR, Hc0, -⟩ := vstk_pop (HG := HG1) (a := ε.Bl) (vs := ε.rs ++ (ls ++ st))
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append]
      omega) $$ HRR
  ihave ⟨HB, Hv⟩ := (vstk_roots (HG := HG1) ε.rs (ls ++ st) hB.2.1).2 $$ HRR
  ihave Hsl := slots_give1 (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (c := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
      rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc]; rfl) $$ [Hc0 Hsl]
  · iframe
  rw [show args.length + (ε.N - (ls.length + st.length + 1 + args.length)) + 1 = ε.N - (ls.length + st.length)
    by omega]
  ihave HK1 := xo_kont_epoch (HG := HG) (HG1 := HG1) (R := (ε.rs ++ (ls ++ st)) ++ [c])
    (fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)) $$ T HKont
  ihave HKR := xo_kontR_close (HG := HG1) hB $$ [HB HK1]
  · iframe
  ihave HR := Hcl $$ %HG1 F8 Hsl HW8 Hra1 Hv HWd HKR
  ihave HR := xo_resM_res (HG := HG1) $$ HR
  ihave #Hx1 := xo_ctx_epoch (HG := HG) (HG1 := HG1) $$ T Hx
  ihave Hty := xo_tyOk_epoch (HG := HG) (HG1 := HG1) (R := (ε.rs ++ (ls ++ st)) ++ [c])
    (fun v hv => List.mem_append_left _ (List.mem_append_right _ hv)) $$ T Hty
  have hJ := c5.seg (bs := stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) RAX)
    (by rw [he5]) (by rw [he5]) (by rw [he5]) hs4B (by simp [emitB])
  iapply (xo_wp_push (HG := HG1) (r := 0) (by decide) hls hN hlt rfl hJ hfit hr4 hrip4')
    $$ Hc Hv0 HR
  iintro %g %⟨hrg, hripg, -⟩ HR
  ihave Hty := xo_ty_push (HG := HG1) (s' := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s4).2)
    (t := AT_UNKNOWN) (src := -1) (v := (f4 .GPR)[0]!) (by rw [he5, e4]) (by rw [he5, e4]) (by rw [he5, e4])
    (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; unfold xtyV; rw [if_neg (by decide)]; isplitr
    · iempintro
    ipureintro; intro h; cases h
  ihave HKF := HK $$ %HG1 Hx1
  unfold xjKF
  iapply HKF $$ %g %ls %_ %⟨hrg, by rw [hripg, he5]; exact xb_jpc_eq _ (by simp; rfl), hls, by simp⟩ Hty HR HVC
end

end
end SafeJIT.X86.Jit
