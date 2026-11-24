import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.XCall
import SafeJIT.X86.Jit.XCallBridge
import SafeJIT.X86.Sep.StepTac

/-! # Helper calls in x86 JIT code

`callHelper h` spills the register locals and emits `call [helpers + 8h]` (`xjCallB h`); it reads `helpers[h]` off `.rodata`
(`rtCtx`) and pushes the return address on the native stack below the JIT code's frame. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjCallB_eq (h : Nat) :
    xjCallB h = [0xff, 0x14, 0x25] ++ le32 ((helpersAddr + BitVec.ofNat 64 (h * 8)).setWidth 32) := by
  simp [xjCallB, absB, rexOf, RSP]

@[simp] theorem xjCallB_length (h : Nat) : (xjCallB h).length = 7 := by
  simp [xjCallB_eq, le32]

theorem jexec_callHelper (h : Nat) (i : JIn) (hi : i.helpers = helpersAddr) (s : JS) :
    jexec (callHelper h) i s = ((), { s with buf := s.buf ++ xjHelperB i h }) := by
  simp [callHelper, CALL_ABS, jexec_bind, jexec_spillLocals, jexec_emitAbs, hi, xjHelperB, xjCallB]

/-- `helpers[h]` in `.rodata`. -/
theorem xj_helper_ro (h : Nat) (hh : h < 11) :
    RoHas (helpersAddr + BitVec.ofNat 64 (8 * h)) (qword (xjHelperFn h)) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide +kernel

/-- The `disp32` of `call [helpers + 8h]` is the address of `helpers[h]`. -/
theorem xj_helper_abs (h : Nat) (hh : h < 11) :
    ((helpersAddr + BitVec.ofNat 64 (h * 8)).setWidth 32).signExtend 64 =
      helpersAddr + BitVec.ofNat 64 (8 * h) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide +kernel

/-- The registers after `call [helpers + 8h]` jumped to `v`. -/
def xjCallPost (f f' : Regs) (v : BitVec 64) : Prop :=
  Cfg f' ∧ f' .RIP = v ∧ f' .GPR = (f .GPR).set! 4 ((f .GPR)[4]! - 8) ∧ f' .ZF = f .ZF ∧
    f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧ f' .ZMM = f .ZMM

theorem xj_getD_app3 (a b c : Byte) (l : List Byte) (j : Nat) : ([a, b, c] ++ l).getD (3 + j) 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, Nat.add_comm 3 j]

/-- **An emitted `call [helpers + 8h]`**, as a cycle obligation. -/
theorem xjcall_stepS {μ : Mem} {os : OS} {B : Addr} {C : List Byte} {n h : Nat} {f : Regs}
    {v : BitVec 64} {pt p : Perm} {ds : List Byte} (hh : h < 11)
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n (xjCallB h))
    (hcfg : Cfg f) (hrip : f .RIP = jpc B n)
    (ht : Sep.Holds μ (helpersAddr + BitVec.ofNat 64 (8 * h)) pt (qword v))
    (htf : (helpersAddr + BitVec.ofNat 64 (8 * h)).toNat + (qword v).length < 2 ^ 64)
    (htu : UserAddr (helpersAddr + BitVec.ofNat 64 (8 * h))) (hpt : pt.r = true)
    (hd : Sep.Holds μ ((f .GPR)[4]! - 8) p ds) (hdl : ds.length = 8)
    (hfd : ((f .GPR)[4]! - 8).toNat + ds.length < 2 ^ 64) (hpr : p.r = true) (hpw : p.w = true) :
    StepS f μ os fun f' μ' => Writes ((f .GPR)[4]! - 8) ds.length μ μ' ∧
      Sep.Holds μ' ((f .GPR)[4]! - 8) p (qword (jpc B (n + 7))) ∧ xjCallPost f f' v := by
  have hld : μ.load _ 8 = some v := ht.load8 htf
  have hrd : μ.readable (helpersAddr + BitVec.ofNat 64 (8 * h)) 8 := by
    simpa using ht.readable htf hpt (n := 8) (off := 0) (by simp [Sep.qword])
  have hwr : μ.writable ((f .GPR)[4]! - 8) 8 := by
    simpa using hd.writable hfd hpw (n := 8) (off := 0) (by omega)
  have hrd' : μ.readable ((f .GPR)[4]! - 8) 8 := by
    simpa using hd.readable hfd hpr (n := 8) (off := 0) (by omega)
  have hst := hd.store hdl (by decide) (jpc B (n + 7))
  rw [bytesOf_qword] at hst
  rw [xjCallB_eq] at hs
  have F := fun k (hk : k < 3) => jseg_fetch1 hc hfit hs (k := k) (by simp [le32]; omega)
  have F3 := jseg_fetch hc hfit hs (k := 3) (m := 4) (by simp [le32])
  rw [leBytes_congr (fun j _ => xj_getD_app3 _ _ _ _ j), leBytes_le32] at F3
  have htx : TextPC (jpc B n) := jpc_textPC hfit (by have := hs.le; simp [le32] at this; omega)
  have habs := xj_helper_abs h hh
  refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) (by decide))
    (fun orc => cycle_xjcall_abs f _ orc hcfg hrip htx 0x14 (by decide) (by decide) (by decide) 0x25
      (by decide) (by decide) _ v (by rw [habs]; exact htu.canonical)) ?_
  rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨μ.store ((f .GPR)[4]! - 8) 8 (jpc B (n + 7)), ?_, by rw [hdl]; exact writes_store _, hst, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [h10, habs]
  simp only [jpc_one, jpc_2, jpc_3, ← jpc_7]
  exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
    serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
    serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
    serves_cons_ifetch F3.1 F3.2 <|
    serves_cons_data hld hrd <| serves_cons_write hrd' hwr (by rw [serves_nil])

section
variable [G : EngineGS]

/-- **An emitted `call [helpers + 8h]`** in JIT code at `B`: it reads `v` at `helpers + 8h` and
pushes the return address. -/
theorem wp_jcall {E : CoPset} {B : Addr} {C : List Byte} {n h : Nat} {f : Regs} {v w : BitVec 64}
    {dq : DFrac} {pt : Perm} {Φ : Byte → IP} (hh : h < 11) (hs : JSeg C n (xjCallB h))
    (hfit : x86JitFits B C.length) (hcfg : Cfg f) (hrip : f .RIP = jpc B n) (hpt : pt.r = true) :
    ⊢ codeAt B C -∗ bytesQ (helpersAddr + BitVec.ofNat 64 (8 * h)) dq pt (qword v) -∗
      bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) -∗
      ▷ (bytesAt ((f .GPR)[4]! - 8) rwPerm (qword (jpc B (n + 7))) -∗ ∀ f', ⌜xjCallPost f f' v⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ht Hd H
  iapply (wp_cycle_w [⟨B, .discard, ⟨true, false, true⟩, C⟩,
      ⟨helpersAddr + BitVec.ofNat 64 (8 * h), dq, pt, qword v⟩] _ rwPerm (qword w)
      (qword (jpc B (n + 7))) (by simp [Sep.qword])
    fun μ os hk hd hfd hud => by
      have k0 := hk _ (.head _)
      have k1 := hk _ (.tail _ (.head _))
      have hl : (qword w).length = 8 := by simp [Sep.qword]
      exact xjcall_stepS hh k0.1 hfit hs hcfg hrip k1.1 k1.2.1 (by simpa using k1.2.2 0 (by simp [Sep.qword]))
        hpt hd hl hfd rfl rfl) $$ [Hc Ht] Hd
  · simp only [chunks]; isplitl []
    · iexact Hc
    · isplitl [Ht]
      · iexact Ht
      · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- Borrow `W` words of native stack below the slot of a helper's return address (at
`sp - 64`), that slot, the runtime's world and the join state. -/
theorem xjRes_rt {W : Nat} (hW : W + 8 ≤ xjW ε) :
    xjResM ε Φ ls st ⊢ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjResM ε Φ ls st) := by
  unfold xjResM xjRes0 xjStk
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, F24⟩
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
  isplitl [Hs2]; · iexact Hs2
  isplitl [Hs3]; · iexact Hs3
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iintro Hs2 Hs3 HW HJ
  ihave Hs2 := (slots_split W 1 a2).2 $$ [Hs2 Hs3]
  · isplitl [Hs2]; · iexact Hs2
    iexact Hs3
  ihave Hs := (slots_split (M - 8 - W) (W + 1) a1).2 $$ [Hs1 Hs2]
  · isplitl [Hs1]; · iexact Hs1
    iexact Hs2
  isplitr [F24]
  · isplitl []; · ipureintro; exact hN
    iframe Hra Hsv Hpad Hs F0 F8 F16 Hv Hsl HK
    simp only [vmWorld]
    iframe HW HG HJ HD
  · iexact F24

theorem xj_pts_qword {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} :
    ptsN a dq p 8 w ⊣⊢ bytesQ a dq p (qword w) := by
  rw [ptsN_eq_bytes, bytesOf_qword]; exact .rfl

/-- `helpers[h]`, read off `.rodata`. -/
theorem xj_rtCtx_helper {pm : Perm} (h : Nat) (hh : h < 11) :
    rtCtx pm ⊢ ⌜pm.r = true⌝ ∗ bytesQ (helpersAddr + BitVec.ofNat 64 (8 * h)) .discard pm (qword (xjHelperFn h)) := by
  unfold rtCtx
  iintro ⟨%hp, -, #HI, -⟩
  isplitl []
  · ipureintro; exact hp
  · iapply (roImg_bytes (xj_helper_ro h hh)) $$ HI

/-- `vs` with the entries `l ≤ j < l + n` replaced by the register locals of `f`. -/
def xspillL (f : Regs) : Nat → Nat → List (BitVec 64) → List (BitVec 64)
  | _, 0, vs => vs
  | l, n + 1, vs => xspillL f (l + 1) n (vs.set l (f .GPR)[locReg l]!)

omit G HG in
theorem xspillL_get (f : Regs) : ∀ (l n : Nat) (vs : List (BitVec 64)) (j : Nat),
    (xspillL f l n vs)[j]? = if l ≤ j ∧ j < l + n ∧ j < vs.length then some (f .GPR)[locReg j]! else vs[j]?
  | l, 0, vs, j => by simp only [xspillL]; split <;> first | rfl | omega
  | l, n + 1, vs, j => by
    rw [xspillL, xspillL_get f (l + 1) n _ j, List.length_set, List.getElem?_set]
    by_cases h1 : l = j
    · subst h1; rw [if_neg (by omega)]; by_cases hl : l < vs.length <;> simp [hl]
    · by_cases h2 : l + 1 ≤ j ∧ j < l + 1 + n ∧ j < vs.length
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg h1]
        split
        · omega
        · rfl

omit G HG in
theorem jstPost.trans {f f1 f2 : Regs} {p1 p2 : Addr} (h1 : jstPost f f1 p1) (h2 : jstPost f1 f2 p2) :
    jstPost f f2 p2 := by
  obtain ⟨-, -, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9⟩

omit HG in
theorem xlocReg_lt16 (l : Nat) : locReg l < 16 := by
  unfold locReg locRegs; rcases l with _ | _ | _ | _ | l <;> simp [R12, R13, R14, R15]

/-- The spill code `spillB l n` stores the register locals `l ≤ j < l + n` to the frame. -/
theorem xwp_spillV {E : CoPset} {B : Addr} {C : List Byte} {a : Addr} (hfit : x86JitFits B C.length) :
    ∀ (n l k : Nat) (f : Regs) (vs : List (BitVec 64)), JSeg C k (spillB l n) → l + n ≤ vs.length →
      l + n ≤ NLREG → Cfg f → f .RIP = jpc B k → (f .GPR)[R_SLOTS]! = a →
    ⊢ codeAt B C -∗ vstk a vs -∗ □ (∀ j, ⌜l ≤ j ∧ j < l + n⌝ → valOk (f .GPR)[locReg j]!) -∗
      (∀ f', ⌜jstPost f f' (jpc B (k + (spillB l n).length))⌝ -∗ vstk a (xspillL f l n vs) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, l, k, f, vs, _, _, _, hcfg, hrip, _ => by
    iintro _ Hv _ H
    simp only [xspillL]
    iapply H $$ %f %⟨hcfg, by simpa [spillB] using hrip, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Hv
  | n + 1, l, k, f, vs, hs, hl, hn, hcfg, hrip, ha => by
    simp only [spillB] at hs ⊢
    rw [xspillL]
    iintro #Hc Hv #Hok H
    ihave ⟨Hp, -, Hcl⟩ := vstk_get vs l a (by omega) $$ Hv
    iapply (wp_jstore (xlocReg_lt16 l) (by decide) (by decide) (by omega) (by unfold NLREG at hn; omega)
      hs.left hfit hcfg hrip (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl) $$ Hc Hp
    iintro !> Hp %f1 %hf1
    ihave #Hl := Hok $$ %l %⟨Nat.le_refl _, by omega⟩
    ihave Hv := Hcl $$ %(f .GPR)[locReg l]! Hp Hl
    have e1 : f1 .GPR = f .GPR := hf1.2.2.1
    have hk := hs.right
    iapply (xwp_spillV hfit n (l + 1) _ f1 _ hk (by simp; omega) (by omega) hf1.1 hf1.2.1
      (by rw [e1]; exact ha)) $$ Hc Hv
    · imodintro; iintro %j %hj; rw [e1]; iapply Hok $$ %j %⟨by omega, by omega⟩
    iintro %f2 %hf2 Hv
    iapply H $$ %f2 %(hf1.trans (by simpa [Nat.add_assoc] using hf2))
    rw [← show xspillL f1 (l + 1) n (vs.set l (f .GPR)[locReg l]!) =
      xspillL f (l + 1) n (vs.set l (f .GPR)[locReg l]!) from by
        have : ∀ (m l : Nat) (ws : List (BitVec 64)), xspillL f1 l m ws = xspillL f l m ws := by
          intro m; induction m with
          | zero => intro l ws; rfl
          | succ m ih => intro l ws; simp only [xspillL, e1, ih]
        exact this _ _ _]
    iexact Hv

/-- **Spilling the register locals** makes the frame in memory consistent. -/
theorem xwp_spill {f : Regs} {n : Nat} (hr : XRegsOk ε f ls) (hls : ls.length = ε.i.fc.nlocals)
    (hrip : f .RIP = jpc ε.B n) (hs : JSeg (compile ε.i).buf n (spillB 0 (xjNl ε.i))) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗
      (∀ f', ⌜jstPost f f' (jpc ε.B (n + (spillB 0 (xjNl ε.i)).length))⌝ -∗ xjResM ε Φ ls st -∗
        □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xjCtx xjRes xjResM xjRes0
  iintro ⟨%hc, #Hc, -⟩ ⟨%lm, %⟨hl1, hl2⟩, ⟨⟨%hN, Hra, Hsv, Hs0, Hstk, P0, P8, P16, Hv, Hsl, HW, HK⟩, F32⟩, #Hl⟩ K
  obtain ⟨-, hfit, -⟩ := hc
  have hn : xjNl ε.i ≤ ls.length := by rw [hls]; exact Nat.min_le_left _ _
  have hn5 : xjNl ε.i ≤ NLREG := Nat.min_le_right _ _
  have hnl : xjNl ε.i = min ls.length NLREG := by rw [hls]
  iapply (xwp_spillV hfit (xjNl ε.i) 0 n f (lm ++ st) hs (by simp; omega) (by omega) hr.1.1 hrip
    hr.1.2.2.1) $$ Hc Hv
  · imodintro; iintro %j %hj
    have hj' : j < ls.length := by omega
    rw [hr.2 j ls[j] (by omega) (List.getElem?_eq_getElem hj')]
    iapply Hl $$ %j %ls[j] %(List.getElem?_eq_getElem hj')
  iintro %f' %hf' Hv
  have e : xspillL f 0 (xjNl ε.i) (lm ++ st) = ls ++ st := by
    apply List.ext_getElem?; intro j
    rw [xspillL_get]
    simp only [List.length_append, Nat.zero_le, _root_.true_and, Nat.zero_add]
    split
    · rename_i h
      have hj : j < ls.length := by omega
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj,
        hr.2 j ls[j] (by omega) (List.getElem?_eq_getElem hj)]
    · rename_i h
      by_cases hj : j < ls.length
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hj]
        apply hl2; omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl1]
  rw [e]
  iapply K $$ %f' %hf' [Hra Hsv Hs0 Hstk P0 P8 P16 Hv Hsl HW HK F32]
  · rw [← hl1]
    isplitr [F32]
    · isplitl []
      · ipureintro; exact hN
      iframe
    · iexact F32
  · iexact Hl

spec_holds xwp_rtCall := by
  iintro #Hx HQ R K
  have hsl := hs.left
  have hsc := hs.right
  have eL : n + (xjHelperB ε.i h).length = n + (spillB 0 (xjNl ε.i)).length + 7 := by
    simp [xjHelperB]; omega
  iapply (xwp_spill hr hls hrip hsl) $$ Hx R
  iintro %f1 %hf1 R #Hl
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hf1
  unfold xjCtx
  icases Hx with ⟨%hc, #Hc, -, #HC, #HΦ, -⟩
  obtain ⟨hin, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  ihave ⟨Hl', Hra, HW, HJ, Hb⟩ := xjRes_rt hW $$ R
  have h4 : (f1 .GPR)[4]! = ε.sp - 56#64 := by rw [hg1]; exact hr.1.2.1
  have e64 : (f1 .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f1 .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) hh hsc hfit hcf1 hrip1 hpm) $$ Hc Ht Hra
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64, hg1]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl'] HW HJ [Hra]
  · rw [hg4]; iexact Hl'
  · rw [hg4, ← e64, eL]; iexact Hra
  iintro %f' %hret ⟨#Hv, %hP, Hl', HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XRegsOk ε f' ls := by
    obtain ⟨⟨-, -, h3, h5⟩, hlo⟩ := hr
    refine ⟨⟨hc', ?_, ?_, ?_⟩, hlo.agree fun r h1 h2 => hcs' r ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
    · simp [calleeSaved]; omega
  iapply K $$ %f' %⟨hr', hcs', by rw [hrip', eL], hP⟩ Hv
  unfold xjRes
  iexists ls
  isplitl []; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitr []
  · iapply Hb $$ [Hl'] [Hra] HW HJ
    · rw [hg4]; iexact Hl'
    · iapply (slots_of_ptsN (w := jpc ε.B (n + (spillB 0 (xjNl ε.i)).length + 7)))
      rw [← hg4]; rw [eL] at *; iapply xj_pts_qword.2 $$ Hra
  · iexact Hl

end

end SafeJIT.X86.Jit
