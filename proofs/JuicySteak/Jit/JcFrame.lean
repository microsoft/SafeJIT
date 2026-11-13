import JuicySteak.Jit.BinopFr

/-! `jit_compile`: the frame of its main loop, and the tails of the per-opcode cases. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers `jit_compile` saves. -/
def jcSaved : List Nat := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The collects-feedback mask in `s5`. -/
def fbMask : BitVec 64 := 0x38dffffff00#64

/-- The register facts that hold throughout the main loop of `jit_compile` (entry registers `x`,
stack pointer `S`, function `fp`, at bytecode `pc`). -/
structure JcB (x y : Nat → BitVec 64) (S fp : Addr) (pc : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r9 : y 9 = BitVec.ofNat 64 (4 * pc)
  r19 : y 19 = BitVec.ofNat 64 (2 * pc)
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j

/-- The registers the cases may write. -/
def jcFree : List Nat := [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 27, 28, 29, 30, 31]

theorem jcFree_ne : ∀ r ∈ jcFree, ∀ j ∈ [0, 2, 3, 8, 9, 19, 20, 21, 22, 25, 26], j ≠ r := by decide
theorem jcFree_ro : ∀ r ∈ jcFree, r ∈ callerSaved ∨ r ∈ jcSaved := by decide

theorem JcB.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcB x y S fp pc) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jcFree) : JcB x (updX y r v) S fp pc := by
  have hn := jcFree_ne r hr
  have e : ∀ j ∈ [0, 2, 3, 8, 9, 19, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 9 (by decide)]; exact h.r9
  · rw [e 19 (by decide)]; exact h.r19
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl; rcases jcFree_ro j hr with h | h <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2

theorem JcB.clob {x y y' : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcB x y S fp pc)
    (hc : Clobbers y y' callerSaved) : JcB x y' S fp pc :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   by rw [hc 9 (by decide)]; exact h.r9, by rw [hc 19 (by decide)]; exact h.r19,
   by rw [hc 20 (by decide)]; exact h.r20, by rw [hc 21 (by decide)]; exact h.r21,
   by rw [hc 22 (by decide)]; exact h.r22, by rw [hc 25 (by decide)]; exact h.r25,
   by rw [hc 26 (by decide)]; exact h.r26, fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

/-- Peel register updates off a `JcB` goal. -/
macro "jcb" : tactic => `(tactic| (repeat (apply JcB.upd <;> try decide)))

/-- The registers at `400069bc`, the dispatch on the opcode `op` at `pc` (depth `d`). -/
structure JcA (x y : Nat → BitVec 64) (S fp : Addr) (codeP : Addr) (pc op d : Nat) : Prop extends
    JcB x y S fp pc where
  r18 : y 18 = BitVec.ofNat 64 (pc + opSize op)
  r27 : y 27 = BitVec.ofNat 64 (pc + opSize op)
  r24 : y 24 = BitVec.ofNat 64 d
  r23 : y 23 = BitVec.ofNat 64 op
  r28 : y 28 = BitVec.ofNat 64 op
  r11 : y 11 = codeP

/-- The registers at the jump to the case of the instruction `op` at `pc` (depth `d`). -/
structure JcR (x y : Nat → BitVec 64) (S fp : Addr) (codeP : Addr) (pc op d : Nat) : Prop extends
    JcA x y S fp codeP pc op d where
  r15 : y 15 = codeP + BitVec.ofNat 64 (pc + 1)

/-- The registers at the end of a case, which continues with the instruction at `nx`. -/
structure JcP (x y : Nat → BitVec 64) (S fp : Addr) (pc nx : Nat) : Prop extends JcB x y S fp pc where
  r18 : y 18 = BitVec.ofNat 64 nx

theorem u16_bv (m : FnCode) (j : Nat) :
    (BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0)) <<< 3#6 =
      BitVec.ofInt 64 ((m.u16 j : Int) * 8) := by
  have e : ∀ a b : BitVec 8, (BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a) <<< 3#6 =
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64) * 8#64 := by intro a b; bv_decide
  rw [e, show ((m.u16 j : Int) * 8) = ((m.u16 j * 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega

theorem ldxCode_le (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega

theorem sdxCode_le (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (sdxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold sdxCode; split <;> simp <;> omega

theorem JcP.mk15 {x z y' : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (g : JcB x z S fp pc)
    (h18 : z 18 = BitVec.ofNat 64 nx) (hy : ∀ j, j ≠ 15 → y' j = z j) : JcP x y' S fp pc nx := by
  have e : y' = updX z 15 (y' 15) := by
    funext j; by_cases hj : j = 15
    · subst hj; simp [updX]
    · simp [updX, hj, hy j hj]
  rw [e]
  exact ⟨g.upd _ (by decide), by simp [updX, h18]⟩

variable [G : JuicyGS]

/-- `pc_map` of the `struct J` at `j`. -/
def jPcMap (j : Addr) (P : List Int) : IP := iprop(∃ p : Addr, ptsN (j + 24#64) (.own 1) rwPerm 8 p ∗
  mblock p (4 * P.length) (codeBytes (P.map (BitVec.ofInt 32))))

/-- `deopt_exit`/`epilogue` of the `struct J` at `j`. -/
def jDE (j : Addr) (de ep : Nat) : IP := iprop(ptsN (j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 de) ∗
  ptsN (j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ep))

/-- What the main loop of `jit_compile` (stack pointer `S`, `struct J` at `S + 32`) works on beyond
`gbW`: 12 more free slots, the spill slot at `S`, `pc_map`, the exits and the feedback bytes. -/
def jcX (S fbp : Addr) (fb : List Byte) (s : JS) : IP :=
  iprop(slots (S - 464) 12 ∗ (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) ∗ jPcMap (S + 32) s.pcMap ∗
    jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbp (.own 1) rwPerm fb)

theorem jcX_of {S fbp : Addr} {fb : List Byte} {s s' : JS} (h1 : s'.pcMap = s.pcMap)
    (h2 : s'.deoptExit = s.deoptExit) (h3 : s'.epilogue = s.epilogue) : jcX S fbp fb s ⊢ jcX S fbp fb s' := by
  unfold jcX; rw [h1, h2, h3]

def jcW (os : OS) (S fp fbp : Addr) (fb : List Byte) (s : JS) : IP :=
  iprop(gbW os (S + 32) fp (.own 1) S s ∗ jcX S fbp fb s)

/-- The continuation of a case: the stub (if there are guards) with the result `r` of `genInsn`. -/
abbrev jcK (x f : Nat → BitVec 64) (os : OS) (S fp fbp : Addr) (fb : List Byte) (Φ : Byte → IP)
    (pc op : Nat) (r : Nat × JS) : IP :=
  iprop(∀ y', ⌜JcP x y' S fp pc (pc + opSize op + r.1)⌝ -∗ jcW os S fp fbp fb r.2 -∗
    WP (AExpr.run ⟨if r.2.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x86c#64, y', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- A call of `LDX(j, rd, base, off)`. -/
theorem w_ldx {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd base : Nat} {off : Int} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 base)
    (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (LDX rd base off) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LDX#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply ldx_bin y f os Φ pm s.buf rd base off hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd hb h11 h12 h13
    ho1 ho2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- The tail of most cases: go to the stub if the instruction has guards. -/
theorem jc_tail {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    {pc : Addr} (hpc : pc = &jit_compile+0x105c#64 ∨ pc = &jit_compile+0xab4#64 ∨ pc = &jit_compile+0x9f8#64 ∨ pc = &jit_compile+0xb10#64 ∨ pc = &jit_compile+0x7c0#64 ∨ pc = &jit_compile+0xd94#64 ∨ pc = &jit_compile+0xdb8#64 ∨ pc = &jit_compile+0xe00#64 ∨ pc = &jit_compile+0xe70#64 ∨ pc = &jit_compile+0xf14#64 ∨ pc = &jit_compile+0xf8c#64) (hy0 : y 0 = 0) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x86c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_cases c
    · skip
      have h0 : s.guards.length = 0 := by rw [sext_ofNat (by omega)] at c; bv_omega
      rw [e _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn
    · skip
      have h0 : ¬s.guards.length = 0 := by intro h; apply c; rw [h]; rfl
      sl_step Hc
      rw [e' _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn

set_option maxHeartbeats 8000000 in
/-- The case tail `lw; bnez → j stub; j &jit_compile+0x364`. -/
theorem jc_tail2 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    {pc : Addr} (hpc : pc = &jit_compile+0x14cc#64 ∨ pc = &jit_compile+0x1518#64 ∨ pc = &jit_compile+0x1314#64 ∨ pc = &jit_compile+0x13b0#64) (hy0 : y 0 = 0)
    (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x86c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_cases c
    · skip
      have h0 : ¬s.guards.length = 0 := by intro h; apply c; rw [sext_ofNat (by omega)]; rw [h]; rfl
      sl_step Hc
      rw [e' _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn
    · skip
      have h0 : s.guards.length = 0 := by rw [sext_ofNat (by omega)] at c; bv_omega
      sl_step Hc
      rw [e _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn

set_option maxHeartbeats 8000000 in
/-- `GET_GLOBAL`. -/
theorem jc_getg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.GET_GLOBAL d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.GET_GLOBAL (exec (genInsn pc Op.GET_GLOBAL d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xe0c#64, y, f⟩) {{ Φ }} := by
  rw [exec_GET_GLOBAL pc d i s (by rw [hfc]; omega), hfc]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  unfold jcW; icases HW with ⟨HG, HXX⟩
  sl_step Hc with Hb2
  all_goals try (rw [h.r15]; bv_omega)
  sl_step Hc with Hb1
  all_goals try exact h.r15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have hu : y1 13 = BitVec.ofInt 64 ((fi.fc.u16 (pc + 1) : Int) * 8) := by
    have e := u16_bv fi.fc (pc + 1); simp at e; subst hy1; simp; exact e
  have e10 : y1 10 = S + 32#64 := by subst hy1; simp [updX, h.r2]
  iapply w_ldx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 23)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) e10 (by subst hy1; simp [updX, h.r0])
    (by subst hy1; simp [updX, h.r0]) hu (by decide) (by decide) (by have := u16_lt fi.fc (pc + 1); omega)
    (by have := u16_lt fi.fc (pc + 1); omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  sl_step Hc with Hfn
  all_goals try (rw [g2.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have e24 : y2 24 = BitVec.ofNat 64 d := by rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact h.r24
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (d : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [e24, BitVec.add_comm]; exact e
  rw [exec_LDX (show 5 < 32 by decide) (show 23 < 32 by decide) _ (by have := u16_lt fi.fc (pc + 1); omega)
    (by have := u16_lt fi.fc (pc + 1); omega)]
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 23 ((fi.fc.u16 (pc + 1) : Int) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 23 ((fi.fc.u16 (pc + 1) : Int) * 8) (by have := u16_lt fi.fc (pc + 1); omega)
          (by have := u16_lt fi.fc (pc + 1); omega)
        simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z24 : y4 24 = BitVec.ofNat 64 d := by
    rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact h.r24
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) d AT_UNKNOWN
    (by simpa using hd) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z24]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y4 24 <<< 2#6 = BitVec.ofNat 64 (4 * d) := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 0) = BitVec.ofNat 8 AT_UNKNOWN := by rw [g4.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_GLOBAL) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S7 ((fi.fc.u16 (pc + 1) : Int) * 8) ++
          sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8)
      stype := s.stype.set d AT_UNKNOWN, ssrc := s.ssrc.set d (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show T0 = 5 from rfl, show S7 = 23 from rfl,
        show S1 = 9 from rfl]; iexact HJ
    · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW
