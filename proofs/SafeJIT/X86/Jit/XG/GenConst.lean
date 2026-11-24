import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_const` (`src/x86_64/jit.c`): proof of `gen_const_spec`, a leaf (no stack, no code):
slot `d` becomes pending `P_CONST v`, then its abstract type is computed from the tag of `v`
(three paths joining at `0x40ba60`, `vsb_gc_join`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_const`, `0x40ba00`–`0x40ba79`. -/
def vsbGcCode : List Byte := [0x48, 0x8b, 0x8f, 0x80, 0x01, 0x00, 0x00, 0x48, 0x63, 0xc2, 0xc6, 0x04, 0x01, 0x03, 0x48, 0x8b,
   0x8f, 0x88, 0x01, 0x00, 0x00, 0x48, 0x89, 0x34, 0xc1, 0x3b, 0x97, 0x7c, 0x01, 0x00, 0x00, 0x7d,
   0x06, 0x89, 0x97, 0x7c, 0x01, 0x00, 0x00, 0x48, 0x89, 0xf1, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48,
   0xc1, 0xe9, 0x30, 0x48, 0x81, 0xf9, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x24, 0xba, 0x02, 0x00, 0x00,
   0x00, 0x48, 0x81, 0xf9, 0xf8, 0xff, 0x00, 0x00, 0x76, 0x16, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x06, 0x00, 0x48, 0x01, 0xd6, 0x48, 0x83, 0xfe, 0x02, 0x19, 0xd2, 0x83, 0xe2, 0x03,
   0x48, 0x8b, 0x8f, 0x40, 0x01, 0x00, 0x00, 0x88, 0x14, 0x01, 0x48, 0x8b, 0x97, 0x48, 0x01, 0x00,
   0x00, 0xc7, 0x04, 0x82, 0xff, 0xff, 0xff, 0xff, 0xc3]

theorem vsb_getD_set {α} (L : List α) (k j : Nat) (x d : α) :
    (L.set k x).getD j d = if j = k ∧ k < L.length then x else L.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; by_cases hk : k < L.length <;> simp [hk]
  · simp [h, Ne.symm h]

/-- `XVInv` after `setPending k kind a`. -/
theorem vsb_sp_inv {i : Jit.JIn} {s : Jit.JS} {k kind : Nat} {a : BitVec 64}
    (h : XVInv i s) (hkd : kind < 4) (ha : kind = Jit.P_LOCAL → a.toNat < i.fc.nlocals)
    (hk : k < 2 ^ 31) :
    XVInv i { s with pkind := s.pkind.set k kind, parg := s.parg.set k a,
                     pb := if k < s.pb then k else s.pb } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, h2, by simp [h3], by simp [h4], h5, h6, ?_, h8, ?_, h10⟩
  · split <;> omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · exact hkd
  · intro j hj
    simp only [vsb_getD_set] at hj ⊢
    have hl : s.pkind.length = s.parg.length := by rw [h3, h4]
    by_cases hjk : j = k ∧ k < s.pkind.length
    · rw [if_pos hjk] at hj; rw [if_pos ⟨hjk.1, hl ▸ hjk.2⟩]; exact ha hj
    · rw [if_neg hjk] at hj; rw [if_neg (by rw [← hl]; exact hjk)]; exact h9 j hj

/-- `jge` after `cmp pb, d` (`d - pb`, 32-bit, both below `2^31`). -/
theorem vsb_ge {d pb : Nat} (hd : d < 2 ^ 31) (hpb : pb < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 d - BitVec.ofNat 32 pb).msb =
      BitVec.ofBool ((BitVec.ofNat 32 d).ssubOverflow (BitVec.ofNat 32 pb))) ↔ pb ≤ d := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔ y ≤ x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega),
    BitVec.le_def]
  simp; omega

/-- The abstract type of a constant (`genConst`). -/
def vsbConstTy (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then Jit.AT_INT else if v >>> 48 < 0xFFF9#64 then Jit.AT_DOUBLE
    else if v = Jit.V_TRUE ∨ v = Jit.V_FALSE then Jit.AT_BOOL else Jit.AT_UNKNOWN

theorem vsb_gc_jexec (v : BitVec 64) (d : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genConst v d) i s = ((), { s with
      pkind := s.pkind.set d Jit.P_CONST, parg := s.parg.set d v,
      pb := if d < s.pb then d else s.pb,
      stype := s.stype.set d (vsbConstTy v), ssrc := s.ssrc.set d (-1) }) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  simp only [Jit.genConst, Jit.setPending, Jit.jexec_bind, hm, Int.toNat_natCast, Int.ofNat_lt]
  rfl

set_option hygiene false in
macro "vsbx " h:term : tactic => `(tactic| first | (rw [hgpr]; exact $h) | (xreg; exact $h))

theorem xg_li_len (d : Nat) (v : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.LI d v) i s).2.buf.length ≤ s.buf.length + 14 := by
  rw [Jit.jexec_LI]
  have := xg_emitB_len 0 1 0xc7 0 false d 0
  simp only [Jit.liB, List.length_append]
  repeat' split
  all_goals simp_all [Jit.le32]
  all_goals omega

variable [G : EngineGS]

theorem vsbGcCode_code : textCode ⊢ codeAt 0x40ba00#64 vsbGcCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- The join point `0x40ba60` (`dl` holds the type `t`): `stype[d] = t; ssrc[d] = -1; ret`. -/
theorem vsb_gc_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {d t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ba60#64) (g0 : (f .GPR)[0]! = BitVec.ofNat 64 d)
    (g7 : (f .GPR)[7]! = e.j) (g4 : (f .GPR)[4]! = sp)
    (g2 : BitVec.setWidth 8 (f .GPR)[2]! = BitVec.ofNat 8 t) (ht : t < 256)
    (gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (hd : d < e.fi.fc.maxStack) :
    ⊢ codeAt 0x40ba00#64 vsbGcCode -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp { s with stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Hr Hk
  have hfc := e.hfc
  ihave ⟨%htl, HT, KT⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  try dsimp only at hinv htl ⊢
  obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv
  have hds : d < s.stype.length := by rw [htl.1, hfc]; omega
  have hdq : d < s.ssrc.length := by rw [htl.2.1, hfc]; omega
  generalize hG5 : f .GPR = G5 at *
  -- mov 0x140(%rdi),%rcx
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [g7])
  all_goals try pside
  have k1 : (f .GPR)[1]! = ps := by xreg
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact g0
  have k2 : BitVec.setWidth 8 (f .GPR)[2]! = BitVec.ofNat 8 t := by xreg; exact g2
  have k7 : (f .GPR)[7]! = e.j := by xreg; exact g7
  have k4 : (f .GPR)[4]! = sp := by xreg; exact g4
  have kk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), gk i hi]
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- mov %dl,(%rcx,%rax,1)
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := d) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 d) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [k1, k0])
  all_goals try (rw [k0])
  all_goals try (rw [k2])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  -- mov 0x148(%rdi),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [k7])
  all_goals try pside
  have m2 : (f .GPR)[2]! = pq := by xreg
  have m0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact k0
  have m4 : (f .GPR)[4]! = sp := by xreg; exact k4
  have mk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2), kk i hi]
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  -- movl $-1,(%rdx,%rax,4)
  ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s.ssrc.map (BitVec.ofInt 32)) (k := d) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * d)) _]
  have hadr4 : pq + BitVec.ofNat 64 d <<< 2#2 = pq + BitVec.ofNat 64 (4 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Pq
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0 (b := 0x04#8) (s := 0x82#8) (i := 4294967295#32))
    all_goals try (rw [m2, m0, hadr4])
    all_goals try xgside4
  iintro !> Pq %f %hpost
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Pq := ptsN_of_bytes $$ Pq
  rw [show (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (-1) by decide]
  ihave Mq := Mq $$ Pq
  -- ret
  xstep Hc with Hr (v := ra)
  all_goals try (rw [m4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, m4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), mk i hi]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s.stype.length ((s.stype.map (BitVec.ofNat 8)).set d (BitVec.ofNat 8 t)) =
      mblock ps (s.stype.set d t).length ((s.stype.set d t).map (BitVec.ofNat 8)) := by
    simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s.ssrc.length) (xjI32 ((s.ssrc.map (BitVec.ofInt 32)).set d (BitVec.ofInt 32 (-1)))) =
      mblock pq (4 * (s.ssrc.set d (-1)).length) (xjI32 ((s.ssrc.set d (-1)).map (BitVec.ofInt 32))) := by
    simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  have hinv' : xjTyInv (s.stype.set d t) (s.ssrc.set d (-1)) s.ltype := by
    refine ⟨by simp [hsl], by simp [hstl], hl1, hlt, ?_, hlt', ?_⟩
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hst x hx
      · exact ht
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hss x hx
      · omega
  ihave HW := KT $$ %(s.stype.set d t) %(s.ssrc.set d (-1)) %s.ltype [] [Pps Ppq Ppl Ms Mq Ml]
  · ipureintro; simp
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe
  iapply Hk $$ %f %hret [HW] Hr
  isplitr
  · ipureintro; trivial
  iexact HW

set_option maxHeartbeats 16000000 in
/-- The type computation from `0x40ba27` (`rsi` holds `v`), then `vsb_gc_join`. -/
theorem vsb_gc_ty {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {d : Nat} {v : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ba27#64) (g0 : (f .GPR)[0]! = BitVec.ofNat 64 d)
    (g7 : (f .GPR)[7]! = e.j) (g4 : (f .GPR)[4]! = sp) (g6 : (f .GPR)[6]! = v)
    (gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (hd : d < e.fi.fc.maxStack) :
    ⊢ codeAt 0x40ba00#64 vsbGcCode -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp { s with stype := s.stype.set d (vsbConstTy v), ssrc := s.ssrc.set d (-1) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Hr Hk
  generalize hG0 : f .GPR = G0 at *
  -- mov %rsi,%rcx; mov $1,%edx; shr $0x30,%rcx
  xstep Hc
  xstep Hc
  xstep Hc
  have x1 : (f .GPR)[1]! = v >>> 48 := by xreg; rw [g6]; rfl
  have x0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact g0
  have x7 : (f .GPR)[7]! = e.j := by xreg; exact g7
  have x4 : (f .GPR)[4]! = sp := by xreg; exact g4
  have x6 : (f .GPR)[6]! = v := by xreg; exact g6
  have xk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 1 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi
  have x2 : BitVec.setWidth 8 (f .GPR)[2]! = BitVec.ofNat 8 1 := by xreg; rfl
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- cmp $0xfff9,%rcx; je
  xstep Hc
  rw [x1] at hzf hcf
  xstep Hc
  split at hrip
  · rename_i hz
    have hv : v >>> 48 = 0xFFF9#64 := by
      revert hz; generalize v >>> 48 = x; bv_decide
    rw [show vsbConstTy v = 1 by rw [vsbConstTy, if_pos hv]; rfl]
    iapply (vsb_gc_join (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
      (dq := dq) (pm := pm) (d := d) (t := 1) hcfg hrip (by vsbx x0) (by vsbx x7)
      (by vsbx x4) (by vsbx x2) (by decide)
      (fun i hi => by vsbx (xk i hi)) hpm hd) $$ Hc HW Hr Hk
  · rename_i hz
    have hv : ¬ v >>> 48 = 0xFFF9#64 := by
      intro h; apply hz; rw [h]; rfl
    -- mov $2,%edx; cmp $0xfff8,%rcx; jbe
    xstep Hc
    have y2 : BitVec.setWidth 8 (f .GPR)[2]! = BitVec.ofNat 8 2 := by xreg; rfl
    have yk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 2 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi
    have y1 : (f .GPR)[1]! = v >>> 48 := by xreg; exact x1
    have y0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact x0
    have y7 : (f .GPR)[7]! = e.j := by xreg; exact x7
    have y4 : (f .GPR)[4]! = sp := by xreg; exact x4
    have y6 : (f .GPR)[6]! = v := by xreg; exact x6
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    xstep Hc
    rw [y1] at hzf hcf
    xstep Hc
    split at hrip
    · rename_i hja
      have hlt : v >>> 48 < 0xFFF9#64 := by revert hja; generalize v >>> 48 = x; bv_decide
      rw [show vsbConstTy v = 2 by rw [vsbConstTy, if_neg hv, if_pos hlt]; rfl]
      iapply (vsb_gc_join (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
        (dq := dq) (pm := pm) (d := d) (t := 2) hcfg hrip (by vsbx y0) (by vsbx y7)
        (by vsbx y4) (by vsbx y2) (by decide)
        (fun i hi => by vsbx (yk i hi)) hpm hd) $$ Hc HW Hr Hk
    · rename_i hja
      have hlt : ¬ v >>> 48 < 0xFFF9#64 := by revert hja hv; generalize v >>> 48 = x; bv_decide
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
      rw [BitVec.sub_self, y6] at hgpr
      have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro i hi
        have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact yk i hi
      have z0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact y0
      have z7 : (f .GPR)[7]! = e.j := by xreg; exact y7
      have z4 : (f .GPR)[4]! = sp := by xreg; exact y4
      have z2 : gpr32 f 2 = 0#32 - BitVec.setWidth 32 (BitVec.ofBool ((v + 1688849860263936#64).usubOverflow 2#64)) := by
        unfold gpr32; xreg; generalize BitVec.ofBool _ = b; bv_decide
      clear hgpr
      generalize hG3 : f .GPR = G3 at *
      xstep Hc
      rw [z2] at hgpr
      have hbo : (v + 1688849860263936#64).usubOverflow 2#64 = decide (v = Jit.V_TRUE ∨ v = Jit.V_FALSE) := by
        unfold Jit.V_TRUE Jit.V_FALSE; bv_decide
      rw [hbo] at hgpr
      by_cases hb : v = Jit.V_TRUE ∨ v = Jit.V_FALSE
      · rw [show vsbConstTy v = 3 by rw [vsbConstTy, if_neg hv, if_neg hlt, if_pos hb]; rfl]
        iapply (vsb_gc_join (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
          (dq := dq) (pm := pm) (d := d) (t := 3) hcfg hrip (by vsbx z0) (by vsbx z7)
          (by vsbx z4) (by xreg; rw [decide_eq_true hb]; decide) (by decide)
          (fun i hi => by
            have hx : i ≠ 2 := by simp [calleeSaved] at hi; omega
            rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact zk i hi) hpm hd) $$ Hc HW Hr Hk
      · rw [show vsbConstTy v = 0 by rw [vsbConstTy, if_neg hv, if_neg hlt, if_neg hb]; rfl]
        iapply (vsb_gc_join (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (Gr := Gr) (sp := sp) (ra := ra)
          (dq := dq) (pm := pm) (d := d) (t := 0) hcfg hrip (by vsbx z0) (by vsbx z7)
          (by vsbx z4) (by xreg; rw [decide_eq_false hb]; decide) (by decide)
          (fun i hi => by
            have hx : i ≠ 2 := by simp [calleeSaved] at hi; omega
            rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact zk i hi) hpm hd) $$ Hc HW Hr Hk

set_option hygiene false in
/-- The common tail of the `pb` branch: close the virtual stack, then `vsb_gc_ty`. -/
local macro "vsb_gc_tail" : tactic => `(tactic| (
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave Ppa := ptsN_of_bytes $$ Ppa
    have hMk : mblock pk s.pkind.length ((s.pkind.map (BitVec.ofNat 8)).set d 3#8) =
        mblock pk (s.pkind.set d Jit.P_CONST).length ((s.pkind.set d Jit.P_CONST).map (BitVec.ofNat 8)) := by
      simp [List.map_set, Jit.P_CONST]
    ihave Mk := xg_cv hMk $$ Mk
    have hMa : mblock pa (8 * s.parg.length) (wordsBytes (s.parg.set d v)) =
        mblock pa (8 * (s.parg.set d v).length) (wordsBytes (s.parg.set d v)) := by
      simp
    ihave Ma := xg_cv hMa $$ Ma
    have hvi2 := vsb_sp_inv (k := d) (kind := Jit.P_CONST) (a := v) hvi (by decide)
      (fun h => by simp [Jit.P_CONST, Jit.P_LOCAL] at h) (by omega)
    ihave HW := KV $$ %s.virt %(if d < s.pb then d else s.pb) %(s.pkind.set d Jit.P_CONST)
      %(s.parg.set d v) %s.spb %s.spk %s.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi2
      iframe
    iapply (vsb_gc_ty (e := e) (Φ := Φ) (E := E) (n := n) (Gr := Gr) (sp := sp) (ra := ra)
      (dq := dq) (pm := pm) (d := d) (v := v) hcfg hrip g0 g7 g4
      g6 gk hpm (by omega)) $$ Hc HW Hr Hk
))

set_option maxHeartbeats 16000000 in
spec_holds gen_const_spec := by
  obtain ⟨d, rfl⟩ : ∃ d' : Nat, d = d' := ⟨d.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [vsb_gc_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ba00#64 := hc.rip
  have h7 := hc.r7
  have hms := e.hms
  have hfc := e.hfc
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp]
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsbGcCode_code) $$ HP
  ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  have hvi' := hvi
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hvi'
  have hdk : d < s.pkind.length := by rw [hv3, hfc]; omega
  have hda : d < s.parg.length := by rw [hv4, hfc]; omega
  -- mov 0x180(%rdi),%rcx
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Ppk (v := pk)
  all_goals try (rw [h7])
  all_goals try pside
  -- movslq %edx,%rax
  have e2 : gpr32 f 2 = BitVec.ofNat 32 d := by
    simp only [gpr32]; xreg; rw [h2]; simp
  xstep Hc
  have hd32 : BitVec.signExtend 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := cs_sext_ofNat (by omega)
  rw [e2, hd32] at hgpr
  have a0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg
  have a1 : (f .GPR)[1]! = pk := by xreg
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a6 : (f .GPR)[6]! = v := by xreg; exact h6
  have a2 : (f .GPR)[2]! = Gr[2]! := by xreg
  have a4 : (f .GPR)[4]! = sp := by xreg; exact hsp
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- movb $3,(%rcx,%rax,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := d) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 d) _]
  xstep Hc with Pk writes (bytesOf 1 (3#8 : BitVec (8 * 1)))
  all_goals try (rw [a1, a0])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  have b0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, a0]
  have b7 : (f .GPR)[7]! = e.j := by rw [hgpr, a7]
  have b6 : (f .GPR)[6]! = v := by rw [hgpr, a6]
  have b2 : (f .GPR)[2]! = Gr[2]! := by rw [hgpr, a2]
  have b4 : (f .GPR)[4]! = sp := by rw [hgpr, a4]
  have bk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, ak i hi]
  clear hgpr
  generalize hG1' : f .GPR = G1' at *
  -- mov 0x188(%rdi),%rcx
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Ppa (v := pa)
  all_goals try (rw [b7])
  all_goals try pside
  have c0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact b0
  have c1 : (f .GPR)[1]! = pa := by xreg
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact b7
  have c6 : (f .GPR)[6]! = v := by xreg; exact b6
  have c2 : (f .GPR)[2]! = Gr[2]! := by xreg; exact b2
  have c4 : (f .GPR)[4]! = sp := by xreg; exact b4
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), bk i hi]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov %rsi,(%rcx,%rax,8)
  ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s.parg) (k := d) hda $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * d)) _]
  have hadr : pa + BitVec.ofNat 64 d <<< 3#2 = pa + BitVec.ofNat 64 (8 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  xstep Hc with Pa writes (bytesOf 8 v)
  all_goals try (rw [c1, c0, hadr])
  all_goals try (rw [c6])
  all_goals try mside
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ma $$ Pa
  have d2 : gpr32 f 2 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr, c2, h2]; simp
  have d7 : (f .GPR)[7]! = e.j := by rw [hgpr, c7]
  -- cmp 0x17c(%rdi),%edx; jge
  rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
  xstep Hc with Vpb (v := BitVec.ofNat 32 s.pb)
  all_goals try (rw [d7])
  all_goals try (rw [c7])
  all_goals try pside
  all_goals try xgside4
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, c0]
  have e7 : (f .GPR)[7]! = e.j := by rw [hgpr, c7]
  have e6 : (f .GPR)[6]! = v := by rw [hgpr, c6]
  have e2 : (f .GPR)[2]! = Gr[2]! := by rw [hgpr, c2]
  have e4 : (f .GPR)[4]! = sp := by rw [hgpr, c4]
  have ek : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, ck i hi]
  have hdpb := d2
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  rw [hdpb] at hrip
  simp only [vsb_ge (show d < 2 ^ 31 by omega) hv1] at hrip
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, e0]
  have g7 : (f .GPR)[7]! = e.j := by rw [hgpr, e7]
  have g6 : (f .GPR)[6]! = v := by rw [hgpr, e6]
  have g4 : (f .GPR)[4]! = sp := by rw [hgpr, e4]
  have g2 : gpr32 f 2 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr, e2, h2]; simp
  have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, ek i hi]
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  by_cases hge : s.pb ≤ d
  · rw [if_pos hge] at hrip
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 s.pb)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if d < s.pb then d else s.pb))) (by rw [if_neg (by omega), ptsN_eq_bytes]) $$ Vpb
    have g0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hG4, g0]
    have g7 : (f .GPR)[7]! = e.j := by rw [hG4, g7]
    have g6 : (f .GPR)[6]! = v := by rw [hG4, g6]
    have g4 : (f .GPR)[4]! = sp := by rw [hG4, g4]
    have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hG4, gk i hi]
    vsb_gc_tail
  · rw [if_neg hge] at hrip
    xstep Hc with Vpb writes (bytesOf 4 (BitVec.ofNat 32 d))
    all_goals try (rw [g7])
    all_goals try (rw [e7])
    all_goals try (rw [g2])
    all_goals try pside
    all_goals try xgside4
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if d < s.pb then d else s.pb))) (by rw [if_pos (by omega), ptsN_eq_bytes]) $$ Vpb
    have g0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, g0]
    have g7 : (f .GPR)[7]! = e.j := by rw [hgpr, g7]
    have g6 : (f .GPR)[6]! = v := by rw [hgpr, g6]
    have g4 : (f .GPR)[4]! = sp := by rw [hgpr, g4]
    have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, gk i hi]
    vsb_gc_tail

end SafeJIT.X86.Sep
