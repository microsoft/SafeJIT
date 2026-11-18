import SafeJITX86.Jit.XJcIterOpBin

/-! # `xji_case` for the binary operators `ADD` … `SNE` (`0x40ce40`): the fusion test, choosing
between the unfused (`xjo14_bin_nf`) and fused (`xjo14_bin_fu`) tails. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `genBinop` keeps the pc map's length (from a step's prefix state). -/
theorem xjo14_binop_pml (pc op : Nat) (d : Int) (br : Option (Nat × Nat)) (i : JIn) (n : Nat) :
    (jexec (genBinop pc op d br) i (xjPreInsn pc i (xjTraj i n).2)).2.pcMap.length =
      (xjPreInsn pc i (xjTraj i n).2).pcMap.length := by
  obtain ⟨hf, hb, -, hg, -, -, -⟩ := xjPreInsn_facts pc i (xjTraj i n).2
  have h0 : XPre (xjSnap (xjPreInsn pc i (xjTraj i n).2) (pc + 1)) (xjPreInsn pc i (xjTraj i n).2) :=
    ⟨xj_pfx_snap _ _ (by unfold XFixOK; rw [hf, hb]; exact xjtraj_ok i n), by simp [xjSnap], by simp [hg],
      by simp [hg, XGuardW]⟩
  have := (xj_triple_jexec (xgenBinop_spec pc op d br _) i _ h0).1.2.2.1
  simpa [xjSnap] using this

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo14_jt : ∀ o, 8 ≤ o → o ≤ 32 → xjiTgt o = 0x40ce40#64
  | 0, h, _ => absurd h (by decide)
  | 1, h, _ => absurd h (by decide)
  | 2, h, _ => absurd h (by decide)
  | 3, h, _ => absurd h (by decide)
  | 4, h, _ => absurd h (by decide)
  | 5, h, _ => absurd h (by decide)
  | 6, h, _ => absurd h (by decide)
  | 7, h, _ => absurd h (by decide)
  | 8, _, _ => rfl
  | 9, _, _ => rfl
  | 10, _, _ => rfl
  | 11, _, _ => rfl
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => rfl
  | 15, _, _ => rfl
  | 16, _, _ => rfl
  | 17, _, _ => rfl
  | 18, _, _ => rfl
  | 19, _, _ => rfl
  | 20, _, _ => rfl
  | 21, _, _ => rfl
  | 22, _, _ => rfl
  | 23, _, _ => rfl
  | 24, _, _ => rfl
  | 25, _, _ => rfl
  | 26, _, _ => rfl
  | 27, _, _ => rfl
  | 28, _, _ => rfl
  | 29, _, _ => rfl
  | 30, _, _ => rfl
  | 31, _, _ => rfl
  | 32, _, _ => rfl
  | _ + 33, _, h => absurd h (by omega)

theorem xjo14_jle (x y : BitVec 32) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    (BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
      x.toNat ≤ y.toNat := by
  rw [show x.toNat ≤ y.toNat ↔ x ≤ y by simp [BitVec.le_def]]
  have hx' : x < 0x80000000#32 := by simp [BitVec.lt_def]; omega
  have hy' : y < 0x80000000#32 := by simp [BitVec.lt_def]; omega
  revert hx' hy'
  bv_decide

theorem xjo14_sw (n : Nat) (_h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem xjo14_ga (op : Nat) (h : 8 ≤ op ∧ op ≤ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 op + 18446744073709551608#64))) = BitVec.ofNat 32 (op - 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, op = k + 8 := ⟨op - 8, by omega⟩
  rw [show k + 8 - 8 = k by omega]
  bv_omega

theorem xjo14_ja (x c : BitVec 32) : (BitVec.ofBool (x.usubOverflow c) = 0#1 ∧
    BitVec.ofBool (x - c == 0) = 0#1) ↔ c.toNat < x.toNat := by
  rw [show c.toNat < x.toNat ↔ c < x by simp [BitVec.lt_def]]
  bv_decide

theorem xjo14_ja18 (op : Nat) (h : 8 ≤ op ∧ op ≤ 26) :
    ¬ (BitVec.ofBool ((BitVec.ofNat 32 (op - 8)).usubOverflow 18#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 (op - 8) - 18#32 == 0) = 0#1) := by
  rw [xjo14_ja]
  simp only [BitVec.toNat_ofNat]
  omega

theorem xjo14_jlen (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  rw [xjo14_jle _ _ (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega
theorem xjo14_gb (op : Nat) (_h : op < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 op + 18446744073709551597#64))) = BitVec.ofNat 32 op - 19#32 := by
  bv_omega
theorem xjo14_jcmp (op : Nat) (h : 8 ≤ op ∧ op ≤ 26) :
    (BitVec.ofBool ((BitVec.ofNat 32 op - 19#32).usubOverflow 7#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 op - 19#32 - 7#32 == 0) = 0#1) ↔ Jit.isCompare op = false := by
  rw [xjo14_ja]
  simp only [Jit.isCompare, Jit.Op.LT, Sep.Op.SNE, decide_eq_false_iff_not]
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega
theorem xjo14_g34 (n : Nat) (_h : n < 256) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 n + 18446744073709551582#64))) = BitVec.ofNat 32 n - 34#32 := by
  bv_omega
theorem xjo14_j34 (n : Nat) (h : n < 256) :
    (BitVec.ofBool ((BitVec.ofNat 32 n - 34#32).usubOverflow 1#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - 34#32 - 1#32 == 0) = 0#1) ↔ ¬ (n = 34 ∨ n = 35) := by
  rw [xjo14_ja]
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega
theorem xjo14_gc8 (b : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 b + 18446744073709551582#64))) = BitVec.ofNat 32 b.toNat - 34#32 := by
  rw [show BitVec.ofNat 32 b.toNat = BitVec.setWidth 32 b from by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    all_goals (have := b.isLt; omega)]
  bv_decide

theorem xjo14_fn_tg {p : Addr} {fi : FnInfo} [HeapGS] : fnRo p fi ⊢ ⌜fi.tgts.length = fi.fc.len⌝ ∗
    ptsN (p + 72#64) .discard rwPerm 8 fi.tgtP ∗ bytesQ fi.tgtP .discard rwPerm fi.tgts := by
  unfold fnRo
  iintro ⟨%hwf, -, -, -, -, -, -, -, -, Htp, -, -, -, -, Htg, -⟩
  iframe
  ipureintro; exact hwf.2.2.2.1

theorem xjo14_sw8 (b : BitVec 8) : BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  all_goals (have := b.isLt; omega)

theorem xjo14_fn_len {p : Addr} {fi : FnInfo} [HeapGS] :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hl, -⟩
  iexact Hl

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_binop_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`ADD` … `SNE`** (`0x40ce40`): `gen_binop`, fused with a following `JMP_IF_FALSE/TRUE` for the
comparisons if that is no jump target. -/
theorem xjo14_bin {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op) (hb : 8 ≤ op ∧ op ≤ 26)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc op d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hfl := Jit.xjo5_fix_len pc (xjcIn fi fb) n
  have hbl := Jit.xjo5_len_le pc op d (xjcIn fi fb) n
  have hpl := Jit.xjo5_pcMap_len pc (xjcIn fi fb) n
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)).1
  have hpmlF := Jit.xjo14_binop_pml pc op d
    (some ((xjcIn fi fb).fc.byte (pc + 1), (xjcIn fi fb).fc.u16 (pc + 1 + 1))) (xjcIn fi fb) n
  have hbo := Nat.lt_of_le_of_lt hbl hbuf
  clear hbl
  rw [Jit.xjo14_genInsn_bin pc op d _ _ hb hfk] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).tgts = fi.tgts from rfl] at *
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by omega)
  replace hrip : g .RIP = 0x40ce40#64 := by
    rw [hrip, xjo14_jt op (by omega) (by omega)]
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
  rw [hs1] at h12
  have hopB : Jit.isBinop op = true := by simp [Jit.isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, -, htgl, -, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -, -, -, -, -, -, hnx⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hsz hpop hdm hnx
  simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE] at hpop
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hpop
  simp only at hpop
  rw [hs1] at hsz hnx
  ihave #Hc := (rtCtx_text.trans xjo14_bin_code) $$ HR
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have ga : gpr32 f 0 = BitVec.ofNat 32 (op - 8) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h10]
    exact xjo14_ga op (by omega)
  xstep Hc
  xstep Hc
  have hr : f .RIP = 0x40ce4d#64 := by
    rw [hrip, ga, if_neg]; exact xjo14_ja18 op hb
  have hlen := hwf.2.1
  have g12 : gpr32 f 12 = BitVec.ofNat 32 (pc + 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
    exact xjo14_sw _ (by omega)
  ihave #Hln := xjo14_fn_len $$ Hfn
  rw [ptsN_eq_bytes 4 (p + 40#64)]
  xstep Hc with Hln (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  all_goals try pside
  xstep Hc
  have hk0 : ∀ k, k ≠ 0 → (f .GPR)[k]! = G0[k]! := by
    intro k hk; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hk)]
  by_cases hle : fi.fc.len ≤ pc + 1
  · have hr : f .RIP = 0x40ce7c#64 := by
      rw [hrip, g12, if_pos ((xjo14_jlen _ _ (by omega) (by omega)).2 hle)]
    rw [if_neg (by omega)]
    have N := xjo14_bin_nf (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (fi := fi) (pc := pc) (op := op) (d := d) (s := s) hS hsl hcfg hr
      (by rw [hk0 4 (by decide), h4]) (by rw [hk0 14 (by decide), h14]) (by rw [hk0 13 (by decide), h13])
      (by rw [hk0 3 (by decide), h3]) (by rw [hk0 12 (by decide), h12, hs1])
      (by rw [hk0 5 (by decide), h5]) (by rw [hk0 10 (by decide), h10]) hopB hn (by omega) (by omega)
      hpop (by rw [htl]; exact hdm) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
      (by omega) (by omega)
    unfold xjoGoal at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have hr : f .RIP = 0x40ce53#64 := by
    rw [hrip, g12, if_neg (fun h => hle ((xjo14_jlen _ _ (by omega) (by omega)).1 h))]
  xstep Hc
  have gb : gpr32 f 0 = BitVec.ofNat 32 op - 19#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h10]
    exact xjo14_gb op (by omega)
  xstep Hc
  xstep Hc
  have hk1 : ∀ k, k ≠ 0 → (f .GPR)[k]! = G0[k]! := by
    intro k hk; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  by_cases hc : Jit.isCompare op = false
  · have hr : f .RIP = 0x40ce7c#64 := by
      rw [hrip, gb, if_pos ((xjo14_jcmp op hb).2 hc)]
    rw [if_neg (by simp [hc])]
    have N := xjo14_bin_nf (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (fi := fi) (pc := pc) (op := op) (d := d) (s := s) hS hsl hcfg hr
      (by rw [hk1 4 (by decide), h4]) (by rw [hk1 14 (by decide), h14]) (by rw [hk1 13 (by decide), h13])
      (by rw [hk1 3 (by decide), h3]) (by rw [hk1 12 (by decide), h12, hs1])
      (by rw [hk1 5 (by decide), h5]) (by rw [hk1 10 (by decide), h10]) hopB hn (by omega) (by omega)
      hpop (by rw [htl]; exact hdm) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
      (by omega) (by omega)
    unfold xjoGoal at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have hr : f .RIP = 0x40ce5c#64 := by
    rw [hrip, gb, if_neg (fun h => hc ((xjo14_jcmp op hb).1 h))]
  replace hc : Jit.isCompare op = true := by simpa using hc
  have g12b : gpr32 f 12 = BitVec.ofNat 32 (pc + 1) := by
    simp only [gpr32]; rw [hk1 12 (by decide), h12]
    exact xjo14_sw _ (by omega)
  xstep Hc
  rw [g12b, cs_sext_ofNat (by omega)] at hgpr
  ihave #Hb1 := xjo5_code_c (i := pc + 1) (by omega) $$ Hfn
  ihave #Hb1 := cell_ptsN1 $$ Hb1
  rw [ptsN_eq_bytes 1 (fi.codeP + _)]
  xstep Hc with Hb1 (v := fi.fc.code.getD (pc + 1) 0)
  all_goals try rw [h6]
  all_goals try pside
  have g8 : gpr32 f 8 = BitVec.ofNat 32 (fi.fc.byte (pc + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [FnCode.byte]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := (fi.fc.code.getD (pc + 1) 0).isLt; omega
  xstep Hc
  have gc : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.byte (pc + 1)) - 34#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact xjo14_gc8 _
  xstep Hc
  xstep Hc
  have hb8 : fi.fc.byte (pc + 1) < 256 := by
    simp only [FnCode.byte]; exact (fi.fc.code.getD (pc + 1) 0).isLt
  have hk2 : ∀ k, k ≠ 0 → k ≠ 8 → k ≠ 15 → (f .GPR)[k]! = G0[k]! := by
    intro k _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  by_cases hj : ¬ (fi.fc.byte (pc + 1) = 34 ∨ fi.fc.byte (pc + 1) = 35)
  · have hr : f .RIP = 0x40ce7c#64 := by
      rw [hrip, gc, if_pos ((xjo14_j34 _ hb8).2 hj)]
    rw [if_neg (fun h => hj h.2.2.1)]
    have N := xjo14_bin_nf (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (fi := fi) (pc := pc) (op := op) (d := d) (s := s) hS hsl hcfg hr
      (by rw [hk2 4 (by decide) (by decide) (by decide), h4])
      (by rw [hk2 14 (by decide) (by decide) (by decide), h14])
      (by rw [hk2 13 (by decide) (by decide) (by decide), h13])
      (by rw [hk2 3 (by decide) (by decide) (by decide), h3])
      (by rw [hk2 12 (by decide) (by decide) (by decide), h12, hs1])
      (by rw [hk2 5 (by decide) (by decide) (by decide), h5])
      (by rw [hk2 10 (by decide) (by decide) (by decide), h10]) hopB hn (by omega) (by omega)
      hpop (by rw [htl]; exact hdm) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
      (by omega) (by omega)
    unfold xjoGoal at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have hr : f .RIP = 0x40ce6d#64 := by
    rw [hrip, gc, if_neg (fun h => hj ((xjo14_j34 _ hb8).1 h))]
  replace hj := Decidable.of_not_not hj
  ihave ⟨%htl2, #Htp, #Htg⟩ := xjo14_fn_tg $$ Hfn
  ihave ⟨#Ht1, -⟩ := bytesQ_read _ (pc + 1) _ (by omega) $$ Htg
  ihave #Ht1 := cell_ptsN1 $$ Ht1
  rw [ptsN_eq_bytes 1 (fi.tgtP + _), ptsN_eq_bytes 8 (p + 72#64) fi.tgtP]
  xstep Hc with Htp (v := fi.tgtP)
  all_goals try rw [h14]
  all_goals try pside
  xstep Hc with Ht1 (v := fi.tgts.getD (pc + 1) 0)
  all_goals try pside
  xstep Hc
  have hk3 : ∀ k, k ≠ 0 → k ≠ 8 → k ≠ 15 → (f .GPR)[k]! = G0[k]! := by
    intro k _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  by_cases ht0 : fi.tgts.getD (pc + 1) 0 = 0
  · have hr : f .RIP = 0x40d75a#64 := by rw [hrip, ht0]; rfl
    rw [if_pos ⟨hc, by omega, hj, ht0⟩]
    have hdn := hnx (by omega)
    have hi2 := hwf.2.2.2.2.2 (pc + 1) hdn
    obtain ⟨-, hsz2, -, -, -, -, -, -, -, hjt, -, -⟩ := hi2
    have hos3 : opSize (fi.fc.byte (pc + 1)) = 3 := by rcases hj with h | h <;> rw [h] <;> rfl
    rw [hos3] at hsz2
    have hu := hjt (by simp only [Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]; omega)
    have hul : fi.fc.u16 (pc + 1 + 1) < fi.fc.len := by
      unfold FnCode.depthAt at hu; split at hu <;> omega
    have N := xjo14_bin_fu (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (fi := fi) (pc := pc) (op := op) (d := d) (s := s) (nop := fi.fc.byte (pc + 1))
      hS hsl hcfg hr
      (by rw [hk3 4 (by decide) (by decide) (by decide), h4])
      (by rw [hk3 14 (by decide) (by decide) (by decide), h14])
      (by rw [hk3 13 (by decide) (by decide) (by decide), h13])
      (by rw [hk3 3 (by decide) (by decide) (by decide), h3])
      (by rw [hk3 12 (by decide) (by decide) (by decide), h12])
      (by rw [hk3 5 (by decide) (by decide) (by decide), h5])
      (by rw [hk3 10 (by decide) (by decide) (by decide), h10])
      (by rw [hk3 6 (by decide) (by decide) (by decide), h6])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          rw [xjo14_sw8]; rfl)
      hopB hc hs1 hj (by omega) (by omega) (by omega)
      hpop (by rw [htl]; exact hdm) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
      (by omega) (by omega) hpmlF (by omega) (by omega)
    unfold xjoGoal at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have hr : f .RIP = 0x40ce7c#64 := by
    have : (fi.tgts.getD (pc + 1) 0 == 0) = false := by simpa using ht0
    rw [hrip, this]; rfl
  rw [if_neg (fun h => ht0 h.2.2.2)]
  have N := xjo14_bin_nf (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
    (S := S) (p := p) (fi := fi) (pc := pc) (op := op) (d := d) (s := s) hS hsl hcfg hr
    (by rw [hk3 4 (by decide) (by decide) (by decide), h4])
    (by rw [hk3 14 (by decide) (by decide) (by decide), h14])
    (by rw [hk3 13 (by decide) (by decide) (by decide), h13])
    (by rw [hk3 3 (by decide) (by decide) (by decide), h3])
    (by rw [hk3 12 (by decide) (by decide) (by decide), h12, hs1])
    (by rw [hk3 5 (by decide) (by decide) (by decide), h5])
    (by rw [hk3 10 (by decide) (by decide) (by decide), h10]) hopB hn (by omega) (by omega)
    hpop (by rw [htl]; exact hdm) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
    (by omega) (by omega)
  unfold xjoGoal at N
  iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
