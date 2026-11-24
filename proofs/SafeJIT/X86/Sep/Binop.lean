/-
`rt_binop` (at `0x407310`, `src/runtime.c`) in the separation logic: the prologue, the
bad-operator error and the jump table into the per-operator pieces (`Binop*.lean`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BinopAdd
import SafeJIT.X86.Sep.BinopCmp
import SafeJIT.X86.Sep.BinopMod
import SafeJIT.X86.Sep.BinopBit

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt] [SafeJIT.Holds to_string_spec.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
variable [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
variable [SafeJIT.Holds loose_eq_spec.Stmt] [SafeJIT.Holds strict_eq_spec.Stmt]
variable [SafeJIT.Holds memcmp_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]

theorem bo_open {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (boWx nj) ⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ∗ slots (sp - 96) 1 ∗ slots (sp - 88) 5 ∗
      slots (sp - 48) 1 ∗ slots (sp - 40) 1 ∗ slots (sp - 32) 1 ∗ slots (sp - 24) 1 ∗
      slots (sp - 16) 1 ∗ slots (sp - 8) 1 := by
  iintro A
  rw [show boWx nj = t32Wx nj + 1 + 5 + 1 + 1 + 1 + 1 + 1 + 1 by unfold boWx; omega]
  ihave ⟨A, H15⟩ := (slots_split (b := sp - 8) (t32Wx nj + 1 + 5 + 1 + 1 + 1 + 1 + 1) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, H14⟩ := (slots_split (b := sp - 16) (t32Wx nj + 1 + 5 + 1 + 1 + 1 + 1) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, H13⟩ := (slots_split (b := sp - 24) (t32Wx nj + 1 + 5 + 1 + 1 + 1) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, H12⟩ := (slots_split (b := sp - 32) (t32Wx nj + 1 + 5 + 1 + 1) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, H5⟩ := (slots_split (b := sp - 40) (t32Wx nj + 1 + 5 + 1) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, H3⟩ := (slots_split (b := sp - 48) (t32Wx nj + 1 + 5) 1 (by bv_omega)).1 $$ A
  ihave ⟨A, L⟩ := (slots_split (b := sp - 88) (t32Wx nj + 1) 5 (by bv_omega)).1 $$ A
  ihave ⟨A, B⟩ := (slots_split (b := sp - 96) (t32Wx nj) 1 (by bv_omega)).1 $$ A
  rw [show t32Wx nj + 1 + 5 + 1 + 1 + 1 + 1 + 1 + 1 = boWx nj by unfold boWx; omega]
  iframe

/-- `"internal error: bad binop %d"`. -/
def badBinFs : List Byte := sb "internal error: bad binop " ++ [37, 100]

theorem bo_badMsg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418461#64 .discard pm (badBinFs ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem bo_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (bo_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem bo_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 1 0 = a) :
    VaF R [] badBinFs ⟨8, 48, 0⟩ [a] := by
  unfold badBinFs
  refine bo_vaF_lits _ (by decide) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

theorem bo_fmt (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS badBinFs a [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨mr, hf, hmr⟩ := fmt_d a h
  exact ⟨_, FmtS.lits _ (by decide) hf, by simp [sb]; omega⟩

theorem bo_split_bad {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj - 196) ∗ slots (sp - 96 - 1568) 196 := by
  have e : t32Wx nj = t32Wx nj - 196 + 196 := by unfold t32Wx tnWx tsWx; omega
  conv => lhs; rw [e]
  exact slots_split _ 196 (by unfold boWx t32Wx tnWx tsWx; bv_omega)

theorem bo_case (t : BitVec 32)
    (h : ¬(BitVec.ofBool (t.usubOverflow 18#32) = 0#1 ∧ BitVec.ofBool (t - 18#32 == 0) = 0#1)) :
    t = 0#32 ∨ t = 1#32 ∨ t = 2#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 ∨ t = 6#32 ∨ t = 7#32 ∨
      t = 8#32 ∨ t = 9#32 ∨ t = 10#32 ∨ t = 11#32 ∨ t = 12#32 ∨ t = 13#32 ∨ t = 14#32 ∨
      t = 15#32 ∨ t = 16#32 ∨ t = 17#32 ∨ t = 18#32 := by
  have hle : t ≤ 18#32 := by revert h; bv_decide
  have hl : t.toNat < 19 := by rw [BitVec.le_def] at hle; simp at hle; omega
  have key : ∀ n : Fin 19, BitVec.ofNat 32 n.val = 0#32 ∨ BitVec.ofNat 32 n.val = 1#32 ∨ BitVec.ofNat 32 n.val = 2#32 ∨ BitVec.ofNat 32 n.val = 3#32 ∨ BitVec.ofNat 32 n.val = 4#32 ∨ BitVec.ofNat 32 n.val = 5#32 ∨ BitVec.ofNat 32 n.val = 6#32 ∨ BitVec.ofNat 32 n.val = 7#32 ∨ BitVec.ofNat 32 n.val = 8#32 ∨ BitVec.ofNat 32 n.val = 9#32 ∨ BitVec.ofNat 32 n.val = 10#32 ∨ BitVec.ofNat 32 n.val = 11#32 ∨ BitVec.ofNat 32 n.val = 12#32 ∨ BitVec.ofNat 32 n.val = 13#32 ∨ BitVec.ofNat 32 n.val = 14#32 ∨ BitVec.ofNat 32 n.val = 15#32 ∨ BitVec.ofNat 32 n.val = 16#32 ∨ BitVec.ofNat 32 n.val = 17#32 ∨ BitVec.ofNat 32 n.val = 18#32 := by decide
  have := key ⟨t.toNat, hl⟩
  simpa using this

theorem bo_hop {op : BitVec 64} {k : BitVec 32}
    (h : BitVec.setWidth 32 (op + 18446744073709551608#64) = k) (hk : k.toNat < 11) :
    ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26) := by
  rintro ⟨h1, h2⟩
  have a1 : 19#64 ≤ op := by rw [BitVec.le_def]; simpa using h1
  have a2 : op ≤ 26#64 := by rw [BitVec.le_def]; simpa using h2
  have a3 : k < 11#32 := by rw [BitVec.lt_def]; simpa using hk
  subst h; revert a1 a2 a3; bv_decide

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 16000000 in
/-- `0x407340`: the comparisons dispatch on whether `a` is an object. -/
theorem bo_cmp {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407340#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  xstep Hc
  have k0 : (f .GPR)[0]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q6
  ba_upd
  xstep Hc
  have k0' : (f .GPR)[0]! = a >>> (48#8 &&& 63#8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k0]
  ba_upd
  xstep Hc; ba_upd; xstep Hc; ba_upd
  split at hrip
  · rename_i hc
    have ha : a >>> 48 = 0xFFFC#64 := by
      simp only [Functions.RAX] at hc; rw [k0'] at hc; exact ba_tag a hc
    iapply (bo_cmpobj hpr' hsl hal hcfg hrip ha q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  iapply (bo_cmpnum hpr' hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K

set_option hygiene false in
/-- One jump-table entry: load the target from the table at `0x4193a0`. -/
macro "bo_jt " k:num addr:num tgt:num : tactic => `(tactic| (
  ihave #T := (rtCtx_ro.trans (roImg_bytes (by decide +kernel)) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 $addr) .discard pm (qword (BitVec.ofNat 64 $tgt))) $$ HC
  xstep Hc with T (v := (BitVec.ofNat 64 $tgt))
  all_goals bo_noniris (try (rw [show ((BitVec.setWidth 64 (BitVec.ofNat 32 $k)) <<< 3#2 + 4297632#64) = (BitVec.ofNat 64 $addr) by decide]))
  all_goals bo_noniris (try (rw [show ((BitVec.ofNat 64 $k) <<< 3#2 + 4297632#64) = (BitVec.ofNat 64 $addr) by decide]))
  all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals bo_noniris (try (exact hdat.load8 hfit))
  all_goals bo_noniris (try decide)
  have q4 : (f .GPR)[4]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have q3 : (f .GPR)[3]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q5 : (f .GPR)[5]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 16000000 in
spec_holds rt_binop_spec := by
  replace hrip : f .RIP = 0x407310#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Ha #Hb Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := rt_binop_code $$ Ht
  ihave ⟨A, B, L, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩ := bo_open $$ Hs
  ihave ⟨⟨%w, Hp15⟩, -⟩ := slots_succ.1 $$ Hp15
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with Hp15 writes (bytesOf 8 Gr[15]!)
  all_goals try rw [hsp]
  all_goals try mside
  ihave ⟨⟨%w, Hp14⟩, -⟩ := slots_succ.1 $$ Hp14
  rw [ptsN_eq_bytes 8 (sp - 16) w]
  xstep Hc with Hp14 writes (bytesOf 8 Gr[14]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  ihave ⟨⟨%w, Hp13⟩, -⟩ := slots_succ.1 $$ Hp13
  rw [ptsN_eq_bytes 8 (sp - 24) w]
  xstep Hc with Hp13 writes (bytesOf 8 Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  all_goals try mside
  ihave ⟨⟨%w, Hp12⟩, -⟩ := slots_succ.1 $$ Hp12
  rw [ptsN_eq_bytes 8 (sp - 32) w]
  xstep Hc with Hp12 writes (bytesOf 8 Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨⟨%w, Hp5⟩, -⟩ := slots_succ.1 $$ Hp5
  rw [ptsN_eq_bytes 8 (sp - 40) w]
  xstep Hc with Hp5 writes (bytesOf 8 Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  all_goals try mside
  xstep Hc; xstep Hc
  ihave ⟨⟨%w, Hp3⟩, -⟩ := slots_succ.1 $$ Hp3
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  xstep Hc with Hp3 writes (bytesOf 8 Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave Hp3 := ptsN_of_bytes $$ Hp3
  ihave Hp5 := ptsN_of_bytes $$ Hp5
  ihave Hp12 := ptsN_of_bytes $$ Hp12
  ihave Hp13 := ptsN_of_bytes $$ Hp13
  ihave Hp14 := ptsN_of_bytes $$ Hp14
  ihave Hp15 := ptsN_of_bytes $$ Hp15
  ihave Fr : boFr sp nj Gr $$ [A B L Hp3 Hp5 Hp12 Hp13 Hp14 Hp15]
  · unfold boFr boSv; iframe
  have h4 : (f .GPR)[4]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have h5 : (f .GPR)[5]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2 : gpr32 f 2 = BitVec.setWidth 32 (Gr[7]! + 18446744073709551608#64) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    bv_omega
  xstep Hc; xstep Hc
  split at hrip
  · clear hzf hsf hpf hcf hof
    unfold boFr
    icases Fr with ⟨A, B, -⟩
    ihave ⟨-, A⟩ := bo_split_bad.1 $$ A
    ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
    rw [ptsN_eq_bytes 8 (sp - 96) w0]
    xstep Hc; xstep Hc; xstep Hc
    have hs96 : (f .GPR)[4]! - 8 = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hsp]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40796c#64 := ⟨_, rfl⟩
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs96]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs96]
    have h7c : (f .GPR)[7]! = 0x418461#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    ihave #Hm := bo_badMsg $$ HC
    unfold rtWorld
    icases HW with ⟨%os, Hos, HSt, -, -, -, Hbn, Hd, -⟩
    ihave %hpm := rtCtx_pm $$ HC
    have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := badBinFs) (O := [])
      (ss := []) (args := [(f .GPR)[6]!]) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; unfold boWx t32Wx tnWx tsWx at hsl; bv_omega) hpm hpm
      (by decide) (by decide) (fun R hR => bo_vaF (hR.2.1 1 (le_refl _) (by decide)))
      (bo_fmt _ (by simp))
    rw [h4c, h7c] at M
    iapply M $$ HC A Hos HSt Hm [] [] Hbn Hd HΦ B
    · simp only [argsAt]; iempintro
    · simp only [strsAt]; iempintro
  rename_i hc
  rw [h2] at hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  ihave %hpm := rtCtx_pm $$ HC
  generalize ht : BitVec.setWidth 32 (Gr[7]! + 18446744073709551608#64) = t at *
  rcases bo_case t hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · bo_jt 0 4297632 4224792
    iapply (bo_add hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 1 4297640 4224704
    iapply (bo_divsub (Or.inr rfl) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 2 4297648 4224752
    iapply (bo_muladd (Or.inl rfl) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 3 4297656 4224000
    iapply (bo_divsub (Or.inl rfl) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 4 4297664 4224056
    iapply (bo_mod hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 5 4297672 4224136
    iapply (bo_bit (Or.inl rfl) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 6 4297680 4224208
    iapply (bo_bit (Or.inr (Or.inl rfl)) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 7 4297688 4224288
    iapply (bo_bit (Or.inr (Or.inr (Or.inl rfl))) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 8 4297696 4224448
    iapply (bo_bit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 9 4297704 4224368
    iapply (bo_bit (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 10 4297712 4224528
    iapply (bo_bit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hpr' (bo_hop ht (by decide)) hsl hal hcfg hrip q4 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 11 4297720 4223808
    iapply (bo_cmp hpr' hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 12 4297728 4223808
    iapply (bo_cmp hpr' hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 13 4297736 4223808
    iapply (bo_cmp hpr' hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 14 4297744 4223808
    iapply (bo_cmp hpr' hsl hal hcfg hrip q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 15 4297752 4223952
    iapply (bo_eq (Or.inl rfl) hpr' hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 16 4297760 4224640
    iapply (bo_eq (Or.inr (Or.inl rfl)) hpr' hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 17 4297768 4224672
    iapply (bo_eq (Or.inr (Or.inr (Or.inl rfl))) hpr' hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  · bo_jt 18 4297776 4224608
    iapply (bo_eq (Or.inr (Or.inr (Or.inr rfl))) hpr' hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K

end heap
end SafeJIT.X86.Sep
