import SafeJITX86.Sep.ToStrNum10

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the shortest round-tripping `"%.*e"` precision. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_fmt_pe (p : Nat) (x : BitVec 64) (hp : p ≤ 16) :
    ∃ mr, FmtS [37, 46, 42, 101] [BitVec.ofNat 64 p, x] [] mr ∧ mr ≤ 30 := by
  have hw : ∀ p, p < 17 → (Dir.argW [BitVec.ofNat 64 p, x] 0).slt 0#32 = false ∧
      (Dir.argW [BitVec.ofNat 64 p, x] 0).toInt.toNat = p := by
    simp only [Dir.argW, List.getD_cons_zero]; decide
  obtain ⟨hs, ht⟩ := hw p (by omega)
  have hd := FmtS.dir [46, 42, 101] [BitVec.ofNat 64 p, x] [] [] 30 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, eMax]
    rw [hs]; simp only [Bool.false_eq_true, if_false]; omega

theorem tsn_vaF_pe {R : List (BitVec 64)} {a x : BitVec 64} (ha : R.getD 3 0 = a) (hx : R.getD 6 0 = x) :
    VaF R [] [37, 46, 42, 101] ⟨24, 48, 0⟩ [a, x] := by
  refine VaF.dir _ _ ⟨32, 64, 0⟩ _ ?_ ?_ (by decide) ?_
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simp only [List.getD_eq_getElem?_getD] at ha hx; exact ⟨ha, hx⟩
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

theorem tsn_eoba_pe (a x : BitVec 64) (hx : x >>> 52#6 &&& 2047#64 ≠ 2047#64) :
    EObA [37, 46, 42, 101] [a, x] := by
  refine EObA.here _ _ (by simp [parseDir, pw, pflags, pnum, pprec, plen]) ?_
  simpa [parseDir, pw, pflags, pnum, pprec, plen, Dir.valSlot, Dir.hasArg, Dir.isInt, Dir.nargs] using hx

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt]

/-- The precision loop at `0x406468` with precision `ebp = p` for the double `rbx = x`. -/
abbrev tsnPrec (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm) (nj : Nat)
    (Gr : Vector (BitVec 64) 16) (x : BitVec 64) (p : Nat) : Prop :=
  ∀ (f : Regs) (L B : List Byte), Cfg f → f .RIP = 0x406468#64 → (f .GPR)[4]! = sp - 216 →
    (f .GPR)[3]! = x → gpr32 f 5 = BitVec.ofNat 32 p → L.length = 96 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x406460`: the next precision, up to 17 digits. -/
theorem tn_460 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (x : BitVec 64) (p Ee len : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406460#64) (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = x)
    (h5 : gpr32 f 5 = BitVec.ofNat 32 p) (hp : p ≤ 16)
    (Hk : p + 1 ≤ 16 → tsnPrec E Φ sp ra dq' pm' pm nj Gr x (p + 1))
    (hE : Ee < len) (hlen : len ≤ 30)
    (hEe : L.getD (48 + Ee) 0 = 0x65#8) (hz : L.getD (48 + len) 0 = 0)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h5
  xstep Hc
  have a5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 (p + 1) := by
    tsg32n [hG, h5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a3 : (f .GPR)[3]! = x := by tsrfact [h3]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hGa, a5] at hrip
  by_cases h17 : p + 1 = 17
  · rw [if_pos (by rw [tsn_beq32 _ _ (by omega) (by omega)]; simp [h17])] at hrip
    iapply tn_4a1 (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) Ee len hpr' hsl hal hcfg hrip
      (by tsrfact [a4]) hE hlen hEe hz hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_beq32 _ _ (by omega) (by omega)]; simp [h17])] at hrip
  iapply Hk (by omega) f L B hcfg hrip (by tsrfact [a4]) (by tsrfact [a3]) (by tsg32n [hGa, a5]) hL hB
    $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
