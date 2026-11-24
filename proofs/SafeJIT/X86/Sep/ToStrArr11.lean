import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.ToStrArr10
import SafeJIT.X86.Sep.ToStrEnt2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array case entry (`0x406670`), the induction over the join depth, and
`to_string_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406670`: load `njoining`, then the join's setup (empty stack) or the cycle scan. -/
theorem tsa_entry {pm : Perm} {nj : Nat} (REC : nj < 1000 → tsSpecAt pm (nj + 1)) :
    tsArrK pm nj := by
  intro E Φ sp ra dq' pm' Gr f p hpr' hsl hal hcfg hrip h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha ⟨Hs, Hr, H12, H8, H1, HW, HJ, Fr⟩
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  unfold joinSt
  icases HJ with ⟨%hle, Hn, Hjs⟩
  rw [ptsN_eq_bytes 4 &njoining#64 (BitVec.ofNat 32 nj)]
  xstep Hc with Hn (v := BitVec.ofNat 32 nj)
  all_goals try first | (simpa using (huser 0 (by simp)).canonical) | (exact hdat.load4 hfit) | (have := hdat.load4 (by simpa [bytesOf] using hfit); simpa using this) | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 nj) = BitVec.ofNat 64 nj := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have t3 : gpr32 f 3 = BitVec.ofNat 32 nj := by simp [gpr32, hgpr]
  xstep Hc
  rw [t3, hse] at hgpr
  have t3b : gpr32 f 3 = BitVec.ofNat 32 nj := by simp [gpr32, hgpr]
  have c3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := t3b
  have c4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have c6 : (f .GPR)[6]! = BitVec.ofNat 64 nj := by tsrfact []
  have c15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [t3b] at hrip
  have eG : f .GPR = G1 := by assumption
  ihave Hn := ptsN_of_bytes $$ Hn
  have hmsb : (BitVec.ofNat 32 nj).msb = false := by simp [BitVec.msb_eq_decide]; omega
  by_cases h0 : nj = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    iapply (tsj_init hpr' hsl hal hcfg hrip (by rw [eG]; exact c4) (by rw [eG]; exact c3)
      (by rw [eG]; exact c6) (by rw [eG]; exact c15) (by omega) (tsa_loop hpr' hsl hal (REC (by omega)) 0))
      $$ HC HΦ Ha [Hs Hr H12 H8 H1 HW Hn Hjs Fr]
    simp only [tsB]; iframe; unfold joinSt; iframe; ipureintro; exact hle
  have hz : (BitVec.ofNat 32 nj == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [if_neg (by rw [hz, hmsb]; decide)] at hrip
  have t3c : gpr32 f 3 = BitVec.ofNat 32 nj := by simp only [gpr32, eG]; exact c3
  xstep Hc
  rw [t3c, hse] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (tsj_scan hpr' hsl hal hle (fun h => tsa_loop hpr' hsl hal (REC h) 0) nj 0 (by omega) (by omega)
      hcfg hrip (by tsrfact [c4]) (by tsrfact []) (by tsrfact [tsh_sh (show nj < 2 ^ 28 by omega), BitVec.add_comm])
      (by tsrfact [c3]) (by tsrfact []) (by tsrfact [c15]))
    $$ HC HΦ Ha [Hs Hr H12 H8 H1 HW Hn Hjs Fr]
  simp only [tsB]; iframe; unfold joinSt; iframe; ipureintro; exact hle

variable [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt] [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strtod_spec.Stmt]
  [SafeJIT.Holds strcpy_spec.Stmt]

/-- `to_string` at every join depth, by induction on `1000 - nj`. -/
theorem ts_at {pm : Perm} : ∀ n nj, 1000 - nj = n → tsSpecAt pm nj := by
  intro n
  induction n with
  | zero =>
    intro nj hn E Φ ra dq' pm' f hcfg hrip hpr' hal hsl
    exact ts_ent (tsa_entry fun h => absurd h (by omega)) hcfg hrip hpr' hal hsl
  | succ n IH =>
    intro nj hn E Φ ra dq' pm' f hcfg hrip hpr' hal hsl
    exact ts_ent (tsa_entry fun _ => IH (nj + 1) (by omega)) hcfg hrip hpr' hal hsl

spec_holds to_string_spec := by
  replace hrip : f .RIP = 0x406350#64 := hrip
  exact ts_at _ nj rfl hcfg hrip hpr' hal hsl

end heap

end SafeJIT.X86.Sep
