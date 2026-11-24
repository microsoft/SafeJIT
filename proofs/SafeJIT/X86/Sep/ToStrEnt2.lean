import SafeJIT.X86.Sep.ToStrEnt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s prologue: the pushes and the frame allocation, then the dispatch. -/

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
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt] [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strtod_spec.Stmt]
  [SafeJIT.Holds strcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `to_string` at join depth `nj`, given its array case at that depth. -/
theorem ts_ent {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (A : tsArrK pm nj) (hcfg : Cfg f) (hrip : f .RIP = 0x406350#64)
    (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * tsWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ cs, objAt (f' .GPR)[0]! (.str cs) ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hv Hsl HW HJ Hra K
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave Hsl := (show slots (sp - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ⊢
      slots (sp - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj - 226 + 226) by
    rw [Nat.sub_add_cancel (tsWx_ge nj)]) $$ Hsl
  ihave ⟨Hd, Hs⟩ := (slots_split (b := sp - 1808) (tsWx nj - 226) 226 (ts_deep_top hsl)).1 $$ Hsl
  ihave ⟨Hs, H1⟩ := (slots_split (a := sp - 1808) (b := sp - 224) 198 28 (by bv_omega)).1 $$ Hs
  ihave ⟨Hr, H1⟩ := (slots_split (a := sp - 224) (b := sp - 216) 1 27 (by bv_omega)).1 $$ H1
  ihave ⟨Hl, H1⟩ := (slots_split (a := sp - 216) (b := sp - 120) 12 15 (by bv_omega)).1 $$ H1
  ihave ⟨Hb, H1⟩ := (slots_split (a := sp - 120) (b := sp - 56) 8 7 (by bv_omega)).1 $$ H1
  ihave ⟨Hz, Hs6⟩ := (slots_split (a := sp - 56) (b := sp - 48) 1 6 (by bv_omega)).1 $$ H1
  ihave ⟨⟨%w0, S0⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w1, S1⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w2, S2⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w3, S3⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w4, S4⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ Hs6
  rw [show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 8), ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 24),
    ptsN_eq_bytes 8 (sp - 32), ptsN_eq_bytes 8 (sp - 40), ptsN_eq_bytes 8 (sp - 48)]
  xstep Hc with S5 writes (bytesOf 8 Gr[15]!)
  all_goals try rw [hsp]
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with S4 writes (bytesOf 8 Gr[14]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  all_goals try mside
  xstep Hc with S2 writes (bytesOf 8 Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  all_goals try mside
  xstep Hc with S1 writes (bytesOf 8 Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  all_goals try mside
  xstep Hc with S0 writes (bytesOf 8 Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  all_goals try mside
  xstep Hc
  rw [bytesOf_qword, bytesOf_qword, bytesOf_qword, bytesOf_qword, bytesOf_qword, bytesOf_qword]
  have h4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    bv_omega
  have h7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have h0 : (f .GPR)[0]! = Gr[7]! >>> 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rfl
  have h1 : (f .GPR)[1]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  iapply ts_disp A hpr' hsl hal hcfg hrip h4 h7 h0 h1 $$ HC HΦ Hv
  unfold tsB tsFr tsSaved tsQ
  iframe

end heap

end SafeJIT.X86.Sep
