import SafeJIT.X86.Sep.PropSetHit
import SafeJIT.X86.Sep.PropSetNew

set_option linter.unusedSectionVars false
/-! The slow path of `rt_set_prop` (`0x4081f2`, inline-cache miss): look the property up in the
shape, then in the shape's transitions, and add it if needed. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
variable [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x4081f2`: the inline cache missed (the cache in RSI and R13, the object in R12, its shape
in R15, the value in R14). -/
theorem sp_slow {E : CoPset} {Φ : Byte → IP} {S w ic p sh d : Addr} {n cap : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4081f2#64) (hsl : 1640 ≤ S.toNat)
    (h4 : (f .GPR)[4]! = S - 56) (h6 : (f .GPR)[6]! = ic) (h12 : (f .GPR)[12]! = p)
    (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w) (h15 : (f .GPR)[15]! = sh)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗
      □ propName n -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  ihave %hn4 := sp_propName_lt $$ Hpn
  unfold icCell
  icases HI with ⟨%sh0, %nx0, %sl0, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (ic + 16#64)]
  xstep Hc with Hi2 (v := BitVec.ofNat 32 n)
  all_goals pl_noniris (try (rw [h6]))
  all_goals pl_noniris (try (rside 4))
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have h0 : (f .GPR)[0]! = sh := by
    simp (disch := decide) only [hgpr, e1, hF, vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have h5 : (f .GPR)[5]! = BitVec.ofNat 64 n := by
    simp (disch := decide) only [hgpr, e1, hF, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      gpr32, sp_z32 n (by omega)]
  have hkk : ∀ i, i ≠ 0 → i ≠ 5 → (f .GPR)[i]! = F0[i]! := by
    intro i h0 h5
    simp (disch := omega) only [hgpr, e1, vector_set!_getElem!_ne]
  ihave HI := sp_ic_close $$ Hi0 Hi1 [Hi2] Hi3 Hok
  · rw [ptsN_eq_bytes]; iexact Hi2
  clear hgpr e1 hzf hsf hpf hcf hof hzmm
  iapply (sp_walk (E := E) (Φ := Φ) hn4 ns f sh (by omega) hcfg hrip h0 h5) $$ Hc Hsa
  iintro %f' %⟨hc', hk', hr'⟩
  have hk : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 5 → (f' .GPR)[i]! = F0[i]! := by
    intro i a b c; rw [hk' i a b, hkk i a c]
  have h5' : (f' .GPR)[5]! = BitVec.ofNat 64 n := by rw [hk' 5 (by decide) (by decide), h5]
  have g4 : (f' .GPR)[4]! = S - 56 := by rw [hk 4 (by decide) (by decide) (by decide), h4]
  have g12 : (f' .GPR)[12]! = p := by rw [hk 12 (by decide) (by decide) (by decide), h12]
  have g13 : (f' .GPR)[13]! = ic := by rw [hk 13 (by decide) (by decide) (by decide), h13]
  have g14 : (f' .GPR)[14]! = w := by rw [hk 14 (by decide) (by decide) (by decide), h14]
  have g15 : (f' .GPR)[15]! = sh := by rw [hk 15 (by decide) (by decide) (by decide), h15]
  clear hk' hkk hk h0 h5 hrip hcfg
  rcases hr' with ⟨hr', hn⟩ | ⟨hr', m, hm, h0⟩
  rotate_left
  · iapply (sp_found hc' hr' h0 g4 g12 g13 g14 g15 hm hc) $$ Hc Hx Hsa Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  ihave ⟨%k, %mk, Hk, #Hch, Hcl⟩ := sp_shapes_kids $$ Hsa HS
  clear hF
  generalize hF : f' .GPR = F1 at *
  rw [ptsN_eq_bytes 8 (sh + 16#64), bytesOf_qword]
  xstep Hc with Hk (v := k)
  all_goals pl_noniris (try (rw [g15]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals pl_noniris (try (simp [qword]))
  have e1 := hgpr
  rw [← bytesOf_qword k, ← ptsN_eq_bytes 8 (sh + 16#64)]
  ihave HS := Hcl $$ Hk
  xstep Hc
  xstep Hc
  have hkk : ∀ i, i ≠ 3 → (f' .GPR)[i]! = F1[i]! := by
    intro i h3
    simp (disch := omega) only [hgpr, vector_set!_getElem!_ne]
  have h3 : (f' .GPR)[3]! = k := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  clear hgpr e1
  split at hrip
  · rename_i hb
    have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hb (by decide)
    rw [← h3] at hk0
    rw [← h3]
    iapply (sp_kloop (E := E) (Φ := Φ) hn4 mk f' hcfg hrip hk0 (by rw [hkk 5 (by decide), h5'])) $$ Hc Hch
    isplit
    · iintro %f2 %⟨hc2, hr2, hk2⟩ #Ht
      iapply (sp_add hc2 hr2 hsl rfl (by rw [hk2 4 (by decide), hkk 4 (by decide), g4])
        (by rw [hk2 12 (by decide), hkk 12 (by decide), g12])
        (by rw [hk2 13 (by decide), hkk 13 (by decide), g13])
        (by rw [hk2 14 (by decide), hkk 14 (by decide), g14])
        (by rw [hk2 15 (by decide), hkk 15 (by decide), g15]) hc)
        $$ HC HΦ Hc Hx Hsa Ht Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
    · iintro %f2 %⟨hc2, hr2, hk2⟩
      iapply (sp_new hc2 hr2 hsl (by rw [hk2 4 (by decide), hkk 4 (by decide), g4])
        (by rw [hk2 5 (by decide), hkk 5 (by decide), h5'])
        (by rw [hk2 12 (by decide), hkk 12 (by decide), g12])
        (by rw [hk2 13 (by decide), hkk 13 (by decide), g13])
        (by rw [hk2 14 (by decide), hkk 14 (by decide), g14])
        (by rw [hk2 15 (by decide), hkk 15 (by decide), g15]) hn hc)
        $$ HC HΦ Hc Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  · xstep Hc
    iapply (sp_new hcfg hrip hsl (by rw [hgpr, hkk 4 (by decide), g4])
      (by rw [hgpr, hkk 5 (by decide), h5']) (by rw [hgpr, hkk 12 (by decide), g12])
      (by rw [hgpr, hkk 13 (by decide), g13]) (by rw [hgpr, hkk 14 (by decide), g14])
      (by rw [hgpr, hkk 15 (by decide), g15]) hn hc) $$ HC HΦ Hc Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HS Hs HW K

end heap

end SafeJIT.X86.Sep
