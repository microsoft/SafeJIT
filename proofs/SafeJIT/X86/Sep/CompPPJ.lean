/-
`primary_postfix` (`0x402620`): an identifier's resolution after the advance — the global
fallback (`0x402e18`: intern a copy of the name with `global_index`).
-/
import SafeJIT.X86.Sep.CompPPI
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Memcpy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402e18`: no local of that name — `global_index(strndup(src + off, len))`, kind 2. -/
theorem ppj_glob {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402e18#64) (hP : PW G0 src off len (f .GPR)) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #HRt := (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_rt) $$ HC
  have hp0 := ppS_ge n
  have hp1 := ppS_le n
  have hl31 : len ≤ 2 ^ 30 := by omega
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (len + 1) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    simp (disch := decide) only [gpr32, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      hP.h13]
    rw [← ei_sx (n := len + 1) (by omega)]; congr 1
    apply BitVec.eq_of_toNat_eq; (try simp); try omega
  have c12 : (f .GPR)[12]! = 2#64 := by
    simp (disch := decide) only [hgpr, s2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hP1 : PW G0 src off len (f .GPR) := by
    rw [hgpr]; repeat (first | refine PW.set ?_ | exact hP)
  clear s1 s2 hgpr
  generalize hG1 : f .GPR = G1 at *
  -- `xmalloc(len + 1)`
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 16 (by unfold ppS at *; omega) (a := 0x402e25#64)
    (t := 0x406160#64) (by decide) hcfg hrip (by rw [hG1]; exact hP1.h4)) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := 0x402e25#64 + 5)
    (dq' := .own 1) (pm' := rwPerm) hcfg' hrip' rfl hpm
  rw [h4', hk' 7 (by decide), hG1, c7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 128) (by bv_omega) $$ Hsp
  iapply M $$ Ht HRt HΦ Hsp Hos HSt Herr HA Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hsp, Hos, HSt, Herr⟩ Hr
  clear M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 16)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  have hr2 : ppRet f f2 0x402e25#64 G0 := ⟨hcfg2, hrip2, by rw [h42]; bv_omega,
    fun j hj => by rw [hk2 j hj, hk' j (by rintro rfl; simp at hj), hG1]⟩
  have hP2 : PW G0 src off len (f2 .GPR) := PW.ret (f := f) (by rw [hG1]; exact hP1) hr2
  have d12 : (f2 .GPR)[12]! = 2#64 := by rw [hr2.2.2.2 12 (by decide), hG1, c12]
  have hxs : xmSize (BitVec.ofNat 64 (len + 1)) = len + 1 := by
    unfold xmSize
    have : len + 1 < 2 ^ 64 := by omega
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  have hcfg := hr2.1
  have hrip := hr2.2.1
  simp only [BitVec.reduceAdd] at hrip
  clear hk2 hk' h42 h4' hrip' hcfg' hrip2 hcfg2 hr2 hP1 c12 c7 hG1
  generalize hG2 : f2 .GPR = G2 at *
  generalize hbuf : G2[0]! = buf at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave HB := (show bytesAt buf rwPerm (List.replicate (len + 1) 0) ⊢
    bytesAt buf rwPerm (List.replicate len 0 ++ [0]) by rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  -- `memcpy(buf, src + off, len)`
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have c2 : (f2 .GPR)[2]!.toNat = ((bs.drop off).take len).length := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hP2.h15]; simp; omega
  have c6 : (f2 .GPR)[6]! = src + BitVec.ofNat 64 off := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hP2.h14
  have c7 : (f2 .GPR)[7]! = buf := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      hbuf]
  have hP3 : PW G0 src off len (f2 .GPR) := by
    rw [hgpr]; repeat (first | refine PW.set ?_ | exact hP2)
  have d12' : (f2 .GPR)[12]! = 2#64 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, d12]
  clear s1 s2 hgpr
  generalize hG3 : f2 .GPR = G3 at *
  ihave #HT := cstr_sub off len hb $$ Hsrc
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 0 (by unfold ppS at *; omega) (a := 0x402e33#64)
    (t := 0x40acc0#64) (by decide) hcfg hrip (by rw [hG3]; exact hP3.h4)) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := (bs.drop off).take len)
    (ds := List.replicate len 0) (ra := 0x402e33#64 + 5) (dq := .discard) (dq' := .own 1)
    (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg' hrip'
    (by rw [hk' 2 (by decide), hG3, c2]) (by simp; omega) rfl ⟨rfl, rfl⟩ rfl
  rw [h4', hk' 6 (by decide), hk' 7 (by decide), hG3, c6, c7] at M
  iapply M $$ Ht HT HB Hr
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ - HB Hr
  clear M
  ihave Lo := Lo $$ Hsp Hr
  have k7' : (f' .GPR)[7]! = buf := by rw [hk' 7 (by decide), hG3, c7]
  rw [k7']
  have k0 : (f3 .GPR)[0]! = buf := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k7']
  have hP4 : PW G0 src off len (f3 .GPR) := by
    constructor <;> rw [hg3] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [hk' 3 (by decide), hG3]; exact hP3.h3
    · bv_omega
    · rw [hk' 13 (by decide), hG3]; exact hP3.h13
    · rw [hk' 14 (by decide), hG3]; exact hP3.h14
    · rw [hk' 15 (by decide), hG3]; exact hP3.h15
  have e12 : (f3 .GPR)[12]! = 2#64 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk' 12 (by decide), hG3]; exact d12'
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hg3 hk' h4' hrip' hcfg' hcfg3 hrip3 c2 c6 c7 hP3 d12' d12 hP2 hG3
  generalize hG4 : f3 .GPR = G4 at *
  generalize hnm : List.take len (List.drop off bs) = nm at *
  have hnl : nm.length = len := by rw [← hnm]; simp; omega
  rw [List.length_replicate]
  ihave HB := (bytesQ_append nm [0] buf).2 $$ [HB HZ]
  · rw [hnl]; iframe
  have hc : len < (nm ++ [0]).length := by simp; omega
  xstep Hc with HB writes ((nm ++ [0]).set len 0)
  all_goals try simp only [k0, hP4.h15]
  all_goals try exact (huser len hc).canonical
  all_goals try exact hdat.readable hfit rfl hc
  all_goals try exact hdat.writable hfit rfl hc
  all_goals try exact writes_store1 hc _
  all_goals try exact hdat.store1 (by omega) hc _
  have hset : (nm ++ [0]).set len 0 = nm ++ [0] := by rw [← hnl]; simp
  rw [hset]
  imod bytesQ_persist _ _ _ $$ HB with #HB
  ihave %h0b := (show cstrQ src .discard rwPerm bs ⊢ ⌜0 ∉ bs⌝ by
    unfold cstrQ; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Hsrc
  have h0n : 0 ∉ nm := fun h => h0b (by
    rw [← hnm] at h; exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  ihave #Hgn : gName buf $$ [HB]
  · unfold gName; iexists rwPerm, nm; isplitr
    · ipureintro; rfl
    unfold cstrQ; isplitr
    · ipureintro; exact h0n
    iexact HB
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe Hos HSt Herr HA HW
  -- `global_index(buf)`
  xstep Hc
  have c7 : (f3 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k0]
  have hP5 : PW G0 src off len (f3 .GPR) := by pwinv hP4
  have c12 : (f3 .GPR)[12]! = 2#64 := by ppk e12
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  ihave #HRc := cCtx_rt $$ HC
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 202 (by unfold ppS at *; omega) (a := 0x402e40#64)
    (t := 0x405290#64) (by decide) hcfg hrip (by rw [hG5]; exact hP5.h4)) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := global_index_spec (E := E) (Φ := Φ) (ra := 0x402e40#64 + 5) (dq' := .own 1)
    (pm' := rwPerm) (pm := pm) hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
  rw [h4', hk' 7 (by decide), hG5, c7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1616) (by bv_omega) $$ Hsp
  iapply M $$ HRc HΦ Hgn Hsp HGl HW Hr
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨%i, %⟨hi0, hi⟩, Hsp, HGl, HW⟩ Hr
  clear M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 202)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  have hr4 : ppRet f3 f4 0x402e40#64 G0 := ⟨hcfg4, hrip4, by rw [h44]; bv_omega,
    fun j hj => by rw [hk4 j hj, hk' j (by rintro rfl; simp at hj), hG5]⟩
  have hP6 : PW G0 src off len (f4 .GPR) := PW.ret (f := f3) (by rw [hG5]; exact hP5) hr4
  have g12 : (f4 .GPR)[12]! = 2#64 := by rw [hr4.2.2.2 12 (by decide), hG5, c12]
  have hcfg := hcfg4
  have hrip := hrip4
  simp only [BitVec.reduceAdd] at hrip
  clear hk4 hk' h44 h4' hrip' hcfg' hrip4 hcfg4 hr4 hP5 hP4 c12 c7 e12 hG5
  generalize hG6 : f4 .GPR = G6 at *
  xstep Hc
  have b5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [gpr32, hG6, hi0]; apply BitVec.eq_of_toNat_eq; (try simp); try omega
  have hP7 : PW G0 src off len (f4 .GPR) := by pwinv hP6
  have b12 : (f4 .GPR)[12]! = 2#64 := by ppk g12
  clear hgpr
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc
  ihave #Hpn : □ lvPN 2#32 i $$ []
  · imodintro; unfold lvPN; ileft; ipureintro; decide
  iapply IH $$ %f4 %e0 %2#32 %i %⟨hcfg, hrip, ?_, ?_, ?_, ?_,
    by rw [show lvW 2#32 = 0 by decide]; exact ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩,
    ⟨by omega, Or.inr (Or.inr (Or.inl rfl)), fun h => absurd h (by decide), fun _ => hi⟩⟩
    Hpn HF Lo HW HGl HV HPs HN
  all_goals try (rw [hgpr])
  · exact hP7.h3
  · exact hP7.h4
  · exact b5
  · rw [b12]; rfl

end

end SafeJIT.X86.Sep
