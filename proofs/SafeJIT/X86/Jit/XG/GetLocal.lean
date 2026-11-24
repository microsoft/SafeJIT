import SafeJIT.X86.Jit.XG.VslBase
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_get_local` (`src/x86_64/jit.c`): proof of `gen_get_local_spec`, a leaf (no stack, no
code): slot `d` becomes pending `P_LOCAL l`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_get_local`, `0x40ba80`–`0x40baca`. -/
def vslGlCode : List Byte :=
  [0x48, 0x8b, 0x8f, 0x80, 0x01, 0x00, 0x00, 0x48, 0x63, 0xc2, 0xc6, 0x04, 0x01, 0x02, 0x4c, 0x8b,
   0x87, 0x88, 0x01, 0x00, 0x00, 0x48, 0x63, 0xce, 0x49, 0x89, 0x0c, 0xc0, 0x3b, 0x97, 0x7c, 0x01,
   0x00, 0x00, 0x7d, 0x06, 0x89, 0x97, 0x7c, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x97, 0x50, 0x01, 0x00,
   0x00, 0x0f, 0xb6, 0x0c, 0x0a, 0x48, 0x8b, 0x97, 0x40, 0x01, 0x00, 0x00, 0x88, 0x0c, 0x02, 0x48,
   0x8b, 0x97, 0x48, 0x01, 0x00, 0x00, 0x89, 0x34, 0x82, 0xc3]

theorem vsl_gl_jexec (l d : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genGetLocal l d) i s = ((), { s with
      pkind := s.pkind.set d Jit.P_LOCAL, parg := s.parg.set d (BitVec.ofNat 64 l),
      pb := if d < s.pb then d else s.pb,
      stype := s.stype.set d (s.ltype.getD l 0), ssrc := s.ssrc.set d l }) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  simp only [Jit.genGetLocal, Jit.setPending, Jit.jexec_bind, hm, Int.toNat_natCast, Int.ofNat_lt]

variable [G : EngineGS]

theorem vslGlCode_code : textCode ⊢ codeAt 0x40ba80#64 vslGlCode := textCode_code (by decide +kernel)

set_option hygiene false in
/-- The common tail of `gen_get_local` (from `0x40baaa`): close the virtual stack, then
`stype[d] = ltype[l]; ssrc[d] = l; ret`. -/
local macro "vsl_gl_tail" : tactic => `(tactic| (
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave Ppa := ptsN_of_bytes $$ Ppa
    have hMk : mblock pk s.pkind.length ((s.pkind.map (BitVec.ofNat 8)).set d 2#8) =
        mblock pk (s.pkind.set d Jit.P_LOCAL).length ((s.pkind.set d Jit.P_LOCAL).map (BitVec.ofNat 8)) := by
      simp [List.map_set, Jit.P_LOCAL]
    ihave Mk := xg_cv hMk $$ Mk
    have hMa : mblock pa (8 * s.parg.length) (wordsBytes (s.parg.set d (BitVec.ofNat 64 l))) =
        mblock pa (8 * (s.parg.set d (BitVec.ofNat 64 l)).length) (wordsBytes (s.parg.set d (BitVec.ofNat 64 l))) := by
      simp
    ihave Ma := xg_cv hMa $$ Ma
    have hvi2 := vsl_sp_inv (k := d) (kind := Jit.P_LOCAL) (a := BitVec.ofNat 64 l) hvi (by decide)
      (fun _ => by rw [hfc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlo) (by omega)
    ihave HW := KV $$ %s.virt %(if d < s.pb then d else s.pb) %(s.pkind.set d Jit.P_LOCAL)
      %(s.parg.set d (BitVec.ofNat 64 l)) %s.spb %s.spk %s.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi2
      iframe
    ihave ⟨%htl2, HT, KT⟩ := xgW_types $$ HW
    unfold xjTypes
    ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
    dsimp only at hinv htl2 ⊢
    have hinv0 := hinv
    obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv0
    have hll : l < s.ltype.length := by rw [htl.2.2.1, hfc]; omega
    have hds : d < s.stype.length := by rw [htl.1, hfc]; omega
    have hdq : d < s.ssrc.length := by rw [htl.2.1, hfc]; omega
    -- mov 0x150(%rdi),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
    xstep Hc with Ppl (v := pl)
    all_goals try (rw [g7])
    all_goals try pside
    have i2 : (f .GPR)[2]! = pl := by xreg
    have i1 : (f .GPR)[1]! = BitVec.ofNat 64 l := by xreg; exact g1
    -- movzbl (%rdx,%rcx,1),%ecx
    ihave ⟨Pt, Ml⟩ := xg_mset8 (k := l) (by simp; omega) $$ Ml
    rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l) _]
    xstep Hc with Pt (v := (s.ltype.map (BitVec.ofNat 8))[l]'(by simp; omega))
    all_goals try (rw [i2, i1])
    all_goals try (rw [g1])
    all_goals try pside
    ihave Pt := ptsN_of_bytes $$ Pt
    ihave Ml := Ml $$ Pt
    rw [List.set_getElem_self]
    have hlv : (s.ltype.map (BitVec.ofNat 8))[l]'(by simp; omega) = BitVec.ofNat 8 (s.ltype.getD l 0) := by
      simp [List.getD_eq_getElem?_getD, hll]
    rw [hlv] at hgpr
    have j1 : (f .GPR)[1]! = BitVec.setWidth 64 (BitVec.ofNat 8 (s.ltype.getD l 0)) := by xreg
    have j0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact g0
    have j7 : (f .GPR)[7]! = e.j := by xreg; exact g7
    have j6 : (f .GPR)[6]! = Gr[6]! := by xreg; exact g6
    have j4 : (f .GPR)[4]! = sp := by xreg; exact g4
    have jk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
      have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2), gk i hi]
    clear hgpr
    generalize hG5 : f .GPR = G5 at *
    -- mov 0x140(%rdi),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
    xstep Hc with Pps (v := ps)
    all_goals try (rw [j7])
    all_goals try pside
    have k2 : (f .GPR)[2]! = ps := by xreg
    have k0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact j0
    -- mov %cl,(%rdx,%rax,1)
    ihave ⟨Pk, Ms⟩ := xg_mset8 (k := d) (by simp; omega) $$ Ms
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 d) _]
    have hcl : BitVec.setWidth 8 G5[1]! = BitVec.ofNat 8 (s.ltype.getD l 0) := by
      rw [j1, BitVec.setWidth_setWidth_of_le _ (by omega)]; simp
    xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s.ltype.getD l 0) : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [k2, k0])
    all_goals try (rw [j0])
    all_goals try (rw [hcl])
    all_goals try pside
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Ms := Ms $$ Pk
    -- mov 0x148(%rdi),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
    xstep Hc with Ppq (v := pq)
    all_goals try (rw [j7])
    all_goals try pside
    have m2 : (f .GPR)[2]! = pq := by xreg
    have m0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact j0
    have m6 : gpr32 f 6 = BitVec.ofInt 32 (l : Int) := by
      simp only [gpr32]; xreg; rw [j6, h6]; simp
    have m4 : (f .GPR)[4]! = sp := by xreg; exact j4
    have mk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2), jk i hi]
    clear hgpr
    generalize hG6 : f .GPR = G6 at *
    -- mov %esi,(%rdx,%rax,4)
    ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s.ssrc.map (BitVec.ofInt 32)) (k := d) (by simp; omega) $$ Mq
    rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * d)) _]
    have hadr4 : pq + BitVec.ofNat 64 d <<< 2#2 = pq + BitVec.ofNat 64 (4 * d) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
    xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (l : Int)))
    all_goals try (rw [m2, m0, hadr4])
    all_goals try (rw [m6])
    all_goals try xgside4
    ihave Pq := ptsN_of_bytes $$ Pq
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
    ihave Ppl := ptsN_of_bytes $$ Ppl
    have hMs : mblock ps s.stype.length ((s.stype.map (BitVec.ofNat 8)).set d (BitVec.ofNat 8 (s.ltype.getD l 0))) =
        mblock ps (s.stype.set d (s.ltype.getD l 0)).length
          ((s.stype.set d (s.ltype.getD l 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
    ihave Ms := xg_cv hMs $$ Ms
    have hMq : mblock pq (4 * s.ssrc.length) (xjI32 ((s.ssrc.map (BitVec.ofInt 32)).set d (BitVec.ofInt 32 (l : Int)))) =
        mblock pq (4 * (s.ssrc.set d (l : Int)).length) (xjI32 ((s.ssrc.set d (l : Int)).map (BitVec.ofInt 32))) := by
      simp [List.map_set]
    ihave Mq := xg_cv hMq $$ Mq
    have hinv' : xjTyInv (s.stype.set d (s.ltype.getD l 0)) (s.ssrc.set d (l : Int)) s.ltype := by
      refine ⟨by simp [hsl], by simp [hstl], hl1, hlt, ?_, hlt', ?_⟩
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hst x hx
        · exact hlt' _ (by simp [List.getD_eq_getElem?_getD, hll])
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hss x hx
        · omega
    ihave HW := KT $$ %(s.stype.set d (s.ltype.getD l 0)) %(s.ssrc.set d (l : Int)) %s.ltype [] [Pps Ppq Ppl Ms Mq Ml]
    · ipureintro; simp
    · iexists ps, pq, pl
      isplitr
      · ipureintro; exact hinv'
      iframe
    iapply Hk $$ %f %hret [HW] Hr
    isplitr
    · ipureintro; trivial
    iapply xgW_congr rfl rfl
    iexact HW
))

set_option maxHeartbeats 16000000 in
spec_holds gen_get_local_spec := by
  obtain ⟨d, rfl⟩ : ∃ d' : Nat, d = d' := ⟨d.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [vsl_gl_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ba80#64 := hc.rip
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  have hfc := e.hfc
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp]
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vslGlCode_code) $$ HP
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
  have a6 : (f .GPR)[6]! = Gr[6]! := by xreg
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
  -- movb $2,(%rcx,%rax,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := d) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 d) _]
  xstep Hc with Pk writes (bytesOf 1 (2#8 : BitVec (8 * 1)))
  all_goals try (rw [a1, a0])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  have b0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, a0]
  have b7 : (f .GPR)[7]! = e.j := by rw [hgpr, a7]
  have b6 : (f .GPR)[6]! = Gr[6]! := by rw [hgpr, a6]
  have b2 : (f .GPR)[2]! = Gr[2]! := by rw [hgpr, a2]
  have b4 : (f .GPR)[4]! = sp := by rw [hgpr, a4]
  have bk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, ak i hi]
  clear hgpr
  generalize hG1' : f .GPR = G1' at *
  -- mov 0x188(%rdi),%r8
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Ppa (v := pa)
  all_goals try (rw [b7])
  all_goals try pside
  -- movslq %esi,%rcx
  have e6 : gpr32 f 6 = BitVec.ofNat 32 l := by
    simp only [gpr32]; xreg; rw [b6, h6]
  xstep Hc
  have hl32 : BitVec.signExtend 64 (BitVec.ofNat 32 l) = BitVec.ofNat 64 l := cs_sext_ofNat (by omega)
  rw [e6, hl32] at hgpr
  have c0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact b0
  have c1 : (f .GPR)[1]! = BitVec.ofNat 64 l := by xreg
  have c8 : (f .GPR)[8]! = pa := by xreg
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact b7
  have c6 : (f .GPR)[6]! = Gr[6]! := by xreg; exact b6
  have c2 : (f .GPR)[2]! = Gr[2]! := by xreg; exact b2
  have c4 : (f .GPR)[4]! = sp := by xreg; exact b4
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
    have h8 : i ≠ 8 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8), bk i hi]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov %rcx,(%r8,%rax,8)
  ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s.parg) (k := d) hda $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * d)) _]
  have hadr : pa + BitVec.ofNat 64 d <<< 3#2 = pa + BitVec.ofNat 64 (8 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  xstep Hc with Pa writes (bytesOf 8 (BitVec.ofNat 64 l))
  all_goals try (rw [c8, c0, hadr])
  all_goals try (rw [c1])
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
  have e1 : (f .GPR)[1]! = BitVec.ofNat 64 l := by rw [hgpr, c1]
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, c0]
  have e7 : (f .GPR)[7]! = e.j := by rw [hgpr, c7]
  have e6 : (f .GPR)[6]! = Gr[6]! := by rw [hgpr, c6]
  have e2 : (f .GPR)[2]! = Gr[2]! := by rw [hgpr, c2]
  have e4 : (f .GPR)[4]! = sp := by rw [hgpr, c4]
  have ek : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr, ck i hi]
  have hdpb := d2
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  rw [hdpb] at hrip
  simp only [vsl_ge (show d < 2 ^ 31 by omega) hv1] at hrip
  have g1 : (f .GPR)[1]! = BitVec.ofNat 64 l := by rw [hgpr, e1]
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, e0]
  have g7 : (f .GPR)[7]! = e.j := by rw [hgpr, e7]
  have g6 : (f .GPR)[6]! = Gr[6]! := by rw [hgpr, e6]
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
    vsl_gl_tail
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
    obtain hG4 := hgpr
    vsl_gl_tail

end SafeJIT.X86.Sep
