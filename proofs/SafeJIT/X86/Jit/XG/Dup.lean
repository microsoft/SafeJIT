import SafeJIT.X86.Jit.XG.VslBase
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_dup` (`src/x86_64/jit.c`): proof of `gen_dup_spec`: `load_stack(preg(d), d - 1)`, then
slot `d` becomes pending `P_REG`, and its type/source are copied from `d - 1`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_dup`, `0x40eb30`–`0x40ebad`. -/
def vslDupCode : List Byte :=
  [0x89, 0xf2, 0x55, 0x8d, 0x4e, 0xff, 0x89, 0xf5, 0xc1, 0xfa, 0x1f, 0x53, 0x48, 0x89, 0xfb, 0xc1,
   0xea, 0x1e, 0x8d, 0x04, 0x16, 0x83, 0xe0, 0x03, 0x48, 0x83, 0xec, 0x08, 0x29, 0xd0, 0x89, 0xca,
   0x48, 0x98, 0x8b, 0x34, 0x85, 0xd0, 0x9d, 0x41, 0x00, 0xe8, 0x12, 0xff, 0xff, 0xff, 0x48, 0x8b,
   0x93, 0x80, 0x01, 0x00, 0x00, 0x48, 0x63, 0xc5, 0xc6, 0x04, 0x02, 0x01, 0x48, 0x8b, 0x93, 0x88,
   0x01, 0x00, 0x00, 0x48, 0xc7, 0x04, 0xc2, 0x00, 0x00, 0x00, 0x00, 0x3b, 0xab, 0x7c, 0x01, 0x00,
   0x00, 0x7d, 0x06, 0x89, 0xab, 0x7c, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x93, 0x40, 0x01, 0x00, 0x00,
   0x0f, 0xb6, 0x4c, 0x02, 0xff, 0x88, 0x0c, 0x02, 0x48, 0x8b, 0x93, 0x48, 0x01, 0x00, 0x00, 0x8b,
   0x4c, 0x82, 0xfc, 0x89, 0x0c, 0x82, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3]

/-- The state after `gen_dup d` from the state `s1` after `load_stack`. -/
def vslDupPost (s1 : Jit.JS) (d : Nat) : Jit.JS :=
  { s1 with pkind := s1.pkind.set d Jit.P_REG, parg := s1.parg.set d 0,
            pb := if d < s1.pb then d else s1.pb,
            stype := s1.stype.set d (s1.stype.getD (d - 1) 0),
            ssrc := s1.ssrc.set d (s1.ssrc.getD (d - 1) (-1)) }

theorem vsl_dup_jexec (d : Nat) (hd : 1 ≤ d) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genDup d) i s =
      ((), vslDupPost (Jit.jexec (Jit.loadStack (Jit.preg d) ((d : Int) - 1)) i s).2 d) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  have h1 : ((d : Int) - 1).toNat = d - 1 := by omega
  simp only [Jit.genDup, Jit.setPending, Jit.jexec_bind, hm, Int.toNat_natCast, Int.ofNat_lt, h1,
    vslDupPost]

theorem vsl_a1 (ps : BitVec 64) {d : Nat} (hd : 1 ≤ d) :
    ps + BitVec.ofNat 64 d + 18446744073709551615#64 = ps + BitVec.ofNat 64 (d - 1) := by
  rw [show BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 1) + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  bv_omega

theorem vsl_a4 (pq : BitVec 64) {d : Nat} (hd : 1 ≤ d) (hd' : d < 2 ^ 31) :
    pq + BitVec.ofNat 64 d <<< 2#2 + 18446744073709551612#64 = pq + BitVec.ofNat 64 (4 * (d - 1)) := by
  have : BitVec.ofNat 64 d <<< 2#2 = BitVec.ofNat 64 (4 * (d - 1)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
    omega
  rw [this]; bv_omega

theorem vsl_sh (p : BitVec 64) (d k : Nat) (hk : k < 4) :
    p + BitVec.ofNat 64 d <<< BitVec.ofNat 2 k = p + BitVec.ofNat 64 (2 ^ k * d) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hk]

theorem vsl_s1 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem vsl_s2 (x : BitVec 64) : x - 16 + 8 = x - 8 := by bv_omega
theorem vsl_s3 (x : BitVec 64) : x - 8 + 8 = x := by bv_omega
theorem vsl_s4 (x : BitVec 64) : x - 16 = x - 8 - 8 := by bv_omega
theorem vsl_s5 (x : BitVec 64) : x - 16 = x - 24 + BitVec.ofNat 64 (8 * 1) := by bv_omega
theorem vsl_s6 (x : BitVec 64) : x - 8 = x - 16 + BitVec.ofNat 64 (8 * 1) := by bv_omega

variable [G : EngineGS]

theorem vslDupCode_code : textCode ⊢ codeAt 0x40eb30#64 vslDupCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds load_stack_spec.Stmt]

set_option hygiene false in
/-- The common tail of `gen_dup` (from `0x40eb89`): close the virtual stack, copy
`stype`/`ssrc` from `d - 1` to `d`, and return. -/
local macro "vsl_dup_tail" : tactic => `(tactic| (
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave Ppa := ptsN_of_bytes $$ Ppa
    have hMk : mblock pk s1.pkind.length ((s1.pkind.map (BitVec.ofNat 8)).set d 1#8) =
        mblock pk (s1.pkind.set d Jit.P_REG).length ((s1.pkind.set d Jit.P_REG).map (BitVec.ofNat 8)) := by
      simp [List.map_set, Jit.P_REG]
    ihave Mk := xg_cv hMk $$ Mk
    have hMa : mblock pa (8 * s1.parg.length) (wordsBytes (s1.parg.set d 0#64)) =
        mblock pa (8 * (s1.parg.set d 0#64).length) (wordsBytes (s1.parg.set d 0#64)) := by
      simp
    ihave Ma := xg_cv hMa $$ Ma
    have hvi2 := vsl_sp_inv (k := d) (kind := Jit.P_REG) (a := 0#64) hvi (by decide)
      (fun h => absurd h (by decide)) hd31
    ihave HW := KV $$ %s1.virt %(if d < s1.pb then d else s1.pb) %(s1.pkind.set d Jit.P_REG)
      %(s1.parg.set d 0#64) %s1.spb %s1.spk %s1.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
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
    -- mov 0x140(%rbx),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
    xstep Hc with Pps (v := ps)
    all_goals try (rw [g3])
    all_goals try pside
    have i2 : (f2 .GPR)[2]! = ps := by xreg
    have i0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact g0
    -- movzbl -1(%rdx,%rax,1),%ecx
    ihave ⟨Pt, Ms⟩ := xg_mset8 (k := d - 1) (by simp; exact hds1) $$ Ms
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 (d - 1)) _]
    xstep Hc with Pt (v := (s1.stype.map (BitVec.ofNat 8))[d - 1]'(by simp; exact hds1))
    all_goals try (rw [i2, i0, vsl_a1 _ hd1])
    all_goals try (rw [g0, vsl_a1 _ hd1])
    all_goals try pside
    ihave Pt := ptsN_of_bytes $$ Pt
    ihave Ms := Ms $$ Pt
    rw [List.set_getElem_self]
    have hsv : (s1.stype.map (BitVec.ofNat 8))[d - 1]'(by simp; exact hds1) =
        BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) := by
      simp [List.getD_eq_getElem?_getD, hds1]
    rw [hsv] at hgpr
    have j1 : (f2 .GPR)[1]! = BitVec.setWidth 64 (BitVec.ofNat 8 (s1.stype.getD (d - 1) 0)) := by xreg
    have j0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg; try exact g0
    have j2 : (f2 .GPR)[2]! = ps := by xreg
    have j3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
    have j4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact g4
    have jk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (if i = 3 then e.j else if i = 5 then BitVec.ofNat 64 d else Gr[i]!) := by
      intro i hi
      have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
      have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
      by_cases h3 : i = 3
      · subst h3; simp only [if_pos]; exact g3
      by_cases h5 : i = 5
      · subst h5; simp only [if_neg h3, if_pos]; exact g5
      simp only [if_neg h3, if_neg h5]; exact gk i hi h3 h5
    clear hgpr
    generalize hG7 : f2 .GPR = G7 at *
    -- mov %cl,(%rdx,%rax,1)
    ihave ⟨Pk, Ms⟩ := xg_mset8 (k := d) (by simp; exact hds) $$ Ms
    rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 d) _]
    have hcl : BitVec.setWidth 8 G7[1]! = BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) := by
      rw [j1, BitVec.setWidth_setWidth_of_le _ (by decide)]; simp
    xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [j2, j0])
    all_goals try (rw [hcl])
    all_goals try pside
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Ms := Ms $$ Pk
    -- mov 0x148(%rbx),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
    xstep Hc with Ppq (v := pq)
    all_goals try (rw [hgpr, j3])
    all_goals try (rw [j3])
    all_goals try pside
    have m2 : (f2 .GPR)[2]! = pq := by xreg
    have m0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact j0
    have m3 : (f2 .GPR)[3]! = e.j := by xreg; exact j3
    have m4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact j4
    have mk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (if i = 3 then e.j else if i = 5 then BitVec.ofNat 64 d else Gr[i]!) := by
      intro i hi
      have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2), jk i hi]
    clear hgpr
    generalize hG8 : f2 .GPR = G8 at *
    -- mov -4(%rdx,%rax,4),%ecx
    ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s1.ssrc.map (BitVec.ofInt 32)) (k := d - 1) (by simp; exact hdq1) $$ Mq
    rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * (d - 1))) _]
    xstep Hc with Pq (v := (s1.ssrc.map (BitVec.ofInt 32))[d - 1]'(by simp; exact hdq1))
    all_goals try (rw [m2, m0, vsl_a4 _ hd1 hd31])
    all_goals try xgside4
    ihave Pq := ptsN_of_bytes $$ Pq
    ihave Mq := Mq $$ Pq
    rw [List.set_getElem_self]
    have hqv : (s1.ssrc.map (BitVec.ofInt 32))[d - 1]'(by simp; exact hdq1) =
        BitVec.ofInt 32 (s1.ssrc.getD (d - 1) (-1)) := by
      simp [List.getD_eq_getElem?_getD, hdq1]
    rw [hqv] at hgpr
    have n1 : gpr32 f2 1 = BitVec.ofInt 32 (s1.ssrc.getD (d - 1) (-1)) := by
      simp only [gpr32]; xreg; simp
    have n0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact m0
    have n2 : (f2 .GPR)[2]! = pq := by xreg; exact m2
    have n4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact m4
    have nk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (if i = 3 then e.j else if i = 5 then BitVec.ofNat 64 d else Gr[i]!) := by
      intro i hi
      have h1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), mk i hi]
    clear hgpr
    generalize hG9 : f2 .GPR = G9 at *
    -- mov %ecx,(%rdx,%rax,4)
    ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (vs := s1.ssrc.map (BitVec.ofInt 32)) (k := d) (by simp; exact hdq) $$ Mq
    rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * d)) _]
    have hadr4 : pq + BitVec.ofNat 64 d <<< 2#2 = pq + BitVec.ofNat 64 (4 * d) :=
      vsl_sh pq d 2 (by decide)
    xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (s1.ssrc.getD (d - 1) (-1))))
    all_goals try (rw [n2, n0, hadr4])
    all_goals try (rw [n1])
    all_goals try xgside4
    ihave Pq := ptsN_of_bytes $$ Pq
    ihave Mq := Mq $$ Pq
    -- add $8,%rsp; pop %rbx; pop %rbp; ret
    xstep Hc
    have o4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [n4]; exact vsl_s1 sp
    have ok : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (if i = 3 then e.j else if i = 5 then BitVec.ofNat 64 d else Gr[i]!) := by
      intro i hi
      have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), nk i hi]
    clear hgpr
    generalize hG10 : f2 .GPR = G10 at *
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [o4, vsl_s4 sp])
    all_goals try mside
    have p4 : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [o4]; exact vsl_s2 sp
    have pk' : ∀ i ∈ calleeSaved, i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi h5
      by_cases h3 : i = 3
      · subst h3; xreg
      have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4),
        ok i hi, if_neg h3, if_neg h5]
    clear hgpr
    generalize hG11 : f2 .GPR = G11 at *
    xstep Hc with P0 (v := Gr[5]!)
    all_goals try (rw [p4])
    all_goals try mside
    have q4 : (f2 .GPR)[4]! = sp := by xreg; rw [p4]; exact vsl_s3 sp
    have qk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      by_cases h5 : i = 5
      · subst h5; xreg
      have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4),
        pk' i hi h5]
    clear hgpr
    generalize hG12 : f2 .GPR = G12 at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [q4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f2 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk i hi]
    ihave Pps := ptsN_of_bytes $$ Pps
    ihave Ppq := ptsN_of_bytes $$ Ppq
    have hMs : mblock ps s1.stype.length ((s1.stype.map (BitVec.ofNat 8)).set d (BitVec.ofNat 8 (s1.stype.getD (d - 1) 0))) =
        mblock ps (s1.stype.set d (s1.stype.getD (d - 1) 0)).length
          ((s1.stype.set d (s1.stype.getD (d - 1) 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
    ihave Ms := xg_cv hMs $$ Ms
    have hMq : mblock pq (4 * s1.ssrc.length)
          (xjI32 ((s1.ssrc.map (BitVec.ofInt 32)).set d (BitVec.ofInt 32 (s1.ssrc.getD (d - 1) (-1))))) =
        mblock pq (4 * (s1.ssrc.set d (s1.ssrc.getD (d - 1) (-1))).length)
          (xjI32 ((s1.ssrc.set d (s1.ssrc.getD (d - 1) (-1))).map (BitVec.ofInt 32))) := by
      simp [List.map_set]
    ihave Mq := xg_cv hMq $$ Mq
    have hinv' : xjTyInv (s1.stype.set d (s1.stype.getD (d - 1) 0))
        (s1.ssrc.set d (s1.ssrc.getD (d - 1) (-1))) s1.ltype := by
      refine ⟨by simp [hsl], by simp [hstl], hl1, hlt, ?_, hlt', ?_⟩
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hst x hx
        · exact hst _ (by simp [List.getD_eq_getElem?_getD, hds1])
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hss x hx
        · exact hss _ (by simp [List.getD_eq_getElem?_getD, hdq1])
    ihave HW := KT $$ %(s1.stype.set d (s1.stype.getD (d - 1) 0)) %(s1.ssrc.set d (s1.ssrc.getD (d - 1) (-1)))
      %s1.ltype [] [Pps Ppq Ppl Ms Mq Ml]
    · ipureintro; simp
    · iexists ps, pq, pl
      isplitr
      · ipureintro; exact hinv'
      iframe
    ihave P0 := ptsN_of_bytes $$ P0
    ihave P0 := slots_of_ptsN $$ P0
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P1 := slots_of_ptsN $$ P1
    ihave P2 := slots_of_ptsN $$ P2
    iapply Hk $$ %f2 %hret [-Hr] Hr
    isplitr
    · ipureintro; trivial
    iapply (xgW_pop (e := e) (sp := sp) (n := n) 3 hp1 hp2)
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, hp3]
    isplitl [P0 P1 P2]
    · iapply (slots_split (a := sp - 24) (b := sp - 16) 1 2 (vsl_s5 sp)).2
      iframe P2
      iapply (slots_split (a := sp - 16) (b := sp - 8) 1 1 (vsl_s6 sp)).2
      rw [← vsl_s4 sp]
      iframe P1 P0
    iapply xgW_congr rfl rfl
    iexact HW
))

set_option maxHeartbeats 16000000 in
spec_holds gen_dup_spec := by
  obtain ⟨d, rfl⟩ : ∃ d' : Nat, d = d' := ⟨d.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [vsl_dup_jexec d (by omega)]
  unfold vslDupPost
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40eb30#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  have hfc := e.hfc
  have hd1 : 1 ≤ d := by omega
  have hd31 : d < 2 ^ 31 := by omega
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  have hp1 : 3 ≤ n := by omega
  have hp3 : n - 4 + 1 = n - 3 := by omega
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vslDupCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hp2 : 8 * 3 ≤ sp.toNat := by omega
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  have g6 : gpr32 f 6 = BitVec.ofNat 32 d := by simp only [gpr32]; rw [hG, h6]; simp
  -- mov esi,edx; push rbp; lea -1(rsi),ecx; mov esi,ebp; sar; push rbx; ...
  xstep Hc
  rw [g6] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with P0 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  have g6'' : gpr32 f 6 = BitVec.ofNat 32 d := by simp only [gpr32]; xreg; rw [h6]; simp
  xstep Hc
  rw [g6''] at hgpr
  -- sar $31,edx
  have q2 : gpr32 f 2 = BitVec.ofNat 32 d := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q2, vsl_sar31 (by omega)] at hgpr
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 16) w1, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov rdi,rbx; shr $30,edx
  xstep Hc
  have q2' : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q2'] at hgpr
  -- lea (rsi,rdx),eax; and $3,eax
  xstep Hc
  have q0 : gpr32 f 0 = BitVec.ofNat 32 d := by
    have h6' : BitVec.setWidth 32 Gr[6]! = BitVec.ofNat 32 d := by rw [h6]; simp
    simp only [gpr32]; xreg; simp at h6' ⊢; exact h6'
  xstep Hc
  rw [q0, vsl_and3] at hgpr
  -- sub $8,rsp; sub edx,eax; mov ecx,edx; cltq
  xstep Hc
  have q0' : gpr32 f 0 = BitVec.ofNat 32 (d % 4) := by simp only [gpr32]; xreg; simp
  have q2'' : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q0', q2''] at hgpr
  have q1 : gpr32 f 1 = BitVec.ofInt 32 ((d : Int) - 1) := by
    simp only [gpr32]; xreg; exact vsl_dec h6
  xstep Hc
  rw [q1] at hgpr
  have q0'' : gpr32 f 0 = BitVec.ofNat 32 (d % 4) := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [q0'', cs_sext_ofNat (by omega)] at hgpr
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (d % 4) := by xreg
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 ((d : Int) - 1) := by xreg; simp
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have r3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have r7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have r4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [hsp]; bv_omega
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hi' := hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x419dd0(,%rax,4),%esi
  ihave #Hpool := (gP_ctx.trans (vsl_pool_ro (pm := e.pm) (k := d % 4) (by omega))) $$ HP
  xstep Hc with Hpool (v := BitVec.ofNat 32 (Jit.pool.getD (d % 4) 0))
  all_goals try (rw [r0, vsl_sib4 _ (by omega)])
  all_goals try (rw [vsl_sib4 _ (by omega)])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  rw [← vsl_preg] at hgpr
  have s6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.preg d) := by xreg; simp
  have s2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 ((d : Int) - 1) := by xreg; exact r2
  have s4 : (f .GPR)[4]! = sp - 24 := by xreg; exact r4
  have s3 : (f .GPR)[3]! = e.j := by xreg; exact r3
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by xreg; exact r5
  have s7 : (f .GPR)[7]! = e.j := by xreg; exact r7
  have sk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have h6 : i ≠ 6 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h6), rk i hi h3 h5]
  clear hgpr
  generalize hG1' : f .GPR = G1' at *
  -- call load_stack
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) wc]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eb5e#64 := ⟨_, rfl⟩
  xstep Hc with Pc writes (bytesOf 8 ra1)
  all_goals try (rw [s4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [s4]
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [s7]⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s)
    (rd := Jit.preg d) (k := (d : Int) - 1) hce (by omega) (by xreg; exact s6) (by xreg; exact s2)
    (vsl_preg_lt d) (by omega) (by omega) (fun _ _ => by omega) hl
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Pc
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  subst hra1
  have t3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact s3
  have t5 : (f2 .GPR)[5]! = BitVec.ofNat 64 d := by rw [hk2 5 (by decide)]; xreg; exact s5
  have t4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    have h4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hk2 i hi, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), sk i hi h3 h5]
  clear hgpr hk2 hcfg hrip hce h4d
  generalize hs1 : (Jit.jexec (Jit.loadStack (Jit.preg d) ((d : Int) - 1)) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  have hvi' := hvi
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hvi'
  have hdk : d < s1.pkind.length := by rw [hv3, hfc]; omega
  have hda : d < s1.parg.length := by rw [hv4, hfc]; omega
  -- mov 0x180(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Ppk (v := pk)
  all_goals try (rw [t3])
  all_goals try pside
  -- movslq %ebp,%rax
  have e5 : gpr32 f2 5 = BitVec.ofNat 32 d := by simp only [gpr32]; xreg; rw [t5]; simp
  xstep Hc
  rw [e5, cs_sext_ofNat (by omega)] at hgpr
  have a0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg
  have a2 : (f2 .GPR)[2]! = pk := by xreg
  have a3 : (f2 .GPR)[3]! = e.j := by xreg; exact t3
  have a5 : (f2 .GPR)[5]! = BitVec.ofNat 64 d := by xreg; exact t5
  have a4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact t4
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have h0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2),
      tk i hi h3 h5]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  -- movb $1,(%rdx,%rax,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := d) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 d) _]
  xstep Hc with Pk writes (bytesOf 1 (1#8 : BitVec (8 * 1)))
  all_goals try (rw [a2, a0])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  -- mov 0x188(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Ppa (v := pa)
  all_goals try (rw [hgpr, a3])
  all_goals try (rw [a3])
  all_goals try pside
  have b0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by xreg; exact a0
  have b2 : (f2 .GPR)[2]! = pa := by xreg
  have b3 : (f2 .GPR)[3]! = e.j := by xreg; exact a3
  have b5 : (f2 .GPR)[5]! = BitVec.ofNat 64 d := by xreg; exact a5
  have b4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact a4
  have bk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have h2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2), ak i hi h3 h5]
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  -- movq $0,(%rdx,%rax,8)
  ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s1.parg) (k := d) hda $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * d)) _]
  have hadr : pa + BitVec.ofNat 64 d <<< 3#2 = pa + BitVec.ofNat 64 (8 * d) :=
    vsl_sh pa d 3 (by decide)
  xstep Hc with Pa writes (bytesOf 8 (0#64))
  all_goals try (rw [b2, b0, hadr])
  all_goals try mside
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ma $$ Pa
  -- cmp 0x17c(%rbx),%ebp; jge
  have c5 : gpr32 f2 5 = BitVec.ofNat 32 d := by simp only [gpr32]; rw [hgpr, b5]; simp
  have c3 : (f2 .GPR)[3]! = e.j := by rw [hgpr, b3]
  rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
  xstep Hc with Vpb (v := BitVec.ofNat 32 s1.pb)
  all_goals try (rw [c3])
  all_goals try (rw [b3])
  all_goals try pside
  all_goals try xgside4
  have d0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, b0]
  have d3 : (f2 .GPR)[3]! = e.j := by rw [hgpr, b3]
  have d5 : (f2 .GPR)[5]! = BitVec.ofNat 64 d := by rw [hgpr, b5]
  have d4 : (f2 .GPR)[4]! = sp - 24 := by rw [hgpr, b4]
  have dk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5; rw [hgpr, bk i hi h3 h5]
  have hdpb := c5
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc
  rw [hdpb] at hrip
  simp only [vsl_ge (show d < 2 ^ 31 by omega) hv1] at hrip
  have g0 : (f2 .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr, d0]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hgpr, d3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 d := by rw [hgpr, d5]
  have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [hgpr, d4]
  have g5' : gpr32 f2 5 = BitVec.ofNat 32 d := by simp only [gpr32]; rw [hgpr, d5]; simp
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5; rw [hgpr, dk i hi h3 h5]
  clear hgpr
  generalize hG6 : f2 .GPR = G6 at *
  have hds : d < s1.stype.length := by rw [htl.1, hfc]; omega
  have hdq : d < s1.ssrc.length := by rw [htl.2.1, hfc]; omega
  have hds1 : d - 1 < s1.stype.length := Nat.lt_of_le_of_lt (Nat.sub_le d 1) hds
  have hdq1 : d - 1 < s1.ssrc.length := Nat.lt_of_le_of_lt (Nat.sub_le d 1) hdq
  by_cases hge : s1.pb ≤ d
  · rw [if_pos hge] at hrip
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 s1.pb)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if d < s1.pb then d else s1.pb))) (by rw [if_neg (by omega), ptsN_eq_bytes]) $$ Vpb
    vsl_dup_tail
  · rw [if_neg hge] at hrip
    xstep Hc with Vpb writes (bytesOf 4 (BitVec.ofNat 32 d))
    all_goals try (rw [g3])
    all_goals try (rw [d3])
    all_goals try (rw [g5'])
    all_goals try pside
    all_goals try xgside4
    ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)))
      (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (if d < s1.pb then d else s1.pb))) (by rw [if_pos (by omega), ptsN_eq_bytes]) $$ Vpb
    clear hG6
    have hG6 := hgpr
    clear hgpr
    vsl_dup_tail
