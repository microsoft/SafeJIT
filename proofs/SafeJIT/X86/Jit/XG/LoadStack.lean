import SafeJIT.X86.Jit.XG.LoadStackR
import SafeJIT.X86.Jit.XG.LoadLocal
import SafeJIT.X86.BridgeVscore

/-! `load_stack` (`src/x86_64/jit.c`): proof of `load_stack_spec` (the dispatch on `pb`, `virt`
and `pkind[k]`, the tail calls to `load_local`/`load_const`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The fields of the virtual operand stack read by `load_stack` (`virt`, `pb`, `pkind`, `parg`). -/
theorem xls_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XVInv e.i s⌝ ∗ ∃ pk pa : Addr,
      ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) ∗
      ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗ mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) ∗
      ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) ∗
      (ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) -∗
        ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) -∗
        ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk -∗
        mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) -∗
        ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa -∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) -∗
        xgW e n sp s) := by
  iintro HW
  ihave ⟨%ht, HV, HC⟩ := xgW_virt $$ HW
  ihave ⟨%pk, %pa, %hv, Hvt, Hpb, Hpk, Mk, Hpa, Ma, Hsb, Hsk, Hsa⟩ := HV
  isplitr; · ipureintro; exact hv
  iexists pk, pa
  iframe Hvt Hpb Hpk Mk Hpa Ma
  iintro Hvt Hpb Hpk Mk Hpa Ma
  iapply HC $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa
  iexists pk, pa
  iframe Hvt Hpb Hpk Mk Hpa Ma Hsb Hsk Hsa
  ipureintro; exact hv

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_const_spec.Stmt]
variable [SafeJIT.Holds load_local_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds load_stack_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ea70#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k := h2
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xlsCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨%hv, %pk, %pa, Hvt, Hpb, Hpk, Mk, Hpa, Ma, HC⟩ := xls_open $$ HW
  obtain ⟨hpb, -, hkl, hal', -, -, hkx, -, hka, -⟩ := hv
  rw [e.hfc] at hkl hal'
  -- sub $8,%rsp; cmp %edx,0x17c(%rdi); jg
  xstep Hc
  have g7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have g2 : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h2
  rw [ptsN_eq_bytes 4 (e.j + 380#64) (BitVec.ofNat 32 s.pb)]
  xstep Hc with Hpb (v := BitVec.ofNat 32 s.pb)
  all_goals try (rw [g7])
  all_goals try (rw [h7])
  all_goals try pside
  rw [g2] at hzf hsf hof
  xstep Hc
  have hcnd := xls_jg s.pb k hpb hk0 hk
  have t4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [hsp]; bv_omega
  have t7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have t6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd := by xreg; exact h6
  have t2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h2
  have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  split at hrip <;> rename_i hz
  · -- `k < pb`: from the frame
    have hkp : (k : Int) < s.pb := hcnd.1 hz
    ihave HW := HC $$ Hvt Hpb Hpk Mk Hpa Ma
    rw [xls_m_frm e rd k s (Or.inl hkp)]
    iapply (xls_frm (Gr := Gr) hn hn8 hal hrd hk0 hk hl hcfg hrip (by rw [hG1]; exact t4)
      (by rw [hG1]; exact t7) (by rw [hG1]; exact t6) (by rw [hG1]; exact t2) (by rw [hG1]; exact tk) hpm)
      $$ HP HW Hr Hk
  have hkp : ¬ (k : Int) < s.pb := fun h => hz (hcnd.2 h)
  -- cmpb $0,0x179(%rdi); jne
  rw [ptsN_eq_bytes 1 (e.j + 377#64) _]
  xstep Hc with Hvt (v := if s.virt then (1 : BitVec (8 * 1)) else 0)
  all_goals try (rw [t7])
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hz2
  rotate_left
  · -- `virt = false`: from the frame
    have hvf : s.virt = false := by
      cases hv : s.virt
      · rfl
      · simp [hv] at hz2
    ihave HW := HC $$ Hvt Hpb Hpk Mk Hpa Ma
    rw [xls_m_frm e rd k s (Or.inr hvf)]
    have hrip' : f .RIP = 4254341#64 := by rw [hrip]; simp
    iapply (xls_frm (Gr := Gr) hn hn8 hal hrd hk0 hk hl hcfg hrip' (by rw [hgpr]; exact t4)
      (by rw [hgpr]; exact t7) (by rw [hgpr]; exact t6) (by rw [hgpr]; exact t2) (by rw [hgpr]; exact tk) hpm)
      $$ HP HW Hr Hk
  have hvt : s.virt = true := by
    cases hv : s.virt
    · simp [hv] at hz2
    · rfl
  simp [hvt] at hrip
  have hnv : ¬(k < s.pb ∨ s.virt = false) := by rw [hvt]; simp; omega
  have hk0' : 0 ≤ k := by omega
  have hkm : k < e.fi.fc.maxStack := hkv hvt (by omega)
  have hix : k.toNat < s.pkind.length := by rw [hkl]; omega
  have hia : k.toNat < s.parg.length := by rw [hal']; omega
  have u4 : (f .GPR)[4]! = sp - 8 := by rw [hgpr]; exact t4
  have u6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd := by rw [hgpr]; exact t6
  have u7 : (f .GPR)[7]! = e.j := by rw [hgpr]; exact t7
  have u2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hgpr]; exact t2
  have uk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by rw [hgpr]; exact tk
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x180(%rdi),%rax; movslq %edx,%rcx; movzbl (%rax,%rcx,1),%eax
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Hpk (v := pk)
  all_goals try (rw [u7])
  all_goals try pside
  have w2 : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact u2
  xstep Hc
  rw [w2, xmt_ofInt k hk0', xfb_sext _ (by omega)] at hgpr
  have c1 : (f .GPR)[1]! = BitVec.ofNat 64 k.toNat := by xreg
  have c0 : (f .GPR)[0]! = pk := by xreg
  have hix' : k.toNat < (s.pkind.map (BitVec.ofNat 8)).length := by simpa using hix
  ihave ⟨Pk, Kk⟩ := xg_mset8 (k := k.toNat) hix' $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 k.toNat) _]
  xstep Hc with Pk (v := (s.pkind.map (BitVec.ofNat 8))[k.toNat])
  all_goals try (rw [c0, c1])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Kk $$ %((s.pkind.map (BitVec.ofNat 8))[k.toNat]) Pk
  rw [List.set_getElem_self]
  have hkx' : s.pkind[k.toNat] < 4 := hkx _ (List.getElem_mem hix)
  have hkk : s.pkind.getD k.toNat 0 = s.pkind[k.toNat] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
  have a8 : (f .GPR)[0]!.setWidth 8 = BitVec.ofNat 8 s.pkind[k.toNat] := by
    xreg; rw [List.getElem_map]; apply BitVec.eq_of_toNat_eq; simp
  have v1 : (f .GPR)[1]! = BitVec.ofNat 64 k.toNat := by xreg
  have v4 : (f .GPR)[4]! = sp - 8 := by xreg; exact u4
  have v6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd := by xreg; exact u6
  have v7 : (f .GPR)[7]! = e.j := by xreg; exact u7
  have v2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact u2
  have vk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 1 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact uk i hi
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- cmp $1,%al; je
  xstep Hc
  rw [show Functions.RAX = 0 from rfl, a8] at hzf
  xstep Hc
  split at hrip <;> rename_i hz3
  · -- `P_REG`
    have hk1 : s.pkind[k.toNat] = 1 := by
      generalize s.pkind[k.toNat] = q at hz3 hkx'
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hz3; decide)
    ihave HW := HC $$ Hvt Hpb Hpk Mk Hpa Ma
    rw [xls_m_reg e rd k s hnv (by rw [hkk, hk1])]
    iapply (xls_reg (Gr := Gr) hn hn8 hal hrd hk0' hk hl hcfg hrip (by rw [hgpr]; exact v4)
      (by rw [hgpr]; exact v7) (by rw [hgpr]; exact v6) (by rw [hgpr]; exact v2) (by rw [hgpr]; exact vk) hpm)
      $$ HP HW Hr Hk
  have hk1 : s.pkind[k.toNat] ≠ 1 := by intro h; rw [h] at hz3; exact hz3 (by decide)
  -- mov 0x188(%rdi),%rdx; mov (%rdx,%rcx,8),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Hpa (v := pa)
  all_goals try (rw [v7])
  all_goals try pside
  have w2 : (f .GPR)[2]! = pa := by xreg
  have w1 : (f .GPR)[1]! = BitVec.ofNat 64 k.toNat := by xreg; exact v1
  ihave ⟨Pa, Ka⟩ := xgl_mset64 (k := k.toNat) hia $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * k.toNat)) s.parg[k.toNat]]
  xstep Hc with Pa (v := s.parg[k.toNat])
  all_goals try (rw [v1, xfb_sh3 _ (by omega)])
  all_goals try pside
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ka $$ %(s.parg[k.toNat]) Pa
  rw [List.set_getElem_self]
  ihave HW := HC $$ Hvt Hpb Hpk Mk Hpa Ma
  have haa : s.parg.getD k.toNat 0 = s.parg[k.toNat] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia]
  have x2 : (f .GPR)[2]! = s.parg[k.toNat] := by xreg
  have x4 : (f .GPR)[4]! = sp - 8 := by xreg; exact v4
  have x6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd := by xreg; exact v6
  have x7 : (f .GPR)[7]! = e.j := by xreg; exact v7
  have a8' : (f .GPR)[0]!.setWidth 8 = BitVec.ofNat 8 s.pkind[k.toNat] := by xreg; exact a8
  have xk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact vk i hi
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- cmp $2,%al; je
  xstep Hc
  rw [show Functions.RAX = 0 from rfl, a8'] at hzf
  xstep Hc
  split at hrip <;> rename_i hz4
  · -- `P_LOCAL`: add $8,%rsp; jmp load_local
    have hk2 : s.pkind[k.toNat] = 2 := by
      generalize s.pkind[k.toNat] = q at hz4 hkx' hk1
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hz4; decide) | exact absurd rfl hk1
    have hlo : (s.parg.getD k.toNat 0).toNat < e.fi.fc.nlocals := by
      have := hka k.toNat (by rw [hkk, hk2]; rfl); rwa [e.hfc] at this
    rw [xls_m_loc e rd k s hnv (by rw [hkk, hk2])]
    xstep Hc
    xstep Hc
    have y4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [x4, hsp]; bv_omega
    have hce : XGC e f &load_local#64 := ⟨hcfg, hrip, by rw [y4, hsp]; exact hal, by xreg; exact x7⟩
    ihave HS := load_local_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (rd := rd)
      (l := (s.parg.getD k.toNat 0).toNat) hce (by omega) (by xreg; exact x6)
      (by xreg; rw [x2, ← haa]; apply BitVec.eq_of_toNat_eq; simp) hrd (by omega) hl
    rw [← hsp]
    iapply (xgspec_tail (G0 := Gr) (ra := ra) (dq' := dq) (pm' := pm) y4
      (by intro i hi; have hx : i ≠ 4 := (by rintro rfl; simp [calleeSaved] at hi); rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi) hpm)
      $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  · -- `P_CONST`/`P_MEM`: add $8,%rsp; jmp load_const
    have hk2 : s.pkind[k.toNat] ≠ 2 := by intro h; rw [h] at hz4; exact hz4 (by decide)
    rw [xls_m_cst e rd k s hnv (by rw [hkk]; exact hk1) (by rw [hkk]; exact hk2)]
    xstep Hc
    xstep Hc
    have y4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [x4, hsp]; bv_omega
    have hce : XGC e f &load_const#64 := ⟨hcfg, hrip, by rw [y4, hsp]; exact hal, by xreg; exact x7⟩
    ihave HS := load_const_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (rd := rd)
      (v := s.parg.getD k.toNat 0) hce (by omega) (by xreg; exact x6) (by xreg; rw [x2, haa]) hrd hl
    rw [← hsp]
    iapply (xgspec_tail (G0 := Gr) (ra := ra) (dq' := dq) (pm' := pm) y4
      (by intro i hi; have hx : i ≠ 4 := (by rintro rfl; simp [calleeSaved] at hi); rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact xk i hi) hpm)
      $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW

end SafeJIT.X86.Sep
