import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `store_stack` (`src/x86_64/jit.c`): proof of `store_stack_spec` (calls `emit`, then writes
`j->stype[k]` and `j->ssrc[k]`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `store_stack`, `0x40cc60`–`0x40ccb7`. -/
def xssCode : List Byte :=
  [0x48, 0x8b, 0x07, 0x41, 0x54, 0x41, 0x89, 0xf0, 0x41, 0x89, 0xcc, 0x55, 0x41, 0xb9, 0x01, 0x00,
   0x00, 0x00, 0x48, 0x89, 0xfd, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x53, 0x8b, 0x70, 0x14, 0x48, 0x63,
   0xda, 0xba, 0x01, 0x00, 0x00, 0x00, 0x01, 0xde, 0x89, 0xf0, 0x31, 0xf6, 0xc1, 0xe0, 0x03, 0x50,
   0x6a, 0x03, 0xe8, 0x29, 0xf5, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x40, 0x01, 0x00, 0x00, 0x44, 0x88,
   0x24, 0x18, 0x48, 0x8b, 0x85, 0x48, 0x01, 0x00, 0x00, 0xc7, 0x04, 0x98, 0xff, 0xff, 0xff, 0xff,
   0x58, 0x5a, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

variable [G : EngineGS]

theorem xssCode_code : textCode ⊢ codeAt 0x40cc60#64 xssCode := textCode_code (by decide +kernel)

theorem xss_jexec (rs k t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.storeStack rs k t) i s =
      ((), { (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2 with
        stype := (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2.stype.set k t,
        ssrc := (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2.ssrc.set k (-1),
        ltype := (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((i.fc.nlocals + k) * 8)) i s).2.ltype }) := rfl

theorem xg_store_inv {st lt : List Nat} {ss : List Int} {k t : Nat} (h : xjTyInv st ss lt) (ht : t < 256) :
    xjTyInv (st.set k t) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h5 x hx
    · exact ht
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · omega

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds store_stack_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xss_jexec, e.hfc]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cc60#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hnl := e.hnl
  have hms := e.hms
  have hz : (BitVec.ofNat 32 rs).setWidth 64 = BitVec.ofNat 64 rs := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xssCode_code) $$ HP
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- mov rax,[rdi]
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rs := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  have e1 : gpr32 f 1 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h1
  xstep Hc
  rw [e1] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by unfold gpr32; xreg; rw [h2]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 k := by unfold gpr32; xreg; simp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e3, e6] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 e.fi.fc.nlocals + BitVec.ofNat 32 k := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals + BitVec.ofNat 32 k := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e0, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  have hvd : (BitVec.setWidth 64 ((BitVec.ofNat 32 e.fi.fc.nlocals + BitVec.ofNat 32 k) <<< 3#8)).setWidth 32 =
      BitVec.ofInt 32 ((e.fi.fc.nlocals + (k : Int)) * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl, xg_stackOff_bv, BitVec.ofInt_natCast,
      BitVec.add_comm]; simp
  generalize hvv : BitVec.setWidth 64 ((BitVec.ofNat 32 e.fi.fc.nlocals + BitVec.ofNat 32 k) <<< 3#8) = vd at *
  have h0v : (f .GPR)[0]! = vd := by xreg
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [h0v])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cc97#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = BitVec.ofNat 64 k := by xreg
  have hf5 : (f .GPR)[5]! = e.j := by xreg; exact h7
  have hf12 : (f .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 t) := by xreg
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := rs) (rm := 3) (mem := true)
    (disp := (e.fi.fc.nlocals + (k : Int)) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; simp) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) hrs (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  ihave HW := HWc $$ Hfn
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 k := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide), hf5]
  have g12 : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 t) := by rw [hk2 12 (by decide), hf12]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk2 i hi, hfk i hi h3 h5 h12]
  clear hgpr hcfg hrip M hce hfk hf3 hf5 hf12 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 rs true 3 ((e.fi.fc.nlocals + (k : Int)) * 8)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hinv' := xg_store_inv (k := k) hinv ht
  obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv
  have hks : k < s1.stype.length := by rw [htl.1, e.hfc]; omega
  have hssk : k < s1.ssrc.length := by omega
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [g5])
  all_goals try pside
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t)) = BitVec.ofNat 8 t := by
    apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [g3])
  all_goals try (rw [g12, hd8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (xreg; exact g5)
  all_goals try (rw [g5])
  all_goals try pside
  ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (k := k) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * k)) _]
  have hadr : pq + G2[3]! <<< 2#2 = pq + BitVec.ofNat 64 (4 * k) := by
    rw [g3]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  -- `xstep` is very slow here (it tries other bridge candidates): pick the lemma.
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Pq
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0 (b := 0x04#8) (s := 0x98#8) (i := 4294967295#32))
    all_goals try (rw [hadr])
    all_goals try xgside4
  iintro !> Pq %f2 %hpost
  clear hgpr
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have a4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact h42
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi0)]; exact gk i hi h3 h5 h12
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (sp - 40) (3 : BitVec 64)]
  xstep Hc with P1 (v := (3 : BitVec 64))
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f2 .GPR)[4]! = sp - 32 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5 h12
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (sp - 32) vd]
  xstep Hc with P2 (v := vd)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f2 .GPR)[4]! = sp - 24 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hi2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5 h12
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h5 h12
    by_cases h3 : i = 3
    · subst h3; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5 h12
  clear hgpr
  generalize hG6 : f2 .GPR = G6 at *
  xstep Hc with P4 (v := Gr[5]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h12
    by_cases h5 : i = 5
    · subst h5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h5 h12
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at *
  xstep Hc with P5 (v := Gr[12]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (f2 .GPR)[4]! = sp := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h12 : i = 12
    · subst h12; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h12
  clear hgpr
  generalize hG8 : f2 .GPR = G8 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [a4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
  iapply Hk $$ %f2 %hret [HW Ms Mq Ml Pps Ppq Ppl P1 P2 P3 P4 P5] Hr
  isplitr
  · ipureintro; trivial
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s1.stype.length ((s1.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t)) =
      mblock ps (s1.stype.set k t).length ((s1.stype.set k t).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s1.ssrc.length) (xjI32 ((s1.ssrc.map (BitVec.ofInt 32)).set k 4294967295#32)) =
      mblock pq (4 * (s1.ssrc.set k (-1)).length) (xjI32 ((s1.ssrc.set k (-1)).map (BitVec.ofInt 32))) := by
    simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  isplitl [P1 P2 P3 P4 P5]
  · ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply HW
  · ipureintro; simp
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  iframe

end SafeJIT.X86.Sep
