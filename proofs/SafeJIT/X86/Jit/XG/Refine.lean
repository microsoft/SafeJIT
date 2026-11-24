import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `refine` (`src/x86_64/jit.c`): proof of `refine_spec`, a leaf (no stack). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `refine`, `0x40b9d0`–`0x40b9f7`. -/
def xrfCode : List Byte :=
  [0x48, 0x8b, 0x87, 0x40, 0x01, 0x00, 0x00, 0x48, 0x63, 0xf6, 0x88, 0x14, 0x30, 0x48, 0x8b, 0x87,
   0x48, 0x01, 0x00, 0x00, 0x48, 0x63, 0x04, 0xb0, 0x85, 0xc0, 0x78, 0x0a, 0x48, 0x8b, 0x8f, 0x50,
   0x01, 0x00, 0x00, 0x88, 0x14, 0x01, 0xc3]

variable [G : EngineGS]

theorem xrfCode_code : textCode ⊢ codeAt 0x40b9d0#64 xrfCode := textCode_code (by decide +kernel)

theorem xrf_jexec (k : Nat) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.refine k t) i s = ((), { s with
      stype := s.stype.set k t
      ssrc := s.ssrc
      ltype := (if 0 ≤ s.ssrc.getD k (-1) then s.ltype.set (s.ssrc.getD k (-1)).toNat t else s.ltype) }) := by
  have hm : ∀ (g : Jit.JS → Jit.JS) (s : Jit.JS), Jit.jexec (modify g) i s = ((), g s) := fun _ _ => rfl
  simp only [Jit.refine, Jit.jexec_bind, hm, Jit.jexec_get, Int.toNat_natCast]
  split <;> rfl

set_option maxHeartbeats 8000000 in
spec_holds refine_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xrf_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40b9d0#64 := hc.rip
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp]
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xrfCode_code) $$ HP
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hinv' := xg_refine_inv (k := k) hinv ht
  obtain ⟨hsl, hstl, hl1, hlt, hst, hlt', hss⟩ := hinv
  have hks : k < s.stype.length := by rw [htl.1, e.hfc]; omega
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h7])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofNat 32 k := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h6]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  have a6 : (f .GPR)[6]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e6]; exact hk32
  have a0 : (f .GPR)[0]! = ps := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have a7 : (f .GPR)[7]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have a2 : (f .GPR)[2]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hd8 : BitVec.setWidth 8 Gr[2]! = BitVec.ofNat 8 t := by
    have := congrArg (BitVec.setWidth 8) h2
    rw [BitVec.setWidth_setWidth_of_le _ (by omega)] at this
    rw [this]; apply BitVec.eq_of_toNat_eq; simp
  have a4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a0, a6])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [a7])
  all_goals try pside
  have hssk : k < s.ssrc.length := by omega
  ihave ⟨Pq, Mq⟩ := xg_mset32 (p := pq) (k := k) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * k)) _]
  have hadr : pq + G1[6]! <<< 2#2 = pq + BitVec.ofNat 64 (4 * k) := by
    rw [a6]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  xstep Hc with Pq (v := (s.ssrc.map (BitVec.ofInt 32))[k]'(by simp; omega))
  all_goals try (rw [hadr])
  all_goals try xgside4
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  rw [List.set_getElem_self]
  have hx : (s.ssrc.map (BitVec.ofInt 32))[k]'(by simp; omega) = BitVec.ofInt 32 (s.ssrc[k]'hssk) := by simp
  have hxb := hss _ (List.getElem_mem hssk)
  have e0 : gpr32 f 0 = BitVec.ofInt 32 (s.ssrc[k]'hssk) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hx]
    generalize BitVec.ofInt 32 _ = v; bv_decide
  xstep Hc
  xstep Hc
  rw [e0] at hrip
  have b7 : (f .GPR)[7]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a7]
  have b4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a4]
  have b2 : (f .GPR)[2]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a2]
  have bk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi0), ak i hi]
  have b0 : (f .GPR)[0]! = BitVec.signExtend 64 ((s.ssrc.map (BitVec.ofInt 32))[k]'(by simp; omega)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s.stype.length ((s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t)) =
      mblock ps (s.stype.set k t).length ((s.stype.set k t).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hsrc : s.ssrc.getD k (-1) = s.ssrc[k]'hssk := by simp [List.getD_eq_getElem?_getD, hssk]
  generalize hG2 : f .GPR = G2 at *
  by_cases hneg : 0 ≤ s.ssrc[k]'hssk
  · obtain ⟨u, hu⟩ : ∃ u : Nat, (u : Int) = s.ssrc[k]'hssk := ⟨(s.ssrc[k]'hssk).toNat, by omega⟩
    have hul : u < s.ltype.length := by omega
    have hm : (BitVec.ofInt 32 (s.ssrc[k]'hssk)).msb = false := by
      rw [← hu, BitVec.msb_eq_decide]; simp; omega
    simp only [hm] at hrip
    simp at hrip
    rw [hsrc, if_pos hneg, ← hu, Int.toNat_natCast]
    rw [hsrc, if_pos hneg, ← hu, Int.toNat_natCast] at hinv'
    rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
    xstep Hc with Ppl (v := pl)
    all_goals try (rw [b7])
    all_goals try pside
    have c0 : BitVec.signExtend 64 ((s.ssrc.map (BitVec.ofInt 32))[k]'(by simp; omega)) = BitVec.ofNat 64 u := by
      rw [hx, ← hu]; simp only [BitVec.ofInt_natCast]; exact cs_sext_ofNat (by omega)
    ihave ⟨Pt, Ml⟩ := xg_mset8 (k := u) (by simp; omega) $$ Ml
    rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 u) _]
    xstep Hc with Pt writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [b0, c0])
    all_goals try (rw [b2, hd8])
    all_goals try pside
    ihave Pt := ptsN_of_bytes $$ Pt
    ihave Ml := Ml $$ Pt
    ihave Ppl := ptsN_of_bytes $$ Ppl
    have hMl : mblock pl s.ltype.length ((s.ltype.map (BitVec.ofNat 8)).set u (BitVec.ofNat 8 t)) =
        mblock pl (s.ltype.set u t).length ((s.ltype.set u t).map (BitVec.ofNat 8)) := by simp [List.map_set]
    ihave Ml := xg_cv hMl $$ Ml
    have c4 : (f .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b4]
    have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hi1 : i ≠ 1 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi1), bk i hi]
    generalize hG3 : f .GPR = G3 at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [c4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, c4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ck i hi]
    iapply Hk $$ %f %hret [HW Ms Mq Ml Pps Ppq Ppl] Hr
    isplitr
    · ipureintro; trivial
    iapply HW
    · ipureintro; simp
    iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe
  · have hm1 : s.ssrc[k]'hssk = -1 := by omega
    have hm : (BitVec.ofInt 32 (s.ssrc[k]'hssk)).msb = true := by rw [hm1]; decide
    simp only [hm] at hrip
    simp at hrip
    rw [hsrc, if_neg hneg]
    rw [hsrc, if_neg hneg] at hinv'
    xstep Hc with Hr (v := ra)
    all_goals try (rw [b4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, b4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), bk i hi]
    iapply Hk $$ %f %hret [HW Ms Mq Ml Pps Ppq Ppl] Hr
    isplitr
    · ipureintro; trivial
    iapply HW
    · ipureintro; simp
    iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe

end SafeJIT.X86.Sep
