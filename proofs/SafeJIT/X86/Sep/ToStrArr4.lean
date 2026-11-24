import SafeJIT.X86.Sep.ToStrArr3
import SafeJIT.X86.Sep.JsError

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: after an element's text is known (`0x4069cb`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
private theorem tsm_ob (b : Bool) : BitVec.ofBool b = 0#1 ↔ b = false := by cases b <;> decide

omit G in
private theorem tsm_ja (x : BitVec 64) :
    (BitVec.ofBool (x.usubOverflow 1073741799#64) = 0#1 ∧
      BitVec.ofBool (x - 1073741799#64 == 0) = 0#1) ↔ 1073741799 < x.toNat := by
  simp only [tsm_ob, BitVec.usubOverflow, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩; bv_omega
  · intro h; constructor <;> bv_omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

private theorem tsm_lenMsg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418a38#64 .discard pm (strLenMsg ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x4069cb`: the element's text is the string `s` (in RBX); check the joined length,
grow the buffer and append. -/
theorem tsa_mid {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p s b : Addr} {pos cap i : Nat} {bs cs : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4069cb#64) (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = s)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pos) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap)
    (h14 : (f .GPR)[14]! = b) (h15 : (f .GPR)[15]! = p)
    (_hpos : pos ≤ cap) (hc0 : 0 < cap) (hc1 : cap < 2 ^ 31) (hlp : pos ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28)
    (NEXT : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ □ objAt s (.str cs) -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗
      bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) -∗ rtWorld -∗ joinSt (nj + 1) -∗
      mblock b cap bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  ihave #HR := (rtCtx_rt (pm := pm)) $$ HC
  iintro #HΦ #Ha #Ho ⟨Hs, Hr, H20, Fr⟩ Hi HW HJ Hm
  ihave #Hc := ts_code $$ Ht
  ihave %hcs := objAt_str_len $$ Ho
  simp only [maxStrLen] at hcs
  ihave ⟨%dq, HW, H0, Hl, Hb, Hcl⟩ := rtWorld_borrow_str $$ HW Ho
  rw [ptsN_eq_bytes 4 (s + 4#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 cs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (s + 4#64)]
  xstep Hc
  ihave ⟨⟨%w8, H8⟩, H19⟩ := slots_succ.1 $$ H20
  rw [ptsN_eq_bytes 8 (sp - 208) w8]
  have e8 : (f .GPR)[4]! + 8#64 = sp - 208 := by tsrfact [h4]
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 (pos + 1) := by tsrfact [h12]
  have e2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  have e4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have e3 : (f .GPR)[3]! = s := by tsrfact [h3]
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [h12]
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [h13]
  have e14 : (f .GPR)[14]! = b := by tsrfact [h14]
  have e15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 (pos + 1)))
  all_goals try (rw [e8])
  all_goals try (rw [e0])
  all_goals try mside
  rw [bytesOf_qword]
  have f2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by tsrfact [e2]
  have f0 : (f .GPR)[0]! = BitVec.ofNat 64 (pos + 1) := by tsrfact [e0]
  have f4 : (f .GPR)[4]! = sp - 216 := by tsrfact [e4]
  have f3 : (f .GPR)[3]! = s := by tsrfact [e3]
  have f12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [e12]
  have f13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [e13]
  have f14 : (f .GPR)[14]! = b := by tsrfact [e14]
  have f15 : (f .GPR)[15]! = p := by tsrfact [e15]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have ex : (G2.set! 0 (G2[0]! + G2[2]!))[0]! = BitVec.ofNat 64 (pos + 1 + cs.length) := by
    simp (disch := decide) only [vector_set!_getElem!_self, ← hgpr, f0, f2]
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  rw [show Functions.RAX = 0 from rfl, ex] at hrip
  by_cases hbig : 1073741799 < pos + 1 + cs.length
  · rw [if_pos ((tsm_ja _).2 (by simp; omega))] at hrip
    have g4 : (f .GPR)[4]! = sp - 216 := by tsrfact [f4]
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    xstep Hc; xstep Hc
    have hs8 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [g4]
    have h7c : (f .GPR)[7]! = 0x418a38#64 := by tsrfact []
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
    rw [ptsN_eq_bytes 8 (sp - 224) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406bb7#64 := ⟨_, rfl⟩
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals try (rw [hs8])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 224 := by tsrfact [hs8]
    have h7' : (f .GPR)[7]! = 0x418a38#64 := by tsrfact [h7c]
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 1792) 2 196 (by bv_omega)).1 $$ Hs
    ihave #Hmsg := tsm_lenMsg $$ HC
    unfold rtWorldL
    icases HW with ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩
    have hW := tsWx_ge nj
    have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (dqf := .discard) (fs := strLenMsg) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [h4c, h7', show sp - 224 - 1568 = sp - 1792 by bv_omega] at M
    iapply M $$ HC Hs Hos HS Hmsg Hbn Hd HΦ Hr
  rw [if_neg (fun h => hbig (by have := (tsm_ja _).1 h; simp at this; omega))] at hrip
  have g4 : (f .GPR)[4]! = sp - 216 := by tsrfact [f4]
  have g3 : (f .GPR)[3]! = s := by tsrfact [f3]
  have g2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by tsrfact [f2]
  have g12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [f12]
  have g13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [f13]
  have g14 : (f .GPR)[14]! = b := by tsrfact [f14]
  have g15 : (f .GPR)[15]! = p := by tsrfact [f15]
  clear hgpr
  have G3_12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := g12
  have G3_15 : (f .GPR)[15]! = p := g15
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (pos + 2) := by
    tsrfact [g12]
  have k4 : (f .GPR)[4]! = sp - 216 := by tsrfact [g4]
  have k3 : (f .GPR)[3]! = s := by tsrfact [g3]
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 cs.length := by tsrfact [g2]
  have k12 : (f .GPR)[12]! = G3[12]! := by tsrfact []
  have k15 : (f .GPR)[15]! = G3[15]! := by tsrfact []
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [g13]
  have k14 : (f .GPR)[14]! = b := by tsrfact [g14]
  iapply (tsa_grow (pm := pm) (dq := dq) (sp := sp) (s := s) (E := E) (Φ := Φ) (len := cs.length) (pos := pos)
    (R := iprop(bytesAt (sp - 208) rwPerm (qword (BitVec.ofNat 64 (pos + 1))) ∗ slots (sp - 200) 19 ∗
      tsFr E Φ sp ra dq' pm' Gr nj ∗ bytesAt (sp - 216) rwPerm (qword (BitVec.ofNat 64 i)) ∗
      ptsN s dq rwPerm 4 0 ∗ bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN s dq rwPerm 4 0 -∗ ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (s + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [s] -∗ rtWorld) ∗ joinSt (nj + 1)))
    G3 (by omega) _ rfl hcfg hrip k4 k14 k13 k3 k5 k2 k12 k15 hc0 hc1) $$ Ht HR HΦ %hpm Hc Hs Hr HW Hl Hm
    [H8 H19 Fr Hi H0 Hb Hcl HJ]
  · iframe; iapply slots_mv (by bv_omega) $$ H19
  iintro %f' %b' %cap' %bs' %⟨hcfg', hrip', h4', h14', h13', h3', h2', h12', h15', hcap', hc1'⟩ Hs Hr HW Hl Hm
    ⟨H8, H19, Fr, Hi, H0, Hb, Hcl, HJ⟩
  rw [G3_12] at h12'
  rw [G3_15] at h15'
  iapply (tsa_cat (pos := pos) (cap := cap') (i := i) (bs := bs') hpr' hsl hal hcfg' hrip' h4' h3' h2' h12' h13'
    h14' h15' (by omega) hc1' (by omega) hi NEXT) $$ HC HΦ Ha Hs Hr H8 H19 Fr Hi HW H0 Hl Hb Hcl HJ Hm

end heap
end SafeJIT.X86.Sep
