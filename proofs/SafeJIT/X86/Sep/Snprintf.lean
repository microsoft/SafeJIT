/-
`snprintf` in separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Snprintf
import SafeJIT.X86.Sep.VfprintfFprintf

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `snprintf`, `0x409c20`–`0x409d0f`. -/
def snCode : List Byte :=
  [0x55, 0x48, 0x89, 0xfd, 0x53, 0x48, 0x89, 0xf3, 0x48, 0x89, 0xd6, 0x48, 0x81, 0xec, 0xf8, 0x00,
   0x00, 0x00, 0x48, 0x89, 0x4c, 0x24, 0x58, 0x4c, 0x89, 0x44, 0x24, 0x60, 0x4c, 0x89, 0x4c, 0x24,
   0x68, 0x84, 0xc0, 0x74, 0x3d, 0x0f, 0x29, 0x44, 0x24, 0x70, 0x0f, 0x29, 0x8c, 0x24, 0x80, 0x00,
   0x00, 0x00, 0x0f, 0x29, 0x94, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x9c, 0x24, 0xa0, 0x00,
   0x00, 0x00, 0x0f, 0x29, 0xa4, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xac, 0x24, 0xc0, 0x00,
   0x00, 0x00, 0x0f, 0x29, 0xb4, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xbc, 0x24, 0xe0, 0x00,
   0x00, 0x00, 0x48, 0x8d, 0x54, 0x24, 0x08, 0x48, 0x8d, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0xc7,
   0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x8d, 0x7c, 0x24,
   0x20, 0x48, 0x8d, 0x44, 0x24, 0x40, 0x48, 0x89, 0x44, 0x24, 0x18, 0xc7, 0x44, 0x24, 0x0c, 0x30,
   0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x6c, 0x24,
   0x28, 0x48, 0x89, 0x5c, 0x24, 0x30, 0x48, 0xc7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00, 0xe8,
   0x0c, 0xf8, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x48, 0x85, 0xdb, 0x74, 0x10, 0x48, 0x8d,
   0x53, 0xff, 0x48, 0x39, 0xd8, 0x48, 0x0f, 0x42, 0xd0, 0xc6, 0x44, 0x15, 0x00, 0x00, 0x48, 0x3d,
   0xff, 0xff, 0xff, 0x7f, 0xba, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x47, 0xc2, 0x48, 0x81, 0xc4, 0xf8,
   0x00, 0x00, 0x00, 0x5b, 0x5d, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS]

theorem sn_code : textCode ⊢ codeAt 0x409c20#64 snCode := textCode_code (by decide +kernel)

omit G in
theorem sn_snOut {cap : Nat} {out ws rest : List Byte} (hws : ws.length = cap - 1)
    (hl : (ws ++ rest).length = cap) (hc : cap ≠ 0)
    (hpre : ∀ j, j < out.length → j < cap - 1 → ws.getD j 0 = out.getD j 0) :
    SnOut cap out ((ws ++ rest).set (min out.length (cap - 1)) 0) := by
  refine ⟨by simp only [List.length_set]; exact hl, fun j hj hjc => ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, hpre j hj hjc]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl

variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_spec.Stmt]

/-- `snprintf`'s postcondition. -/
abbrev snPost (sp : Addr) (Gr : Vector (BitVec 64) 16) (os : OS) (m : Nat) (dqf : DFrac) (pf : Perm)
    (fs : List Byte) (dqo : DFrac) (po : Perm) (O args : List (BitVec 64)) (ss : List StrR) : Regs → IP :=
  fun f' => iprop(∃ os' out ws,
    ⌜SameFds os os' ∧ out.length ≤ m ∧ (EObA fs args → (101#8 : Byte) ∈ out) ∧
      SnOut Gr[6]!.toNat out ws ∧ (f' .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32⌝ ∗
    slots (sp - 1568) 196 ∗ osIs os' ∗ bytesAt Gr[7]! rwPerm ws ∗
    bytesQ Gr[2]! dqf pf (fs ++ [0]) ∗ argsAt (sp + 8) dqo po O ∗ strsAt ss ∗
    bnAt eBn ∗ anyBytes eDig 780)

theorem cmovb_min (x c : BitVec 64) (hc : c ≠ 0) :
    (if BitVec.ofBool (x.usubOverflow c) = 1#1 then x else c + 18446744073709551615#64) =
      BitVec.ofNat 64 (min x.toNat (c.toNat - 1)) := by
  have hc' : c.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
  have hx := x.isLt
  have hcl := c.isLt
  by_cases h : x.toNat < c.toNat
  · rw [if_pos (by simp [BitVec.usubOverflow, h])]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.min_eq_left (by omega)]; omega
  · rw [if_neg (by simp [BitVec.usubOverflow, h])]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.min_eq_right (by omega), BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]; omega

theorem cmova_ret (x : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64
      (if BitVec.ofBool (x.usubOverflow 2147483647#64) = 0#1 ∧ BitVec.ofBool (x - 2147483647#64 == 0) = 0#1
        then 0xffffffff#32 else x.setWidth 32)) =
      BitVec.setWidth 32 (if 0x7fffffff < x.toNat then 0xffffffffffffffff#64 else x) := by
  have : (0x7fffffff < x.toNat) = (2147483647#64 < x) := by
    rw [BitVec.lt_def]; rfl
  simp only [this]; bv_decide

set_option maxHeartbeats 8000000 in
/-- `snprintf` after `__fmt` returns (`0x409cd4`): NUL-terminate, compute the result and return. -/
theorem sn_epi {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os os' : OS} {m : Nat} {dqf : DFrac} {pf : Perm}
    {fs : List Byte} {dqo : DFrac} {po : Perm} {R O args : List (BitVec 64)} {ss : List StrR}
    {ws0 out ws : List Byte} {c' : VaCur}
    (hpr' : pm'.r = true) (hsl : 1576 ≤ sp.toNat)
    (hcap : Gr[6]! ≠ 0) (hmc : m + Gr[6]!.toNat + 1 < 2 ^ 64) (hws0 : ws0.length = Gr[6]!.toNat)
    (hlen : out.length ≤ m) (hsd : SameFds os os') (hE : EObA fs args → (101#8 : Byte) ∈ out)
    (hwsl : ws.length = Gr[6]!.toNat - 1)
    (hpre : ∀ j, j < out.length → j < Gr[6]!.toNat - 1 → ws.getD j 0 = out.getD j 0)
    (hR : R.length = 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x409cd4#64)
    (e4 : (f .GPR)[4]! = sp - 264) (e3 : (f .GPR)[3]! = Gr[6]!) (e5 : (f .GPR)[5]! = Gr[7]!)
    (ecs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x409c20#64 snCode -∗ slots (sp - 1568) 162 -∗ word8 (sp - 272) -∗ word8 (sp - 264) -∗
      vaAt (sp - 256) (sp - 200) (sp + 8) c' (.own 1) rwPerm dqo po R O -∗
      ptsN (sp - 232) (.own 1) rwPerm 8 0#64 -∗ ptsN (sp - 224) (.own 1) rwPerm 8 Gr[7]! -∗
      ptsN (sp - 216) (.own 1) rwPerm 8 Gr[6]! -∗
      ptsN (sp - 208) (.own 1) rwPerm 8 (BitVec.ofNat 64 out.length) -∗ word8 (sp - 24) -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ osIs os' -∗
      bytesAt Gr[7]! rwPerm (ws ++ ws0.drop (Gr[6]!.toNat - 1)) -∗
      bytesQ Gr[2]! dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (snPost sp Gr os m dqf pf fs dqo po O args ss) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG2 : f .GPR = G2 at *
  iintro #Hc Hs Hra H264 HA H232 H224 H216 Hlen H24 H16 H8 Hos HW HB HSs Hbn Hd Hr K
  have hcn : Gr[6]!.toNat ≠ 0 := fun h => hcap (BitVec.eq_of_toNat_eq (by simpa using h))
  have hWl : (ws ++ ws0.drop (Gr[6]!.toNat - 1)).length = Gr[6]!.toNat := by
    simp only [List.length_append, List.length_drop]; omega
  rw [ptsN_eq_bytes 8 (sp - 208)]
  xstep Hc with Hlen (v := BitVec.ofNat 64 out.length)
  all_goals try rw [e4, show sp - 264 + 56#64 = sp - 208 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [if_neg (by rw [e3]; intro h; apply hcap; revert h; bv_decide)] at hrip
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 out.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have e3' : (f .GPR)[3]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3
  have e5' : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e5
  have e4' : (f .GPR)[4]! = sp - 264 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4
  have ecs' : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), ecs i hi]
  clear hgpr e3 e4 e5 ecs
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hol : out.length < 2 ^ 64 := by omega
  have e2 : (f .GPR)[2]! = BitVec.ofNat 64 (min out.length (Gr[6]!.toNat - 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e0, e3', cmovb_min _ _ hcap,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hol]
  have e5'' : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e5'
  have hk : min out.length (Gr[6]!.toNat - 1) < (ws ++ ws0.drop (Gr[6]!.toNat - 1)).length := by omega
  have hcap1 : Gr[6]!.toNat - 1 < 2 ^ 64 := by omega
  have e0'' : (f .GPR)[0]! = BitVec.ofNat 64 out.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e0
  have e4'' : (f .GPR)[4]! = sp - 264 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4'
  have ecs'' : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), ecs' i hi]
  clear hgpr e0 e4' ecs' e3' e5'
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with HW writes ((ws ++ ws0.drop (Gr[6]!.toNat - 1)).set (min out.length (Gr[6]!.toNat - 1)) 0)
  all_goals try rw [e5'', e2, BitVec.add_zero]
  all_goals try exact (huser _ hk).canonical
  all_goals try exact hdat.readable hfit rfl hk
  all_goals try exact hdat.writable hfit rfl hk
  all_goals try exact writes_store1 hk _
  all_goals try exact hdat.store1 (by omega) hk _
  xstep Hc
  xstep Hc
  have g2 : gpr32 f 2 = 0xffffffff#32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    try rfl
    try decide
  have g0 : gpr32 f 0 = (BitVec.ofNat 64 out.length).setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0'']
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[3]!]
  xstep Hc with H16 (v := Gr[3]!)
  all_goals try (rw [e4'', show (sp - 264 + 248#64 : BitVec 64) = sp - 16 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
  xstep Hc with H8 (v := Gr[5]!)
  all_goals try (rw [e4'', show (sp - 264 + 248#64 + 8 : BitVec 64) = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [e4'', show (sp - 264 + 248#64 + 8 + 8 : BitVec 64) = sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have er : (f .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g2, g0, show G4[Functions.RAX]! = G4[0]! from rfl, e0'', cmova_ret]
    simp only [pfRet, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hol]
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H8 := ptsN_of_bytes $$ H8
  ihave Hlen := ptsN_of_bytes $$ Hlen
  unfold vaAt
  ihave ⟨%-, Hgp, Hfp, Hov, Hrs, HR, HO⟩ := HA
  rw [ptsN_eq_bytes 4 (sp - 256), ptsN_eq_bytes 4 (sp - 256 + 4)]
  ihave Hh : slots (sp - 256) 1 $$ [Hgp Hfp]
  · iapply bytes_slots 1 _ (bytesOf 4 (BitVec.ofNat 32 c'.gp) ++ bytesOf 4 (BitVec.ofNat 32 c'.fp))
      (by simp [bytesOf_length])
    iapply (bytesQ_append _ _ _).2
    rw [bytesOf_length]; iframe Hgp; iexact Hfp
  ihave Hov := slots_of_ptsN $$ Hov
  ihave Hrs := slots_of_ptsN $$ Hrs
  ihave HR := argsAt_slots R _ $$ HR
  rw [hR]
  ihave Hra := slots_of_word $$ Hra
  ihave H264 := slots_of_word $$ H264
  ihave H24 := slots_of_word $$ H24
  ihave H232 := slots_of_ptsN $$ H232
  ihave H224 := slots_of_ptsN $$ H224
  ihave H216 := slots_of_ptsN $$ H216
  ihave Hlen := slots_of_ptsN $$ Hlen
  ihave H16 := slots_of_ptsN $$ H16
  ihave H8 := slots_of_ptsN $$ H8
  ihave Hs := slots_cat 162 1 (by bv_omega) $$ Hs Hra
  ihave Hs := slots_cat 163 1 (by bv_omega) $$ Hs H264
  ihave Hs := slots_cat 164 1 (by bv_omega) $$ Hs Hh
  ihave Hs := slots_cat 165 1 (by bv_omega) $$ Hs Hov
  ihave Hs := slots_cat 166 1 (by bv_omega) $$ Hs Hrs
  ihave Hs := slots_cat 167 1 (by bv_omega) $$ Hs H232
  ihave Hs := slots_cat 168 1 (by bv_omega) $$ Hs H224
  ihave Hs := slots_cat 169 1 (by bv_omega) $$ Hs H216
  ihave Hs := slots_cat 170 1 (by bv_omega) $$ Hs Hlen
  ihave Hs := slots_cat 171 22 (by bv_omega) $$ Hs HR
  ihave Hs := slots_cat 193 1 (by bv_omega) $$ Hs H24
  ihave Hs := slots_cat 194 1 (by bv_omega) $$ Hs H16
  ihave Hs := slots_cat 195 1 (by bv_omega) $$ Hs H8
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hs Hos HW HB HO HSs Hbn Hd] Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e4'']; bv_omega
  · intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact ecs'' _ (by simp)
  · iexists os', out, (ws ++ ws0.drop (Gr[6]!.toNat - 1)).set (min out.length (Gr[6]!.toNat - 1)) 0
    isplitr
    · ipureintro; exact ⟨hsd, hlen, hE, sn_snOut hwsl hWl hcn hpre, er⟩
    iframe

set_option maxHeartbeats 8000000 in
/-- `snprintf` from `0x409c82`: build the `va_list` and the sink, call `__fmt`, terminate and
return. -/
theorem sn_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm}
    {fs : List Byte} {dqo : DFrac} {po : Perm} {R O args : List (BitVec 64)} {ss : List StrR} {pm : Perm}
    {ws0 : List Byte}
    (hpr' : pm'.r = true) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hvaR : VaF R O fs ⟨24, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hcap : Gr[6]! ≠ 0) (hmc : m + Gr[6]!.toNat + 1 < 2 ^ 64)
    (hsl : 1576 ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hws0 : ws0.length = Gr[6]!.toNat)
    (hR : R.length = 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x409c82#64)
    (h4 : (f .GPR)[4]! = sp - 264) (h5 : (f .GPR)[5]! = Gr[7]!) (h3 : (f .GPR)[3]! = Gr[6]!)
    (h6 : (f .GPR)[6]! = Gr[2]!) (hcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x409c20#64 snCode -∗ □ fmtRo pm -∗ slots (sp - 1568) 162 -∗ word8 (sp - 272) -∗
      word8 (sp - 264) -∗ word8 (sp - 256) -∗ word8 (sp - 248) -∗ word8 (sp - 240) -∗ word8 (sp - 232) -∗
      word8 (sp - 224) -∗ word8 (sp - 216) -∗ word8 (sp - 208) -∗
      argsAt (sp - 200) (.own 1) rwPerm R -∗ word8 (sp - 24) -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ osIs os -∗ bytesAt Gr[7]! rwPerm ws0 -∗
      bytesQ Gr[2]! dqf pf (fs ++ [0]) -∗ argsAt (sp + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (snPost sp Gr os m dqf pf fs dqo po O args ss) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HR Hs Hra H264 H256 H248 H240 H232 H224 H216 H208 HA H24 H16 H8 Hos HW HB HO HSs Hbn Hd
    Hr K
  xstep Hc
  xstep Hc
  ihave H256 := slots_any 1 _ $$ [H256]
  · iapply slots_of_word $$ H256
  ihave ⟨%bs, %hbl, H256⟩ := fp_any_open $$ H256
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ : ∃ b1 b2 : List Byte, bs = b1 ++ b2 ∧ b1.length = 4 ∧ b2.length = 4 :=
    ⟨bs.take 4, bs.drop 4, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  ihave ⟨H256, H252⟩ := (bytesQ_append _ _ _).1 $$ H256
  rw [hb1, show sp - 256 + BitVec.ofNat 64 4 = sp - 252 by bv_omega]
  xstep Hc with H256 writes (bytesOf 4 (24#32))
  all_goals try (rw [h4, show sp - 264 + 8#64 = sp - 256 by bv_omega])
  · simpa using (huser 0 (by simp [hb1])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa [hb1] using writes_store (μ := μ) (a := sp - 256) (n := 4) 24#32
  · exact hdat.store hb1 (by decide) _
  · simp [hb1]
  ihave ⟨%w248, H248⟩ := H248
  rw [ptsN_eq_bytes 8 (sp - 248) w248]
  xstep Hc with H248 writes (bytesOf 8 (sp + 8))
  all_goals try (rw [h4, show sp - 264 + 16#64 = sp - 248 by bv_omega])
  all_goals try (rw [show sp - 264 + 272#64 = sp + 8 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%w240, H240⟩ := H240
  rw [ptsN_eq_bytes 8 (sp - 240) w240]
  xstep Hc with H240 writes (bytesOf 8 (sp - 200))
  all_goals try (rw [h4, show sp - 264 + 24#64 = sp - 240 by bv_omega])
  all_goals try (rw [show sp - 264 + 64#64 = sp - 200 by bv_omega])
  all_goals try mside
  xstep Hc with H252 writes (bytesOf 4 (48#32))
  all_goals try (rw [h4, show sp - 264 + 12#64 = sp - 252 by bv_omega])
  · simpa using (huser 0 (by simp [hb2])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa [hb2] using writes_store (μ := μ) (a := sp - 252) (n := 4) 48#32
  · exact hdat.store hb2 (by decide) _
  · simp [hb2]
  ihave ⟨%w232, H232⟩ := H232
  rw [ptsN_eq_bytes 8 (sp - 232) w232]
  xstep Hc with H232 writes (bytesOf 8 (0#64))
  all_goals try (rw [h4, show sp - 264 + 32#64 = sp - 232 by bv_omega])
  all_goals try mside
  ihave ⟨%w224, H224⟩ := H224
  rw [ptsN_eq_bytes 8 (sp - 224) w224]
  xstep Hc with H224 writes (bytesOf 8 Gr[7]!)
  all_goals try (rw [h4, show sp - 264 + 40#64 = sp - 224 by bv_omega])
  all_goals try rw [h5]
  all_goals try mside
  ihave ⟨%w216, H216⟩ := H216
  rw [ptsN_eq_bytes 8 (sp - 216) w216]
  xstep Hc with H216 writes (bytesOf 8 Gr[6]!)
  all_goals try (rw [h4, show sp - 264 + 48#64 = sp - 216 by bv_omega])
  all_goals try rw [h3]
  all_goals try mside
  ihave ⟨%w208, H208⟩ := H208
  rw [ptsN_eq_bytes 8 (sp - 208) w208]
  xstep Hc with H208 writes (bytesOf 8 (0#64))
  all_goals try (rw [h4, show sp - 264 + 56#64 = sp - 208 by bv_omega])
  all_goals try mside
  ihave ⟨%w272, Hra⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 272) w272]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409cd4#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 264 - 8 = sp - 272 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 272 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = sp - 232 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = sp - 256 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k : ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 4 → j ≠ 7 → (f .GPR)[j]! = G0[j]! := by
    intro j j0 j2 j4 j7; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j0.symm,
      vector_set!_getElem!_ne _ _ _ _ j2.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [k4]; bv_omega
  have hcn : Gr[6]!.toNat ≠ 0 := fun h => hcap (BitVec.eq_of_toNat_eq (by simpa using h))
  have M := fmt_spec (E := E) (Φ := Φ) (os := os) (acc := []) (r := m + Gr[6]!.toNat) (m := m)
    (dqf := dqf) (pf := pf) (fs := fs) (dqr := .own 1) (pr := rwPerm) (dqa := dqo) (pa := po)
    (rsa := sp - 200) (ov := sp + 8) (c := ⟨24, 48, 0⟩) (R := R) (O := O) (args := args) (ss := ss)
    (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hal' ‹pf.r = true› rfl hpo h0 (by omega)
    (by omega) hfs hpm hvaR hV
  rw [k4, k7, k2, k 6 (by decide) (by decide) (by decide) (by decide), h6,
    show sp - 272 - 1296 = sp - 1568 by bv_omega] at M
  ihave Hra : bytesQ (sp - 272) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  ihave ⟨HWa, HWb⟩ := (bytesQ_split ws0 (Gr[6]!.toNat - 1) Gr[7]!).1 $$ HW
  ihave H232 := ptsN_of_bytes $$ H232
  ihave H224 := ptsN_of_bytes $$ H224
  ihave H216 := ptsN_of_bytes $$ H216
  ihave H208 := ptsN_of_bytes $$ H208
  ihave ⟨H232a, H232b⟩ := (ptsN_halves 8 _ _).1 $$ H232
  ihave ⟨H224a, H224b⟩ := (ptsN_halves 8 _ _).1 $$ H224
  ihave ⟨H216a, H216b⟩ := (ptsN_halves 8 _ _).1 $$ H216
  iapply M $$ Ht HR Hs Hos [H232a H224a H216a H208 HWa] HB [H256 H252 H248 H240 HA HO] HSs Hbn Hd Hra
  · unfold sinkAt
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists 0
    isplitl [H232a]; · iexact H232a
    isplitl [H208]; · rw [show sp - 232 + 8 + 8 + 8 = sp - 208 by bv_omega]; iexact H208
    ileft
    isplitr; · ipureintro; rfl
    iexists Gr[7]!; iexists Gr[6]!; iexists ws0.take (Gr[6]!.toNat - 1)
    rw [show sp - 232 + 8 + 8 = sp - 216 by bv_omega, show sp - 232 + 8 = sp - 224 by bv_omega]
    isplitl [H224a]; · iexact H224a
    isplitl [H216a]; · iexact H216a
    isplitr
    · ipureintro
      refine ⟨by simp only [List.length_nil]; omega, by simp only [List.length_take, List.length_nil]; omega,
        fun j h _ => by simp at h⟩
    iexact HWa
  · unfold vaAt
    dsimp only
    isplitr; · ipureintro; simp [hR]
    rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes,
      show sp - 256 + 4 = sp - 252 by bv_omega, show sp - 256 + 8 + 8 = sp - 240 by bv_omega,
      show sp - 256 + 8 = sp - 248 by bv_omega, show sp + 8 + BitVec.ofNat 64 (8 * 0) = sp + 8 by bv_omega]
    iframe
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %c', %⟨hsd, hlen, hE⟩, Hs, Hos, Hk, HB, HA, HSs, Hbn, Hd⟩ Hra
  rw [hra1] at hrip2
  unfold sinkAt
  icases Hk with ⟨%-, %fp, Hfp, Hlen, HT⟩
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H232b $Hfp]
  subst efp
  icases HT with (⟨%-, %buf, %cap, %ws, Hbuf, Hcap, %⟨hl1, hws, hpre⟩, Hws⟩ | ⟨%h, -⟩)
  rotate_left
  · exact absurd rfl h
  rw [show sp - 232 + 8 + 8 + 8 = sp - 208 by bv_omega, show sp - 232 + 8 + 8 = sp - 216 by bv_omega,
    show sp - 232 + 8 = sp - 224 by bv_omega]
  ihave %eb := ptsN_agree 8 _ _ _ $$ [$H224b $Hbuf]
  ihave %ec := ptsN_agree 8 _ _ _ $$ [$H216b $Hcap]
  subst eb ec
  ihave H232 := (ptsN_halves 8 _ _).2 $$ [$H232b $Hfp]
  ihave H224 := (ptsN_halves 8 _ _).2 $$ [$H224b $Hbuf]
  ihave H216 := (ptsN_halves 8 _ _).2 $$ [$H216b $Hcap]
  have e4 : (f2 .GPR)[4]! = sp - 264 := by rw [h42]; bv_omega
  have e3 : (f2 .GPR)[3]! = Gr[6]! := by
    rw [hk2 3 (by decide), k 3 (by decide) (by decide) (by decide) (by decide), h3]
  have e5 : (f2 .GPR)[5]! = Gr[7]! := by
    rw [hk2 5 (by decide), k 5 (by decide) (by decide) (by decide) (by decide), h5]
  have ecs : ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hk2 i (by simp [calleeSaved]; omega), k i (by omega) (by omega) (by omega) (by omega), hcs i hi]
  clear hk2 h42 k hgpr
  simp only [List.nil_append] at hws hpre ⊢
  have hwsl : ws.length = Gr[6]!.toNat - 1 := by rw [hws]; omega
  rw [show min (Gr[6]!.toNat - 1) ws0.length = ws.length by omega]
  ihave HW := (bytesQ_append ws _ Gr[7]!).2 $$ [Hws HWb]
  · iframe Hws; iexact HWb
  have hWl : (ws ++ ws0.drop (Gr[6]!.toNat - 1)).length = Gr[6]!.toNat := by
    simp only [List.length_append, List.length_drop]; omega
  ihave Hra : word8 (sp - 272) $$ [Hra]
  · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  iapply (sn_epi hpr' hsl hcap hmc hws0 hlen hsd hE hwsl hpre hR hcfg2 hrip2 e4 e3 e5 ecs) $$ Hc Hs Hra H264 HA
    H232 H224 H216 Hlen H24 H16 H8 Hos HW HB HSs Hbn Hd Hr K

theorem argsAt3 {a : Addr} {v0 v1 v2 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 v1 ∗ ptsN (a + 16) (.own 1) rwPerm 8 v2 ⊢
      argsAt a (.own 1) rwPerm [v0, v1, v2] := by
  simp only [argsAt]
  rw [show a + 8 + 8 = a + 16 by bv_omega]
  iintro ⟨H0, H1, H2⟩; iframe H0 H1 H2

set_option maxHeartbeats 16000000 in
spec_holds snprintf_spec := by
  replace hrip : f .RIP = 0x409c20#64 := hrip
  have hva' : ∀ R : List (BitVec 64), R.length = 22 →
      (∀ i, 3 ≤ i → i < 6 → R.getD i 0 = (f .GPR)[[7, 6, 2, 1, 8, 9].getD i 0]!) →
      ((f .GPR)[0]!.setWidth 8 ≠ 0 → ∀ j, j < 8 → R.getD (6 + 2 * j) 0 = (f .ZMM)[j]!.extractLsb' 0 64) →
      VaF R O fs ⟨24, 48, 0⟩ args := fun R a b c => hva R ⟨a, b, c⟩
  clear hva
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR Hs Hos HW HB HO HSs Hbn Hd Hr K
  ihave #Hc := sn_code $$ Ht
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 195 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H16, -⟩ := slots_pick (b := sp - 16) 194 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H24, -⟩ := slots_pick (b := sp - 24) 193 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, HX⟩ := (slots_split (a := sp - 1568) (b := sp - 152) 177 16 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H160, -⟩ := slots_pick (b := sp - 160) 176 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H168, -⟩ := slots_pick (b := sp - 168) 175 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H176, -⟩ := slots_pick (b := sp - 176) 174 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H012⟩ := (slots_split (a := sp - 1568) (b := sp - 200) 171 3 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H208, -⟩ := slots_pick (b := sp - 208) 170 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H216, -⟩ := slots_pick (b := sp - 216) 169 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H224, -⟩ := slots_pick (b := sp - 224) 168 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H232, -⟩ := slots_pick (b := sp - 232) 167 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H240, -⟩ := slots_pick (b := sp - 240) 166 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H248, -⟩ := slots_pick (b := sp - 248) 165 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H256, -⟩ := slots_pick (b := sp - 256) 164 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H264, -⟩ := slots_pick (b := sp - 264) 163 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, Hra, -⟩ := slots_pick (b := sp - 272) 162 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨%w, H8⟩ := H8
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with H8 writes (bytesOf 8 Gr[5]!)
  all_goals try rw [hsp]
  all_goals try mside
  ihave H8 := ptsN_of_bytes $$ H8
  xstep Hc
  ihave ⟨%w, H16⟩ := H16
  rw [ptsN_eq_bytes 8 (sp - 16) w]
  xstep Hc with H16 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  ihave H16 := ptsN_of_bytes $$ H16
  xstep Hc
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 264 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rw [hsp]
    bv_omega
  have g5 : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g3 : (f .GPR)[3]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g6 : (f .GPR)[6]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 3 → j ≠ 6 → (f .GPR)[j]! = Gr[j]! := by
    intro j j4 j5 j3 j6; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j5.symm,
      vector_set!_getElem!_ne _ _ _ _ j3.symm, vector_set!_getElem!_ne _ _ _ _ j6.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w, H176⟩ := H176
  rw [ptsN_eq_bytes 8 (sp - 176) w]
  xstep Hc with H176 writes (bytesOf 8 G1[1]!)
  all_goals try rw [g4, show sp - 264 + 88#64 = sp - 176 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H168⟩ := H168
  rw [ptsN_eq_bytes 8 (sp - 168) w]
  xstep Hc with H168 writes (bytesOf 8 G1[8]!)
  all_goals try rw [g4, show sp - 264 + 96#64 = sp - 168 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H160⟩ := H160
  rw [ptsN_eq_bytes 8 (sp - 160) w]
  xstep Hc with H160 writes (bytesOf 8 G1[9]!)
  all_goals try rw [g4, show sp - 264 + 104#64 = sp - 160 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%W, %hW, H012⟩ := slots_argsAt 3 _ $$ H012
  ihave H176 := ptsN_of_bytes $$ H176
  ihave H168 := ptsN_of_bytes $$ H168
  ihave H160 := ptsN_of_bytes $$ H160
  ihave HGW := argsAt3 $$ [H176 H168 H160]
  · rw [show sp - 176 + 8 = sp - 168 by bv_omega, show sp - 176 + 16 = sp - 160 by bv_omega]
    iframe H176 H168 H160
  ihave HW6 := (argsAt_append _ _ _).2 $$ [H012 HGW]
  · rw [hW, show sp - 200 + BitVec.ofNat 64 (8 * 3) = sp - 176 by bv_omega]; iframe H012 HGW
  obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, W = [w0, w1, w2] := by
    rcases W with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hW; exact ⟨w0, w1, w2, rfl⟩
  have hgw : ∀ (X : List (BitVec 64)), ∀ i, 3 ≤ i → i < 6 →
      (([w0, w1, w2] ++ [G1[1]!, G1[8]!, G1[9]!]) ++ X).getD i 0 = Gr[[7, 6, 2, 1, 8, 9].getD i 0]! := by
    intro X i h3 h6
    rw [g 1 (by decide) (by decide) (by decide) (by decide), g 8 (by decide) (by decide) (by decide) (by decide),
      g 9 (by decide) (by decide) (by decide) (by decide)]
    rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl <;> rfl
  by_cases hz : G1[0]!.setWidth 8 = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    ihave ⟨%X, %hX, HX⟩ := slots_argsAt 16 _ $$ HX
    ihave HA := (argsAt_append _ _ _).2 $$ [HW6 HX]
    · rw [show sp - 200 + BitVec.ofNat 64 (8 * ([w0, w1, w2] ++ [G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 152 by simp; bv_omega]; iframe HW6 HX
    have hvaR := hva' _ (by simp [hX]) (hgw X)
      (fun h => absurd (by rw [← g 0 (by decide) (by decide) (by decide) (by decide)]; exact hz) h)
    iapply (sn_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hfs hpm hvaR hV hcap hmc hsl hal hws0
      (by simp [hX]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g5]) (by rw [hgpr, g3]) (by rw [hgpr, g6])
      (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rw [hgpr, g i (by omega) (by omega) (by omega) (by omega)])) $$ Ht Hc HR Hs Hra H264 H256 H248 H240
      H232 H224 H216 H208 HA H24 H16 H8 Hos HW HB HO HSs Hbn Hd Hr K
  · rw [if_neg (by revert hz; bv_decide)] at hrip
    ihave ⟨HX0, HX⟩ := (slots_split (a := sp - 152) (b := sp - 136) 2 14 (by bv_omega)).1 $$ HX
    ihave ⟨HX1, HX⟩ := (slots_split (a := sp - 136) (b := sp - 120) 2 12 (by bv_omega)).1 $$ HX
    ihave ⟨HX2, HX⟩ := (slots_split (a := sp - 120) (b := sp - 104) 2 10 (by bv_omega)).1 $$ HX
    ihave ⟨HX3, HX⟩ := (slots_split (a := sp - 104) (b := sp - 88) 2 8 (by bv_omega)).1 $$ HX
    ihave ⟨HX4, HX⟩ := (slots_split (a := sp - 88) (b := sp - 72) 2 6 (by bv_omega)).1 $$ HX
    ihave ⟨HX5, HX⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 4 (by bv_omega)).1 $$ HX
    ihave ⟨HX6, HX7⟩ := (slots_split (a := sp - 56) (b := sp - 40) 2 2 (by bv_omega)).1 $$ HX
    ihave ⟨%b0, %hb0, HX0⟩ := fp_any_open $$ [HX0]
    · iapply slots_any $$ HX0
    xstep Hc with HX0 writes (bytesOf 16 (Z[0]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 112#64 = sp - 152 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 152).toNat = sp.toNat - 152 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb0])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa [hb0] using writes_store (μ := μ) (a := sp - 152) (n := 16) (Z[0]!.extractLsb' 0 128)
    · exact hdat.store hb0 (by decide) _
    · simp [hb0]
    ihave ⟨%b1, %hb1, HX1⟩ := fp_any_open $$ [HX1]
    · iapply slots_any $$ HX1
    xstep Hc with HX1 writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 128#64 = sp - 136 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 136).toNat = sp.toNat - 136 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := sp - 136) (n := 16) (Z[1]!.extractLsb' 0 128)
    · exact hdat.store hb1 (by decide) _
    · simp [hb1]
    ihave ⟨%b2, %hb2, HX2⟩ := fp_any_open $$ [HX2]
    · iapply slots_any $$ HX2
    xstep Hc with HX2 writes (bytesOf 16 (Z[2]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 144#64 = sp - 120 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 120).toNat = sp.toNat - 120 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := sp - 120) (n := 16) (Z[2]!.extractLsb' 0 128)
    · exact hdat.store hb2 (by decide) _
    · simp [hb2]
    ihave ⟨%b3, %hb3, HX3⟩ := fp_any_open $$ [HX3]
    · iapply slots_any $$ HX3
    xstep Hc with HX3 writes (bytesOf 16 (Z[3]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 160#64 = sp - 104 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 104).toNat = sp.toNat - 104 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb3])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa [hb3] using writes_store (μ := μ) (a := sp - 104) (n := 16) (Z[3]!.extractLsb' 0 128)
    · exact hdat.store hb3 (by decide) _
    · simp [hb3]
    ihave ⟨%b4, %hb4, HX4⟩ := fp_any_open $$ [HX4]
    · iapply slots_any $$ HX4
    xstep Hc with HX4 writes (bytesOf 16 (Z[4]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 176#64 = sp - 88 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 88).toNat = sp.toNat - 88 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb4])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa [hb4] using writes_store (μ := μ) (a := sp - 88) (n := 16) (Z[4]!.extractLsb' 0 128)
    · exact hdat.store hb4 (by decide) _
    · simp [hb4]
    ihave ⟨%b5, %hb5, HX5⟩ := fp_any_open $$ [HX5]
    · iapply slots_any $$ HX5
    xstep Hc with HX5 writes (bytesOf 16 (Z[5]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 192#64 = sp - 72 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 72).toNat = sp.toNat - 72 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb5])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa [hb5] using writes_store (μ := μ) (a := sp - 72) (n := 16) (Z[5]!.extractLsb' 0 128)
    · exact hdat.store hb5 (by decide) _
    · simp [hb5]
    ihave ⟨%b6, %hb6, HX6⟩ := fp_any_open $$ [HX6]
    · iapply slots_any $$ HX6
    xstep Hc with HX6 writes (bytesOf 16 (Z[6]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 208#64 = sp - 56 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 56).toNat = sp.toNat - 56 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb6])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa [hb6] using writes_store (μ := μ) (a := sp - 56) (n := 16) (Z[6]!.extractLsb' 0 128)
    · exact hdat.store hb6 (by decide) _
    · simp [hb6]
    ihave ⟨%b7, %hb7, HX7⟩ := fp_any_open $$ [HX7]
    · iapply slots_any $$ HX7
    xstep Hc with HX7 writes (bytesOf 16 (Z[7]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 264 + 224#64 = sp - 40 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 40).toNat = sp.toNat - 40 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb7])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa [hb7] using writes_store (μ := μ) (a := sp - 40) (n := 16) (Z[7]!.extractLsb' 0 128)
    · exact hdat.store hb7 (by decide) _
    · simp [hb7]
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 0 (sp - 152) (sp - 152) (by simp) $$ [HX0]
    · isplitr; · simp only [xw, argsAt]; iempintro
      iexact HX0
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 1 (sp - 152) (sp - 136) (by bv_omega) $$ [HX HX1]
    · iframe HX; iexact HX1
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 2 (sp - 152) (sp - 120) (by bv_omega) $$ [HX HX2]
    · iframe HX; iexact HX2
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 3 (sp - 152) (sp - 104) (by bv_omega) $$ [HX HX3]
    · iframe HX; iexact HX3
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 4 (sp - 152) (sp - 88) (by bv_omega) $$ [HX HX4]
    · iframe HX; iexact HX4
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 5 (sp - 152) (sp - 72) (by bv_omega) $$ [HX HX5]
    · iframe HX; iexact HX5
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 6 (sp - 152) (sp - 56) (by bv_omega) $$ [HX HX6]
    · iframe HX; iexact HX6
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 7 (sp - 152) (sp - 40) (by bv_omega) $$ [HX HX7]
    · iframe HX; iexact HX7
    ihave HA := (argsAt_append _ _ _).2 $$ [HW6 HX]
    · rw [show sp - 200 + BitVec.ofNat 64 (8 * ([w0, w1, w2] ++ [G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 152 by simp; bv_omega]; iframe HW6 HX
    have hvaR := hva' ([w0, w1, w2] ++ [G1[1]!, G1[8]!, G1[9]!] ++ xw (fun j => Z[j]!.extractLsb' 0 128) 8) (by simp [xw_length]) (hgw _) (fun _ j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xw, ext_lo])
    iapply (sn_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hfs hpm hvaR hV hcap hmc hsl hal hws0
      (by simp [xw_length]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g5]) (by rw [hgpr, g3]) (by rw [hgpr, g6])
      (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rw [hgpr, g i (by omega) (by omega) (by omega) (by omega)])) $$ Ht Hc HR Hs Hra H264 H256 H248 H240
      H232 H224 H216 H208 HA H24 H16 H8 Hos HW HB HO HSs Hbn Hd Hr K

end SafeJIT.X86.Sep
