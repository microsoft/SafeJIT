/-
`sprintf` in separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Snprintf

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `sprintf`, `0x409d10`–`0x409dff`. -/
def sprCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0x48, 0x81, 0xec, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x54, 0x24, 0x50,
   0x48, 0x89, 0x4c, 0x24, 0x58, 0x4c, 0x89, 0x44, 0x24, 0x60, 0x4c, 0x89, 0x4c, 0x24, 0x68, 0x84,
   0xc0, 0x74, 0x3d, 0x0f, 0x29, 0x44, 0x24, 0x70, 0x0f, 0x29, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00,
   0x0f, 0x29, 0x94, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x9c, 0x24, 0xa0, 0x00, 0x00, 0x00,
   0x0f, 0x29, 0xa4, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xac, 0x24, 0xc0, 0x00, 0x00, 0x00,
   0x0f, 0x29, 0xb4, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xbc, 0x24, 0xe0, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x54, 0x24, 0x08, 0x48, 0x8d, 0x7c, 0x24, 0x20, 0x66, 0x0f, 0x6f, 0x05, 0x1e, 0xf4,
   0x00, 0x00, 0xc7, 0x44, 0x24, 0x08, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x84, 0x24, 0x00, 0x01,
   0x00, 0x00, 0xc7, 0x44, 0x24, 0x0c, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48,
   0x8d, 0x44, 0x24, 0x40, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00,
   0x00, 0x00, 0x48, 0x89, 0x5c, 0x24, 0x28, 0x0f, 0x29, 0x44, 0x24, 0x30, 0xe8, 0x1f, 0xf7, 0xff,
   0xff, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x48, 0x83, 0xf8, 0xff, 0x75, 0x14, 0xc6, 0x43, 0xfe, 0x00,
   0x48, 0x81, 0xc4, 0xf0, 0x00, 0x00, 0x00, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x5b, 0xc3, 0x66, 0x90,
   0xc6, 0x04, 0x03, 0x00, 0x48, 0x3d, 0xff, 0xff, 0xff, 0x7f, 0x77, 0xe4, 0x48, 0x81, 0xc4, 0xf0,
   0x00, 0x00, 0x00, 0x5b, 0xc3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS]

theorem spr_code : textCode ⊢ codeAt 0x409d10#64 sprCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_spec.Stmt]

/-- `sprintf`'s postcondition. -/
abbrev sprPost (sp : Addr) (Gr : Vector (BitVec 64) 16) (os : OS) (m : Nat) (dqf : DFrac) (pf : Perm)
    (fs : List Byte) (dqo : DFrac) (po : Perm) (O args : List (BitVec 64)) (ss : List StrR) : Regs → IP :=
  fun f' => iprop(∃ os' out ws,
    ⌜SameFds os os' ∧ out.length ≤ m ∧ (EObA fs args → (101#8 : Byte) ∈ out) ∧
      SnOut (m + 1) out ws ∧ (f' .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32⌝ ∗
    slots (sp - 1552) 194 ∗ osIs os' ∗ bytesAt Gr[7]! rwPerm ws ∗
    bytesQ Gr[6]! dqf pf (fs ++ [0]) ∗ argsAt (sp + 8) dqo po O ∗ strsAt ss ∗
    bnAt eBn ∗ anyBytes eDig 780)

set_option maxHeartbeats 8000000 in
/-- `sprintf` after `__fmt` returns (`0x409dc1`): NUL-terminate, compute the result and return. -/
theorem spr_epi {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os os' : OS} {m : Nat} {dqf : DFrac} {pf : Perm}
    {fs : List Byte} {dqo : DFrac} {po : Perm} {R O args : List (BitVec 64)} {ss : List StrR}
    {ws0 out ws : List Byte} {c' : VaCur}
    (hpr' : pm'.r = true) (hsl : 1560 ≤ sp.toNat) (hm : m + 2 < 2 ^ 64) (hws0 : ws0.length = m + 1)
    (hlen : out.length ≤ m) (hsd : SameFds os os') (hE : EObA fs args → (101#8 : Byte) ∈ out)
    (hwsl : ws.length = m) (hpre : ∀ j, j < out.length → j < m → ws.getD j 0 = out.getD j 0)
    (hR : R.length = 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x409dc1#64)
    (e4 : (f .GPR)[4]! = sp - 248) (e3 : (f .GPR)[3]! = Gr[7]!)
    (ecs : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x409d10#64 sprCode -∗ slots (sp - 1552) 162 -∗ word8 (sp - 256) -∗ word8 (sp - 248) -∗
      vaAt (sp - 240) (sp - 184) (sp + 8) c' (.own 1) rwPerm dqo po R O -∗
      ptsN (sp - 216) (.own 1) rwPerm 8 0#64 -∗ ptsN (sp - 208) (.own 1) rwPerm 8 Gr[7]! -∗
      ptsN (sp - 200) (.own 1) rwPerm 8 0xffffffffffffffff#64 -∗
      ptsN (sp - 192) (.own 1) rwPerm 8 (BitVec.ofNat 64 out.length) -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗ osIs os' -∗
      bytesAt Gr[7]! rwPerm (ws ++ ws0.drop m) -∗
      bytesQ Gr[6]! dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (sprPost sp Gr os m dqf pf fs dqo po O args ss) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG2 : f .GPR = G2 at *
  iintro #Hc Hs Hra H248 HA H216 H208 H200 Hlen H8 Hos HW HB HSs Hbn Hd Hr K
  have hWl : (ws ++ ws0.drop m).length = m + 1 := by
    simp only [List.length_append, List.length_drop]; omega
  have hol : out.length < 2 ^ 64 := by omega
  rw [ptsN_eq_bytes 8 (sp - 192)]
  xstep Hc with Hlen (v := BitVec.ofNat 64 out.length)
  all_goals try rw [e4, show sp - 248 + 56#64 = sp - 192 by bv_omega]
  all_goals try mside
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 out.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have e3' : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3
  have e4' : (f .GPR)[4]! = sp - 248 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4
  have ecs' : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), ecs i hi]
  clear hgpr e3 e4 ecs
  generalize hG3 : f .GPR = G3 at *
  have hx : G3[Functions.RAX]! ≠ 0xffffffffffffffff#64 := by
    rw [show G3[Functions.RAX]! = G3[0]! from rfl, e0]; intro h
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hol] at this; omega
  xstep Hc
  xstep Hc
  rw [show G3[Functions.RAX]! = G3[0]! from rfl] at hx
  have hc : BitVec.ofBool (G3[0]! - 18446744073709551615#64 == 0) = 0#1 := by
    revert hx; generalize G3[0]! = x; bv_decide
  rw [if_pos hc] at hrip
  have e0f : (f .GPR)[0]! = BitVec.ofNat 64 out.length := by
    first | exact e0 | (rw [hgpr]; exact e0) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e0)
  have e3f : (f .GPR)[3]! = Gr[7]! := by
    first | exact e3' | (rw [hgpr]; exact e3') | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3')
  have e4f : (f .GPR)[4]! = sp - 248 := by
    first | exact e4' | (rw [hgpr]; exact e4') | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4')
  have ecsf : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    first
      | exact ecs' i hi
      | (rw [hgpr]; exact ecs' i hi)
      | (have hi' := hi
         simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
         rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), ecs' i hi])
  clear e0 e3' e4' ecs' hx
  try clear hgpr
  generalize hG4 : f .GPR = G4 at *
  have hk : out.length < (ws ++ ws0.drop m).length := by omega
  xstep Hc with HW writes ((ws ++ ws0.drop m).set out.length 0)
  all_goals try rw [e3f, e0f]
  all_goals try rw [BitVec.add_zero]
  all_goals try exact (huser _ hk).canonical
  all_goals try exact hdat.readable hfit rfl hk
  all_goals try exact hdat.writable hfit rfl hk
  all_goals try exact writes_store1 hk _
  all_goals try exact hdat.store1 (by omega) hk _
  ihave Hlen := ptsN_of_bytes $$ Hlen
  unfold vaAt
  ihave ⟨%-, Hgp, Hfp, Hov, Hrs, HR, HO⟩ := HA
  rw [ptsN_eq_bytes 4 (sp - 240), ptsN_eq_bytes 4 (sp - 240 + 4)]
  ihave Hh : slots (sp - 240) 1 $$ [Hgp Hfp]
  · iapply bytes_slots 1 _ (bytesOf 4 (BitVec.ofNat 32 c'.gp) ++ bytesOf 4 (BitVec.ofNat 32 c'.fp))
      (by simp [bytesOf_length])
    iapply (bytesQ_append _ _ _).2
    rw [bytesOf_length]; iframe Hgp; iexact Hfp
  ihave Hov := slots_of_ptsN $$ Hov
  ihave Hrs := slots_of_ptsN $$ Hrs
  ihave HR := argsAt_slots R _ $$ HR
  rw [hR]
  ihave Hra := slots_of_word $$ Hra
  ihave H248 := slots_of_word $$ H248
  ihave H216 := slots_of_ptsN $$ H216
  ihave H208 := slots_of_ptsN $$ H208
  ihave H200 := slots_of_ptsN $$ H200
  ihave Hlen := slots_of_ptsN $$ Hlen
  ihave Hs := slots_cat 162 1 (by bv_omega) $$ Hs Hra
  ihave Hs := slots_cat 163 1 (by bv_omega) $$ Hs H248
  ihave Hs := slots_cat 164 1 (by bv_omega) $$ Hs Hh
  ihave Hs := slots_cat 165 1 (by bv_omega) $$ Hs Hov
  ihave Hs := slots_cat 166 1 (by bv_omega) $$ Hs Hrs
  ihave Hs := slots_cat 167 1 (by bv_omega) $$ Hs H216
  ihave Hs := slots_cat 168 1 (by bv_omega) $$ Hs H208
  ihave Hs := slots_cat 169 1 (by bv_omega) $$ Hs H200
  ihave Hs := slots_cat 170 1 (by bv_omega) $$ Hs Hlen
  ihave Hs := slots_cat 171 22 (by bv_omega) $$ Hs HR
  have hso : SnOut (m + 1) out ((ws ++ ws0.drop m).set out.length 0) := by
    have := sn_snOut (cap := m + 1) (out := out) (rest := ws0.drop m) (by omega) hWl (by omega)
      (fun j h1 h2 => hpre j h1 (by omega))
    rwa [show min out.length (m + 1 - 1) = out.length by omega] at this
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hc
  · have hgt : 2147483647#64 < G4[0]! := by
      try rw [show G4[Functions.RAX]! = G4[0]! from rfl] at hc
      revert hc; generalize G4[0]! = x; bv_decide
    rw [e0f] at hgt
    have hgt' : 0x7fffffff < out.length := by
      simpa [BitVec.lt_def, Nat.mod_eq_of_lt hol] using hgt
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 8) Gr[3]!]
    xstep Hc with H8 (v := Gr[3]!)
    all_goals try (rw [e4f, show (sp - 248 + 240#64 : BitVec 64) = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc with Hr (v := ra)
    all_goals try (rw [e4f, show (sp - 248 + 240#64 + 8 : BitVec 64) = sp by bv_omega])
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have er : (f .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      unfold pfRet; rw [if_pos hgt']; decide
    ihave H8 := ptsN_of_bytes $$ H8
    ihave H8 := slots_of_ptsN $$ H8
    ihave Hs := slots_cat 193 1 (by bv_omega) $$ Hs H8
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hs Hos HW HB HO HSs Hbn Hd] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e4f]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ecsf _ (by simp)
    · iexists os', out, (ws ++ ws0.drop m).set out.length 0
      isplitr
      · ipureintro; exact ⟨hsd, hlen, hE, hso, er⟩
      iframe
  · have hgt : ¬ 2147483647#64 < G4[0]! := by
      try rw [show G4[Functions.RAX]! = G4[0]! from rfl] at hc
      revert hc; generalize G4[0]! = x; bv_decide
    rw [e0f] at hgt
    have hgt' : ¬ 0x7fffffff < out.length := by
      simpa [BitVec.lt_def, Nat.mod_eq_of_lt hol] using hgt
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 8) Gr[3]!]
    xstep Hc with H8 (v := Gr[3]!)
    all_goals try (rw [e4f, show (sp - 248 + 240#64 : BitVec 64) = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc with Hr (v := ra)
    all_goals try (rw [e4f, show (sp - 248 + 240#64 + 8 : BitVec 64) = sp by bv_omega])
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have er : (f .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      unfold pfRet; rw [if_neg hgt']
      first | rw [e0f] | rw [show G4[Functions.RAX]! = G4[0]! from rfl, e0f]
    ihave H8 := ptsN_of_bytes $$ H8
    ihave H8 := slots_of_ptsN $$ H8
    ihave Hs := slots_cat 193 1 (by bv_omega) $$ Hs H8
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hs Hos HW HB HO HSs Hbn Hd] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e4f]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ecsf _ (by simp)
    · iexists os', out, (ws ++ ws0.drop m).set out.length 0
      isplitr
      · ipureintro; exact ⟨hsd, hlen, hE, hso, er⟩
      iframe

/-- `sprintf`'s `.rodata` constant as an XMM value. -/
def spr16 : BitVec 128 := 0x0000000000000000ffffffffffffffff#128

theorem xmm0_lo' {n : Nat} (z : Vector (BitVec 512) n) (hn : 0 < n) (v : BitVec 128) :
    ((z.set! 0 (setXmm z[0]! v))[0]!).extractLsb' 0 128 = v := by
  rw [vector_set!_getElem!_self _ _ _ hn]
  unfold setXmm
  generalize z[0]! = a
  bv_decide

theorem spr16_le :
    (leBytes 16 fun j => (bytesOf 8 0xffffffffffffffff#64 ++ bytesOf 8 0#64).getD j 0) = spr16 := by decide

theorem spr16_bytes : bytesOf 16 spr16 = bytesOf 8 0xffffffffffffffff#64 ++ bytesOf 8 0#64 := by decide

set_option maxHeartbeats 8000000 in
/-- `sprintf` from `0x409d70`: build the `va_list` and the buffer sink and call `__fmt`. -/
theorem spr_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm}
    {fs : List Byte} {dqo : DFrac} {po : Perm} {R O args : List (BitVec 64)} {ss : List StrR} {pm : Perm}
    {ws0 : List Byte}
    (hpr' : pm'.r = true) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hvaR : VaF R O fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hm : m + 2 < 2 ^ 64) (hsl : 1560 ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hws0 : ws0.length = m + 1)
    (hR : R.length = 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x409d70#64)
    (h4 : (f .GPR)[4]! = sp - 248) (h3 : (f .GPR)[3]! = Gr[7]!)
    (h6 : (f .GPR)[6]! = Gr[6]!) (hcs : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x409d10#64 sprCode -∗ □ fmtRo pm -∗
      □ bytesQ &rodata+0x11a0#64 .discard pm (bytesOf 8 0xffffffffffffffff#64 ++ bytesOf 8 0#64) -∗
      slots (sp - 1552) 162 -∗ word8 (sp - 256) -∗
      word8 (sp - 248) -∗ word8 (sp - 240) -∗ word8 (sp - 232) -∗ word8 (sp - 224) -∗ word8 (sp - 216) -∗
      word8 (sp - 208) -∗ slots (sp - 200) 2 -∗
      argsAt (sp - 184) (.own 1) rwPerm R -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗
      osIs os -∗ bytesAt Gr[7]! rwPerm ws0 -∗
      bytesQ Gr[6]! dqf pf (fs ++ [0]) -∗ argsAt (sp + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (sprPost sp Gr os m dqf pf fs dqo po O args ss) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HR #Hro Hs Hra H248 H240 H232 H224 H216 H208 H200 HA H8 Hos HW HB HO HSs Hbn Hd Hr K
  xstep Hc
  xstep Hc
  generalize hZ0 : f .ZMM = Z0 at *
  xstep Hc with Hro (v := leBytes 16 fun j => (bytesOf 8 0xffffffffffffffff#64 ++ bytesOf 8 0#64).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp [bytesOf_length]))
  all_goals try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp [bytesOf_length]))
  rw [spr16_le] at hzmm
  have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = spr16 := by rw [hzmm]; exact xmm0_lo' _ (by decide) _
  clear hzmm
  ihave H240 := slots_any 1 _ $$ [H240]
  · iapply slots_of_word $$ H240
  ihave ⟨%bs, %hbl, H240⟩ := fp_any_open $$ H240
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ : ∃ b1 b2 : List Byte, bs = b1 ++ b2 ∧ b1.length = 4 ∧ b2.length = 4 :=
    ⟨bs.take 4, bs.drop 4, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  ihave ⟨H240, H236⟩ := (bytesQ_append _ _ _).1 $$ H240
  rw [hb1, show sp - 240 + BitVec.ofNat 64 4 = sp - 236 by bv_omega]
  xstep Hc with H240 writes (bytesOf 4 (16#32))
  all_goals try (rw [h4, show sp - 248 + 8#64 = sp - 240 by bv_omega])
  · simpa using (huser 0 (by simp [hb1])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa [hb1] using writes_store (μ := μ) (a := sp - 240) (n := 4) 16#32
  · exact hdat.store hb1 (by decide) _
  · simp [hb1]
  xstep Hc
  xstep Hc with H236 writes (bytesOf 4 (48#32))
  all_goals try (rw [h4, show sp - 248 + 12#64 = sp - 236 by bv_omega])
  · simpa using (huser 0 (by simp [hb2])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa [hb2] using writes_store (μ := μ) (a := sp - 236) (n := 4) 48#32
  · exact hdat.store hb2 (by decide) _
  · simp [hb2]
  ihave ⟨%w232, H232⟩ := H232
  rw [ptsN_eq_bytes 8 (sp - 232) w232]
  xstep Hc with H232 writes (bytesOf 8 (sp + 8))
  all_goals try (rw [h4, show sp - 248 + 16#64 = sp - 232 by bv_omega])
  all_goals try (rw [show sp - 248 + 256#64 = sp + 8 by bv_omega])
  all_goals try mside
  xstep Hc
  ihave ⟨%w224, H224⟩ := H224
  rw [ptsN_eq_bytes 8 (sp - 224) w224]
  xstep Hc with H224 writes (bytesOf 8 (sp - 184))
  all_goals try (rw [h4, show sp - 248 + 24#64 = sp - 224 by bv_omega])
  all_goals try (rw [show sp - 248 + 64#64 = sp - 184 by bv_omega])
  all_goals try mside
  ihave ⟨%w216, H216⟩ := H216
  rw [ptsN_eq_bytes 8 (sp - 216) w216]
  xstep Hc with H216 writes (bytesOf 8 (0#64))
  all_goals try (rw [h4, show sp - 248 + 32#64 = sp - 216 by bv_omega])
  all_goals try mside
  ihave ⟨%w208, H208⟩ := H208
  rw [ptsN_eq_bytes 8 (sp - 208) w208]
  xstep Hc with H208 writes (bytesOf 8 Gr[7]!)
  all_goals try (rw [h4, show sp - 248 + 40#64 = sp - 208 by bv_omega])
  all_goals try rw [h3]
  all_goals try mside
  ihave ⟨%b0, %hb0, H200⟩ := fp_any_open $$ [H200]
  · iapply slots_any $$ H200
  xstep Hc with H200 writes (bytesOf 16 spr16)
  all_goals try rw [hx]
  all_goals try rw [h4, show sp - 248 + 48#64 = sp - 200 by bv_omega]
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
    have : (sp - 200).toNat = sp.toNat - 200 := by bv_omega
    rw [this]; simp; omega
  · simpa using (huser 0 (by simp [hb0])).canonical
  · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb0])
  · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb0])
  · simpa [hb0] using writes_store (μ := μ) (a := sp - 200) (n := 16) spr16
  · exact hdat.store hb0 (by decide) _
  · simp [hb0]
  rw [spr16_bytes]
  ihave ⟨H200, H192⟩ := (bytesQ_append _ _ _).1 $$ H200
  rw [bytesOf_length, show sp - 200 + BitVec.ofNat 64 8 = sp - 192 by bv_omega]
  ihave H200 := ptsN_of_bytes $$ H200
  ihave H192 := ptsN_of_bytes $$ H192
  ihave ⟨%w256, Hra⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 256) w256]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409dc1#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 248 - 8 = sp - 256 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 256 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = sp - 240 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k : ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 4 → j ≠ 7 → (f .GPR)[j]! = G0[j]! := by
    intro j j0 j2 j4 j7; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j0.symm,
      vector_set!_getElem!_ne _ _ _ _ j2.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [k4]; bv_omega
  have hcv : (0xffffffffffffffff#64 : BitVec 64).toNat = 18446744073709551615 := by simp
  have M := fmt_spec (E := E) (Φ := Φ) (os := os) (acc := []) (r := m) (m := m)
    (dqf := dqf) (pf := pf) (fs := fs) (dqr := .own 1) (pr := rwPerm) (dqa := dqo) (pa := po)
    (rsa := sp - 184) (ov := sp + 8) (c := ⟨16, 48, 0⟩) (R := R) (O := O) (args := args) (ss := ss)
    (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hal' ‹pf.r = true› rfl hpo h0 (by omega)
    (by omega) hfs hpm hvaR hV
  rw [k4, k7, k2, k 6 (by decide) (by decide) (by decide) (by decide), h6,
    show sp - 256 - 1296 = sp - 1552 by bv_omega] at M
  ihave Hra : bytesQ (sp - 256) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  ihave ⟨HWa, HWb⟩ := (bytesQ_split ws0 m Gr[7]!).1 $$ HW
  ihave H216 := ptsN_of_bytes $$ H216
  ihave H208 := ptsN_of_bytes $$ H208
  ihave ⟨H216a, H216b⟩ := (ptsN_halves 8 _ _).1 $$ H216
  ihave ⟨H208a, H208b⟩ := (ptsN_halves 8 _ _).1 $$ H208
  ihave ⟨H200a, H200b⟩ := (ptsN_halves 8 _ _).1 $$ H200
  iapply M $$ Ht HR Hs Hos [H216a H208a H200a H192 HWa] HB [H240 H236 H232 H224 HA HO] HSs Hbn Hd Hra
  · unfold sinkAt
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists 0
    isplitl [H216a]; · iexact H216a
    isplitl [H192]; · rw [show sp - 216 + 8 + 8 + 8 = sp - 192 by bv_omega]; iexact H192
    ileft
    isplitr; · ipureintro; rfl
    iexists Gr[7]!; iexists 0xffffffffffffffff#64; iexists ws0.take m
    rw [show sp - 216 + 8 + 8 = sp - 200 by bv_omega, show sp - 216 + 8 = sp - 208 by bv_omega]
    isplitl [H208a]; · iexact H208a
    isplitl [H200a]; · iexact H200a
    isplitr
    · ipureintro
      refine ⟨by simp only [List.length_nil]; omega, by simp only [List.length_take, List.length_nil, hcv]; omega,
        fun j h _ => by simp at h⟩
    iexact HWa
  · unfold vaAt
    dsimp only
    isplitr; · ipureintro; simp [hR]
    rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes,
      show sp - 240 + 4 = sp - 236 by bv_omega, show sp - 240 + 8 + 8 = sp - 224 by bv_omega,
      show sp - 240 + 8 = sp - 232 by bv_omega, show sp + 8 + BitVec.ofNat 64 (8 * 0) = sp + 8 by bv_omega]
    iframe
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %c', %⟨hsd, hlen, hE⟩, Hs, Hos, Hk, HB, HA, HSs, Hbn, Hd⟩ Hra
  rw [hra1] at hrip2
  unfold sinkAt
  icases Hk with ⟨%-, %fp, Hfp, Hlen, HT⟩
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H216b $Hfp]
  subst efp
  icases HT with (⟨%-, %buf, %cap, %ws, Hbuf, Hcap, %⟨hl1, hws, hpre⟩, Hws⟩ | ⟨%h, -⟩)
  rotate_left
  · exact absurd rfl h
  rw [show sp - 216 + 8 + 8 + 8 = sp - 192 by bv_omega, show sp - 216 + 8 + 8 = sp - 200 by bv_omega,
    show sp - 216 + 8 = sp - 208 by bv_omega]
  ihave %eb := ptsN_agree 8 _ _ _ $$ [$H208b $Hbuf]
  ihave %ec := ptsN_agree 8 _ _ _ $$ [$H200b $Hcap]
  subst eb ec
  ihave H216 := (ptsN_halves 8 _ _).2 $$ [$H216b $Hfp]
  ihave H208 := (ptsN_halves 8 _ _).2 $$ [$H208b $Hbuf]
  ihave H200 := (ptsN_halves 8 _ _).2 $$ [$H200b $Hcap]
  have e4 : (f2 .GPR)[4]! = sp - 248 := by rw [h42]; bv_omega
  have e3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hk2 3 (by decide), k 3 (by decide) (by decide) (by decide) (by decide), h3]
  have ecs : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hk2 i (by simp [calleeSaved]; omega), k i (by omega) (by omega) (by omega) (by omega), hcs i hi]
  clear hk2 h42 k hgpr
  simp only [List.nil_append] at hws hpre ⊢
  have hwsl : ws.length = m := by rw [hws, hcv]; omega
  rw [show min m ws0.length = ws.length by omega]
  ihave HW := (bytesQ_append ws _ Gr[7]!).2 $$ [Hws HWb]
  · iframe Hws; iexact HWb
  ihave Hra : word8 (sp - 256) $$ [Hra]
  · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword ra1]; iexact Hra
  iapply (spr_epi hpr' hsl hm hws0 hlen hsd hE hwsl (fun j h1 h2 => hpre j h1 (by rw [hcv]; omega)) hR
    hcfg2 hrip2 e4 e3 ecs) $$ Hc Hs Hra H248 HA H216 H208 H200 Hlen H8 Hos HW HB HSs Hbn Hd Hr K

set_option maxHeartbeats 16000000 in
spec_holds sprintf_spec := by
  replace hrip : f .RIP = 0x409d10#64 := hrip
  have hva' : ∀ R : List (BitVec 64), R.length = 22 →
      (∀ i, 2 ≤ i → i < 6 → R.getD i 0 = (f .GPR)[[7, 6, 2, 1, 8, 9].getD i 0]!) →
      ((f .GPR)[0]!.setWidth 8 ≠ 0 → ∀ j, j < 8 → R.getD (6 + 2 * j) 0 = (f .ZMM)[j]!.extractLsb' 0 64) →
      VaF R O fs ⟨16, 48, 0⟩ args := fun R a b c => hva R ⟨a, b, c⟩
  clear hva
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR #Hro Hs Hos HW HB HO HSs Hbn Hd Hr K
  ihave #Hc := spr_code $$ Ht
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 193 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, HX⟩ := (slots_split (a := sp - 1552) (b := sp - 136) 177 16 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H144, -⟩ := slots_pick (b := sp - 144) 176 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H152, -⟩ := slots_pick (b := sp - 152) 175 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H160, -⟩ := slots_pick (b := sp - 160) 174 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H168, -⟩ := slots_pick (b := sp - 168) 173 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H01⟩ := (slots_split (a := sp - 1552) (b := sp - 184) 171 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H200⟩ := (slots_split (a := sp - 1552) (b := sp - 200) 169 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H208, -⟩ := slots_pick (b := sp - 208) 168 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H216, -⟩ := slots_pick (b := sp - 216) 167 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H224, -⟩ := slots_pick (b := sp - 224) 166 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H232, -⟩ := slots_pick (b := sp - 232) 165 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H240, -⟩ := slots_pick (b := sp - 240) 164 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H248, -⟩ := slots_pick (b := sp - 248) 163 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, Hra, -⟩ := slots_pick (b := sp - 256) 162 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨%w, H8⟩ := H8
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with H8 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp]
  all_goals try mside
  ihave H8 := ptsN_of_bytes $$ H8
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 248 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rw [hsp]
    bv_omega
  have g3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 4 → j ≠ 3 → (f .GPR)[j]! = Gr[j]! := by
    intro j j4 j3; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j3.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w, H168⟩ := H168
  rw [ptsN_eq_bytes 8 (sp - 168) w]
  xstep Hc with H168 writes (bytesOf 8 G1[2]!)
  all_goals try rw [g4, show sp - 248 + 80#64 = sp - 168 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H160⟩ := H160
  rw [ptsN_eq_bytes 8 (sp - 160) w]
  xstep Hc with H160 writes (bytesOf 8 G1[1]!)
  all_goals try rw [g4, show sp - 248 + 88#64 = sp - 160 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H152⟩ := H152
  rw [ptsN_eq_bytes 8 (sp - 152) w]
  xstep Hc with H152 writes (bytesOf 8 G1[8]!)
  all_goals try rw [g4, show sp - 248 + 96#64 = sp - 152 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H144⟩ := H144
  rw [ptsN_eq_bytes 8 (sp - 144) w]
  xstep Hc with H144 writes (bytesOf 8 G1[9]!)
  all_goals try rw [g4, show sp - 248 + 104#64 = sp - 144 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%W, %hW, H01⟩ := slots_argsAt 2 _ $$ H01
  ihave H168 := ptsN_of_bytes $$ H168
  ihave H160 := ptsN_of_bytes $$ H160
  ihave H152 := ptsN_of_bytes $$ H152
  ihave H144 := ptsN_of_bytes $$ H144
  ihave HGW := argsAt4 $$ [H168 H160 H152 H144]
  · rw [show sp - 168 + 8 = sp - 160 by bv_omega, show sp - 168 + 16 = sp - 152 by bv_omega,
      show sp - 168 + 24 = sp - 144 by bv_omega]
    iframe H168 H160 H152 H144
  ihave HW6 := (argsAt_append _ _ _).2 $$ [H01 HGW]
  · rw [hW, show sp - 184 + BitVec.ofNat 64 (8 * 2) = sp - 168 by bv_omega]; iframe H01 HGW
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, W = [w0, w1] := by
    rcases W with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hW; exact ⟨w0, w1, rfl⟩
  have hgw : ∀ (X : List (BitVec 64)), ∀ i, 2 ≤ i → i < 6 →
      (([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]) ++ X).getD i 0 = Gr[[7, 6, 2, 1, 8, 9].getD i 0]! := by
    intro X i h2 h6
    rw [g 2 (by decide) (by decide), g 1 (by decide) (by decide), g 8 (by decide) (by decide),
      g 9 (by decide) (by decide)]
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl <;> rfl
  by_cases hz : G1[0]!.setWidth 8 = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    ihave ⟨%X, %hX, HX⟩ := slots_argsAt 16 _ $$ HX
    ihave HA := (argsAt_append _ _ _).2 $$ [HW6 HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW6 HX
    have hvaR := hva' _ (by simp [hX]) (hgw X)
      (fun h => absurd (by rw [← g 0 (by decide) (by decide)]; exact hz) h)
    iapply (spr_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hfs hpm hvaR hV hm hsl hal hws0
      (by simp [hX]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g3]) (by rw [hgpr, g 6 (by decide) (by decide)])
      (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rw [hgpr, g i (by omega) (by omega)])) $$ Ht Hc HR Hro Hs Hra H248 H240 H232 H224 H216 H208 H200
      HA H8 Hos HW HB HO HSs Hbn Hd Hr K
  · rw [if_neg (by revert hz; bv_decide)] at hrip
    ihave ⟨HX0, HX⟩ := (slots_split (a := sp - 136) (b := sp - 120) 2 14 (by bv_omega)).1 $$ HX
    ihave ⟨HX1, HX⟩ := (slots_split (a := sp - 120) (b := sp - 104) 2 12 (by bv_omega)).1 $$ HX
    ihave ⟨HX2, HX⟩ := (slots_split (a := sp - 104) (b := sp - 88) 2 10 (by bv_omega)).1 $$ HX
    ihave ⟨HX3, HX⟩ := (slots_split (a := sp - 88) (b := sp - 72) 2 8 (by bv_omega)).1 $$ HX
    ihave ⟨HX4, HX⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 6 (by bv_omega)).1 $$ HX
    ihave ⟨HX5, HX⟩ := (slots_split (a := sp - 56) (b := sp - 40) 2 4 (by bv_omega)).1 $$ HX
    ihave ⟨HX6, HX7⟩ := (slots_split (a := sp - 40) (b := sp - 24) 2 2 (by bv_omega)).1 $$ HX
    ihave ⟨%b0, %hb0, HX0⟩ := fp_any_open $$ [HX0]
    · iapply slots_any $$ HX0
    xstep Hc with HX0 writes (bytesOf 16 (Z[0]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 112#64 = sp - 136 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 136).toNat = sp.toNat - 136 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb0])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa [hb0] using writes_store (μ := μ) (a := sp - 136) (n := 16) (Z[0]!.extractLsb' 0 128)
    · exact hdat.store hb0 (by decide) _
    · simp [hb0]
    ihave ⟨%b1, %hb1, HX1⟩ := fp_any_open $$ [HX1]
    · iapply slots_any $$ HX1
    xstep Hc with HX1 writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 128#64 = sp - 120 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 120).toNat = sp.toNat - 120 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := sp - 120) (n := 16) (Z[1]!.extractLsb' 0 128)
    · exact hdat.store hb1 (by decide) _
    · simp [hb1]
    ihave ⟨%b2, %hb2, HX2⟩ := fp_any_open $$ [HX2]
    · iapply slots_any $$ HX2
    xstep Hc with HX2 writes (bytesOf 16 (Z[2]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 144#64 = sp - 104 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 104).toNat = sp.toNat - 104 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := sp - 104) (n := 16) (Z[2]!.extractLsb' 0 128)
    · exact hdat.store hb2 (by decide) _
    · simp [hb2]
    ihave ⟨%b3, %hb3, HX3⟩ := fp_any_open $$ [HX3]
    · iapply slots_any $$ HX3
    xstep Hc with HX3 writes (bytesOf 16 (Z[3]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 160#64 = sp - 88 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 88).toNat = sp.toNat - 88 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb3])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa [hb3] using writes_store (μ := μ) (a := sp - 88) (n := 16) (Z[3]!.extractLsb' 0 128)
    · exact hdat.store hb3 (by decide) _
    · simp [hb3]
    ihave ⟨%b4, %hb4, HX4⟩ := fp_any_open $$ [HX4]
    · iapply slots_any $$ HX4
    xstep Hc with HX4 writes (bytesOf 16 (Z[4]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 176#64 = sp - 72 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 72).toNat = sp.toNat - 72 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb4])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa [hb4] using writes_store (μ := μ) (a := sp - 72) (n := 16) (Z[4]!.extractLsb' 0 128)
    · exact hdat.store hb4 (by decide) _
    · simp [hb4]
    ihave ⟨%b5, %hb5, HX5⟩ := fp_any_open $$ [HX5]
    · iapply slots_any $$ HX5
    xstep Hc with HX5 writes (bytesOf 16 (Z[5]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 192#64 = sp - 56 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 56).toNat = sp.toNat - 56 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb5])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa [hb5] using writes_store (μ := μ) (a := sp - 56) (n := 16) (Z[5]!.extractLsb' 0 128)
    · exact hdat.store hb5 (by decide) _
    · simp [hb5]
    ihave ⟨%b6, %hb6, HX6⟩ := fp_any_open $$ [HX6]
    · iapply slots_any $$ HX6
    xstep Hc with HX6 writes (bytesOf 16 (Z[6]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 208#64 = sp - 40 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 40).toNat = sp.toNat - 40 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb6])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa [hb6] using writes_store (μ := μ) (a := sp - 40) (n := 16) (Z[6]!.extractLsb' 0 128)
    · exact hdat.store hb6 (by decide) _
    · simp [hb6]
    ihave ⟨%b7, %hb7, HX7⟩ := fp_any_open $$ [HX7]
    · iapply slots_any $$ HX7
    xstep Hc with HX7 writes (bytesOf 16 (Z[7]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 248 + 224#64 = sp - 24 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 24).toNat = sp.toNat - 24 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb7])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa [hb7] using writes_store (μ := μ) (a := sp - 24) (n := 16) (Z[7]!.extractLsb' 0 128)
    · exact hdat.store hb7 (by decide) _
    · simp [hb7]
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 0 (sp - 136) (sp - 136) (by simp) $$ [HX0]
    · isplitr; · simp only [xw, argsAt]; iempintro
      iexact HX0
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 1 (sp - 136) (sp - 120) (by bv_omega) $$ [HX HX1]
    · iframe HX; iexact HX1
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 2 (sp - 136) (sp - 104) (by bv_omega) $$ [HX HX2]
    · iframe HX; iexact HX2
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 3 (sp - 136) (sp - 88) (by bv_omega) $$ [HX HX3]
    · iframe HX; iexact HX3
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 4 (sp - 136) (sp - 72) (by bv_omega) $$ [HX HX4]
    · iframe HX; iexact HX4
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 5 (sp - 136) (sp - 56) (by bv_omega) $$ [HX HX5]
    · iframe HX; iexact HX5
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 6 (sp - 136) (sp - 40) (by bv_omega) $$ [HX HX6]
    · iframe HX; iexact HX6
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 7 (sp - 136) (sp - 24) (by bv_omega) $$ [HX HX7]
    · iframe HX; iexact HX7
    ihave HA := (argsAt_append _ _ _).2 $$ [HW6 HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW6 HX
    have hvaR := hva' ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!] ++ xw (fun j => Z[j]!.extractLsb' 0 128) 8) (by simp [xw_length]) (hgw _) (fun _ j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xw, ext_lo])
    iapply (spr_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hfs hpm hvaR hV hm hsl hal hws0
      (by simp [xw_length]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g3]) (by rw [hgpr, g 6 (by decide) (by decide)])
      (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rw [hgpr, g i (by omega) (by omega)])) $$ Ht Hc HR Hro Hs Hra H248 H240 H232 H224 H216 H208 H200
      HA H8 Hos HW HB HO HSs Hbn Hd Hr K

end SafeJIT.X86.Sep
