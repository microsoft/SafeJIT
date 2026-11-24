import SafeJIT.X86.Sep.PropSetAdd

set_option linter.unusedSectionVars false
/-! `rt_set_prop` storing an existing property: found in the shape (`0x408288`) or through the
inline cache (`0x4082b0`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem sp_sx (m : Nat) (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
  rw [sp_w32]
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → v.signExtend 64 = v.setWidth 64 := by
    intro v; bv_decide
  rw [e _ (by bv_omega)]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem sp_sl3 (sl : BitVec 32) : BitVec.setWidth 64 sl <<< 3#2 = BitVec.ofNat 64 (8 * sl.toNat) := by
  have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
  rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega


set_option maxHeartbeats 16000000 in
/-- `0x408288`: the property was found in the shape at slot `m` (EAX): store `w` there, point the
inline cache at it and return. -/
theorem sp_found {E : CoPset} {Φ : Byte → IP} {S w ic p sh d : Addr} {n cap m : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408288#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 m)
    (h4 : (f .GPR)[4]! = S - 56) (h12 : (f .GPR)[12]! = p)
    (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w) (h15 : (f .GPR)[15]! = sh)
    (hm : m < ns.length) (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  have hmv : m < vs.length := by omega
  ihave ⟨He, Hbc⟩ := arr_set vs rest m d hmv $$ Hb
  unfold icCell
  icases HI with ⟨%sh0, %nx0, %sl0, Hi0, Hi1, Hi2, Hi3, -⟩
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 8 (p + 16#64) d, bytesOf_qword]
  xstep Hc with Hdp (v := d)
  all_goals pl_noniris (try (rw [h12]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals pl_noniris (try (simp [qword]))
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * m)), ptsN_eq_bytes 8 ic, ptsN_eq_bytes 4 (ic + 20#64),
    ptsN_eq_bytes 8 (ic + 8#64)]
  xstep Hc with He writes (bytesOf 8 w)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h0, h14, gpr32, e1, e2, hF, sp_sx m (by omega),
    sp_x8 m (by omega)]))
  all_goals pl_noniris (try mside)
  have e3 := hgpr
  xstep Hc with Hi0 writes (bytesOf 8 sh)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13, h15, e1, e2, e3, hF, BitVec.add_zero]))
  all_goals pl_noniris (try mside)
  have e4 := hgpr
  xstep Hc with Hi3 writes (bytesOf 4 (BitVec.ofNat 32 m))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13, h0, gpr32, e1, e2, e3, e4, hF, sp_w32]))
  all_goals pl_noniris (try mside4)
  have e5 := hgpr
  xstep Hc with Hi1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13, e1, e2, e3, e4, e5, hF]))
  all_goals pl_noniris (try mside)
  have e6 := hgpr
  xstep Hc
  have g4 : (f .GPR)[4]! = S - 56 := by
    simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h4]
  have g14 : (f .GPR)[14]! = w := by
    simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h14]
  ihave He := ptsN_of_bytes $$ He
  ihave Hb := Hbc $$ He
  rw [← bytesOf_qword d]
  ihave Hdp := ptsN_of_bytes $$ Hdp
  ihave Ho := objO_close (rest := rest) (vs := vs.set m w) (ns := ns)
      ⟨by simp; omega, hc.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa [Hvs]
  · unfold mblock
    isplitr
    · ipureintro
      refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
      simp only [List.length_append, wordsBytes_length, List.length_set]; omega
    isplitl [Hbh]; · iexact Hbh
    isplitl [Hbp]; · iexact Hbp
    iexact Hb
  · iapply valOks_set vs _ _ hmv
    isplitl; · iexact Hvs
    iexact Hx
  ihave Hi0 := ptsN_of_bytes $$ Hi0
  ihave Hi1 := ptsN_of_bytes $$ Hi1
  ihave Hi3 := ptsN_of_bytes $$ Hi3
  iapply K $$ %f %⟨hcfg, hrip, g4, g14⟩ Ho [Hi0 Hi1 Hi2 Hi3] HS Hs HW
  iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 []
  unfold icOk; iright; iexists ns
  isplit
  · iexact Hsa
  · ileft; ipureintro; refine ⟨rfl, ?_⟩
    simp; omega

set_option maxHeartbeats 16000000 in
/-- `0x4082b0`: the inline cache hit (the object in RDI, the cache in RSI): store `w` in the
cached slot and, for a cached transition, move the object to its shape. -/
theorem sp_fast {E : CoPset} {Φ : Byte → IP} {S w ic p sh d nx : Addr} {n cap : Nat} {sl : BitVec 32}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4082b0#64) (h4 : (f .GPR)[4]! = S - 56)
    (h6 : (f .GPR)[6]! = ic) (h7 : (f .GPR)[7]! = p) (h14 : (f .GPR)[14]! = w)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      □ icOk n sh nx sl -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      ptsN ic (.own 1) rwPerm 8 sh -∗ ptsN (ic + 8#64) (.own 1) rwPerm 8 nx -∗
      ptsN (ic + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (ic + 20#64) (.own 1) rwPerm 4 sl -∗
      shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hvs #Hok Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HS Hs HW K
  ihave %hs0 := gp_shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', #Hsa', #Hc'⟩ := (show icOk n sh nx sl ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜nx = 0 ∧ sl.toNat < ns'.length⌝ ∨ ⌜nx ≠ 0 ∧ sl.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt nx (n :: ns'))) by
    unfold icOk; iintro (%h | H)
    · exact absurd h hs0
    · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 8 (p + 16#64) d, bytesOf_qword]
  xstep Hc with Hdp (v := d)
  all_goals pl_noniris (try (rw [h7]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  all_goals pl_noniris (try (simp [qword]))
  have e1 := hgpr
  rw [← bytesOf_qword d, ptsN_eq_bytes 4 (ic + 20#64) sl]
  xstep Hc with Hi3 (v := sl)
  all_goals pl_noniris (try (simp (disch := decide) only [e1, vector_set!_getElem!_ne, h6]))
  all_goals pl_noniris (try (rside 4))
  have e2 := hgpr
  icases Hc' with (%⟨hnx, hsl⟩ | ⟨%⟨hnx, hsl, hL⟩, #Hnx⟩)
  · subst hnx
    have hmv : sl.toNat < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_set vs rest sl.toNat d hmv $$ Hb
    rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * sl.toNat)), ptsN_eq_bytes 8 (ic + 8#64), bytesOf_qword 0]
    xstep Hc with He writes (bytesOf 8 w)
    all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h14, e1, e2, hF, sp_sl3]))
    all_goals pl_noniris (try mside)
    have e3 := hgpr
    xstep Hc with Hi1 (v := 0)
    all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, hF, h6]))
    all_goals pl_noniris (try (exact hdat.load8 hfit))
    all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
    all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
    all_goals pl_noniris (try (simp [qword]))
    have e4 := hgpr
    xstep Hc
    xstep Hc
    rw [if_pos (by decide)] at hrip
    have g4 : (f .GPR)[4]! = S - 56 := by
      simp (disch := decide) only [hgpr, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h4]
    have g14 : (f .GPR)[14]! = w := by
      simp (disch := decide) only [hgpr, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h14]
    ihave He := ptsN_of_bytes $$ He
    ihave Hb := Hbc $$ He
    try rw [← bytesOf_qword 0]
    ihave Hdp := ptsN_of_bytes $$ Hdp
    ihave Hi1 := ptsN_of_bytes $$ Hi1
    ihave Hi3 := ptsN_of_bytes $$ Hi3
    ihave Ho := objO_close (rest := rest) (vs := vs.set sl.toNat w) (ns := ns)
        ⟨by simp; omega, hc.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa [Hvs]
    · unfold mblock
      isplitr
      · ipureintro
        refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
        simp only [List.length_append, wordsBytes_length, List.length_set]; omega
      isplitl [Hbh]; · iexact Hbh
      isplitl [Hbp]; · iexact Hbp
      iexact Hb
    · iapply valOks_set vs _ _ hmv
      isplitl; · iexact Hvs
      iexact Hx
    iapply K $$ %f %⟨hcfg, hrip, g4, g14⟩ Ho [Hi0 Hi1 Hi2 Hi3] HS Hs HW
    iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
  · have hr8 : 8 ≤ rest.length := by omega
    ihave ⟨⟨%w', He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
    have esl : BitVec.ofNat 64 (8 * sl.toNat) = BitVec.ofNat 64 (8 * vs.length) := by rw [hsl, hc.1]
    rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * vs.length)), ptsN_eq_bytes 8 (ic + 8#64),
      bytesOf_qword nx, ptsN_eq_bytes 8 (p + 8#64)]
    xstep Hc with He writes (bytesOf 8 w)
    all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h14, e1, e2, hF, sp_sl3, esl]))
    all_goals pl_noniris (try mside)
    have e3 := hgpr
    xstep Hc with Hi1 (v := nx)
    all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, hF, h6]))
    all_goals pl_noniris (try (exact hdat.load8 hfit))
    all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
    all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
    all_goals pl_noniris (try (simp [qword]))
    have e4 := hgpr
    xstep Hc
    xstep Hc
    rw [if_neg (by rw [show (nx == 0) = false by simpa using hnx]; decide)] at hrip
    have e5 := hgpr
    xstep Hc with Hsh writes (bytesOf 8 nx)
    all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h7, e1, e2, e3, e4, e5, hF]))
    all_goals pl_noniris (try mside)
    have e6 := hgpr
    xstep Hc
    have g4 : (f .GPR)[4]! = S - 56 := by
      simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h4]
    have g14 : (f .GPR)[14]! = w := by
      simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h14]
    ihave He := ptsN_of_bytes $$ He
    ihave Hb := Hbc $$ He
    try rw [← bytesOf_qword nx]
    ihave Hdp := ptsN_of_bytes $$ Hdp
    ihave Hsh := ptsN_of_bytes $$ Hsh
    ihave Hi1 := ptsN_of_bytes $$ Hi1
    ihave Hi3 := ptsN_of_bytes $$ Hi3
    ihave Ho := objO_close (rest := rest.drop 8) (vs := vs ++ [w]) (ns := n :: ns)
        ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hnx [Hvs]
    · unfold mblock
      isplitr
      · ipureintro
        refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
        simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
          List.length_nil]; omega
      isplitl [Hbh]; · iexact Hbh
      isplitl [Hbp]; · iexact Hbp
      iexact Hb
    · iapply BigSepL.bigSepL_snoc.2
      isplitl; · iexact Hvs
      iexact Hx
    iapply K $$ %f %⟨hcfg, hrip, g4, g14⟩ Ho [Hi0 Hi1 Hi2 Hi3] HS Hs HW
    iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok

end heap

end SafeJIT.X86.Sep
