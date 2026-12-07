import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Disasm
import SafeJIT.RV.Sep.Intf.Snprintf
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.RV.Sep.Intf.BinopT
import SafeJIT.RV.Sep.Intf.BinopS

/-! The proof of `rv_disasm_spec`: `rv_disasm` (`src/rvdisasm.c`) prints an instruction word. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

set_option linter.unusedSectionVars false

/-! ## Strings in `.rodata` -/

/-- The offset of `a` in `.rodata`. -/
def roOff (a : BitVec 64) : Nat := (a - &_etext#64).toNat
/-- The C string at `a` in `.rodata`. -/
def roS (a : BitVec 64) : List Byte := (postText.drop (roOff a)).takeWhile (· ≠ 0)
/-- `a` points to a NUL-terminated string in `.rodata`. -/
def RoF (a : BitVec 64) : Prop :=
  roOff a ≤ postTextLen ∧ (postText.drop (roOff a)).take ((roS a).length + 1) = roS a ++ [0]
instance (a : BitVec 64) : Decidable (RoF a) := by unfold RoF; infer_instance
/-- `a` points to a short string in `.rodata` (a `%s` argument). -/
def RoA (a : BitVec 64) : Prop := RoF a ∧ a ≠ 0 ∧ (roS a).length ≤ 16
instance (a : BitVec 64) : Decidable (RoA a) := by unfold RoA; infer_instance

theorem roS_nz (a : BitVec 64) : 0 ∉ roS a := nz_takeWhile _

theorem roImg_roS {pm : Perm} {a : BitVec 64} (h : RoF a) :
    roImg pm ⊢ bytesQ a .discard pm (roS a ++ [0]) := by
  have e : &_etext#64 + BitVec.ofNat 64 (roOff a) = a := by
    unfold roOff; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have := roImg_str (pm := pm) _ _ h.2 h.1; rw [e] at this; exact this

/-- The `.rodata` string at `a`, as read by `%s`. -/
def roR (pm : Perm) (a : BitVec 64) : StrR := ⟨a, .discard, pm, roS a⟩

/-! ## A checker for the formats -/

/-- The format `fs` with argument kinds `ks` (`true`: a `%s` of at most 16 bytes, `false`: an
integer) emits at most the result. -/
def chk : Nat → List Byte → List Bool → Option Nat
  | _, [], ks => if ks = [] then some 0 else none
  | 0, _ :: _, _ => none
  | n + 1, c :: t, ks =>
    if c = 37 then
      if (parseDir t).wstar = false ∧ (parseDir t).prec = none ∧ (parseDir t).wlit < 64 then
        match ks with
        | [] => none
        | k :: ks' =>
          if k then
            (if (parseDir t).conv = 115 then (chk n (parseDir t).rest ks').map (max (parseDir t).wlit 16 + ·)
             else none)
          else if (parseDir t).isInt then (chk n (parseDir t).rest ks').map (max (parseDir t).wlit 26 + ·)
          else none
      else none
    else (chk n t ks).map (· + 1)

/-- The `%s` argument `v` reads the string `s`. -/
def SOk (v : BitVec 64) (s : StrR) : Prop :=
  s.a = v ∧ v ≠ 0 ∧ s.p.r = true ∧ 0 ∉ s.bs ∧ s.bs.length ≤ 16
/-- The arguments `as` and strings `ss` fit the kinds `ks`. -/
def AOk : List Bool → List (BitVec 64) → List StrR → Prop
  | [], _, _ => True
  | k :: ks, a :: xs, s :: ss => (k = true → SOk a s) ∧ AOk ks xs ss
  | _ :: _, _, _ => False
/-- The strings of the `%s` arguments. -/
def sel : List Bool → List StrR → List StrR
  | k :: ks, s :: ss => if k then s :: sel ks ss else sel ks ss
  | _, _ => []

theorem chk_ok : ∀ (n : Nat) (fs : List Byte) (ks : List Bool) (m : Nat) (args : List (BitVec 64))
    (strs : List StrR), chk n fs ks = some m → AOk ks args strs → FmtS fs args (sel ks strs) m
  | _, [], ks, m, args, strs, h, _ => by
    unfold chk at h; split at h
    · subst ks; cases h; exact FmtS.nil _
    · cases h
  | 0, _ :: _, _, _, _, _, h, _ => by cases h
  | n + 1, c :: t, ks, m, args, strs, h, ha => by
    unfold chk at h
    split at h
    · next hc =>
      subst hc
      split at h
      · next hd =>
        obtain ⟨hw, hp, hwl⟩ := hd
        split at h
        · cases h
        · next k ks' =>
          match args, strs, ha with
          | a :: xs, s :: ss, ⟨hk, ha'⟩ =>
          have hwA : (parseDir t).widthA (a :: xs) = BitVec.ofNat 64 (parseDir t).wlit := by
            simp [Dir.widthA, hw]
          have hwN : (BitVec.ofNat 64 (parseDir t).wlit).toNat = (parseDir t).wlit := by
            simp; omega
          have hpA : (parseDir t).precVA (a :: xs) = 0xffffffff#32 := by simp [Dir.precVA, hp]
          have hn : (parseDir t).nargs = 1 ∧ (parseDir t).valSlot = 0 := by
            constructor
            · simp only [Dir.nargs, hw, hp]
              split at h
              · split at h
                · next h115 => simp [Dir.hasArg, h115]
                · cases h
              · split at h
                · next hi => simp [Dir.hasArg, hi]
                · cases h
            · simp [Dir.valSlot, hw, hp]
          split at h
          · next hkt =>
            split at h
            · next h115 =>
              obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 h
              obtain ⟨hsa, ha0, hsp, hs0, hsl⟩ := hk hkt
              have := FmtS.dir t (a :: xs) [s] (sel ks' ss) (max (parseDir t).wlit 16) m' ?_
                (by rw [hn.1]; exact chk_ok n _ ks' m' xs ss hm' ha')
              · simpa [sel, hkt] using this
              · refine ⟨by simp [hn.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro hi; simp [Dir.isInt, h115] at hi
                · intro h99; rw [h115] at h99; cases h99
                · intro _; refine ⟨fun h0 => absurd (by simpa [hn.2] using h0) ha0, fun _ => ⟨s, rfl, ?_, hsp, hs0, ?_⟩⟩
                  · simp [hn.2, hsa]
                  · rw [hwA, hwN]; omega
                · intro h; exact absurd h115 h
                · intro h; rw [h115] at h; simp at h
                · intro h; rw [h115] at h; cases h
                · intro h; simp [Dir.hasArg, h115] at h
            · cases h
          · next hkt =>
            split at h
            · next hi =>
              obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 h
              have hns : (parseDir t).conv ≠ 115 := by
                intro e; simp [Dir.isInt, e] at hi
              have := FmtS.dir t (a :: xs) [] (sel ks' ss) (max (parseDir t).wlit 26) m' ?_
                (by rw [hn.1]; exact chk_ok n _ ks' m' xs ss hm' ha')
              · simpa [sel, hkt] using this
              · refine ⟨by simp [hn.1], ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
                · intro _; rw [hwA, hpA]; simp [intMax, hwN]
                · intro h99; simp [Dir.isInt, h99] at hi
                · intro h; exact absurd h hns
                · intro h; rcases h with h | h <;> simp [Dir.isInt, h] at hi
                · intro h; simp [Dir.isInt, h] at hi
                · intro h; simp [Dir.hasArg, hi] at h
            · cases h
      · cases h
    · next hc =>
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 h
      exact FmtS.lit _ _ _ _ _ hc (chk_ok n t ks m' args strs hm' ha)

instance rvRoImgPersistent {pm : Perm} : Persistent (roImg pm) := by unfold roImg; infer_instance

/-- The `%s` arguments (`true` in `ks`) point to short strings in `.rodata`. -/
def RoAs : List Bool → List (BitVec 64) → Prop
  | [], _ => True
  | k :: ks, a :: xs => (k = true → RoA a) ∧ RoAs ks xs
  | _ :: _, [] => False

theorem RoAs.aok {pm : Perm} (hpm : pm.r = true) :
    ∀ {ks : List Bool} {args : List (BitVec 64)}, RoAs ks args → AOk ks args (args.map (roR pm))
  | [], _, _ => trivial
  | k :: ks, a :: xs, ⟨h1, h2⟩ => ⟨fun hk => by
      obtain ⟨-, h0, hl⟩ := h1 hk
      exact ⟨rfl, h0, hpm, roS_nz a, hl⟩, RoAs.aok hpm h2⟩

theorem RoAs.strs {pm : Perm} :
    ∀ {ks : List Bool} {args : List (BitVec 64)}, RoAs ks args →
      roImg pm ⊢ strsAt (sel ks (args.map (roR pm)))
  | [], _, _ => by iintro -; simp only [sel, strsAt]; iempintro
  | k :: ks, a :: xs, ⟨h1, h2⟩ => by
    iintro #H
    simp only [List.map_cons, sel]
    split
    · next hk =>
      simp only [strsAt, roR]
      isplitl []
      · iapply (roImg_roS (h1 hk).1); iexact H
      · iapply (RoAs.strs h2); iexact H
    · iapply (RoAs.strs h2); iexact H

/-! ## `rv_disasm`'s tables -/

/-- The string pointers `xr`, `b`, `l`, `s`, the `addi`… names, `mext`, `alu` and `fr` at `&xr`. -/
def rvTbl : List (BitVec 64) :=
  [0x40019260, 0x40019268, 0x40019270, 0x40019278, 0x40019280, 0x40019288, 0x40019290, 0x40019298,
   0x400192a0, 0x400192a8, 0x400192b0, 0x400192b8, 0x400192c0, 0x400192c8, 0x400192d0, 0x400192d8,
   0x400192e0, 0x400192e8, 0x400192f0, 0x400192f8, 0x40019300, 0x40019308, 0x40019310, 0x40019318,
   0x40019320, 0x40019328, 0x40019330, 0x40019338, 0x40019340, 0x40019348, 0x40019350, 0x40019358,
   0x40019130, 0x40019138, 0x400182b0, 0x400182b0, 0x40019140, 0x40019148, 0x40019150, 0x40019158,
   0x400190f8, 0x40019100, 0x40019108, 0x40019110, 0x40019118, 0x40019120, 0x40019128, 0x400182b0,
   0x400190d8, 0x400190e0, 0x400190e8, 0x400190f0, 0x400182b0, 0x400182b0, 0x400182b0, 0x400182b0,
   0x40019050, 0x40018d88, 0x40018d80, 0x40018d90, 0x40019058, 0x40019098, 0x400190a0, 0x400190a8,
   0x400190b0, 0x400190b8, 0x400190c0, 0x400190c8, 0x400190d0, 0x40019060, 0x40019068, 0x40019070,
   0x40019078, 0x40019080, 0x40019088, 0x40019428, 0x40019090, 0x40019160, 0x40019168, 0x40019170,
   0x40019178, 0x40019180, 0x40019188, 0x40019190, 0x40019198, 0x400191a0, 0x400191a8, 0x400191b0,
   0x400191b8, 0x400191c0, 0x400191c8, 0x400191d0, 0x400191d8, 0x400191e0, 0x400191e8, 0x400191f0,
   0x400191f8, 0x40019200, 0x40019208, 0x40019210, 0x40019218, 0x40019220, 0x40019228, 0x40019230,
   0x40019238, 0x40019240, 0x40019248, 0x40019250, 0x40019258]
/-- `rvTbl[k]`, as a function of the address `a = &xr + 8k`. -/
def rvAt (a : BitVec 64) : BitVec 64 := rvTbl.getD ((a - 0x40019e70#64).toNat / 8) 0

theorem rvTbl_img : (postText.drop 7792).take (wordsBytes rvTbl).length = wordsBytes rvTbl := by
  decide +kernel
theorem rvTbl_ok : ∀ k < 109, RoA (rvTbl.getD k 0) := by decide +kernel
theorem rvTbl_length : rvTbl.length = 109 := rfl

theorem rvAt_ok (a : BitVec 64) (h : a - 0x40019e70#64 < 872#64) : RoA (rvAt a) := by
  apply rvTbl_ok; bv_omega

theorem rvAt_pts {pm : Perm} (a : BitVec 64) (h : a - 0x40019e70#64 < 872#64)
    (h8 : (a - 0x40019e70#64) &&& 7#64 = 0#64) :
    roImg pm ⊢ ptsN a .discard pm 8 (rvAt a) := by
  iintro #HI
  ihave HT := roImg_bytes (pm := pm) 7792 _ rvTbl_img (by decide) $$ HI
  have hk' : (a - 0x40019e70#64).toNat / 8 < 109 := by bv_omega
  have hk : (a - 0x40019e70#64).toNat / 8 < rvTbl.length := rvTbl_length ▸ hk'
  ihave ⟨Hw, -⟩ := args_elem rvTbl _ _ hk $$ HT
  have e : &_etext#64 + BitVec.ofNat 64 7792 + BitVec.ofNat 64 (8 * ((a - 0x40019e70#64).toNat / 8)) = a := by
    have : (a - 0x40019e70#64).toNat % 8 = 0 := by
      have h := congrArg BitVec.toNat h8
      rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at h
      simpa using h
    show 0x40018000#64 + _ + _ = a
    bv_omega
  unfold rvAt
  rw [e, show rvTbl.getD ((a - 0x40019e70#64).toNat / 8) 0 = rvTbl[(a - 0x40019e70#64).toNat / 8] by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl]
  iexact Hw

/-- The jump table of `switch (opc)` (`opc - 3`). -/
def jt1L : List (BitVec 32) :=
  [0x4000834c, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208,
   0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208,
   0x400084f4, 0x40008208, 0x40008208, 0x40008208, 0x400084d4, 0x40008208, 0x40008208, 0x40008208,
   0x40008490, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208,
   0x40008450, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208,
   0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208, 0x40008208,
   0x40008308, 0x40008208, 0x40008208, 0x40008208, 0x400082c4, 0x40008208, 0x40008208, 0x40008208,
   0x400083ac]
def jt1 (k : Nat) : BitVec 32 := jt1L.getD k 0
/-- The jump table of `switch (f7)` (for `opc = 0x53`). -/
def jt2L : List (BitVec 32) :=
  [0x40008208, 0x40008850, 0x40008208, 0x40008208, 0x40008208, 0x40008814, 0x40008208, 0x40008208,
   0x40008208, 0x400087d8, 0x40008208, 0x40008208, 0x40008208, 0x4000879c, 0x40008208, 0x40008208,
   0x40008208, 0x4000888c]
def jt2 (k : Nat) : BitVec 32 := jt2L.getD k 0
theorem jt1_img : (postText.drop 7488).take (tblB jt1 57).length = tblB jt1 57 := by decide +kernel
theorem jt2_img : (postText.drop 7716).take (tblB jt2 18).length = tblB jt2 18 := by decide +kernel
theorem jt1_def : ∀ k < 57, k ∉ [0, 16, 20, 24, 32, 48, 52, 56] → jt1 k = 0x40008208#32 := by decide
theorem jt2_def : ∀ k < 18, k ∉ [1, 5, 9, 13, 17] → jt2 k = 0x40008208#32 := by decide

/-! ## Calling `fprintf` -/

section fp
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}

/-- `fprintf(o, fmt, …)` with a format `fmt` in `.rodata` that `chk` accepts. -/
theorem rv_fpG {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (strs : List StrR)
    (hx0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hsl : 1328 ≤ (y 2).toNat) (hpm : pm.r = true)
    (hfp : y 10 ≠ 0) (hout : OutFd os fd) (hf : RoF (y 11)) (hk : (chk 64 (roS (y 11)) ks).getD (2 ^ 64) < 2 ^ 64)
    (ha : AOk ks (regArgs y) strs) :
    ⊢ □ rtCtx pm -∗ slots (y 2 - 1328) 166 -∗ osIs os -∗ fileAt (y 10) fd u af pos -∗
      strsAt (sel ks strs) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      (∀ os' x' f', ⌜Clobbers y x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
        slots (y 2 - 1328) 166 -∗ osIs os' -∗
        (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (y 10) fd u af pos) -∗ strsAt (sel ks strs) -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, y, f⟩) {{ Φ }} := by
  iintro #HC Hs Hos HF HS Hbn Hd HK
  ihave #Hc := rtCtx_text $$ HC
  unfold rtCtx
  icases HC with ⟨-, -, #HFm, -, -, #HI⟩
  ihave HM := roImg_roS (pm := pm) hf $$ HI
  obtain ⟨m, hm, hmb⟩ : ∃ m, chk 64 (roS (y 11)) ks = some m ∧ m < 2 ^ 64 := by
    revert hk; cases chk 64 (roS (y 11)) ks <;> simp
  have hV := chk_ok _ _ _ _ _ _ hm ha
  have hl : (roS (y 11)).length < 2 ^ 64 := by
    have : (roS (y 11)).length ≤ postText.length := by
      unfold roS; exact Nat.le_trans (List.takeWhile_sublist _).length_le (by simp)
    rw [postText_length] at this; have := postTextLen_lt; omega
  iapply (fprintf_spec (m := m) (dqf := .discard) (pf := pm) (fs := roS (y 11)) (ss := sel ks strs) hx0 hsp
    hpm (roS_nz _) (by omega) hl pm hpm ⟨m, hV, Nat.le_refl _⟩ hfp hout hsl) $$ Hc HFm Hs Hos HF HM HS Hbn Hd
  iintro %os' %x' %f' %hc Hs Hos HF -
  iapply HK $$ %os' %x' %f' %hc Hs Hos HF

/-- A tail call of `fprintf` from `rv_disasm` (whose frame is popped), printing `.rodata`
strings. -/
theorem rv_tail {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (hc : Clobbers x y callerSaved)
    (hx0 : y 0 = 0) (h10 : y 10 = x 10) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * rvW ≤ (x 2).toNat)
    (hpm : pm.r = true) (hfp : x 10 ≠ 0) (hout : OutFd os fd) (hf : RoF (y 11))
    (hk : (chk 64 (roS (y 11)) ks).getD (2 ^ 64) < 2 ^ 64) (ha : RoAs ks (regArgs y)) :
    ⊢ □ rtCtx pm -∗ slots (x 2 - BitVec.ofNat 64 (8 * rvW)) rvW -∗ osIs os -∗
      fileAt (x 10) fd u af pos -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ rvK x f os Φ -∗
      WP (AExpr.run ⟨&fprintf#64, y, f⟩) {{ Φ }} := by
  iintro #HC Hs Hos HF Hbn Hd HK
  have h1 : y 1 = x 1 := hc 1 (by decide)
  have h2 : y 2 = x 2 := hc 2 (by decide)
  unfold rvW at hsl ⊢
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 180)) (b := y 2 - 1328) 14 166
    (by rw [h2]; bv_omega)).1 $$ Hs
  ihave #HI := (show rtCtx pm ⊢ roImg pm by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H) $$ HC
  ihave HS := (RoAs.strs (pm := pm) ha) $$ HI
  rw [← h10] at hfp ⊢
  iapply (rv_fpG ks _ hx0 (by rw [h2]; exact hsp) (by rw [h2]; omega) hpm hfp hout hf hk (RoAs.aok hpm ha))
    $$ HC Hs Hos HF HS Hbn Hd
  iintro %os' %x' %f' %⟨hc', hf', hs'⟩ Hs Hos HF -
  rw [h1]
  iapply HK $$ %os' %x' %f' %⟨hc.trans hc', hf', hs'⟩ [Hs Hlo] Hos [HF]
  · unfold rvW
    iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 180)) (b := y 2 - 1328) 14 166
      (by rw [h2]; bv_omega)).2
    isplitl [Hlo]; · iexact Hlo
    iexact Hs
  · rw [h10]; iexact HF
end fp

/-! ## Calling `fwrite` -/

section fw
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]

/-- The tail call `fwrite("ret", 1, 3, o)` from `rv_disasm` (whose frame is popped). -/
theorem rv_fw {y : Nat → BitVec 64} {pm : Perm} (hc : Clobbers x y callerSaved)
    (hx0 : y 0 = 0) (h13 : y 13 = x 10) (h10 : y 10 = 0x40018e58#64) (h11 : y 11 = 1#64)
    (h12 : y 12 = 3#64) (hsp : (x 2).toNat % 16 = 0)
    (hpm : pm.r = true) (hout : OutFd os fd) :
    ⊢ □ rtCtx pm -∗ slots (x 2 - 1440) 180 -∗ osIs os -∗
      fileAt (x 10) fd u af pos -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ rvK x f os Φ -∗
      WP (AExpr.run ⟨&fwrite#64, y, f⟩) {{ Φ }} := by
  iintro #HC Hs Hos HF Hbn Hd HK
  have h1 : y 1 = x 1 := hc 1 (by decide)
  have h2 : y 2 = x 2 := hc 2 (by decide)
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - 1440) (b := x 2 - 128) 164 16 (by bv_omega)).1 $$ Hs
  ihave #Hc := rtCtx_text $$ HC
  ihave #HI := (show rtCtx pm ⊢ roImg pm by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H) $$ HC
  have hf : RoF (y 10) := by rw [h10]; decide +kernel
  ihave HB := roImg_roS (pm := pm) hf $$ HI
  ihave ⟨HB, -⟩ := (bytesQ_append _ _ _).1 $$ HB
  iapply (fwrite_spec (bs := roS (y 10)) (fd := fd) (dq := .discard) (p := pm) (Φ := Φ) hx0
    (by rw [h2]; exact hsp) hout (by rw [h10, h11, h12]; decide +kernel) hpm) $$ Hc [Hs] Hos [HF] HB [Hlo HK Hbn Hd]
  · rw [h2]; iexact Hs
  · rw [h13]; iexact HF
  iintro %os' %x' %pos' %⟨hc', hs'⟩ Hs Hos HF -
  rw [h1]
  iapply HK $$ %os' %x' %f %⟨hc.trans hc', fun _ _ => rfl, hs'⟩ [Hs Hlo] Hos [HF] Hbn Hd
  · unfold rvW
    iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 180)) (b := x 2 - 128) 164 16 (by bv_omega)).2
    isplitl [Hlo]; · iexact Hlo
    rw [h2]; iexact Hs
  · iexists fd, u, af, pos'
    rw [h13]; isplitr; · ipureintro; exact hout
    iexact HF
end fw

/-! ## Symbolic execution of `rv_disasm` -/

/-- `y` with the registers `rs` taken from `x'`. -/
def updMany (y x' : Nat → BitVec 64) : List Nat → Nat → BitVec 64
  | [] => y
  | r :: rs => updX (updMany y x' rs) r (x' r)

theorem updMany_apply {y x' : Nat → BitVec 64} :
    ∀ (rs : List Nat) (j : Nat), updMany y x' rs j = if j ∈ rs ∧ j ≠ 0 then x' j else y j
  | [], j => by simp [updMany]
  | r :: rs, j => by
    simp only [updMany, updX, updMany_apply rs j, List.mem_cons]
    by_cases h : j = r <;> simp_all

/-- After a call, the registers are the caller's with the caller-saved ones replaced. -/
theorem clob_regs {y x' : Nat → BitVec 64} (h : Clobbers y x' callerSaved) :
    x' = updMany y x' callerSaved := by
  funext j; rw [updMany_apply]
  by_cases hj : j ∈ callerSaved
  · rw [if_pos ⟨hj, by intro e; subst e; simp [callerSaved] at hj⟩]
  · rw [if_neg (fun h => hj h.1)]; exact h j hj

theorem ptsN_cut {dq : DFrac} {p : Perm} (n m : Nat) (a : Addr) (w : BitVec (8 * (n + m))) :
    ptsN a dq p (n + m) w ⊢ ∃ (u : BitVec (8 * n)) (v : BitVec (8 * m)),
      ptsN a dq p n u ∗ ptsN (a + BitVec.ofNat 64 n) dq p m v := by
  rw [ptsN_eq_bytes]
  obtain ⟨u, hu⟩ := bytesOf_surj (n := n) (bs := (bytesOf (n + m) w).take n) (by simp)
  obtain ⟨v, hv⟩ := bytesOf_surj (n := m) (bs := (bytesOf (n + m) w).drop n) (by simp)
  refine (bytesQ_split _ n a).1.trans ?_
  iintro ⟨H1, H2⟩
  iexists u, v
  rw [ptsN_eq_bytes, ptsN_eq_bytes, hu, hv]
  simp only [bytesOf_length, Nat.min_eq_left (Nat.le_add_right n m)]
  isplitl [H1]; · iexact H1
  iexact H2

theorem ptsN_join {dq : DFrac} {p : Perm} (n m : Nat) (a : Addr) (u : BitVec (8 * n)) (v : BitVec (8 * m)) :
    ptsN a dq p n u ∗ ptsN (a + BitVec.ofNat 64 n) dq p m v ⊢ ∃ w : BitVec (8 * (n + m)),
      ⌜bytesOf (n + m) w = bytesOf n u ++ bytesOf m v⌝ ∗ ptsN a dq p (n + m) w := by
  obtain ⟨w, hw⟩ := bytesOf_surj (n := n + m) (bs := bytesOf n u ++ bytesOf m v) (by simp)
  iintro H; iexists w; isplitr; · ipureintro; exact hw
  rw [ptsN_eq_bytes (n + m) a w, hw, ptsN_eq_bytes n a u, ptsN_eq_bytes m _ v]
  iapply (bytesQ_append _ _ a).2
  simp only [bytesOf_length]; iexact H

theorem slots_bytes : ∀ (k : Nat) (a : Addr),
    slots a k ⊢ ∃ ws, ⌜ws.length = 8 * k⌝ ∗ bytesAt a rwPerm ws
  | 0, a => by iintro -; iexists []; isplitr; · ipureintro; rfl
               simp only [bytesAt, bytesQ_nil]; iempintro
  | k + 1, a => by
    simp only [slots]
    iintro ⟨⟨%w, H1⟩, H2⟩
    ihave ⟨%ws, %hl, H2⟩ := slots_bytes k (a + 8) $$ H2
    iexists bytesOf 8 w ++ ws
    isplitr; · ipureintro; simp [hl]; omega
    iapply (bytesQ_append _ _ a).2
    rw [ptsN_eq_bytes]
    isplitl [H1]; · iexact H1
    simp only [bytesOf_length]; iexact H2

theorem split_nul : ∀ ws : List Byte, 0 ∈ ws →
    ws = ws.takeWhile (· ≠ 0) ++ [0] ++ (ws.dropWhile (· ≠ 0)).tail
  | [], h => absurd h List.not_mem_nil
  | b :: t, h => by
    by_cases hb : b = 0
    · subst hb; simp
    · have ht : 0 ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, hb, not_false_eq_true,
        decide_true, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
      exact split_nul t ht

/-- The C string at the start of a buffer `ws` holding a NUL. -/
theorem buf_str {dq : DFrac} {p : Perm} (a : Addr) (ws : List Byte) (h0 : 0 ∈ ws) :
    bytesQ a dq p ws ⊣⊢ bytesQ a dq p (ws.takeWhile (· ≠ 0) ++ [0]) ∗
      bytesQ (a + BitVec.ofNat 64 ((ws.takeWhile (· ≠ 0)).length + 1)) dq p
        (ws.dropWhile (· ≠ 0)).tail := by
  have e := split_nul ws h0
  conv => lhs; rw [e]
  refine (bytesQ_append _ _ a).trans ?_
  simp only [List.length_append, List.length_singleton]; exact .rfl

theorem OutFd.of_same' {os os' : OS} {fd : BitVec 32} (h : OutFd os' fd) (hs : SameFds os os') :
    OutFd os fd := by
  obtain ⟨s, hs'⟩ := h; exact ⟨s, hs.1 ▸ hs'⟩

/-- The 16-byte name buffer, holding a C string. -/
def rvBufAt (a : Addr) : IP := iprop(∃ ws, ⌜ws.length = 16 ∧ 0 ∈ ws⌝ ∗ bytesAt a rwPerm ws)

theorem buf_slots (a : Addr) : rvBufAt a ⊢ slots a 2 := by
  unfold rvBufAt; iintro ⟨%ws, %⟨hl, -⟩, H⟩
  iapply (bytes_slots 2 a ws hl); iexact H

theorem mem_of_getD {ws : List Byte} {i : Nat} (hi : i < ws.length) (h : ws.getD i 0 = 0) :
    (0 : Byte) ∈ ws := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [← h]; exact List.getElem_mem hi

/-- The name buffer after `sw c, 0(a)`. -/
theorem buf_w4 {a b4 b8 : Addr} (c v : BitVec (8 * 4)) (w : BitVec (8 * 8))
    (h : (0 : Byte) ∈ bytesOf 4 c ++ bytesOf 4 v) (h4 : b4 = a + 4) (h8 : b8 = a + 8) :
    ptsN a (.own 1) rwPerm 4 c ∗ ptsN b4 (.own 1) rwPerm 4 v ∗ ptsN b8 (.own 1) rwPerm 8 w ⊢ rvBufAt a := by
  subst h4 h8
  iintro ⟨H1, H2, H3⟩
  unfold rvBufAt
  iexists bytesOf 4 c ++ bytesOf 4 v ++ bytesOf 8 w
  isplitr; · ipureintro; simp only [List.length_append, bytesOf_length, List.mem_append] at h ⊢; exact ⟨trivial, Or.inl h⟩
  iapply (bytesQ_append _ _ a).2
  rw [ptsN_eq_bytes] at *
  simp only [List.length_append, bytesOf_length]
  isplitl [H1 H2]
  · iapply (bytesQ_append _ _ a).2
    simp only [bytesOf_length]
    isplitl [H1]; · rw [← ptsN_eq_bytes]; iexact H1
    rw [← ptsN_eq_bytes]; iexact H2
  · rw [← ptsN_eq_bytes, show a + BitVec.ofNat 64 (4 + 4) = a + 8 by rfl]; iexact H3

/-- The name buffer after `sw c, 0(a)` and `sb d, 4(a)`. -/
theorem buf_w41 {a b4 b5 b8 : Addr} (c : BitVec (8 * 4)) (d : BitVec (8 * 1)) (v : BitVec (8 * 3))
    (w : BitVec (8 * 8)) (h : (0 : Byte) ∈ bytesOf 1 d) (h4 : b4 = a + 4) (h5 : b5 = a + 4 + BitVec.ofNat 64 1)
    (h8 : b8 = a + 8) :
    ptsN a (.own 1) rwPerm 4 c ∗ ptsN b4 (.own 1) rwPerm 1 d ∗ ptsN b5 (.own 1) rwPerm 3 v ∗
      ptsN b8 (.own 1) rwPerm 8 w ⊢ rvBufAt a := by
  subst h4 h5 h8
  iintro ⟨H1, H2, H3, H4⟩
  ihave ⟨%u, %hu, Hu⟩ := ptsN_join 1 3 (a + 4) d v $$ [H2 H3]
  · isplitl [H2]; · iexact H2
    iexact H3
  have h' : (0 : Byte) ∈ bytesOf 4 c ++ bytesOf 4 u := by
    rw [show bytesOf 4 u = bytesOf (1 + 3) u from rfl, hu]; simp only [List.mem_append]; exact Or.inr (Or.inl h)
  iapply (buf_w4 c u w h' rfl rfl)
  isplitl [H1]; · iexact H1
  isplitl [Hu]; · iexact Hu
  iexact H4

/-- A word in `.rodata`. -/
theorem ro_pts {pm : Perm} (a : BitVec 64) (n : Nat) (v : BitVec (8 * n))
    (h : (postText.drop (roOff a)).take n = bytesOf n v) (hj : roOff a ≤ postTextLen) :
    roImg pm ⊢ ptsN a .discard pm n v := by
  have e : &_etext#64 + BitVec.ofNat 64 (roOff a) = a := by
    unfold roOff; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [ptsN_eq_bytes, ← e]
  exact roImg_bytes _ _ (by rw [bytesOf_length]; exact h) hj

section fpn
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable {f : Nat → BitVec 64} {os os0 : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}

/-- A (non-tail) call of `fprintf` printing `.rodata` strings. -/
theorem rv_fpN {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (sB o : Addr)
    (hsB : sB = y 2 - 1328) (ho : y 10 = o) (hx0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hsl : 1328 ≤ (y 2).toNat) (hpm : pm.r = true)
    (hfp : y 10 ≠ 0) (hs0 : SameFds os0 os) (hout : OutFd os0 fd) (hf : RoF (y 11))
    (hk : (chk 64 (roS (y 11)) ks).getD (2 ^ 64) < 2 ^ 64) (ha : RoAs ks (regArgs y)) :
    ⊢ □ rtCtx pm -∗ slots sB 166 -∗ osIs os -∗ fileAt o fd u af pos -∗
      bnAt eBn -∗ anyBytes eDig 780 -∗
      (∀ os' x' f', ⌜Clobbers y x' callerSaved ∧ FAg f f' ∧ SameFds os0 os'⌝ -∗
        slots sB 166 -∗ osIs os' -∗
        (∃ fd u af pos, ⌜OutFd os0 fd⌝ ∗ fileAt o fd u af pos) -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, y, f⟩) {{ Φ }} := by
  subst hsB ho
  iintro #HC Hs Hos HF Hbn Hd HK
  ihave #HI := (show rtCtx pm ⊢ roImg pm by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H) $$ HC
  ihave HS := (RoAs.strs (pm := pm) ha) $$ HI
  iapply (rv_fpG ks _ hx0 hsp hsl hpm hfp (hout.of_same hs0) hf hk (RoAs.aok hpm ha))
    $$ HC Hs Hos HF HS Hbn Hd
  iintro %os' %x' %f' %⟨hc', hf', hs'⟩ Hs Hos HF -
  iapply HK $$ %os' %x' %f' %⟨hc', hf', hs0.trans hs'⟩ Hs Hos [HF]
  icases HF with ⟨%fd', %u', %af', %pos', %ho, HF⟩
  iexists fd', u', af', pos'; isplitr; · ipureintro; exact ho.of_same' hs0
  iexact HF

/-- A (non-tail) call of `fprintf` printing the name buffer at `y 12` and `.rodata` strings. -/
theorem rv_fpB {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (sB o b : Addr)
    (hsB : sB = y 2 - 1328) (ho : y 10 = o) (hb : y 12 = b) (hx0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hsl : 1328 ≤ (y 2).toNat) (hpm : pm.r = true)
    (hfp : y 10 ≠ 0) (hs0 : SameFds os0 os) (hout : OutFd os0 fd) (hf : RoF (y 11))
    (hk : (chk 64 (roS (y 11)) (true :: ks)).getD (2 ^ 64) < 2 ^ 64) (h12 : y 12 ≠ 0)
    (ha : RoAs ks (regArgs y).tail) :
    ⊢ □ rtCtx pm -∗ slots sB 166 -∗ osIs os -∗ fileAt o fd u af pos -∗
      rvBufAt b -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      (∀ os' x' f', ⌜Clobbers y x' callerSaved ∧ FAg f f' ∧ SameFds os0 os'⌝ -∗
        slots sB 166 -∗ osIs os' -∗
        (∃ fd u af pos, ⌜OutFd os0 fd⌝ ∗ fileAt o fd u af pos) -∗ slots b 2 -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, y, f⟩) {{ Φ }} := by
  subst hsB ho hb
  iintro #HC Hs Hos HF HB Hbn Hd HK
  ihave #HI := (show rtCtx pm ⊢ roImg pm by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H) $$ HC
  unfold rvBufAt
  icases HB with ⟨%ws, %⟨hl, h0⟩, HB⟩
  ihave ⟨HB, HR⟩ := (buf_str (y 12) ws h0).1 $$ HB
  ihave HS := (RoAs.strs (pm := pm) ha) $$ HI
  have hal : AOk (true :: ks) (regArgs y)
      (⟨y 12, .own 1, rwPerm, ws.takeWhile (· ≠ 0)⟩ :: ((regArgs y).tail.map (roR pm))) :=
    ⟨fun _ => ⟨rfl, h12, rfl, nz_takeWhile _, by
      have := (List.takeWhile_sublist (fun b : Byte => decide (b ≠ 0)) (l := ws)).length_le
      show (ws.takeWhile (· ≠ 0)).length ≤ 16; omega⟩,
      RoAs.aok hpm ha⟩
  iapply (rv_fpG (true :: ks) _ hx0 hsp hsl hpm hfp (hout.of_same hs0) hf hk hal)
    $$ HC Hs Hos HF [HB HS] Hbn Hd [HK HR]
  · simp only [sel, if_true, strsAt]; isplitl [HB]; · iexact HB
    iexact HS
  iintro %os' %x' %f' %⟨hc', hf', hs'⟩ Hs Hos HF HS
  simp only [sel, if_true, strsAt]
  icases HS with ⟨HB, -⟩
  iapply HK $$ %os' %x' %f' %⟨hc', hf', hs0.trans hs'⟩ Hs Hos [HF] [HB HR]
  · icases HF with ⟨%fd', %u', %af', %pos', %ho, HF⟩
    iexists fd', u', af', pos'; isplitr; · ipureintro; exact ho.of_same' hs0
    iexact HF
  · iapply (bytes_slots 2 (y 12) ws hl)
    iapply (buf_str (y 12) ws h0).2
    isplitl [HB]; · iexact HB
    iexact HR
end fpn

section snp
variable [Holds SafeJIT.Sep.snprintf_spec.Stmt]
variable {f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP}

/-- `snprintf(buf, 16, fmt, …)` into the name buffer, with `.rodata` strings. -/
theorem rv_snp {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (sB b : Addr)
    (hsB : sB = y 2 - 1328) (hb : y 10 = b) (hx0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hsl : 1328 ≤ (y 2).toNat) (hpm : pm.r = true)
    (h11 : y 11 = 16#64) (hf : RoF (y 12))
    (hk : (chk 64 (roS (y 12)) ks).getD (2 ^ 64) < 2 ^ 32) (ha : RoAs ks (snArgs y)) :
    ⊢ □ rtCtx pm -∗ slots sB 166 -∗ osIs os -∗ slots b 2 -∗
      bnAt eBn -∗ anyBytes eDig 780 -∗
      (∀ os' x' f', ⌜Clobbers y x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
        slots sB 166 -∗ osIs os' -∗ rvBufAt b -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&snprintf#64, y, f⟩) {{ Φ }} := by
  subst hsB hb
  iintro #HC Hs Hos HB Hbn Hd HK
  ihave #Hc := rtCtx_text $$ HC
  unfold rtCtx
  icases HC with ⟨-, -, #HFm, -, -, #HI⟩
  ihave HM := roImg_roS (pm := pm) hf $$ HI
  ihave HS := (RoAs.strs (pm := pm) ha) $$ HI
  ihave ⟨%ws0, %hl0, HB⟩ := slots_bytes 2 (y 10) $$ HB
  obtain ⟨m, hm, hmb⟩ : ∃ m, chk 64 (roS (y 12)) ks = some m ∧ m < 2 ^ 32 := by
    revert hk; cases chk 64 (roS (y 12)) ks <;> simp
  have hV := chk_ok _ _ _ _ _ _ hm (RoAs.aok hpm ha)
  have hl : (roS (y 12)).length < 2 ^ 64 := by
    have : (roS (y 12)).length ≤ postText.length := by
      unfold roS; exact Nat.le_trans (List.takeWhile_sublist _).length_le (by simp)
    rw [postText_length] at this; have := postTextLen_lt; omega
  iapply (snprintf_spec (m := m) (dqf := .discard) (pf := pm) (fs := roS (y 12)) hx0 hsp
    hpm (roS_nz _) hl pm hpm ⟨m, hV, Nat.le_refl _⟩ (by rw [h11]; decide)
    (by rw [h11]; simp; omega) hsl (ws0 := ws0) (by rw [h11, hl0]; rfl))
    $$ Hc HFm Hs Hos HB HM HS Hbn Hd
  iintro %os' %x' %f' %out %ws %⟨hc', hf', hs', -, -, ⟨hl, -, hz⟩, -⟩ Hs Hos HB - - Hbn Hd
  rw [h11] at hl hz
  iapply HK $$ %os' %x' %f' %⟨hc', hf', hs'⟩ Hs Hos [HB] Hbn Hd
  unfold rvBufAt
  iexists ws; isplitr
  · ipureintro
    refine ⟨hl, mem_of_getD ?_ hz⟩
    rw [hl]; simp; omega
  iexact HB
end snp

/-- Returning from `rv_disasm`. -/
theorem rv_pk {os : OS} {o : Addr} {fd u af : BitVec 32} {pos : Nat} (h : OutFd os fd) :
    fileAt o fd u af pos ⊢ ∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt o fd u af pos := by
  iintro H
  iexists fd, u, af, pos
  isplitr; · ipureintro; exact h
  iexact H

theorem rv_ret {x z f f' : Nat → BitVec 64} {os os' : OS} {Φ : Byte → IP}
    (hc : Clobbers x z callerSaved) (hfa : FAg f f') (hs : SameFds os os') :
    ⊢ rvK x f os Φ -∗ slots (x 2 - 1440) 180 -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, z, f'⟩) {{ Φ }} := by
  unfold rvK rvW
  iintro HK Hs Hos HF Hbn Hd
  iapply HK $$ %os' %z %f' %⟨hc, hfa, hs⟩ Hs Hos HF Hbn Hd

theorem jt_pts {pm : Perm} (g : Nat → BitVec 32) (n off : Nat)
    (img : (postText.drop off).take (tblB g n).length = tblB g n) (hoff : off ≤ postTextLen)
    (a : BitVec 64) (h : (a - (&_etext#64 + BitVec.ofNat 64 off)).toNat / 4 < n)
    (h4 : (a - (&_etext#64 + BitVec.ofNat 64 off)) &&& 3#64 = 0#64) :
    roImg pm ⊢ ptsN a .discard pm 4 (g ((a - (&_etext#64 + BitVec.ofNat 64 off)).toNat / 4)) := by
  iintro #HI
  ihave HT := roImg_bytes (pm := pm) off _ img hoff $$ HI
  have : (a - (&_etext#64 + BitVec.ofNat 64 off)).toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat h4
    rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    simpa using h
  ihave ⟨Hw, -⟩ := tbl_rd g n _ h _ a (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    generalize hB : &_etext#64 + BitVec.ofNat 64 off = B at *
    have e : 4 * ((a - B).toNat / 4) = (a - B).toNat := by omega
    rw [e, Nat.mod_eq_of_lt (a - B).isLt, ← BitVec.toNat_add, show B + (a - B) = a by bv_omega]) $$ HT
  iexact Hw

theorem toNat_mod_of_and {a : BitVec 64} (k : Nat) (h : a &&& BitVec.ofNat 64 (2 ^ k - 1) = 0#64) (hk : k < 64) :
    a.toNat % 2 ^ k = 0 := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega), Nat.and_two_pow_sub_one_eq_mod] at h
  simpa using h

theorem jt_bnd {d : BitVec 64} {n : Nat} (h : d < BitVec.ofNat 64 (4 * n)) (hn : 4 * n < 2 ^ 64) :
    d.toNat / 4 < n := by
  have := BitVec.lt_def.1 h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; omega

theorem jt_eq {d : BitVec 64} (h4 : d &&& 3#64 = 0#64) {k : Nat} (h : d.toNat / 4 = k) :
    d = BitVec.ofNat 64 (4 * k) := by
  have := toNat_mod_of_and 2 h4 (by decide)
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; have := d.isLt; omega

/-- The jump tables: pc of the `lw`, table, length, offset, image lemma, default lemma, cases. -/
def rvJts : List (Nat × Lean.Name × Nat × Nat × Lean.Name × Lean.Name × List (Nat × Nat)) :=
  [(0x40008144, ``jt1, 57, 7488, ``jt1_img, ``jt1_def,
     [(0, 0x4000834c), (16, 0x400084f4), (20, 0x400084d4), (24, 0x40008490), (32, 0x40008450),
      (48, 0x40008308), (52, 0x400082c4), (56, 0x400083ac)]),
   (0x4000857c, ``jt2, 18, 7716, ``jt2_img, ``jt2_def,
     [(1, 0x40008850), (5, 0x40008814), (9, 0x400087d8), (13, 0x4000879c), (17, 0x4000888c)])]

macro "rv_side" : tactic => `(tactic| first
  | with_reducible assumption
  | bv_decide
  | (apply toNat_mod_of_and 3 _ (by decide); bv_decide)
  | (apply toNat_mod_of_and 2 _ (by decide); bv_decide)
  | (apply toNat_mod_of_and 1 _ (by decide); bv_decide))

open Lean Meta Elab Tactic in
/-- `sl_step` for a load from a jump table (rewriting with `rw`, not `simp`, whose proof the
kernel struggles with). -/
elab "rv_lw " hc:ident " with " hp:ident : tactic => do
    let pc ← slGoalPc (← getMainGoal)
    let some k := pcIndex? pc | throwError "sl_step: {pc} is not in .text"
    let kS := Syntax.mkNumLit (toString k)
    let pcS := Syntax.mkNumLit (toString pc)
    let hpc ← `(term| (by exact (by decide : ($pcS : BitVec 64) = textAddr $kS)))
    slRule (← `(tactic|
        iapply (wp_text_load $kS (by decide) rfl $hpc rfl ?ha ?haa ?hn ?hal (by first | assumption | rfl)) $$ $hc:ident $hp:ident))
    evalTactic (← `(tactic| iintro !> $hp:ident %fl %m %hld))
    evalTactic (← `(tactic| sl_simp))
    evalTactic (← `(tactic| sl_simp at hld))
    evalTactic (← `(tactic| rw [hld, Option.getD_some]))
    evalTactic (← `(tactic| sl_simp))

def rvFmts : List (Nat × List Bool) :=
  [(0x40018e08, [true, false]), (0x40018e20, [true, false]), (0x40018e38, [false]),
   (0x40018e48, [true, false]), (0x40018e60, [false, true]), (0x40018e70, [true, false, true]),
   (0x40018e88, [true, true, false]), (0x40018e98, [true, true, true, false]),
   (0x40018eb0, [true, true, false, true]), (0x40018ec0, [true, false]), (0x40018ed0, [true, true]),
   (0x40018ee0, [true, true, false]), (0x40018ef8, [true, true, true, false]),
   (0x40018f10, [true, true]), (0x40018f20, [true, true]), (0x40018f30, [true, true, true, false]),
   (0x40018f40, [true, true]), (0x40018f50, [true, true, false]), (0x40018f68, [true, true]),
   (0x40018f78, [true, true]), (0x40018f88, [true, true, true, true]), (0x40018f98, [true]),
   (0x40018fa0, [true, true, true]), (0x40018fb8, [true, true, true]), (0x40018fc8, [true]),
   (0x40018fd0, [true, true, true]), (0x40018fe8, [true, true, true]), (0x40019000, [true, true]),
   (0x40019010, [true, true]), (0x40019020, [true, true]), (0x40019030, [true, true]),
   (0x40019040, [false])]

/-- The formats of `snprintf` calls. -/
def rvSnFmts : List (Nat × List Bool) := [(0x40018fc8, [true]), (0x40018f98, [true])]

/-- The format `p.1` with argument kinds `p.2` is a `.rodata` string emitting fewer than `b` bytes. -/
def RvFmtOk (b : Nat) (p : Nat × List Bool) : Prop :=
  RoF (BitVec.ofNat 64 p.1) ∧ (chk 64 (roS (BitVec.ofNat 64 p.1)) p.2).getD (2 ^ 64) < b
instance (b : Nat) (p : Nat × List Bool) : Decidable (RvFmtOk b p) := by unfold RvFmtOk; infer_instance

/- Checked once here (the kernel evaluates `postText`), not at each call. -/
theorem rvFmts_ok : ∀ i < rvFmts.length, RvFmtOk (2 ^ 64) (rvFmts.getD i (0, [])) := by
  decide +kernel
theorem rvSnFmts_ok : ∀ i < rvSnFmts.length, RvFmtOk (2 ^ 32) (rvSnFmts.getD i (0, [])) := by
  decide +kernel

open Lean Meta Elab Tactic in
/-- Close `RoF a` or the `chk` bound of a format `a` (a literal) of `rvFmts` or `rvSnFmts`. -/
elab "rv_fmt" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? (fun e => e.isAppOfArity ``RoF 1 || e.isAppOfArity ``roS 1)
    | throwError "rv_fmt: no format"
  let some ⟨_, v⟩ ← getBitVecValue? e.appArg! | throwError "rv_fmt: not a literal: {e}"
  let mut tacs : Array (TSyntax `tactic) := #[]
  if let some i := rvFmts.findIdx? (·.1 == v.toNat) then
    let iS := Syntax.mkNumLit (toString i)
    tacs := tacs.push (← `(tactic| exact (rvFmts_ok $iS (by decide)).1))
    tacs := tacs.push (← `(tactic| exact (rvFmts_ok $iS (by decide)).2))
  if let some i := rvSnFmts.findIdx? (·.1 == v.toNat) then
    let iS := Syntax.mkNumLit (toString i)
    tacs := tacs.push (← `(tactic| exact (rvSnFmts_ok $iS (by decide)).1))
    tacs := tacs.push (← `(tactic| exact (rvSnFmts_ok $iS (by decide)).2))
  for tac in tacs do
    let s ← saveState
    try evalTactic tac; return catch _ => s.restore
  throwError "rv_fmt: cannot close {t}"

open Lean Meta Elab Tactic in
/-- The address of the Iris hypothesis `nm` (a points-to or block), as syntax. -/
def rvHypAddr (nm : Lean.Name) : TacticM Term := withMainContext do
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← (← getMainGoal).getType))
    | throwError "rvHypAddr: not an Iris goal"
  for (n, _, ty) in irisHyps ig.hyps do
    if n == nm then
      let some pc ← classifyHyp ty | throwError "rvHypAddr: {nm} is not a points-to"
      return ← Term.exprToSyntax pc.addr
  throwError "rvHypAddr: no {nm}"

open Lean Meta Elab Tactic in
def rvHypVal (nm : Lean.Name) : TacticM Term := withMainContext do
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← (← getMainGoal).getType))
    | throwError "rvHypVal: not an Iris goal"
  for (n, _, ty) in irisHyps ig.hyps do
    if n == nm then
      return ← Term.exprToSyntax (← instantiateMVars ty).consumeMData.appArg!
  throwError "rvHypVal: no {nm}"

open Lean Meta Elab Tactic in
def rvHasHyp (nm : Lean.Name) : TacticM Bool := withMainContext do
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← (← getMainGoal).getType))
    | return false
  return (irisHyps ig.hyps).any (·.1 == nm)

/-- Words read from `.rodata` by `rv_disasm`: address, size, value. -/
def rvRo : List (Nat × Nat × Nat) :=
  [(0x40018db8, 4, 0x77627573), (0x40018dbc, 1, 0), (0x40018dc0, 4, 0x77617273), (0x40018dc4, 1, 0)]

theorem buf_w4c {a b4 b8 : Addr} (c v : BitVec (8 * 4)) (w : BitVec (8 * 8))
    (h : (0 : Byte) ∈ bytesOf 4 c ++ bytesOf 4 v) (h4 : b4 = a + 4) (h8 : b8 = a + 8) :
    ptsN a (.own 1) rwPerm 4 c ⊢ ptsN b4 (.own 1) rwPerm 4 v -∗ ptsN b8 (.own 1) rwPerm 8 w -∗ rvBufAt a := by
  iintro H1 H2 H3
  iapply (buf_w4 c v w h h4 h8)
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3

theorem buf_w41c {a b4 b5 b8 : Addr} (c : BitVec (8 * 4)) (d : BitVec (8 * 1)) (v : BitVec (8 * 3))
    (w : BitVec (8 * 8)) (h : (0 : Byte) ∈ bytesOf 1 d) (h4 : b4 = a + 4) (h5 : b5 = a + 4 + BitVec.ofNat 64 1)
    (h8 : b8 = a + 8) :
    ptsN a (.own 1) rwPerm 4 c ⊢ ptsN b4 (.own 1) rwPerm 1 d -∗ ptsN b5 (.own 1) rwPerm 3 v -∗
      ptsN b8 (.own 1) rwPerm 8 w -∗ rvBufAt a := by
  iintro H1 H2 H3 H4
  iapply (buf_w41 c d v w h h4 h5 h8)
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  iexact H4

theorem rv_tail' [Holds SafeJIT.Sep.fprintf_spec.Stmt] {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}
    {y : Nat → BitVec 64} {pm : Perm} (ks : List Bool) (hc : Clobbers x y callerSaved)
    (hx0 : y 0 = 0) (h10 : y 10 = x 10) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * 180 ≤ (x 2).toNat)
    (hpm : pm.r = true) (hfp : x 10 ≠ 0) (hout : OutFd os fd) (hf : RoF (y 11))
    (hk : (chk 64 (roS (y 11)) ks).getD (2 ^ 64) < 2 ^ 64) (ha : RoAs ks (regArgs y)) :
    ⊢ □ rtCtx pm -∗ slots (x 2 - 1440) 180 -∗ osIs os -∗
      fileAt (x 10) fd u af pos -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ rvK x f os Φ -∗
      WP (AExpr.run ⟨&fprintf#64, y, f⟩) {{ Φ }} := rv_tail ks hc hx0 h10 hsp hsl hpm hfp hout hf hk ha

theorem clob_us {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hm : r ≠ 0 ∧ r ∈ rs) (hcl : Clobbers x y (r :: rs)) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => exact absurd (e.1 ▸ hm.2) hj
  · next e => exact hcl j (by simp only [List.mem_cons, not_or]; exact ⟨fun h => e ⟨h, h ▸ hm.1⟩, hj⟩)
theorem clob_ur {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hr : r ≠ 0) (h : v = x r) (hcl : Clobbers x y (r :: rs)) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => rw [e.1, h]
  · next e => exact hcl j (by simp only [List.mem_cons, not_or]; exact ⟨fun h => e ⟨h, h ▸ hr⟩, hj⟩)
theorem clob_base {x : Nat → BitVec 64} {rs : List Nat} : Clobbers x x rs := fun _ _ => rfl

macro "rv_clob" : tactic => `(tactic| repeat (first
  | exact clob_base
  | (refine clob_us ?_ ?_; (next => decide))
  | (refine clob_ur ?_ ?_ ?_; (next => decide); (next => first | with_reducible rfl | bv_omega))))

macro "rv_roas" : tactic => `(tactic| (
  repeat' constructor
  all_goals intro hk
  all_goals first | exact (Bool.false_ne_true hk).elim | exact rvAt_ok _ (by assumption) | exact rvAt_ok _ (by bv_decide) | decide +kernel))

open Lean Meta Elab Tactic in
/-- Clear all propositional hypotheses except the given ones. -/
elab "rv_only " ids:ident* : tactic => withMainContext do
  let keep := ids.map (·.getId)
  let mut g ← getMainGoal
  for d in (← getLCtx).getFVarIds.reverse do
    let some ld := (← g.getDecl).lctx.find? d | continue
    if ld.isImplementationDetail || keep.contains ld.userName then continue
    unless ← Meta.isProp ld.type do continue
    try g ← g.clear d catch _ => pure ()
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- `rv_slots H : slots a k`: like `sl_slots`, but the address side goals are proved by
`bv_omega` without the propositional hypotheses (much faster in large contexts). Gather the words and blocks covering `[a, a + 8k)` into `H`. -/
elab "rv_slots " h:ident " : " t:term : tactic => withMainContext do
  let e ← instantiateMVars (← Term.elabTerm t none)
  unless e.isAppOf ``slots do throwError "rv_slots: expected `slots a k`"
  let args := e.getAppArgs
  let a := args[args.size - 2]!
  let some k := (← whnfD args[args.size - 1]!).nat? <|> args[args.size - 1]!.nat?
    | throwError "rv_slots: the slot count must be a literal"
  let aS ← Term.exprToSyntax a
  if k == 0 then
    evalTactic (← `(tactic| ihave $h:ident := slots_zero (a := $aS)))
    return
  let g ← getMainGoal
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "rv_slots: not an Iris goal"
  let la ← linAddr a
  let mut cands : Array (Nat × Nat × Name × Piece) := #[]
  for (nm, pers, ty) in irisHyps ig.hyps do
    if pers then continue
    let some pc ← classifyHyp ty | continue
    let some d ← linDiff (← linAddr pc.addr) la | continue
    let len := match pc with | .word _ n _ => if n == 8 then 1 else 0 | .block _ k => k
    if len == 0 || d % 8 != 0 || d + 8 * len > 8 * k then continue
    cands := cands.push (d / 8, len, nm, pc)
  -- Cover `[0, k)` from the left, preferring the longest piece at each position.
  let mut pos := 0
  let mut chosen : Array (Nat × Name × Piece) := #[]
  while pos < k do
    let here := cands.filter (·.1 == pos)
    let some best := here.foldl (fun b c => match b with
      | some b => if c.2.1 > b.2.1 then some c else some b | none => some c) none
      | throwError "rv_slots: nothing covers slot {pos} of {e}"
    chosen := chosen.push (best.2.1, best.2.2.1, best.2.2.2)
    pos := pos + best.2.1
  for (_, nm, pc) in chosen do
    if let .word _ _ known := pc then
      let n := mkIdent nm
      if known then evalTactic (← `(tactic| ihave $n:ident := slots_of_ptsN $$ $n:ident))
      else evalTactic (← `(tactic| ihave $n:ident := slots_of_word $$ $n:ident))
  let (c0, n0, p0) := chosen[0]!
  let acc := mkIdent n0
  let a0 ← Term.exprToSyntax p0.addr
  let mut cnt := c0
  for (c, nm, pc) in chosen.toList.drop 1 do
    let ai ← Term.exprToSyntax pc.addr
    evalTactic (← `(tactic| ihave $acc:ident :=
      (slots_cat (a := $a0) (b := $ai) $(Syntax.mkNumLit (toString cnt)) $(Syntax.mkNumLit (toString c))
        (by first | (rv_only; bv_omega) | bv_omega)) $$ $acc:ident $(mkIdent nm):ident))
    cnt := cnt + c
  evalTactic (← `(tactic| ihave $h:ident :=
    (slots_mvk (a := $a0) (b := $aS) (k := $(Syntax.mkNumLit (toString cnt))) (k' := $(Syntax.mkNumLit (toString k)))
      (by first | (rv_only; bv_omega) | bv_omega) rfl) $$ $acc:ident))

set_option hygiene false in
macro "rv_tailk " ks:term : tactic => `(tactic| (
  rv_slots Hs : slots (x 2 - 1440) 180
  sl_regs y hy
  have hcl : Clobbers x y callerSaved := by rw [← hy]; rv_clob
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; try exact hx0
  have hy10 : y 10 = x 10 := by rw [← hy]; sl_simp
  have hyf : RoF (y 11) := by rw [← hy]; sl_simp; rv_fmt
  have hyk : (chk 64 (roS (y 11)) $ks).getD (2 ^ 64) < 2 ^ 64 := by rw [← hy]; sl_simp; rv_fmt
  have hya : RoAs $ks (regArgs y) := by
    rw [← hy]; clear hy hcl hy0 hy10 hyf hyk; simp only [RoAs, regArgs]; sl_simp
    rv_roas
  iapply (rv_tail' (pm := pm) $ks (y := y) hcl hy0 hy10 hsp hsl hpm hfp hout hyf hyk hya) $$ HC Hs Hos HF Hbn Hd HK))

open Lean Meta Elab Tactic in
elab "rv_fin" : tactic => withMainContext do
  let g ← getMainGoal
  let e ← instantiateMVars (← regVal (← slGoalRegs g) 11)
  let some ⟨_, v⟩ ← getBitVecValue? e | throwError "rv_fin: format not a literal: {e}"
  let some ks := rvFmts.lookup v.toNat | throwError "rv_fin: unknown format {v}"
  let ksS ← `([$(ks.toArray.map (fun b => (if b then mkIdent ``true else mkIdent ``false : Term))),*])
  evalTactic (← `(tactic| rv_tailk $ksS))

open Lean Meta Elab Tactic in
/-- Run `k`; report if it logged errors. -/
def rvCtx (msg : MessageData) (k : TacticM Unit) : TacticM Unit := do
  let n := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  tryCatchRuntimeEx k fun ex => do
    logWarning m!"rv: exception in {msg}: {ex.toMessageData}"
    throw ex
  let n' := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  if n' > n then logWarning m!"rv: errors in {msg}"

open Lean Meta Elab Tactic in
/-- Prove the main goal by `t` inside an auxiliary theorem (keeps the proof term shallow). -/
def rvAux (t : TacticM Unit) : TacticM Unit := withCurrHeartbeats do
  let g ← getMainGoal
  let pc0 ← try pure m!"{← slGoalPcExpr g}" catch _ => pure m!"?"
  let gs ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [m.mvarId!]
    t
    let rest ← getGoals
    unless rest.isEmpty do
      logError m!"rv_aux: {rest.length} goals left"
      for r in rest do r.admit
    let v ← instantiateMVars m
    if v.hasMVar then
      let ms ← getMVars v
      logWarning m!"rv_aux: value has mvars {ms.map (mkMVar ·)} : {← ms.mapM fun m => do instantiateMVars (← m.getType)}"
    let r ← Closure.mkValueTypeClosure ty v true
    tryCatchRuntimeEx (do
        let nm ← mkAuxLemma (cache := false) r.levelParams.toList r.type r.value
        let c := mkAppN (mkConst nm r.levelArgs.toList) r.exprArgs
        g.assign c) fun ex => do
      logError m!"rv_aux at {pc0}: {ex.toMessageData}"
      g.admit
    pure []
  setGoals gs

/-- Whether `rv_go` proves branches in parallel tasks (`rvFork`). -/
def rvForkOn : Bool := true

/-- A branch proved in a parallel task by `rvFork`: the auxiliary theorem `name : type`, and the
declarations of the task (kernel-checked in its environment, the theorem last), its messages and
its own forked branches. -/
inductive RvFut where
  | mk (name : Lean.Name) (levelParams : List Lean.Name) (type : Lean.Expr)
      (task : Task (Array Lean.Declaration × Lean.MessageLog × Array RvFut))

abbrev RvFuts := IO.Ref (Array RvFut)

open Lean in
/-- Convert a kernel constant back into a declaration. -/
def rvDeclOf : ConstantInfo → Option Declaration
  | .thmInfo v => some (.thmDecl v)
  | .defnInfo v => some (.defnDecl v)
  | .axiomInfo v => some (.axiomDecl v)
  | .opaqueInfo v => some (.opaqueDecl v)
  | _ => none

open Lean in
/-- The constants of `k` not in `k0` and not in `skip`, in dependency order. -/
partial def rvNewConsts (k0 k : Kernel.Environment) (skip : NameSet) : Array ConstantInfo := Id.run do
  let new : NameMap ConstantInfo := k.constants.foldStage2 (fun (acc : NameMap ConstantInfo) n ci =>
    if k0.constants.contains n || skip.contains n then acc else acc.insert n ci) {}
  let rec visit (n : Name) (st : NameSet × Array ConstantInfo) : NameSet × Array ConstantInfo :=
    if st.1.contains n then st else
    match new.find? n with
    | none => st
    | some ci =>
      let st := (st.1.insert n, st.2)
      let st := ci.getUsedConstantsAsSet.foldl (fun st m => visit m st) st
      (st.1, st.2.push ci)
  let (_, out) := new.foldl (fun st n _ => visit n st) ({}, #[])
  return out

open Lean in
/-- A theorem proved by `sorry` (for failed branches). -/
def rvSorryThm (name : Name) (lps : List Name) (type : Lean.Expr) : Declaration :=
  .thmDecl { name, levelParams := lps, type, value := mkApp2 (mkConst ``sorryAx [.zero]) type (toExpr true) }

open Lean Meta Elab Tactic in
/-- Like `rvAux`, but `t` runs in a parallel task. The task elaborates the branch and kernel-checks
the auxiliary theorem (over the whole local context) in its own copy of the environment, with axioms
standing in for the theorems of its own forked branches; it never waits for other tasks. `rvJoin`
adds the declarations of all tasks to the environment. -/
def rvFork (fs : RvFuts) (t : RvFuts → TacticM Unit) : TacticM Unit := do
  unless rvForkOn do return ← rvAux (t fs)
  let g ← getMainGoal
  let ok ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasMVar then return none
    let lctx ← getLCtx
    if lctx.any (fun d => !d.isImplementationDetail && d.isLet) then return none
    let fvars := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.toExpr
    let type ← instantiateMVars (← mkForallFVars fvars ty)
    if type.hasMVar then return none
    return some (ty, fvars, type)
  let some (ty, fvars, type) := ok | return ← rvAux (t fs)
  let lps := (collectLevelParams {} type).params.toList
  -- Forked theorems are not in the environment until `rvJoin`, so `mkAuxDeclName` alone repeats.
  let base ← mkAuxDeclName `_rv
  let taken := (← fs.get).map fun (.mk n _ _ _) => n
  let mut i := taken.size
  while (← getEnv).contains (base ++ Name.mkSimple s!"f{i}") || taken.contains (base ++ Name.mkSimple s!"f{i}") do
    i := i + 1
  let name := base ++ Name.mkSimple s!"f{i}"
  g.assign (mkAppN (mkConst name (lps.map .param)) fvars)
  replaceMainGoal []
  let act : Unit → BaseIO (Array Declaration × MessageLog × Array RvFut) ←
      g.withContext <| Term.withDeclName name do
    let termCtx ← readThe Term.Context
    let termSt := { (← getThe Term.State) with syntheticMVars := {}, pendingMVars := [] }
    let metaCtx ← readThe Meta.Context
    let metaSt ← getThe Meta.State
    let coreCtx := (← readThe Core.Context).setOptions (Elab.async.set (← getOptions) false)
    let coreSt := { (← getThe Core.State) with
      messages := {}, traceState := {}, snapshotTasks := #[] }
    return fun (_ : Unit) => do
      let fs' ← IO.mkRef #[]
      let job : TermElabM (Array Declaration) := withCurrHeartbeats do
        let k0 := (← getEnv).toKernelEnv
        let res ← tryCatchRuntimeEx (do
            let m ← mkFreshExprSyntheticOpaqueMVar ty
            let rest ← Tactic.run m.mvarId! (t fs')
            unless rest.isEmpty do throwError "rv_fork: {rest.length} goals left"
            let v ← instantiateMVars m
            let v ← instantiateMVars (← mkLambdaFVars fvars v)
            if v.hasMVar then throwError "rv_fork: the proof has metavariables"
            pure (some v))
          fun ex => do logException ex; pure none
        let mut skip : NameSet := {}
        let mut decls := #[]
        if let some value := res then
          for .mk n ls ty _ in ← fs'.get do
            skip := skip.insert n
            addDecl (.axiomDecl { name := n, levelParams := ls, type := ty, isUnsafe := false })
          try
            addDecl (.thmDecl { name, levelParams := lps, type, value })
          catch ex => logException ex
        let k := (← getEnv).toKernelEnv
        for ci in rvNewConsts k0 k (skip.insert name) do
          match rvDeclOf ci with
          | some d => decls := decls.push d
          | none => logError m!"rv_fork: cannot export {ci.name}"
        let thm := match k.find? name with
          | some (.thmInfo v) => Declaration.thmDecl v
          | _ => rvSorryThm name lps type
        return decls.push thm
      let r ← (((job.run termCtx termSt).run metaCtx metaSt).run coreCtx coreSt).toBaseIO
      let subs ← fs'.get
      match r with
      | .ok (((decls, _), _), st) => return (decls, st.messages, subs)
      | .error ex =>
        let thm := rvSorryThm name lps type
        let msg ← MessageData.toString m!"rv_fork: {name} failed: {ex.toMessageData}"
        return (#[thm], MessageLog.empty.add { fileName := "", pos := ⟨0, 0⟩, data := msg, severity := .error }, subs)
  let task ← BaseIO.asTask (act ())
  fs.modify (·.push (.mk name lps type task))

open Lean Meta Elab Tactic in
/-- Wait for the forked branches and add their (already kernel-checked) declarations. -/
partial def rvJoin (fs : Array RvFut) : TacticM Unit := do
  for .mk _ _ _ task in fs do
    let (decls, msgs, subs) ← IO.wait task
    modifyThe Core.State fun s => { s with messages := s.messages ++ msgs }
    let add (d : Declaration) : TacticM Unit := do
      if d.getNames.any (← getEnv).contains then return
      match (← getEnv).addDeclCore 0 (← MonadRecDepth.getMaxRecDepth).toUSize d none (doCheck := false) with
      | .ok env => setEnv env
      | .error ex => throwKernelException ex
    for d in decls.pop do add d
    rvJoin subs
    if let some d := decls.back? then add d

open Lean Elab Tactic in
elab "rv_aux " t:tacticSeq : tactic => rvAux (evalTactic t)


set_option hygiene false in
macro "rv_eq" : tactic => `(tactic| (rw [← hY]; (try sl_simp) <;> first | with_reducible assumption | rv_fmt | (rv_only hsp hsl hx0; bv_omega) | decide +kernel))
set_option hygiene false in
macro "rv_ha" : tactic => `(tactic| (rw [← hY]; simp only [RoAs, regArgs, snArgs, List.tail_cons]; sl_simp; rv_roas))
set_option hygiene false in
macro "rv_retk" : tactic => `(tactic| (
  try ihave HF := rv_pk hout $$ HF
  rv_slots Hs : slots (x 2 - 1440) 180
  sl_regs Z hZ
  iapply (rv_ret (z := Z) (by rw [← hZ]; rv_clob) hFA hSF) $$ HK Hs Hos HF Hbn Hd))

set_option hygiene false in
macro "rv_fwk" : tactic => `(tactic| (
  rv_slots Hs : slots (x 2 - 1440) 180
  sl_regs y hy
  iapply (rv_fw (pm := pm) (y := y) (x := x) (by rw [← hy]; rv_clob) (by rw [← hy]; sl_simp; try exact hx0)
    (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
    hsp hpm hout) $$ HC Hs Hos HF Hbn Hd HK))


open Lean Meta Elab Tactic in
/-- Run a step; close its side goals with `rv_side`. -/
def rvStep (t : TSyntax `tactic) : TacticM Unit := do
  evalTactic t
  let mut wp := none
  for g' in ← getGoals do
    if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
      wp := some g'
    else
      setGoals [g']
      try evalTactic (← `(tactic| rv_side))
      catch _ => throwError "rv_step: side goal {g'}"
  let some w := wp | throwError "rv_step: no WP goal"
  setGoals [w]

open Lean Meta Elab Tactic in
/-- The `sw`/`sb` into the name buffer at `sp`. -/
def rvStore (hc : Ident) (pc : Nat) : TacticM Unit := withMainContext do
  let regs ← slGoalRegs (← getMainGoal)
  let (at?, o) ← linAddr (← regVal regs 2)
  let find (d : Int) : TacticM Lean.Name := do
    let some nm ← slFindAt (at?, o + d) 8 | throwError "rv_store: no word at sp+{d} ({pc})"
    return nm
  if pc == 0x400083e4 then
    evalTacticStr "ihave ⟨%u1, %v1, Hb4, Hb5⟩ := ptsN_cut 1 3 _ _ $$ Hb4"
    rvStep (← `(tactic| sl_step $hc with $(mkIdent `Hb4)))
    let n8 ← find 8
    let a ← rvHypAddr `Hb0
    let b4 ← rvHypAddr `Hb4
    let b5 ← rvHypAddr `Hb5
    let b8 ← rvHypAddr n8
    let d ← rvHypVal `Hb4
    evalTactic (← `(tactic| ihave $(mkIdent `Hbuf):ident := (buf_w41c (a := $a) (b4 := $b4) (b5 := $b5) (b8 := $b8) _ $d _ _
      (by decide +kernel) (by bv_omega) (by bv_omega) (by bv_omega)) $$ $(mkIdent `Hb0):ident $(mkIdent `Hb4):ident $(mkIdent `Hb5):ident $(mkIdent n8):ident))
  else
    let n0 ← find 0
    evalTacticStr s!"ihave ⟨%u0, %v0, Hb0, Hb4⟩ := ptsN_cut 4 4 _ _ $$ {n0}"
    rvStep (← `(tactic| sl_step $hc with $(mkIdent `Hb0)))
    unless pc == 0x400083dc do
      let n8 ← find 8
      let a ← rvHypAddr `Hb0
      let b4 ← rvHypAddr `Hb4
      let b8 ← rvHypAddr n8
      let c ← rvHypVal `Hb0
      evalTactic (← `(tactic| ihave $(mkIdent `Hbuf):ident := (buf_w4c (a := $a) (b4 := $b4) (b8 := $b8) $c _ _
        (by simp only [List.mem_append]; exact Or.inl (by decide +kernel)) (by bv_omega) (by bv_omega)) $$ $(mkIdent `Hb0):ident $(mkIdent `Hb4):ident $(mkIdent n8):ident))

def rvKs (ks : List Bool) : String := "[" ++ ", ".intercalate (ks.map toString) ++ "]"

open Lean Meta Elab Tactic in
/-- A non-tail call of `snprintf` or `fprintf`. -/
def rvCall (pc : Nat) : TacticM Unit := withMainContext do
  let regs ← slGoalRegs (← getMainGoal)
  let fmtR := if pc == 0x4000a4f4 then 12 else 11
  let e ← instantiateMVars (← regVal regs fmtR)
  let some ⟨_, v⟩ ← getBitVecValue? e | throwError "rv_call: format not a literal: {e}"
  if pc == 0x4000a4f4 then
    let some ks := rvSnFmts.lookup v.toNat | throwError "rv_call: unknown snprintf format {v}"
    evalTacticStr "rv_slots Hb : slots (x 2 - 96) 2"
    evalTacticStr "sl_regs Y hY"
    evalTacticStr s!"iapply (rv_snp (y := Y) (pm := pm) {rvKs ks} (x 2 - 1424) (x 2 - 96) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) hpm (by rv_eq) (by rv_eq) (by rv_eq) (by rv_ha)) $$ HC Hs Hos Hb Hbn Hd"
    evalTacticStr "iintro %os2 %x2 %f2 %⟨hc2, hf2, hs2⟩ Hs Hos Hbuf Hbn Hd"
    evalTacticStr "have hFA : FAg f f2 := fun r hr => (hf2 r hr).trans (hFA r hr)"
    evalTacticStr "have hSF := SameFds.trans hSF hs2"
  else
    let some ks := rvFmts.lookup v.toNat | throwError "rv_call: unknown format {v}"
    if v.toNat == 0x40018f88 then
      evalTacticStr "sl_regs Y hY"
      evalTacticStr s!"iapply (rv_fpB (y := Y) (pm := pm) {rvKs ks.tail} (x 2 - 1424) (x 10) (x 2 - 96) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) hpm (by rv_eq) hSF hout (by rv_eq) (by rv_eq) (by rv_eq) (by rv_ha)) $$ HC Hs Hos HF Hbuf Hbn Hd"
      evalTacticStr "iintro %os2 %x2 %f2 %⟨hc2, hf2, hs2⟩ Hs Hos HF Hbx Hbn Hd"
    else
      if ← rvHasHyp `Hbuf then evalTacticStr "ihave Hbx := buf_slots _ $$ Hbuf"
      evalTacticStr "sl_regs Y hY"
      evalTacticStr s!"iapply (rv_fpN (y := Y) (pm := pm) {rvKs ks} (x 2 - 1424) (x 10) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) (by rv_eq) hpm (by rv_eq) hSF hout (by rv_eq) (by rv_eq) (by rv_ha)) $$ HC Hs Hos HF Hbn Hd"
      evalTacticStr "iintro %os2 %x2 %f2 %⟨hc2, hf2, hs2⟩ Hs Hos HF Hbn Hd"
    evalTacticStr "have hFA : FAg f f2 := fun r hr => (hf2 r hr).trans (hFA r hr)"
    evalTacticStr "have hSF := hs2"
  evalTacticStr "subst hY"
  evalTacticStr "rw [clob_regs hc2]"
  evalTacticStr "simp only [callerSaved, updMany]"
  evalTacticStr "sl_simp"

open Lean Meta Elab Tactic in
/-- Symbolically execute `rv_disasm` from the goal's pc: steps, case splits on branches, reads
the string tables; stops at calls, computed jumps and accesses it cannot resolve. -/
partial def rvGo (fs : RvFuts) (hc hi : Ident) (one : Bool := false) (jtStop : Bool := false) (nc : Bool := false) (cnt : Nat := 0) : TacticM Unit := do
  let g ← getMainGoal
  let pc ← slGoalPcExpr g
  if pc.isAppOfArity ``ite 5 then
    evalTactic (← `(tactic| sl_cases))
    let gs ← getGoals
    let gs := if one then gs.take 1 else gs
    let mut out := #[]
    for g' in gs do
      setGoals [g']
      if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
        if jtStop || nc || one then rvGo fs hc hi one jtStop nc
        else rvFork fs fun fs => (rvGo fs hc hi one jtStop nc)
      out := out ++ (← getGoals)
    setGoals out.toList
    return
  let some ⟨_, v⟩ ← getBitVecValue? pc | do
    if jtStop || nc then return
    try (rvFork fs fun _ => do rvCtx m!"ret" (evalTactic (← `(tactic| rv_retk)))) catch ex => logError m!"rv_go: ret: {ex.toMessageData}"
  let pcN := v.toNat
  if pcN == 0x4000b020 then
    if jtStop || nc then return
    try (rvFork fs fun _ => do rvCtx m!"fwrite" (evalTactic (← `(tactic| rv_fwk)))) catch ex => logError m!"rv_go: fwrite: {ex.toMessageData}"
    return
  if pcN == 0x4000ad64 || pcN == 0x4000a4f4 then
    let ra ← instantiateMVars (← regVal (← slGoalRegs g) 1)
    if jtStop || nc then return
    unless (← getBitVecValue? ra).isSome do
      try (rvFork fs fun _ => do rvCtx m!"tail" (evalTactic (← `(tactic| rv_fin)))) catch ex => logError m!"rv_go: tail: {ex.toMessageData}"
      return
    rvCtx m!"call {pcN}" (rvCall pcN)
    rvFork fs fun fs => (rvGo fs hc hi one jtStop nc)
    return
  if pcN == 0x4000832c || pcN == 0x400089cc || pcN == 0x400083dc || pcN == 0x400083e4 then
    rvCtx m!"store {pcN}" (rvStore hc pcN)
    rvGo fs hc hi one jtStop nc
    return
  let some k := pcIndex? pcN | return
  let .insn i := textAt k | return
  if let some (_, tb, n, off, img, df, cs) := rvJts.find? (·.1 == pcN) then
    let some (rs, o, _) := i.memArg? | return
    let e ← regVal (← slGoalRegs g) rs
    let eS ← Term.exprToSyntax e
    let oS := Syntax.mkNumLit (toString o.toNat)
    let aS ← if o == 0 then pure eS else `($eS + ($oS : BitVec 64))
    let nS := Syntax.mkNumLit (toString n)
    let offS := Syntax.mkNumLit (toString off)
    let tbI := mkIdent tb
    let ht := mkIdent `Ht
    let h4 := mkIdent `h4
    let hJn := mkIdent `hJn
    let hJ := mkIdent `hJ
    let J := mkIdent `J
    let run (msg : String) (t : TSyntax `tactic) : TacticM Unit := do
      pure ()
      try evalTactic t catch ex => throwError "rv_go jt {msg} at {aS}: {ex.toMessageData}"
    run "pts" (← `(tactic| ihave $ht:ident := (jt_pts $tbI $nS $offS $(mkIdent img) (by decide) $aS (jt_bnd (by bv_decide) (by decide)) (by bv_decide)) $$ $hi:ident))
    run "h4" (← `(tactic| have $h4 : ($aS - (&_etext#64 + BitVec.ofNat 64 $offS)) &&& 3#64 = 0#64 := by bv_decide))
    run "hJn" (← `(tactic| have $hJn : (($aS - (&_etext#64 + BitVec.ofNat 64 $offS)).toNat / 4) < $nS := jt_bnd (by bv_decide) (by decide)))
    run "gen" (← `(tactic| generalize $hJ:ident : (($aS - (&_etext#64 + BitVec.ofNat 64 $offS)).toNat / 4) = $J at $hJn:ident ⊢))
    run "aln" (← `(tactic| have $(mkIdent `hal) : ($aS).toNat % 4 = 0 := toNat_mod_of_and 2 (by bv_decide) (by decide)))
    run "genA" (← `(tactic| generalize $(mkIdent `hA) : $aS = $(mkIdent `A) at $(mkIdent `hal):ident ⊢))
    run "step" (← `(tactic| rv_lw $hc with $ht))
    evalTacticStr "iclear Ht"
    let mut out := #[]
    for (j, t) in cs do
      let jS := Syntax.mkNumLit (toString j)
      let tS := Syntax.mkNumLit (toString t)
      evalTactic (← `(tactic| by_cases $(mkIdent `hj) : $J = $jS))
      let [gp, gn] ← getGoals | throwError "rv_go: jt split"
      setGoals [gp]
      run "case" (← `(tactic| (subst $(mkIdent `hj); have $hJ := jt_eq $h4 $hJ; clear $hJn; rw [show $tbI $jS = ($tS : BitVec 32) by decide +kernel])))
      unless jtStop do rvCtx m!"jt {pcN} case {j}" (rvFork fs fun fs => (rvGo fs hc hi one jtStop nc))
      out := out ++ (← getGoals)
      setGoals [gn]
    run "dflt" (← `(tactic| (rw [$(mkIdent df):ident $J $hJn (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; clear $hJ $h4 $hJn)))
    unless jtStop do rvCtx m!"jt {pcN} default" (rvFork fs fun fs => (rvGo fs hc hi one jtStop nc))
    setGoals (out.toList ++ (← getGoals))
    return
  if i.accessKind != 0 then
    let s ← saveState
    let found ← (do Pure.pure (← slFindPts i).isSome) <|> (Pure.pure false : TacticM Bool)
    s.restore
    if found then
      rvCtx m!"step {pcN}" (evalTactic (← `(tactic| sl_step $hc)))
    else
      let some (rs, off, n) := i.memArg? | return
      let e ← regVal (← slGoalRegs g) rs
      if let some ⟨_, av⟩ ← getBitVecValue? (← instantiateMVars e) then
        let a := (av.toNat + off.toNat) % 2 ^ 64
        if let some (n', w) := rvRo.lookup a then
          if i.accessKind == 1 && n == n' then
            evalTacticStr s!"ihave Ht := (ro_pts (pm := pm) ({a} : BitVec 64) {n'} ({w} : BitVec (8 * {n'})) (by decide +kernel) (by decide)) $$ HI"
            rvStep (← `(tactic| sl_step $hc with $(mkIdent `Ht)))
            evalTacticStr "iclear Ht"
            rvGo fs hc hi one jtStop nc
            return
      unless i.accessKind == 1 && n == 8 do return
      let eS ← Term.exprToSyntax e
      let offS := Syntax.mkNumLit (toString off.toNat)
      let aS ← if off == 0 then pure eS else `($eS + ($offS : BitVec 64))
      try rvCtx m!"tbl {pcN}" <| evalTactic (← `(tactic| (
          have ⟨$(mkIdent `hb):ident, $(mkIdent `hb8):ident, hal0⟩ : $aS - 0x40019e70#64 < 872#64 ∧
              ($aS - 0x40019e70#64) &&& 7#64 = 0#64 ∧ $aS &&& BitVec.ofNat 64 (2 ^ 3 - 1) = 0#64 := by bv_decide
          have $(mkIdent `hal):ident : ($aS).toNat % 8 = 0 := toNat_mod_of_and 3 hal0 (by decide)
          clear hal0
          generalize $(mkIdent `hA):ident : $aS = $(mkIdent `A) at $(mkIdent `hb):ident $(mkIdent `hb8):ident $(mkIdent `hal):ident ⊢
          ihave Ht := (rvAt_pts (pm := _) $(mkIdent `A) $(mkIdent `hb) $(mkIdent `hb8)) $$ $hi:ident)))
      catch _ => throwError "rv_go: table bounds at {pcN}: {e}" 
      rvFork fs fun fs => do
        rvCtx m!"step {pcN}" (evalTactic (← `(tactic| sl_step $hc with Ht)))
        evalTactic (← `(tactic| iclear Ht))
        let gs ← getGoals
        let mut wp := none
        for g' in gs do
          if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
            wp := some g'
          else
            setGoals [g']
            evalTactic (← `(tactic| rv_side))
        let some w := wp | throwError "rv_go: no WP goal"
        setGoals [w]
        rvFork fs fun fs => (rvGo fs hc hi one jtStop nc 0)
      return
  else
    rvCtx m!"step {pcN}" (evalTactic (← `(tactic| sl_step $hc)))
  let gs ← getGoals
  let mut wp := none
  for g' in gs do
    if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
      wp := some g'
    else
      setGoals [g']
      try rvCtx m!"side {pcN}: {g'}" (evalTactic (← `(tactic| rv_side)))
      catch _ => throwError "rv_go: side goal at {pcN}: {g'}"

  let some w := wp | throwError "rv_go: no WP goal"
  setGoals [w]
  if cnt ≥ 6 && !(one || jtStop || nc) then rvFork fs fun fs => (rvGo fs hc hi one jtStop nc 0)
  else rvGo fs hc hi one jtStop nc (cnt + 1)

elab "rv_go " hc:ident hi:ident : tactic => do
  let fs ← IO.mkRef #[]
  rvGo fs hc hi
  rvJoin (← fs.get)

section main
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt] [Holds SafeJIT.Sep.snprintf_spec.Stmt]
  [Holds SafeJIT.Sep.fwrite_spec.Stmt]

/- `Elab.async false`: auxiliary declarations are kernel-checked synchronously, so failures are
reported where they occur. `rv_go` proves the branches in parallel tasks (`rvFork`). -/
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
spec_holds rv_disasm_spec := by
  iintro #HC Hs Hos HF Hbn Hd HK
  ihave #Hc := rtCtx_text $$ HC
  ihave #HI := (show rtCtx pm ⊢ roImg pm by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H) $$ HC
  unfold rvW at hsl ⊢
  ihave ⟨Hs, Hfr⟩ := (slots_split (a := x 2 - 1440) (b := x 2 - 96) 168 12 (by bv_omega)).1 $$ Hs
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - 1440) (b := x 2 - 1424) 2 166 (by bv_omega)).1 $$ Hs
  have hFA : FAg f f := fun _ _ => rfl
  have hSF := SameFds.refl os
  iterate 27 sl_step Hc
  sl_cases h1
  · rv_go Hc HI
  rv_go Hc HI

end main

end SafeJIT.Sep
