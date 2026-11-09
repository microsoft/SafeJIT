import JuicySteak.Prog.Vfprintf
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # Formats against argument lists

`FmtA` is `FmtV` with the argument slots given as a list: the form a caller passing register
arguments can establish. `FmtA.toV` gives `FmtV` once the list is stored at `ap`. -/

theorem load_bytes {μ : Mem} : ∀ {n : Nat} {a : Addr} {w : BitVec (8 * n)}, μ.load a n = some w →
    ∀ i < n, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = w.extractLsb' (8 * i) 8
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, w, h, i, hi => by
    have h' : ∃ c r, μ a = some c ∧ μ.load (a + 1) n = some r ∧ w = (r ++ c.val).cast (by omega) := by
      simp only [load] at h
      cases hc : μ a <;> cases hr : μ.load (a + 1) n <;> simp_all
    obtain ⟨c, r, hc, hr, rfl⟩ := h'
    rcases i with _ | i
    · refine ⟨c, by simpa using hc, ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hj]
    · obtain ⟨c', hc', hv⟩ := load_bytes hr i (by omega)
      refine ⟨c', ?_, ?_⟩
      · rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm] at hc'; exact hc'
      · rw [hv]; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj,
          decide_true, Bool.true_and]
        rw [if_neg (by omega)]
        simp [show 8 * (i + 1) + j - 8 = 8 * i + j by omega, show 8 * i + j < 8 * n by omega]

theorem load_low4 {μ : Mem} {a : Addr} {v : BitVec 64} (h : μ.load a 8 = some v) :
    μ.load a 4 = some (v.extractLsb' 0 32) := by
  apply load_of_bytes; intro i hi
  obtain ⟨c, hc, hv⟩ := load_bytes h i (by omega)
  refine ⟨c, hc, ?_⟩
  rw [hv]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_extractLsb', hj, show 8 * i + j < 32 by omega]

/-- The low word of argument `i`. -/
def argW (args : List (BitVec 64)) (i : Nat) : BitVec 32 := (args.getD i 0).extractLsb' 0 32

namespace Dir

def widthA (d : Dir) (args : List (BitVec 64)) : BitVec 64 :=
  if d.wstar then
    let w := argW args 0
    BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)
  else BitVec.ofNat 64 d.wlit

def precVA (d : Dir) (args : List (BitVec 64)) : BitVec 32 :=
  match d.prec with
  | none => 0xffffffff#32
  | some none => let p := argW args (if d.wstar then 1 else 0); if p.slt 0 then 0xffffffff#32 else p
  | some (some v) => BitVec.ofNat 32 v

end Dir

/-- `DirOk` with the slots given by `args`. -/
def DirA (s : Sink) (μ : Mem) (sp : Addr) (t : List Byte) (args : List (BitVec 64)) (b : Nat) : Prop :=
  let d := parseDir t
  let w := d.widthA args
  let p := d.precVA args
  d.nargs ≤ args.length ∧
  (d.isInt → intMax w p ≤ b) ∧
  (d.conv = 99 → max w.toNat 1 ≤ b) ∧
  (d.conv = 115 → let v := args.getD d.valSlot 0
    ∃ n, (v ≠ 0 → StrOk s μ sp v p n) ∧ (v = 0 → 6 ≤ n) ∧ max w.toNat n ≤ b) ∧
  ((d.conv = 101 ∨ d.conv = 69) → eMax w p ≤ b) ∧
  (d.conv = 37 → 1 ≤ b) ∧
  (¬ d.hasArg → d.conv ≠ 37 → 1 + t.length - d.rest.length ≤ b)

/-- `FmtV` with the slots given by `args`. -/
inductive FmtA (s : Sink) (μ : Mem) (sp : Addr) : List Byte → List (BitVec 64) → Nat → Prop
  | nil (args : List (BitVec 64)) : FmtA s μ sp [] args 0
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) (m : Nat) : c ≠ 37 → FmtA s μ sp t args m →
      FmtA s μ sp (c :: t) args (m + 1)
  | dir (t : List Byte) (args : List (BitVec 64)) (b m : Nat) : DirA s μ sp t args b →
      FmtA s μ sp (parseDir t).rest (args.drop (parseDir t).nargs) m →
      FmtA s μ sp (37 :: t) args (b + m)

/-- Reads allowed against `(s, μ, sp)` are allowed against `(s', μ', sp')` and see the same bytes. -/
def RdTo (s : Sink) (μ : Mem) (sp : Addr) (s' : Sink) (μ' : Mem) (sp' : Addr) : Prop :=
  ∀ a n, s.Rd μ a n sp → s'.Rd μ' a n sp' ∧ ∀ j k, j + k ≤ n →
    μ'.load (a + BitVec.ofNat 64 j) k = μ.load (a + BitVec.ofNat 64 j) k

/-- `args` are stored at `ap` in `μ`, readable against `(s, sp)`. -/
def ArgsAt (s : Sink) (μ : Mem) (sp ap : Addr) (args : List (BitVec 64)) : Prop :=
  ap.toNat % 8 = 0 ∧ (∀ j k, j + k ≤ 8 * args.length → s.Rd μ (ap + BitVec.ofNat 64 j) k sp) ∧
  ∀ i < args.length, μ.load (ap + BitVec.ofNat 64 (8 * i)) 8 = some (args.getD i 0)

theorem ArgsAt.drop {s : Sink} {μ : Mem} {sp ap : Addr} {args : List (BitVec 64)} (h : ArgsAt s μ sp ap args)
    (k : Nat) (hk : k ≤ args.length) : ArgsAt s μ sp (ap + BitVec.ofNat 64 (8 * k)) (args.drop k) := by
  obtain ⟨hal, hR, hl⟩ := h
  refine ⟨?_, fun j l hjl => ?_, fun i hi => ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [ofNat_add_ofNat]; exact hR _ _ (by simp at hjl; omega)
  · rw [ofNat_add_ofNat, show 8 * k + 8 * i = 8 * (k + i) by omega, hl _ (by simp at hi; omega)]
    simp [List.getD_eq_getElem?_getD]

theorem StrOk.to {s s' : Sink} {μ μ' : Mem} {sp sp' v : Addr} {p : BitVec 32} {n : Nat}
    (h : StrOk s μ sp v p n) (hT : RdTo s μ sp s' μ' sp') : StrOk s' μ' sp' v p n := by
  obtain ⟨q1, q2, q3, q4⟩ := h
  obtain ⟨r2, l2⟩ := hT _ _ q2
  refine ⟨q1, r2, fun i hi => ?_, fun hq => ?_⟩
  · rw [l2 i 1 (by omega)]; exact q3 i hi
  · obtain ⟨r1, r2⟩ := q4 hq
    obtain ⟨t1, l1⟩ := hT _ _ r1
    exact ⟨t1, by rw [l1 n 1 (by omega)]; exact r2⟩

theorem DirA.toOk {s s' : Sink} {μ μ' : Mem} {sp sp' ap : Addr} {t : List Byte} {args : List (BitVec 64)}
    {b : Nat} (h : DirA s μ sp t args b) (hA : ArgsAt s' μ' sp' ap args) (hT : RdTo s μ sp s' μ' sp') :
    DirOk s' μ' sp' t ap b := by
  obtain ⟨hn, hi, hc, hs, he, hp, hq⟩ := h
  obtain ⟨hal, hR, hl⟩ := hA
  have h32 : ∀ i < args.length, Dir.arg32 μ' ap i = argW args i := fun i hi => by
    unfold Dir.arg32 argW; rw [load_low4 (hl i hi)]; rfl
  have hw : (parseDir t).width μ' ap = (parseDir t).widthA args := by
    unfold Dir.width Dir.widthA; split
    · rw [h32 0 (by unfold Dir.nargs at hn; split at hn <;> simp_all <;> omega)]
    · rfl
  have hpv : (parseDir t).precV μ' ap = (parseDir t).precVA args := by
    unfold Dir.precV Dir.precVA
    cases hpn : (parseDir t).prec with
    | none => rfl
    | some o =>
      cases o with
      | none =>
        simp only
        rw [h32 _ (by unfold Dir.nargs at hn; rw [hpn] at hn; split <;> simp_all <;> omega)]
      | some v => rfl
  refine ⟨hal, by simpa using hR 0 (8 * (parseDir t).nargs) (by omega), ?_, ?_, ?_, ?_, hp, hq⟩
  · rw [hw, hpv]; exact hi
  · rw [hw]; exact hc
  · intro h115
    have hv : μ'.load (ap + BitVec.ofNat 64 (8 * (parseDir t).valSlot)) 8 = some (args.getD (parseDir t).valSlot 0) :=
      hl _ (by
        have : (parseDir t).hasArg = true := by simp [Dir.hasArg, h115]
        unfold Dir.nargs at hn; unfold Dir.valSlot; rw [this] at hn; split <;> split <;> simp_all <;> omega)
    obtain ⟨n, h1, h2, h3⟩ := hs h115
    simp only [hv, Option.getD_some, hw, hpv]
    exact ⟨n, fun hv0 => (h1 hv0).to hT, h2, h3⟩
  · rw [hw, hpv]; exact he

theorem FmtA.toV {s s' : Sink} {μ μ' : Mem} {sp sp' : Addr} {fs : List Byte} {args : List (BitVec 64)} {m : Nat}
    (h : FmtA s μ sp fs args m) (hT : RdTo s μ sp s' μ' sp') :
    ∀ {ap : Addr}, ArgsAt s' μ' sp' ap args → FmtV s' μ' sp' fs ap m := by
  induction h with
  | nil args => intro ap _; exact .nil ap
  | lit c t args m hc _ ih => intro ap hA; exact .lit c t ap m hc (ih hA)
  | dir t args b m hd _ ih =>
    intro ap hA
    exact .dir t ap b m (hd.toOk hA hT) (ih (hA.drop _ hd.1))

/-- `EOb` with the slots given by `args`. -/
inductive EObA : List Byte → List (BitVec 64) → Prop
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) : c ≠ 37 → EObA t args → EObA (c :: t) args
  | dir (t : List Byte) (args : List (BitVec 64)) :
      EObA (parseDir t).rest (args.drop (parseDir t).nargs) → EObA (37 :: t) args
  | here (t : List Byte) (args : List (BitVec 64)) : (parseDir t).conv = 101 →
      args.getD (parseDir t).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 → EObA (37 :: t) args

theorem EObA.toE {s s' : Sink} {μ μ' : Mem} {sp sp' : Addr} {fs : List Byte} {args : List (BitVec 64)} {m : Nat}
    (h : FmtA s μ sp fs args m) : ∀ {ap : Addr}, ArgsAt s' μ' sp' ap args → EObA fs args → EOb μ' fs ap := by
  induction h with
  | nil args => intro ap _ he; cases he
  | lit c t args m hc _ ih =>
    intro ap hA he
    cases he with
    | lit _ _ _ _ he => exact .lit c t ap hc (ih hA he)
    | dir => exact absurd rfl hc
    | here => exact absurd rfl hc
  | dir t args b m hd _ ih =>
    intro ap hA he
    cases he with
    | lit _ _ _ h => exact absurd rfl h
    | dir _ _ he => exact .dir t ap (ih (hA.drop _ hd.1) he)
    | here _ _ h1 h2 =>
      refine .here t ap h1 ?_
      have hn := hd.1
      have : (parseDir t).hasArg = true := by simp [Dir.hasArg, h1]
      rw [hA.2.2 _ (by unfold Dir.nargs at hn; unfold Dir.valSlot; rw [this] at hn; split <;> split <;> simp_all <;> omega)]
      exact h2

/-- Moving a sink's `o` lower down the stack, with stack writes below the caller's `sp`. -/
theorem rdTo_reo {μ ν : Mem} {S : Addr → Prop} {s : Sink} {sp sp' o' : Addr} (hF : Frame μ ν S) (hK : KeepPerm μ ν)
    (hS : StackBelow S sp) (hsp : sp'.toNat ≤ sp.toNat) (ho : &__libc_stack ≤ o'.toNat) (ho' : o'.toNat + 32 ≤ sp.toNat) :
    RdTo s μ sp { s with o := o' } ν sp' := by
  intro a n h
  refine ⟨⟨h.1, hK.can h.2.1, ⟨h.2.2.1.1.mono hsp, ?_, h.2.2.1.2.2.1, h.2.2.1.2.2.2⟩, h.2.2.2⟩, fun j k hjk => h.ld hF hS j k hjk⟩
  have := h.2.2.1.1; unfold AboveSp at this; show Disj a n o' 32; unfold Disj; omega

theorem rdTo_file {μ ν : Mem} {S : Addr → Prop} {fp sp sp' o o' : Addr} (hF : Frame μ ν S) (hK : KeepPerm μ ν)
    (hS : StackBelow S sp) (hsp : sp'.toNat ≤ sp.toNat) (ho : &__libc_stack ≤ o'.toNat) (ho' : o'.toNat + 32 ≤ sp.toNat) :
    RdTo (fileSink fp o) μ sp (fileSink fp o') ν sp' :=
  rdTo_reo (s := fileSink fp o) hF hK hS hsp ho ho'

/-! ## `fprintf` -/

def fprintfAddr : Addr := &fprintf#64

/-- What `fprintf` may write: its frame and those below, the `FILE`'s state, `fmt_e`'s statics. -/
def fpFoot (sp fp a : Addr) : Prop := InR (sp - 1328#64) 1328 a ∨ InR (fp + 12#64) 4108 a ∨ InR eStatic 1300 a

/-- The continuation of `fprintf(f, …)`. -/
def FpK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' f' μ' os', FAg f f' → Clobbers x x' callerSaved → Frame μ μ' (fpFoot (x 2) (x 10)) →
    KeepPerm μ μ' → textSegment.loaded μ' → PosOk μ' (x 10) → os'.fs = os.fs → os'.fds = os.fds →
    Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

/-- The sink against which callers state format facts (its `o` is immaterial below `sp`). -/
abbrev callSink (fp sp : Addr) : Sink := fileSink fp (sp - 32#64)

/-- The register arguments `a2..a7`. -/
abbrev regArgs (x : Nat → BitVec 64) : List (BitVec 64) := [x 12, x 13, x 14, x 15, x 16, x 17]

set_option maxHeartbeats 8000000 in
/-- `fprintf(f, fmt, …)` on an output stream `f`, with register arguments. -/
theorem fprintf_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fs : List Byte) (m : Nat)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1328 (x 2))
    (hf : FilePtr (x 10)) (hpos : PosOk μ (x 10)) (hout : FileOut μ os (x 10))
    (hB : Bytes μ (x 11) (fs ++ [0])) (hR : (callSink (x 10) (x 2)).Rd μ (x 11) (fs.length + 1) (x 2))
    (hnz : ∀ c ∈ fs, c ≠ 0) (hV : FmtA (callSink (x 10) (x 2)) μ (x 2) fs (regArgs x) m)
    (k : FpK n x f μ os) :
    Wp n ⟨fprintfAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf2 := hf; unfold FilePtr at hf2
  have hD' := hD; unfold dataLo dataLen at hD'
  unfold fprintfAddr
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hF1s : Frame μ μ1 (InR (x 2 - 80#64) 80) := by simp only [μ1]; stack_frame
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; keep_perm
  have hSB : StackBelow (InR (x 2 - 80#64) 80) (x 2) := fun a h => by unfold InR at h; bv_omega
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1s fun a h => by unfold InR at h; bv_omega
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have hpos1 : PosOk μ1 (x 10) := by
    obtain ⟨pos, hp, hp4⟩ := hpos
    exact ⟨pos, hF1s.load hp fun i hi h => by unfold InR at h; bv_omega, hp4⟩
  have hout1 : FileOut μ1 os (x 10) := hout.frame hF1s (fun i hi h => by unfold InR at h; bv_omega) rfl
  have l1 : μ1.load (x 2 + 18446744073709551536#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have hT := rdTo_file (fp := x 10) (o := x 2 - 32#64) (o' := x 2 - 128#64) hF1s hK1 hSB (sp' := x 2 - 80#64) (by bv_omega) (by bv_omega) (by bv_omega)
  have e1 : x 2 + 18446744073709551536#64 = x 2 - 80#64 := by bv_omega
  have e2 : x 2 - 80#64 + 18446744073709551568#64 = x 2 - 128#64 := by bv_omega
  have e3 : x 2 - 80#64 + 32#64 = x 2 - 48#64 := by bv_omega
  wp_step
  refine vfprintf_spec n _ f μ1 os fs m (by reg_eq hx0) hD1 ht1 ?_ (by reg_simp; exact hf) (by reg_simp; exact hpos1)
    (by reg_simp; exact hout1) ?_ ?_ (by reg_simp; exact hnz) ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp
    exact hB.frame hF1s hK1 fun i hi h => by
      have := hR.1.lt; have := hR.2.2.1.1; unfold AboveSp at this; unfold InR at h; simp at hi; bv_omega
  · simp only [vsp]; reg_simp; rw [e1, e2]; exact (hT _ _ hR).1
  · simp only [vsp]; reg_simp; rw [e1, e2, e3]
    refine hV.toV hT ⟨by bv_omega, fun j l hjl => ?_, fun i hi => ?_⟩
    · simp at hjl
      have ha : (x 2 - 48#64 + BitVec.ofNat 64 j).toNat = (x 2).toNat - 48 + j := by bv_omega
      have hW := hD1'.sub (b := x 2 - 48#64 + BitVec.ofNat 64 j) (m := l) (by rw [ha]; bv_omega) (by rw [ha]; bv_omega)
      refine ⟨hW.1, hW.2.1, ⟨?_, ?_, fun _ => ?_, fun h0 => absurd h0 (by simp only [fileSink]; bv_omega)⟩, ?_⟩ <;>
        simp only [AboveSp, Disj, eStatic, fileSink] <;> rw [ha] <;> bv_omega
    · simp at hi
      obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 0) = x 2 + 18446744073709551536#64 + 32#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 1) = x 2 + 18446744073709551536#64 + 40#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 2) = x 2 + 18446744073709551536#64 + 48#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 3) = x 2 + 18446744073709551536#64 + 56#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 4) = x 2 + 18446744073709551536#64 + 64#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 5) = x 2 + 18446744073709551536#64 + 72#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
  · intro x3 f3 μ3 os3 hf3 hc hF3 hK3 ht3 hpos3 hfs3 hfds3
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3 hpos3
    have m1 : μ3.load (x 2 + 18446744073709551536#64 + 24#64) 8 = some (x 1) := hF3.load l1 fun i hi h => by
      unfold vfFoot InR eStatic at h; rcases h with h | h | h <;> bv_omega
    have hD3' := hD.keep (hK1.trans hK3); unfold dataLo dataLen at hD3'
    wps hD3'
    simp only [m1, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ _ hf3 (clobbers_restore' (B := [1, 2]) (by clob (fun _ _ => rfl)) ?_)
      ((hF1s.mono fun a h => ?_).trans (hF3.mono fun a h => ?_)) (hK1.trans hK3) ht3 hpos3 hfs3 hfds3
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · reg_simp
      · reg_simp; bv_omega
    · left; unfold InR at *; bv_omega
    · unfold vfFoot at h; unfold fpFoot
      rcases h with h | h | h
      · left; unfold InR at *; bv_omega
      · exact .inr (.inl h)
      · exact .inr (.inr h)

end JuicySteak.Image
