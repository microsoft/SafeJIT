/-
`main` (`0x401030`): its code, the helpers its proof shares, and its error exits
(`usage`, `fprintf(stderr, …); exit(1)` and `perror(file); exit(1)`).
-/
import SafeJIT.X86.Sep.Intf.Main
import SafeJIT.X86.Sep.Intf.Strcmp
import SafeJIT.X86.Sep.Intf.Strncmp
import SafeJIT.X86.Sep.Intf.Strtol
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.CompErrTail
import SafeJIT.X86.Sep.Globals

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `main`, `0x401030`–`0x4012c0`. -/
def mnCode : List Byte :=
  [0x41, 0x56, 0x49, 0x89, 0xf6, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x83, 0xff, 0x01, 0x0f, 0x8e,
   0x42, 0x02, 0x00, 0x00, 0x8d, 0x47, 0xfe, 0x48, 0x8d, 0x6e, 0x08, 0x45, 0x31, 0xed, 0x4c, 0x8d,
   0x64, 0xc6, 0x10, 0xeb, 0x13, 0x0f, 0x1f, 0x00, 0xc6, 0x05, 0x11, 0x11, 0x02, 0x00, 0x00, 0x48,
   0x83, 0xc5, 0x08, 0x4c, 0x39, 0xe5, 0x74, 0x78, 0x48, 0x8b, 0x5d, 0x00, 0xbe, 0x9a, 0x83, 0x41,
   0x00, 0x48, 0x89, 0xdf, 0xe8, 0x77, 0x9d, 0x00, 0x00, 0x85, 0xc0, 0x74, 0xdb, 0xba, 0x10, 0x00,
   0x00, 0x00, 0xbe, 0xa3, 0x83, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xa1, 0x9d, 0x00, 0x00, 0x85,
   0xc0, 0x0f, 0x84, 0x39, 0x01, 0x00, 0x00, 0xba, 0x0d, 0x00, 0x00, 0x00, 0xbe, 0xb4, 0x83, 0x41,
   0x00, 0x48, 0x89, 0xdf, 0xe8, 0x87, 0x9d, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x84, 0x57, 0x01, 0x00,
   0x00, 0xbe, 0xc2, 0x83, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x32, 0x9d, 0x00, 0x00, 0x85, 0xc0,
   0x0f, 0x85, 0x22, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc5, 0x08, 0xc6, 0x05, 0xab, 0x10, 0x02, 0x00,
   0x01, 0x4c, 0x39, 0xe5, 0x75, 0x92, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x4d, 0x85, 0xed, 0x0f, 0x84, 0x9d, 0x01, 0x00, 0x00, 0x80, 0x3d, 0x80, 0x10, 0x02, 0x00, 0x00,
   0x0f, 0x85, 0x5c, 0x01, 0x00, 0x00, 0xe8, 0x35, 0x42, 0x00, 0x00, 0xbe, 0xe9, 0x83, 0x41, 0x00,
   0x4c, 0x89, 0xef, 0xe8, 0xd8, 0x98, 0x00, 0x00, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xc0, 0x0f, 0x84,
   0x9a, 0x01, 0x00, 0x00, 0x31, 0xf6, 0xba, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc7, 0xe8, 0x0d,
   0x9a, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x85, 0x63, 0x01, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x4d,
   0x9a, 0x00, 0x00, 0x48, 0x89, 0xc5, 0x48, 0x3d, 0x00, 0x00, 0x00, 0x40, 0x0f, 0x87, 0x4c, 0x01,
   0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xe2, 0x99, 0x00, 0x00, 0x85, 0xc0,
   0x0f, 0x85, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8d, 0x7d, 0x01, 0xe8, 0x01, 0x50, 0x00, 0x00, 0x48,
   0x89, 0xd9, 0x48, 0x89, 0xea, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x49, 0x89, 0xc4,
   0xe8, 0x7b, 0x97, 0x00, 0x00, 0x48, 0x39, 0xc5, 0x0f, 0x85, 0x30, 0x01, 0x00, 0x00, 0x41, 0xc6,
   0x04, 0x2c, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x45, 0x99, 0x00, 0x00, 0x4c, 0x89, 0xee, 0x4c, 0x89,
   0xe7, 0xe8, 0xfa, 0x3a, 0x00, 0x00, 0x48, 0x8b, 0x35, 0x6b, 0xc1, 0x02, 0x00, 0x48, 0xba, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x48, 0x09, 0xd0, 0x31, 0xd2, 0x48, 0x89, 0xc7, 0xe8,
   0xbc, 0x41, 0x00, 0x00, 0x48, 0x8b, 0x3d, 0xcd, 0x0f, 0x02, 0x00, 0xe8, 0x00, 0x93, 0x00, 0x00,
   0x5b, 0x31, 0xc0, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8d, 0x7b, 0x10, 0xe8, 0x47, 0xa4, 0x00, 0x00, 0x89, 0x05, 0x95, 0x0f, 0x02, 0x00, 0xe9,
   0x7b, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0xbe, 0xce, 0x83, 0x41, 0x00, 0x48, 0x89, 0xdf,
   0xe8, 0xfb, 0x9b, 0x00, 0x00, 0x85, 0xc0, 0x75, 0x27, 0xc6, 0x05, 0x7d, 0x0f, 0x02, 0x00, 0x01,
   0xe9, 0x5a, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x00, 0x48, 0x8d, 0x7b, 0x0d, 0xe8, 0x0f, 0xa4, 0x00,
   0x00, 0x89, 0x05, 0x61, 0x0f, 0x02, 0x00, 0xe9, 0x43, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0xbe, 0xd9, 0x83, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xc3, 0x9b, 0x00, 0x00, 0x85, 0xc0, 0x75,
   0x0f, 0xc6, 0x05, 0x46, 0x0f, 0x02, 0x00, 0x01, 0xe9, 0x22, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0x80, 0x3b, 0x2d, 0x74, 0x41, 0x4d, 0x85, 0xed, 0x75, 0x3c, 0x49, 0x89, 0xdd, 0xe9, 0x0d, 0xfe,
   0xff, 0xff, 0xe8, 0x59, 0x09, 0x01, 0x00, 0x84, 0xc0, 0x0f, 0x85, 0x97, 0xfe, 0xff, 0xff, 0xba,
   0x2b, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0xbf, 0xe0, 0x89, 0x41, 0x00, 0x48, 0x8b,
   0x0d, 0x0b, 0x0f, 0x02, 0x00, 0xe8, 0x06, 0x96, 0x00, 0x00, 0xc6, 0x05, 0xef, 0x0e, 0x02, 0x00,
   0x00, 0xe9, 0x70, 0xfe, 0xff, 0xff, 0x49, 0x8b, 0x3e, 0xe8, 0x42, 0x4b, 0x00, 0x00, 0x48, 0x8b,
   0x3d, 0xeb, 0x0e, 0x02, 0x00, 0x4c, 0x89, 0xea, 0xbe, 0x10, 0x8a, 0x41, 0x00, 0x31, 0xc0, 0xe8,
   0xcc, 0x92, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x82, 0xa5, 0x00, 0x00, 0x4c, 0x89,
   0xef, 0xe8, 0x1a, 0x99, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x70, 0xa5, 0x00, 0x00]

/-- The bytes of `jit_supported` (`0x411bb0`): `mov $1,%eax; ret`. -/
def mnJsCode : List Byte := [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]

def mnNoJit : List Byte := sb "--no-jit"
def mnThr : List Byte := sb "--jit-threshold="
def mnMd : List Byte := sb "--max-deopts="

theorem mn_ro_nojit : RoHas 0x41839a#64 (mnNoJit ++ [0]) := by decide +kernel
theorem mn_ro_thr : RoHas 0x4183a3#64 (mnThr ++ [0]) := by decide +kernel
theorem mn_ro_md : RoHas 0x4183b4#64 (mnMd ++ [0]) := by decide +kernel
theorem mn_ro_tr : RoHas 0x4183c2#64 (sTr ++ [0]) := by decide +kernel
theorem mn_ro_dj : RoHas 0x4183ce#64 (sDj ++ [0]) := by decide +kernel
theorem mn_ro_db : RoHas 0x4183d9#64 (sDb ++ [0]) := by decide +kernel
theorem mn_ro_rb : RoHas 0x4183e9#64 (sb "rb" ++ [0]) := by decide +kernel
theorem mn_ro_r : RoHas 0x418084#64 (sb "r" ++ [0]) := by decide +kernel

/-- `": not a regular file or too large\n"` -/
def mnBigA : List Byte := sb ": not a regular file or too large\n"
/-- The format string at `0x418a10`. -/
def mnBigF : List Byte := 37 :: 115 :: mnBigA

theorem mn_ro_big : RoHas 0x418a10#64 (mnBigF ++ [0]) := by decide +kernel

theorem mn_big_fmt (a : Addr) (pf : Perm) (s : List Byte) (ha : a ≠ 0) (h0 : 0 ∉ s) (hpf : pf.r = true) :
    FmtS mnBigF [a] [⟨a, .discard, pf, s⟩] (max s.length 6 + (mnBigA.length + 0)) := by
  have hs : parseDir (115#8 :: mnBigA) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := mnBigA } := by rfl
  unfold mnBigF
  refine (show ([⟨a, .discard, pf, s⟩] : List StrR) = [⟨a, .discard, pf, s⟩] ++ [] from rfl) ▸
    FmtS.dir (115#8 :: mnBigA) _ _ _ _ _ ?_ ?_
  · simp [DirS, hs, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    exact ⟨fun h => absurd h ha, fun _ => ⟨hpf, h0, Nat.le_max_left _ _⟩⟩
  simp only [hs, Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits mnBigA (by decide +kernel) (FmtS.nil _)

theorem mn_vaD {t r : List Byte} {R : List (BitVec 64)} {c : VaCur} {v : BitVec 64}
    {args : List (BitVec 64)} (h : parseDir t = ⟨false, 0, none, 0, 115, r⟩)
    (hc : c.gp < 48) (hv : R.getD (c.gp / 8) 0 = v) (hr : VaF R [] r ⟨c.gp + 8, c.fp, c.k⟩ args)
    (hk : c.k = 0) : VaF R [] (37 :: t) c (v :: args) := by
  rw [List.getD_eq_getElem?_getD] at hv
  refine VaF.dir _ _ ⟨c.gp + 8, c.fp, c.k⟩ _ ?_ ?_ (by simp [hk]) ?_
  · simp [h, vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs, hc]; exact hv
  · simp [h, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem mn_big_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] mnBigF ⟨16, 48, 0⟩ [a] :=
  mn_vaD (r := mnBigA) rfl (by decide) h2
    (xse_vaLits (t := []) (c := ⟨24, 48, 0⟩) (args := []) (R := R) (O := []) mnBigA (by decide +kernel)
      (by simpa using VaF.nil _ _)) rfl

/-! ## OS states -/

theorem mnOnly_refl (os : OS) (fd : BitVec 32) : OnlyFd os os fd := ⟨rfl, fun _ _ => rfl⟩

theorem mnOnly_trans {os os' os'' : OS} {fd : BitVec 32} (h : OnlyFd os os' fd)
    (h' : OnlyFd os' os'' fd) : OnlyFd os os'' fd :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

theorem mn_notOut {os : OS} {fd : BitVec 32} (h : FileFd os fd) : ¬ OutFd os fd :=
  fun ⟨_, hs⟩ => h.not_out hs

theorem mn_notOut_none {os : OS} {fd : BitVec 32} (h : os.fds (fd.signExtend 64).toNat = none) :
    ¬ OutFd os fd := fun ⟨_, hs⟩ => by rw [h] at hs; cases hs

theorem mn_outFd {os os' : OS} {fd g : BitVec 32} (h : OnlyFd os os' fd) (hn : ¬ OutFd os fd)
    (ho : OutFd os g) : OutFd os' g := by
  obtain ⟨s, hs⟩ := ho
  refine ⟨s, ?_⟩
  rw [h.2 _ (fun e => hn ⟨s, by rw [e] at hs; exact hs⟩)]; exact hs

variable [G : EngineGS]

theorem mn_code : textCode ⊢ codeAt 0x401030#64 mnCode := textCode_code (by decide +kernel)
theorem mn_js_code : textCode ⊢ codeAt 0x411bb0#64 mnJsCode := textCode_code (by decide +kernel)

/-- Rebuild `stdStreams` after a change to a descriptor that is not an output stream. -/
theorem mn_streams {os os' : OS} {fd : BitVec 32} (h : OnlyFd os os' fd) (hn : ¬ OutFd os fd) :
    stdStreams os ⊢ stdStreams os' := by
  iintro ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe
  iframe; ipureintro; exact ⟨mn_outFd h hn ho, mn_outFd h hn he, hpo, hpe⟩

theorem mn_perrRo {pm : Perm} : roImg pm ⊢ perrRo pm := by
  iintro #H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  iapply roImg_bytes (by decide +kernel) $$ H

theorem mn_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem mn_unslot {a : Addr} : slots a 1 ⊢ ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  iexists w
  iapply (show ptsN a (.own 1) rwPerm 8 w ⊢ bytesAt a rwPerm (bytesOf 8 w) by rw [ptsN_eq_bytes]) $$ H

theorem mn_argv0 {pa : Perm} : ∀ {a : Addr} {l : List (Addr × List Byte)},
    mnArgv pa a l ⊢ ∃ (v : Addr) (s : List Byte), bytesQ a .discard pa (qword v) ∗ argv0 v pa s
  | a, [] => by
    simp only [mnArgv]; iintro #H; iexists 0, []; iframe H; unfold argv0; ileft; ipureintro; simp
  | a, e :: t => by
    simp only [mnArgv]; iintro ⟨#H, %⟨h1, h2⟩, #Hs, -⟩; iexists e.1, e.2; iframe H
    unfold argv0; iright; iframe Hs; ipureintro; exact ⟨h1, h2⟩

theorem mn_si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

/-- `bytesQ` at user addresses (from `wp_bytes_user`). -/
theorem mn_bytes_user {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {bs : List Byte} (hbs : 0 < bs.length) :
    ⊢ bytesQ a dq p bs -∗ (⌜UserAddr a⌝ -∗ bytesQ a dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, mn_si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup bs a $$ Hauth Hb
  have hu : UserAddr a := by simpa using hok.user _ _ (hh 0 hbs)
  ispecialize H $$ %hu Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

/-! ## The stack frame

`main` is entered with RSP `= S`; it pushes R14, R13, R12, RBP and RBX (to `S - 40`), and its
callees' return addresses go to `S - 48`.  The `mW + 1` free words below `S - 40` are
`slots (mnLo S) (mW + 1)`. -/

abbrev mnLo (S : Addr) : Addr := S - BitVec.ofNat 64 (8 * (mW + 6))

theorem mn_mW : 256 ≤ mW ∧ cpW ≤ mW ∧ vcW 0 0 ≤ mW := by unfold mW; omega

theorem mn_addr {S : Addr} (k : Nat) (hk : k ≤ mW) (hsl : 8 * (mW + 6) ≤ S.toNat) :
    mnLo S + BitVec.ofNat 64 (8 * (mW - k)) = S - 48 - BitVec.ofNat 64 (8 * k) := by
  have h1 : 8 * (mW + 6) < 2 ^ 64 := by have := S.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [mnLo, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 8 * (mW + 6)) (by omega), Nat.mod_eq_of_lt (a := 8 * (mW - k)) (by omega),
    Nat.mod_eq_of_lt (a := 8 * k) (by omega), show (48 : BitVec 64).toNat = 48 from rfl]
  have := S.isLt
  omega

/-- Take `k` words below `S - 48` and the return-address slot `S - 48` off the free words. -/
theorem mn_take {S : Addr} (k : Nat) (hk : k ≤ mW) (hsl : 8 * (mW + 6) ≤ S.toNat) :
    slots (mnLo S) (mW + 1) ⊣⊢
      slots (mnLo S) (mW - k) ∗ slots (S - 48 - BitVec.ofNat 64 (8 * k)) k ∗ slots (S - 48) 1 := by
  have e1 : slots (mnLo S) (mW + 1) ⊣⊢
      slots (mnLo S) (mW - k) ∗ slots (S - 48 - BitVec.ofNat 64 (8 * k)) (k + 1) := by
    have := slots_split (a := mnLo S) (b := S - 48 - BitVec.ofNat 64 (8 * k)) (mW - k) (k + 1)
      (mn_addr k hk hsl).symm
    rwa [show mW - k + (k + 1) = mW + 1 by omega] at this
  exact e1.trans (sep_congr .rfl (slots_split k 1 (by bv_omega)))

/-! ## Error exits -/

section err
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `0x401286`: `usage(argv[0])`. -/
theorem mn_usage {E : CoPset} {Φ : Byte → IP} {f : Regs} {S av : Addr} {pm pa : Perm}
    {args : List (Addr × List Byte)} {thr md : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x401286#64)
    (h4 : (f .GPR)[4]! = S - 40) (h14 : (f .GPR)[14]! = av) (hal : S.toNat % 16 = 8)
    (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ rtCtx pm -∗ □ mnArgv pa av args -∗ slots (mnLo S) (mW + 1) -∗
      ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr -∗ ptsN &opt+0x8#64 (.own 1) rwPerm 4 md -∗
      rtWorld -∗ Φ 2 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HA Hs Hthr Hmd HW HΦ
  ihave #Ht := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := xse_fmtRo $$ HI
  ihave ⟨%v, %s, #Hv, #H0⟩ := mn_argv0 $$ HA
  have hm := mn_mW
  ihave ⟨-, Hs, Hr⟩ := (mn_take 198 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hv (v := v)
  all_goals (try (rw [h14]))
  all_goals (try (simp only [BitVec.add_zero]))
  all_goals (try (exact hdat.load8 hfit))
  all_goals (try (simpa using hdat.readable hfit hpa (n := 8) (off := 0) (by simp [qword])))
  all_goals (try (simpa using (huser 0 (by simp [qword])).canonical))
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40128e#64 := ⟨_, rfl⟩
  have a8 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a8]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have k7 : (f .GPR)[7]! = v := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := usage_spec (E := E) (Φ := Φ) (pm := pm) (pa := pa) (s := s) (dq := .own 1) (dq2 := .own 1)
    (thr := thr) (md := md) hcfg hrip (by rw [k4]; bv_omega) (by rw [k4]; have := mn_mW; bv_omega) hpm hpa
  rw [k4, k7, show S - 48 - 1584 = S - 48 - BitVec.ofNat 64 (8 * 198) from rfl] at M
  iapply M $$ Ht HF HI H0 Hs Hthr Hmd HW HΦ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x40128e`: `fprintf(stderr, "%s: not a regular file or too large\n", file); exit(1)`. -/
theorem mn_big {E : CoPset} {Φ : Byte → IP} {f : Regs} {S a : Addr} {pm pa : Perm} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40128e#64) (h4 : (f .GPR)[4]! = S - 40) (h13 : (f .GPR)[13]! = a)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true) (ha : a ≠ 0)
    (hsn : s.length < 2 ^ 47) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ rtCtx pm -∗ □ cstrQ a .discard pa s -∗ slots (mnLo S) (mW + 1) -∗
      rtWorld -∗ Φ 1 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #Hs Hsl HW HΦ
  ihave #Ht := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := xse_fmtRo $$ HI
  ihave HM := roImg_bytes mn_ro_big $$ HI
  unfold rtWorld
  icases HW with ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    -, -, -, Hbn, Hd, -⟩
  obtain ⟨ho, he, hpo0, hpe0⟩ := hout
  simp only [cstrQ]
  icases Hs with ⟨%h0, #Hs⟩
  have hm := mn_mW
  ihave ⟨-, HL, Hr⟩ := (mn_take 196 (by omega) hsl).1 $$ Hsl
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 196) = S - 48 - 1568 from rfl]
  simp only [ptsN_eq_bytes]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hpe (v := pe)
  all_goals (try mside)
  xstep Hc
  xstep Hc
  xstep Hc
  have e6 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4012a4#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x418a10#64 := by
    rw [hgpr, e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = a := by
    rw [hgpr, e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
  have hbl : mnBigA.length < 100 := by decide +kernel
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := 2 ^ 64 - 1) (dqf := .discard) (pf := pm) (fs := mnBigF) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := [a]) (ss := [⟨a, .discard, pa, s⟩]) (pm := pm)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) hpm rfl (by decide +kernel) (by omega) (by decide +kernel) hpm
    (fun R hR => mn_big_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact k2))
    ⟨_, mn_big_fmt a pa s ha h0 hpa, by omega⟩
    (by rw [k7]; exact hpe0) he (by rw [k4]; bv_omega)
  rw [k4, k7, k6] at M
  clear hgpr
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht HF HL Hos HFe HM [] [] Hbn Hd H0
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; isplitl; · iexact Hs
    iempintro
  iintro %f %hx ⟨%os1, %hs1, HL, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, -, -, -, Hbn, Hd⟩ H0
  obtain ⟨hcfg, hrip, h41, -⟩ := hx
  rw [hra1] at hrip
  clear M k2 k4 k6 k7
  generalize hG2 : f .GPR = G2 at *
  rw [← bytesOf_qword ra1]
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4012ae#64 := ⟨_, rfl⟩
  have a8 : G2[4]! - 8 = S - 48 := by rw [h41]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals (try (rw [a8]))
  all_goals (try (subst hra2; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have k7 : (f .GPR)[7]!.setWidth 8 = 1#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have M := libc_exit_spec (E := E) (Φ := Φ) (os := os1) hcfg hrip
  rw [k4, k7] at M
  ihave ⟨-, HL⟩ := (slots_split (a := S - 48 - 1568) (b := S - 48 - 80) 186 10 (by bv_omega)).1 $$ HL
  iapply M $$ Ht HL Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fd1, u1, af1, qo, pos1
  simp only [ptsN_eq_bytes]
  iframe Hpo HFo HFe
  isplitl [Hpe]; · iexact Hpe
  ipureintro
  exact ⟨let ⟨c, h⟩ := ho; ⟨c, by rw [hs1.1]; exact h⟩, let ⟨c, h⟩ := hout1; ⟨c, by rw [hs1.1]; exact h⟩,
    hpo0, hpe0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x4012ae`: `perror(file); exit(1)`. -/
theorem mn_perr {E : CoPset} {Φ : Byte → IP} {f : Regs} {S a : Addr} {pm pa : Perm} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4012ae#64) (h4 : (f .GPR)[4]! = S - 40) (h13 : (f .GPR)[13]! = a)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat) (hpa : pa.r = true)
    (hsn : s.length < 2 ^ 47) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ rtCtx pm -∗ □ cstrQ a .discard pa s -∗ slots (mnLo S) (mW + 1) -∗
      rtWorld -∗ Φ 1 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #Hs Hsl HW HΦ
  ihave #Ht := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := xse_fmtRo $$ HI
  ihave #HP := mn_perrRo $$ HI
  unfold rtWorld
  icases HW with ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    He, -, -, Hbn, Hd, -⟩
  obtain ⟨ho, he, hpo0, hpe0⟩ := hout
  have hm := mn_mW
  ihave ⟨-, HL, Hr⟩ := (mn_take 200 (by omega) hsl).1 $$ Hsl
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 200) = S - 48 - 1600 from rfl]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have e6 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4012b6#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = a := by
    rw [hgpr, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
  have M := perror_spec (E := E) (Φ := Φ) (os := os) (pe := pe) (dqe := .discard) (dqs := .discard)
    (ps := pa) (s := s) (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) (by rw [k4]; bv_omega) hpe0 hpa (by omega) hpm
  rw [k4, k7] at M
  clear hgpr
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht HF HP HL Hos [HFe] [Hpe He Hbn Hd] H0
  · iexists fe, ue, ae, qe; iframe HFe; ipureintro; exact he
  · isplitl [Hpe]; · iexact Hpe
    isplitl [He]; · iexact He
    isplitl []; · iexact Hs
    isplitl [Hbn]; · iexact Hbn
    iexact Hd
  iintro %f %hx ⟨%os1, %hs1, HL, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, Hpe, -, -, -, -⟩ H0
  obtain ⟨hcfg, hrip, h41, -⟩ := hx
  rw [hra1] at hrip
  clear M k4 k7
  generalize hG2 : f .GPR = G2 at *
  rw [← bytesOf_qword ra1]
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4012c0#64 := ⟨_, rfl⟩
  have a8 : G2[4]! - 8 = S - 48 := by rw [h41]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals (try (rw [a8]))
  all_goals (try (subst hra2; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have k7 : (f .GPR)[7]!.setWidth 8 = 1#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have M := libc_exit_spec (E := E) (Φ := Φ) (os := os1) hcfg hrip
  rw [k4, k7] at M
  ihave ⟨-, HL⟩ := (slots_split (a := S - 48 - 1600) (b := S - 48 - 80) 190 10 (by bv_omega)).1 $$ HL
  iapply M $$ Ht HL Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fd1, u1, af1, qo, pos1
  simp only [ptsN_eq_bytes]
  iframe Hpo HFo HFe
  isplitl [Hpe]; · iexact Hpe
  ipureintro
  exact ⟨let ⟨c, h⟩ := ho; ⟨c, by rw [hs1.1]; exact h⟩, let ⟨c, h⟩ := hout1; ⟨c, by rw [hs1.1]; exact h⟩,
    hpo0, hpe0⟩

end err

end SafeJIT.X86.Sep
