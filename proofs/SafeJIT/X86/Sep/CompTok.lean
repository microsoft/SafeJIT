/-
Token-level parser helpers: `accept` (`0x402180`) and `expect` (`0x402330`).  On x86 `advance`
is inlined into both: `cur = next` and `next = lex(c)` are 48-byte copies through XMM0–XMM5.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompTok
import SafeJIT.X86.Sep.CompLexPunct
import SafeJIT.X86.Sep.LeafPtsN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def acceptCode : List Byte :=
  [0x41, 0x54, 0x45, 0x31, 0xe4, 0x55, 0x53, 0x48, 0x83, 0xec, 0x30, 0x8b, 0x47, 0x20, 0x83, 0xe8,
   0x03, 0x83, 0xf8, 0x01, 0x76, 0x12, 0x48, 0x83, 0xc4, 0x30, 0x44, 0x89, 0xe0, 0x5b, 0x5d, 0x41,
   0x5c, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x89, 0xfb, 0x48, 0x89, 0xf7, 0x48, 0x89,
   0xf5, 0xe8, 0x0a, 0x8c, 0x00, 0x00, 0x48, 0x63, 0x53, 0x30, 0x39, 0xc2, 0x75, 0xd8, 0x48, 0x8b,
   0x7b, 0x28, 0x48, 0x89, 0xee, 0xe8, 0x66, 0x8c, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xc8, 0xf3, 0x0f,
   0x6f, 0x43, 0x50, 0xf3, 0x0f, 0x6f, 0x4b, 0x60, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7, 0xf3, 0x0f,
   0x6f, 0x53, 0x70, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x11, 0x43, 0x20, 0x0f, 0x11, 0x4b,
   0x30, 0x0f, 0x11, 0x53, 0x40, 0xe8, 0x36, 0xf2, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x1c, 0x24, 0x8b,
   0x43, 0x34, 0x0f, 0x11, 0x5b, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10, 0x89, 0x05, 0xae, 0xb0,
   0x02, 0x00, 0x44, 0x89, 0xe0, 0x0f, 0x11, 0x63, 0x60, 0xf3, 0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x0f,
   0x11, 0x6b, 0x70, 0x48, 0x83, 0xc4, 0x30, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

def expectCode : List Byte :=
  [0x55, 0x48, 0x89, 0xf5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x38, 0x8b, 0x47, 0x20, 0x83,
   0xe8, 0x03, 0x83, 0xf8, 0x01, 0x76, 0x19, 0x48, 0x8b, 0x4b, 0x28, 0x8b, 0x53, 0x30, 0x48, 0x89,
   0xee, 0xbf, 0xb3, 0x80, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xf3, 0xef, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0x48, 0x89, 0xf7, 0xe8, 0x58, 0x8a, 0x00, 0x00, 0x48, 0x63, 0x53, 0x30, 0x39, 0xc2, 0x75, 0xd7,
   0x48, 0x8b, 0x7b, 0x28, 0x48, 0x89, 0xee, 0xe8, 0xb4, 0x8a, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xc7,
   0xf3, 0x0f, 0x6f, 0x43, 0x50, 0xf3, 0x0f, 0x6f, 0x4b, 0x60, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7,
   0xf3, 0x0f, 0x6f, 0x53, 0x70, 0x0f, 0x11, 0x43, 0x20, 0x0f, 0x11, 0x4b, 0x30, 0x0f, 0x11, 0x53,
   0x40, 0xe8, 0x8a, 0xf0, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x1c, 0x24, 0x8b, 0x43, 0x34, 0x0f, 0x11,
   0x5b, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10, 0x89, 0x05, 0x02, 0xaf, 0x02, 0x00, 0x0f, 0x11,
   0x63, 0x60, 0xf3, 0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x0f, 0x11, 0x6b, 0x70, 0x48, 0x83, 0xc4, 0x38,
   0x5b, 0x5d, 0xc3]

/-- `expect`'s format `"expected '%s' but got '%.*s'"` in `.rodata`. -/
theorem exF_ro : RoHas 0x4180b3#64 (exF ++ [0]) := by decide +kernel

/-- A token's 48 bytes as `tokAtX` lays them out, with padding `p1`, `p2`. -/
def tkB (t : Tok) (src : Addr) (p1 p2 : BitVec 32) : List Byte :=
  bytesOf 4 t.kind ++ bytesOf 4 p1 ++ bytesOf 8 (src + BitVec.ofNat 64 t.off) ++
    bytesOf 4 (BitVec.ofNat 32 t.len) ++ bytesOf 4 t.line ++ bytesOf 8 t.num ++ bytesOf 8 t.str ++
    bytesOf 4 (BitVec.ofNat 32 t.sb.length) ++ bytesOf 4 p2

theorem tkB_length (t : Tok) (src : Addr) (p1 p2 : BitVec 32) : (tkB t src p1 p2).length = 48 := by
  simp [tkB]

variable [G : EngineGS]

theorem bytes_cut {a : Addr} {p : Perm} {L : List Byte} (n m : Nat) (h : L.length = n + m) :
    bytesAt a p L ⊢ iprop(∃ (w : BitVec (8 * n)) (L' : List Byte), ⌜L = bytesOf n w ++ L' ∧ L'.length = m⌝ ∗
      bytesAt a p (bytesOf n w) ∗ bytesAt (a + BitVec.ofNat 64 n) p L') := by
  obtain ⟨w, hw⟩ := bytesOf_surj (n := n) (bs := L.take n) (by simp; omega)
  have hL : L = bytesOf n w ++ L.drop n := by rw [hw, List.take_append_drop]
  have hd : (L.drop n).length = m := by simp; omega
  rw [hL]
  refine (bytesQ_append _ _ _).1.trans ?_
  rw [bytesOf_length]
  iintro ⟨A, B⟩
  iexists w, L.drop n
  isplitr
  · ipureintro; exact ⟨rfl, hd⟩
  iframe

/-- Split off the first `n` bytes. -/
theorem bytes_app {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)} {L : List Byte} :
    bytesAt a p (bytesOf n w ++ L) ⊣⊢ bytesAt a p (bytesOf n w) ∗ bytesAt (a + BitVec.ofNat 64 n) p L := by
  have := bytesQ_append (dq := .own 1) (p := p) (bytesOf n w) L a
  rw [bytesOf_length] at this
  exact this

theorem tkB_split (t : Tok) (src : Addr) (p1 p2 : BitVec 32) (b : Addr) :
    bytesAt b rwPerm (tkB t src p1 p2) ⊣⊢
      ptsN b (.own 1) rwPerm 4 t.kind ∗ ptsN (b + 4#64) (.own 1) rwPerm 4 p1 ∗
      ptsN (b + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
      ptsN (b + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
      ptsN (b + 20#64) (.own 1) rwPerm 4 t.line ∗
      ptsN (b + 24#64) (.own 1) rwPerm 8 t.num ∗ ptsN (b + 32#64) (.own 1) rwPerm 8 t.str ∗
      ptsN (b + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.sb.length) ∗
      ptsN (b + 44#64) (.own 1) rwPerm 4 p2 := by
  simp only [tkB, List.append_assoc, ptsN_eq_bytes]
  refine bytes_app.trans (sep_congr .rfl ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 = b + 4#64 from rfl]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = b + 8#64 by bv_omega]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 = b + 16#64 by bv_omega]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = b + 20#64 by bv_omega]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = b + 24#64 by bv_omega]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 = b + 32#64 by bv_omega]; exact .rfl) ?_)
  refine bytes_app.trans (sep_congr (by rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = b + 40#64 by bv_omega]; exact .rfl) ?_)
  rw [show b + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = b + 44#64 by bv_omega]
  exact .rfl

theorem tkX_open {a src : Addr} {bs : List Byte} {t : Tok} :
    tokAtX a src bs t ⊢ iprop(∃ L : List Byte, ⌜L.length = 48⌝ ∗ bytesAt a rwPerm L ∗
      (∀ b, bytesAt b rwPerm L -∗ tokAtX b src bs t)) := by
  refine tokAtX_eq.1.trans ?_
  iintro ⟨%hb, K, ⟨%p1, P1⟩, X, Ln, Li, Nm, St, Sl, ⟨%p2, P2⟩, #D⟩
  iexists tkB t src p1 p2
  isplitr
  · ipureintro; exact tkB_length t src p1 p2
  isplitl [K P1 X Ln Li Nm St Sl P2]
  · iapply (tkB_split t src p1 p2 a).2
    iframe
  iintro %b H
  ihave ⟨K, P1, X, Ln, Li, Nm, St, Sl, P2⟩ := (tkB_split t src p1 p2 b).1 $$ H
  iapply tokAtX_eq.2
  isplitr
  · ipureintro; exact hb
  iframe K
  isplitl [P1]
  · iexists _; iexact P1
  iframe X Ln Li Nm St Sl
  isplitl [P2]
  · iexists _; iexact P2
  iexact D

theorem tokW_open {a : Addr} : tokW a ⊢ iprop(∃ L : List Byte, ⌜L.length = 48⌝ ∗ bytesAt a rwPerm L) := by
  iintro ⟨%v0, %v1, %v2, %v3, %v4, %v5, H0, H1, H2, H3, H4, H5⟩
  iexists bytesOf 8 v0 ++ (bytesOf 8 v1 ++ (bytesOf 8 v2 ++ (bytesOf 8 v3 ++ (bytesOf 8 v4 ++ bytesOf 8 v5))))
  isplitr
  · ipureintro; simp
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  iapply bytes_app.2; iframe H0
  rw [show a + BitVec.ofNat 64 8 = a + 8#64 from rfl]
  iapply bytes_app.2; iframe H1
  rw [show a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega]
  iapply bytes_app.2; iframe H2
  rw [show a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 by bv_omega]
  iapply bytes_app.2; iframe H3
  rw [show a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 by bv_omega]
  iapply bytes_app.2; iframe H4
  rw [show a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 by bv_omega]
  iexact H5

theorem tokW_close {a : Addr} {L : List Byte} (h : L.length = 48) : bytesAt a rwPerm L ⊢ tokW a := by
  iintro H
  ihave ⟨%v0, %L, %⟨-, h1⟩, H0, H⟩ := bytes_cut 8 40 (by omega) $$ H
  ihave ⟨%v1, %L, %⟨-, h2⟩, H1, H⟩ := bytes_cut 8 32 (by omega) $$ H
  ihave ⟨%v2, %L, %⟨-, h3⟩, H2, H⟩ := bytes_cut 8 24 (by omega) $$ H
  ihave ⟨%v3, %L, %⟨-, h4⟩, H3, H⟩ := bytes_cut 8 16 (by omega) $$ H
  ihave ⟨%v4, %L, %⟨-, h5⟩, H4, H⟩ := bytes_cut 8 8 (by omega) $$ H
  obtain ⟨v5, hv5⟩ := bytesOf_surj (n := 8) h5
  rw [← hv5]
  iexists v0, v1, v2, v3, v4, v5
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes,
    show a + BitVec.ofNat 64 8 = a + 8#64 from rfl,
    show a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega,
    show a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 by bv_omega,
    show a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 by bv_omega,
    show a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 by bv_omega]
  iframe

/-- 48 bytes as three 16-byte words. -/
theorem blk_open {a : Addr} {L : List Byte} (h : L.length = 48) :
    bytesAt a rwPerm L ⊢ iprop(∃ v0 v1 v2 : BitVec (8 * 16),
      ⌜L = bytesOf 16 v0 ++ (bytesOf 16 v1 ++ bytesOf 16 v2)⌝ ∗ bytesAt a rwPerm (bytesOf 16 v0) ∗
      bytesAt (a + 16#64) rwPerm (bytesOf 16 v1) ∗ bytesAt (a + 32#64) rwPerm (bytesOf 16 v2)) := by
  iintro H
  ihave ⟨%v0, %L1, %⟨e1, h1⟩, H0, H⟩ := bytes_cut 16 32 (by omega) $$ H
  ihave ⟨%v1, %L2, %⟨e2, h2⟩, H1, H⟩ := bytes_cut 16 16 (by omega) $$ H
  obtain ⟨v2, hv2⟩ := bytesOf_surj (n := 16) h2
  iexists v0, v1, v2
  isplitr
  · ipureintro; rw [e1, e2, ← hv2]
  rw [← hv2, show a + BitVec.ofNat 64 16 = a + 16#64 from rfl,
    show a + 16#64 + BitVec.ofNat 64 16 = a + 32#64 by bv_omega]
  iframe

theorem blk_close {a : Addr} {v0 v1 v2 : BitVec (8 * 16)} :
    bytesAt a rwPerm (bytesOf 16 v0) ∗ bytesAt (a + 16#64) rwPerm (bytesOf 16 v1) ∗
      bytesAt (a + 32#64) rwPerm (bytesOf 16 v2) ⊢
    bytesAt a rwPerm (bytesOf 16 v0 ++ (bytesOf 16 v1 ++ bytesOf 16 v2)) := by
  iintro ⟨A, B, C⟩
  iapply bytes_app.2; iframe A
  rw [show a + BitVec.ofNat 64 16 = a + 16#64 from rfl]
  iapply bytes_app.2; iframe B
  rw [show a + 16#64 + BitVec.ofNat 64 16 = a + 32#64 by bv_omega]
  iexact C

theorem tk_setXmm_lo (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  unfold setXmm; bv_decide

set_option hygiene false in
/-- Side goals of a 16-byte access at an address equal to the owned one (`he` rewrites the base). -/
macro "qside" he:term : tactic => `(tactic| first
  | exact canonical_at (user_canonical0 (by simp) huser) (by (try rw [$he:term]) <;> bv_omega)
  | exact load_at (by (try rw [$he:term]) <;> bv_omega) (hdat.loadW hfit)
  | (have hq := hdat.readable hfit rfl (n := 16) (off := 0) (by simp)
     simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hq
     exact readable_at hq (by (try rw [$he:term]) <;> bv_omega))
  | (have hq := hdat.writable hfit rfl (n := 16) (off := 0) (by simp)
     simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hq
     exact writable_at hq (by (try rw [$he:term]) <;> bv_omega))
  | exact writes_store_at _ (by (try rw [$he:term]) <;> bv_omega) (by simp)
  | exact holds_store_at hdat (by simp) (by decide) _ (by (try rw [$he:term]) <;> bv_omega))

theorem accept_code : textCode ⊢ codeAt 0x402180#64 acceptCode := textCode_code (by decide +kernel)
theorem expect_code : textCode ⊢ codeAt 0x402330#64 expectCode := textCode_code (by decide +kernel)

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem tkX_close {a src : Addr} {bs : List Byte} {t : Tok}
    (hb : t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length) :
    ⊢ ptsN a (.own 1) rwPerm 4 t.kind -∗ word4 (a + 4#64) -∗
      ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) -∗
      ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) -∗
      ptsN (a + 20#64) (.own 1) rwPerm 4 t.line -∗
      ptsN (a + 24#64) (.own 1) rwPerm 8 t.num -∗ ptsN (a + 32#64) (.own 1) rwPerm 8 t.str -∗
      ptsN (a + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.sb.length) -∗ word4 (a + 44#64) -∗
      (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) -∗ tokAtX a src bs t := by
  iintro H0 H1 H2 H3 H4 H5 H6 H7 H8 H9
  iapply tokAtX_eq.2
  isplitr
  · ipureintro; exact hb
  iframe H0 H1 H2 H3 H4 H5 H6 H7 H8
  iexact H9

theorem cTkX_intro {c src : Addr} {bs : List Byte} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} :
    ⊢ lxAt c src bs o ln -∗ tokAtX (c + 32#64) src bs t1 -∗ tokAtX (c + 80#64) src bs t2 -∗
      cTkX c src bs := by
  iintro HL H1 H2
  iapply cTkX_eq.2
  iexists o, ln, t1, t2
  iframe HL H1
  iexact H2

end

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]


set_option maxHeartbeats 8000000 in
/-- `0x402196`: `accept`'s epilogue (return R12D). -/
theorem acc_r0 {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {G0 : Vector (BitVec 64) 16} {R : IP} (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x402196#64) (h4 : (f .GPR)[4]! = G0[4]! - 72)
    (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!)
    (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x402180#64 acceptCode -∗ slots (G0[4]! - 1968) 243 -∗
      bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[3]!) -∗
      bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[5]!) -∗
      bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[12]!) -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 1968) 246 ∗ R)) -∗ R -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs H0 H1 H2 Hr K HR
  simp only [bytesOf_qword]
  generalize hG : f .GPR = Gr at *
  have g4 : Gr[4]! = G0[4]! - 72 := h4
  xstep Hc
  xstep Hc
  xstep Hc with H0 (v := G0[3]!)
  all_goals try sload g4
  xstep Hc with H1 (v := G0[5]!)
  all_goals try sload g4
  xstep Hc with H2 (v := G0[12]!)
  all_goals try sload g4
  xstep Hc with Hr (v := ra)
  all_goals try sload g4
  ihave H3 := p_slots3 (a := G0[4]! - 24) (by bv_omega) (by bv_omega) $$ H0 H1 H2
  ihave Hs := slots_cat (b := G0[4]! - 24) 243 3 (by bv_omega) $$ Hs H3
  ihave Hs := slots_mvk (k' := 246) rfl rfl $$ Hs
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hs HR] Hr
  · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4]; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13, h14, h15]
  · isplitl [Hs]
    · iexact Hs
    · iexact HR

/-- `acc_r0` with the stack split around the call slot. -/
theorem acc_r0s {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {G0 : Vector (BitVec 64) 16} {R : IP} (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x402196#64) (h4 : (f .GPR)[4]! = G0[4]! - 72)
    (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!)
    (h15 : (f .GPR)[15]! = G0[15]!) {w : BitVec 64} :
    ⊢ codeAt 0x402180#64 acceptCode -∗ slots (G0[4]! - 1968) 236 -∗
      bytesQ (G0[4]! - 80) (.own 1) rwPerm (qword w) -∗ slots (G0[4]! - 80 + 8) 6 -∗
      bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[3]!) -∗
      bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[5]!) -∗
      bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[12]!) -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 1968) 246 ∗ R)) -∗ R -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hr Hs6 H0 H1 H2 Ha K HR
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  iapply (acc_r0 hpr' hcfg hrip h4 h13 h14 h15) $$ Hc Hs H0 H1 H2 Ha K HR

set_option maxHeartbeats 8000000 in
/-- `0x4021ce`: `accept`'s advance (`cur = next; next = lex(c)`) and return 1. -/
theorem acc_adv {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
    {G0 : Vector (BitVec 64) 16} (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 1976 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4021ce#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h3 : (f .GPR)[3]! = G0[7]!)
    (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!)
    (h15 : (f .GPR)[15]! = G0[15]!) {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} :
    ⊢ codeAt 0x402180#64 acceptCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ slots (G0[4]! - 1968) 243 -∗
      bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[3]!) -∗
      bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[5]!) -∗
      bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[12]!) -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 1968) 246 ∗
        rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 32#64) src bs t1 -∗
      tokAtX (G0[7]! + 80#64) src bs t2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Hs H0 H1 H2 Hra K HW HV HL T1 T2
  generalize hG : f .GPR = Gr at *
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  have z0 := hzmm
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  xstep Hc
  xstep Hc
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  xstep Hc
  have hz : ∀ i, i < 3 → (f .ZMM)[i]!.extractLsb' 0 128 = [v0, v1, v2][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [hz0])
  all_goals try qside h3
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try qside h3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [hz2])
  all_goals try qside h3
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  rw [← hv]
  ispecialize W2 $$ %(G0[7]! + 32#64) B
  ihave ⟨Hs, Hs7⟩ := (slots_split (b := G0[4]! - 80) 236 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, Hs6⟩ := slots_succ.1 $$ Hs7
  ihave Hs6 := slots_mv (b := G0[4]! - 72) (by bv_omega) $$ Hs6
  ihave Htw := (slots_tokW _).1 $$ Hs6
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x4021fa#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (subst hra3; pside hs)
  rw [bytesOf_qword ra3]
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have c6 : (f .GPR)[6]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  ihave Hs := slots_mv (b := G0[4]! - 80 - 1888) (by bv_omega) $$ Hs
  iapply M $$ HC HΦ Hsrc Hs Htw HV HW HL Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%h0, Hs, HV, HW, %o', %ln', %tk, HL, HT⟩ Hr
  rw [hra3] at hrip2
  clear M hra3
  have g3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hcs2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by rw [hsp2]; bv_omega
  have gk : (f2 .GPR)[12]! = 1#64 ∧ (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧
      (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hcs2 _ (by decide), hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13, h14, h15]
  clear hcs2 hgpr hsp2
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL3 $$ B3
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with E0 (v := u0)
  all_goals try qside g4
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have hz3 : (f2 .ZMM)[3]!.extractLsb' 0 128 = u0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 u0)
  all_goals try (erw [hz3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := u1)
  all_goals try qside g4
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have e0 : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [e0])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  xstep Hc
  have hz4 : (f2 .ZMM)[4]!.extractLsb' 0 128 = u1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 u1)
  all_goals try (erw [hz4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E2 (v := u2)
  all_goals try qside g4
  xstep Hc with C2 writes (bytesOf 16 u2)
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  ihave B := blk_close $$ [C0 C1 C2]
  · isplitl [C0]; iexact C0; isplitl [C1]; iexact C1; iexact C2
  rw [← hu]
  ispecialize W3 $$ %(G0[7]! + 80#64) B
  ihave B := blk_close $$ [E0 E1 E2]
  · isplitl [E0]; iexact E0; isplitl [E1]; iexact E1; iexact E2
  rw [← hu]
  ihave Htw := tokW_close hL3 $$ B
  ihave Hs6 := (slots_tokW _).2 $$ Htw
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave HT := cTkX_intro $$ HL T1 W3
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_mv (b := G0[4]! - 1968) (by bv_omega) $$ Hs
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  simp only [bytesOf_qword]
  have g4' : G2[4]! = G0[4]! - 72 := g4
  xstep Hc
  xstep Hc with H0 (v := G0[3]!)
  all_goals try sload g4'
  xstep Hc with H1 (v := G0[5]!)
  all_goals try sload g4'
  xstep Hc with H2 (v := G0[12]!)
  all_goals try sload g4'
  xstep Hc with Hra (v := ra)
  all_goals try sload g4'
  ihave H3 := p_slots3 (a := G0[4]! - 24) (by bv_omega) (by bv_omega) $$ H0 H1 H2
  ihave Hs := slots_cat (b := G0[4]! - 24) 243 3 (by bv_omega) $$ Hs H3
  ihave Hs := slots_mvk (k' := 246) rfl rfl $$ Hs
  iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HV HT] Hra
  · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4']; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gk.2.1, gk.2.2.1,
        gk.2.2.2]
  · isplitl [Hs]
    · iexact Hs
    · iframe HW HV; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
spec_holds accept_spec := by
  replace hrip : f .RIP = 0x402180#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hsrc #Hstr Hs HW HV HT Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := accept_code $$ Ht
  ihave ⟨Hs, Hs3⟩ := (slots_split (a := G0[4]! - 1968) (b := G0[4]! - 24) 243 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave ⟨⟨%w1, H1⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave ⟨⟨%w2, H2⟩, -⟩ := slots_succ.1 $$ Hs3
  have a16 : G0[4]! - (24 : Addr) + (8 : Addr) = G0[4]! - (16 : Addr) := by bv_omega
  have a8 : G0[4]! - (16 : Addr) + (8 : Addr) = G0[4]! - (8 : Addr) := by bv_omega
  rw [a16, a8]
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w2]
  xstep Hc with H2 writes (bytesOf 8 G0[12]!)
  all_goals try mside
  have b16 : G0[4]! - (8 : Addr) - (8 : Addr) = G0[4]! - (16 : Addr) := by bv_omega
  have b24 : G0[4]! - (8 : Addr) - (8 : Addr) - (8 : Addr) = G0[4]! - (24 : Addr) := by bv_omega
  xstep Hc
  rw [ptsN_eq_bytes 8 (G0[4]! - 16) w1]
  xstep Hc with H1 writes (bytesOf 8 G0[5]!)
  all_goals try (rw [b16])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (G0[4]! - 24) w0]
  xstep Hc with H0 writes (bytesOf 8 G0[3]!)
  all_goals try (rw [b24])
  all_goals try mside
  xstep Hc
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb1, K0, P1, X1, N1, L1, M1, S1, B1, P2, #D1⟩ := tokAtX_eq.1 $$ T1
  have g7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  rotate_left
  · ihave K0 := ptsN_of_bytes $$ K0
    ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    have q : (f .GPR)[4]! = G0[4]! - 72 ∧ (f .GPR)[13]! = G0[13]! ∧ (f .GPR)[14]! = G0[14]! ∧
        (f .GPR)[15]! = G0[15]! := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self] <;> bv_omega
    iapply (acc_r0 (R := iprop(rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)) hpr' hcfg hrip q.1 q.2.1
      q.2.2.1 q.2.2.2) $$ Hc Hs H0 H1 H2 Hra K [HW HV HT]
    iframe HW HV; iexact HT
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs7⟩ := (slots_split (b := G0[4]! - 80) 236 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, Hs6⟩ := slots_succ.1 $$ Hs7
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4021b6#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have c7 : (f .GPR)[7]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iunfold cstrQ at Hstr
  icases Hstr with ⟨%h0s, #Hs0⟩
  have M := strlen_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := p) (s := s) hcfg hrip h0s hp rfl
  rw [c4, c7] at M
  iapply M $$ Ht Hs0 Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  rw [hra1] at hrip2
  clear M hra1
  have g3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hg2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g5 : (f2 .GPR)[5]! = G0[6]! := by
    rw [hg2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g0 : (f2 .GPR)[0]! = BitVec.ofNat 64 s.length := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have gk : (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧ (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hg2, hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hg2 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · ihave K0 := ptsN_of_bytes $$ K0
    ihave N1 := ptsN_of_bytes $$ N1
    rw [← q48]
    ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    have q : (f2 .GPR)[4]! = G0[4]! - 72 ∧ (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧
        (f2 .GPR)[15]! = G0[15]! := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self, g4, gk.1, gk.2.1, gk.2.2]
    iapply (acc_r0s (R := iprop(rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)) hpr' hcfg hrip q.1 q.2.1
      q.2.2.1 q.2.2.2) $$ Hc Hs Hr Hs6 H0 H1 H2 Hra K [HW HV HT]
    iframe HW HV; iexact HT
  have g3' : (f2 .GPR)[3]! = G0[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [g3]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  ihave K0 := ptsN_of_bytes $$ K0
  ihave N1 := ptsN_of_bytes $$ N1
  ihave X1 := ptsN_of_bytes $$ X1
  rw [← q48, ← q40]
  ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4021ca#64 := ⟨_, rfl⟩
  have hs : (f2 .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  rw [← bytesOf_qword ra1]
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (subst hra2; pside g4)
  rw [bytesOf_qword ra2]
  have c4 : (f2 .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; bv_omega
  have c7 : (f2 .GPR)[7]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f2 .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  have c2 : (f2 .GPR)[2]!.toNat = t1.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · simp; omega
    · rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  ihave #Hd := cstr_dropQ t1.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := p) (sa := bs.drop t1.off) (sb := s)
    (n := t1.len) hcfg hrip h0a h0s c2 rfl hp rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht Hd Hs0 Hr
  iintro %f3 %⟨hcfg3, hrip3, r0, r1, r8, hg3, -⟩ - - Hr
  rw [hra2] at hrip3
  clear M hra2
  have k : (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[13]! = G0[13]! ∧
      (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg3, hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g3, g4,
        gk.1, gk.2.1, gk.2.2] <;> bv_omega
  clear hg3 hgpr
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip
  · have q : (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[13]! = G0[13]! ∧ (f3 .GPR)[14]! = G0[14]! ∧
        (f3 .GPR)[15]! = G0[15]! := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
    ihave HT := cTkX_intro $$ HL T1 T2
    iapply (acc_r0s (R := iprop(rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)) hpr' hcfg hrip q.1 q.2.1
      q.2.2.1 q.2.2.2) $$ Hc Hs Hr Hs6 H0 H1 H2 Hra K [HW HV HT]
    iframe HW HV; iexact HT
  have q : (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[13]! = G0[13]! ∧
      (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  iapply (acc_adv hpr' hal hsl hbs hcfg hrip q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    $$ Hc HC HΦ Hsrc Hs H0 H1 H2 Hra K HW HV HL T1 T2

end

end SafeJIT.X86.Sep