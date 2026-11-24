/-
`patch_jump` (at `0x4012c0`, `src/compiler.c`) in the separation logic.

    4012c0: mov    0x80(%rdi),%rdx
    4012c7: movslq %esi,%rsi
    4012ca: mov    0x18(%rdx),%eax
    4012cd: mov    %eax,0x6070(%rdx)
    4012d3: mov    0x10(%rdx),%rdx
    4012d7: mov    %al,(%rdx,%rsi,1)
    4012da: mov    0x80(%rdi),%rdx
    4012e1: mov    0x10(%rdx),%rdx
    4012e5: mov    %ah,0x1(%rdx,%rsi,1)
    4012e9: mov    0x80(%rdi),%rax
    4012f0: movb   $0x1,0x38(%rax)
    4012f4: ret
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompPatchJump
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `patch_jump`, `0x4012c0`–`0x4012f5`. -/
def patchJumpCode : List Byte :=
  [0x48, 0x8b, 0x97, 0x80, 0x00, 0x00, 0x00, 0x48, 0x63, 0xf6, 0x8b, 0x42, 0x18, 0x89, 0x82, 0x70,
   0x60, 0x00, 0x00, 0x48, 0x8b, 0x52, 0x10, 0x88, 0x04, 0x32, 0x48, 0x8b, 0x97, 0x80, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0x52, 0x10, 0x88, 0x64, 0x32, 0x01, 0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00,
   0xc6, 0x40, 0x38, 0x01, 0xc3]

variable [G : EngineGS] [HG : HeapGS]

omit HG in
theorem patch_jump_code : textCode ⊢ codeAt 0x4012c0#64 patchJumpCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds patch_jump_spec := by
  replace hrip : f .RIP = 0x4012c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Hfs HE Hr K
  ihave #Hc := patch_jump_code $$ Ht
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at ha
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB a (by omega) hinv.1 $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc with Hfs (v := s)
  all_goals try pside
  have e1 := hgpr
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, h6] at hgpr
  have hsa : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a by
      apply BitVec.eq_of_toNat_eq; simp]
    exact cs_sext_ofNat (by omega)
  rw [hsa] at hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 e.code.length)
  all_goals try pside
  have hax : gpr32 f 0 = BitVec.ofNat 32 e.code.length := by simp [gpr32, hgpr]
  xstep Hc with H6 writes (bytesOf 4 (BitVec.ofNat 32 e.code.length))
  all_goals try (rw [hax]; pside)
  all_goals try pside
  xstep Hc with Hpc (v := pc)
  all_goals try pside
  have hal : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 e.code.length := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 e.code.length))
  all_goals try (rw [hal]; pside)
  all_goals try pside
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (a + 1) (by simp; omega) (by simp; omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc with Hfs (v := s)
  all_goals try pside
  xstep Hc with Hpc (v := pc)
  all_goals try pside
  have hal2 : BitVec.extractLsb' 8 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 (e.code.length / 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega
  rw [show pc + BitVec.ofNat 64 (a + 1) = pc + BitVec.ofNat 64 a + 1#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 (e.code.length / 256)))
  all_goals try (rw [hal2]; pside)
  all_goals try pside
  ihave Bc := KB $$ Hb
  xstep Hc with Hfs (v := s)
  all_goals try pside
  obtain ⟨one, hone⟩ : ∃ v : BitVec 8, v = 1#8 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 1 one)
  all_goals try (subst hone; pside)
  all_goals try pside
  have e9 := hgpr
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr Gr[4]! ra f := ⟨hcfg, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self],
    fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]⟩
  iapply K $$ %f %hret [-Hr] Hr
  subst hone
  dsimp only [Em.patch, Em.len]
  isplitr; · ipureintro; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
  isplitl [Hfs]; · iexact Hfs
  isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap
    isplitr; · ipureintro; simp only [List.length_set]; exact hinv
    simp only [List.length_set]
    iframe
  iframe
  simp only [if_true]
  iexact H3
