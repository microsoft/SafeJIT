import SafeJIT.RV.Jit.GBinopI

/-! `gen_binop_int`: the arithmetic segments. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSimpArgs false

variable [G : EngineGS] [GDeps]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `ADD` (`+0x1c0` → `+0x48c`). -/
theorem bi_add {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r18 : z 18 = BitVec.ofNat 64 8)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 14 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do ADD A2 A0 A1; ADDW A3 A0 A1; deoptIf BNE A2 A3; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802792#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  rw [r18, if_pos rfl]
  bi_put T, ADD A2 A0 A1
  bi_put (exec (ADD A2 A0 A1) e.i T).2, ADDW A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_dne (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802672#64)
    (T := (exec (ADDW A3 A0 A1) e.i (exec (ADD A2 A0 A1) e.i T).2).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, ADDW, exec_put]; exact hds)
    (by simp only [ADD, ADDW, exec_put, List.length_append, List.length_singleton]; omega)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_band {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do AND A3 A0 A1; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803096#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, AND A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (AND A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_bor {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do OR A3 A0 A1; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803116#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, OR A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (OR A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_bxor {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do XOR A3 A0 A1; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803136#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, XOR A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (XOR A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_shl {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SLLW A3 A0 A1; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803156#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, SLLW A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (SLLW A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_shr {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SRAW A3 A0 A1; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803176#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, SRAW A3 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (SRAW A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_ushr {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SRLW A3 A0 A1; deoptIf BLT A3 ZERO; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803196#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, SRLW A3 A0 A1
  bi_deopt (exec (SRLW A3 A0 A1) e.i T).2, BLT, A3, ZERO
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (deoptIf BLT A3 ZERO) e.i (exec (SRLW A3 A0 A1) e.i T).2).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by rw [hDt]; simp only [SRLW, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_sub {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r18 : z 18 = BitVec.ofNat 64 9)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SUB A2 A0 A1; SUBW A3 A0 A1; deoptIf BNE A2 A3; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802792#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  rw [r18, if_neg (by decide)]
  bi_put T, SUB A2 A0 A1
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pdne (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802664#64)
    (T := (exec (SUB A2 A0 A1) e.i T).2) (m := m) (w0 := w0) (w := encR 0x20 A1 A0 0 A3 0x3b) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd (by simp only [SUB, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_mul {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do MUL A2 A0 A1; SEXT_W A3 A2; deoptIf BNE A2 A3; let nz ← branchFwd BNE A3 ZERO; OR T0 A0 A1; deoptIf BLT T0 ZERO; patchHere nz; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802884#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_put T, MUL A2 A0 A1
  bi_put (exec (MUL A2 A0 A1) e.i T).2, SEXT_W A3 A2
  bi_deopt (exec (SEXT_W A3 A2) e.i (exec (MUL A2 A0 A1) e.i T).2).2, BNE, A2, A3
  generalize hT3 : (exec (deoptIf BNE A2 A3) e.i (exec (SEXT_W A3 A2) e.i (exec (MUL A2 A0 A1) e.i T).2).2).2 = T3 at *
  bi_put T3, put (encB 0 ZERO A3 BNE)
  bi_lw
  bi_put (exec (put (encB 0 ZERO A3 BNE)) e.i T3).2, OR T0 A0 A1
  sl_steps Hc
  sl_regs q4 hq4
  rcarry hq4
  have hT2l : (exec (SEXT_W A3 A2) e.i (exec (MUL A2 A0 A1) e.i T).2).2.buf.length = T.buf.length + 2 := by
    simp only [SEXT_W, ADDIW, MUL, exec_put, List.length_append, List.length_singleton]
  have r9' : q4 9 = BitVec.ofNat 64 T3.buf.length := by
    rw [r9]; simp only [exec_put, List.length_append, List.length_singleton]
    rw [sext_ofNat (by omega)]; exact sext_pred (by omega)
  bi_seg_tail (bi_patch (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q4) (f := f) (s := s) (pc := 1073802992#64)
    (T := (exec (OR T0 A0 A1) e.i (exec (put (encB 0 ZERO A3 BNE)) e.i T3).2).2) (m := m) (w0 := w0)
    (r := T0) (nz := T3.buf.length) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r9' r10 (by rw [r11]; rfl) (by rw [r12]; rfl)
    (by rw [r13]; rfl) (by decide) (by bi_len) hd
    (by simp only [OR, exec_put]; rw [hDt]; simp only [SEXT_W, ADDIW, MUL, exec_put]; exact hds) (by bi_len)
    (by rw [hm, ← hT3]; simp only [exec_bind, exec_branchFwd, OR, exec_put]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_mod {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do deoptIf BEQ A1 ZERO; REM A3 A0 A1; let nz ← branchFwd BNE A3 ZERO; deoptIf BLT A0 ZERO; patchHere nz; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803016#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_deopt T, BEQ, A1, ZERO
  generalize hT1 : (exec (deoptIf BEQ A1 ZERO) e.i T).2 = T1 at *
  bi_put T1, REM A3 A0 A1
  generalize hT2 : (exec (REM A3 A0 A1) e.i T1).2 = T2 at *
  have hT2l : T2.buf.length = T1.buf.length + 1 := by
    rw [← hT2]; simp only [REM, exec_put, List.length_append, List.length_singleton]
  have hT2t : T2.stype = T1.stype := by rw [← hT2]; simp only [REM, exec_put]
  bi_put T2, put (encB 0 ZERO A3 BNE)
  bi_lw
  sl_step Hc
  sl_regs q4 hq4
  rcarry hq4
  have r9' : q4 9 = BitVec.ofNat 64 T2.buf.length := by
    rw [r9]; simp only [exec_put, List.length_append, List.length_singleton]
    rw [sext_ofNat (by omega)]; exact sext_pred (by omega)
  bi_seg_tail (bi_patch (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q4) (f := f) (s := s) (pc := 1073802992#64)
    (T := (exec (put (encB 0 ZERO A3 BNE)) e.i T2).2) (m := m) (w0 := w0)
    (r := A0) (nz := T2.buf.length) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r9' r10 (by rw [r11]; rfl) (by rw [r12]; rfl)
    (by rw [r13]; rfl) (by decide) (by bi_len) hd
    (by simp only [exec_put]; rw [hT2t, hDt]; exact hds) (by bi_len)
    (by rw [hm, ← hT2, ← hT1]; simp only [exec_bind, exec_branchFwd, exec_put]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_div {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do deoptIf BEQ A1 ZERO; REM A2 A0 A1; deoptIf BNE A2 ZERO; let nz ← branchFwd BNE A0 ZERO; deoptIf BLT A1 ZERO; patchHere nz; DIV A2 A0 A1; SEXT_W A3 A2; deoptIf BNE A2 A3; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802524#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_deopt T, BEQ, A1, ZERO
  generalize hT1 : (exec (deoptIf BEQ A1 ZERO) e.i T).2 = T1 at *
  have hS1 : T1.stype = T.stype := hDt
  bi_put T1, REM A2 A0 A1
  bi_deopt (exec (REM A2 A0 A1) e.i T1).2, BNE, A2, ZERO
  have hT2l : (exec (REM A2 A0 A1) e.i T1).2.buf.length = T1.buf.length + 1 := by
    simp only [REM, exec_put, List.length_append, List.length_singleton]
  have hT2t : (exec (REM A2 A0 A1) e.i T1).2.stype = T1.stype := by simp only [REM, exec_put]
  generalize hT3 : (exec (deoptIf BNE A2 ZERO) e.i (exec (REM A2 A0 A1) e.i T1).2).2 = T3 at *
  have hS3 : T3.stype = T1.stype := by rw [hDt, hT2t]
  bi_put T3, put (encB 0 ZERO A0 BNE)
  have hT3p : (exec (put (encB 0 ZERO A0 BNE)) e.i T3).2.buf.length = T3.buf.length + 1 := by
    simp only [exec_put, List.length_append, List.length_singleton]
  have hT3t : (exec (put (encB 0 ZERO A0 BNE)) e.i T3).2.stype = T3.stype := by simp only [exec_put]
  bi_lw
  bi_deopt (exec (put (encB 0 ZERO A0 BNE)) e.i T3).2, BLT, A1, ZERO
  generalize hT4 : (exec (deoptIf BLT A1 ZERO) e.i (exec (put (encB 0 ZERO A0 BNE)) e.i T3).2).2 = T4 at *
  have hS4 : T4.stype = T3.stype := by rw [hDt, hT3t]
  bi_lw
  sl_step Hc
  sl_regs q4 hq4
  rcarry hq4
  have r11' : q4 11 = BitVec.ofNat 64 T3.buf.length := by
    rw [r11]; simp only [exec_put, List.length_append, List.length_singleton]
    rw [sext_ofNat (by bi_len)]; exact sext_pred (by omega)
  have r12' : q4 12 = BitVec.ofNat 64 T4.buf.length := by
    rw [r12]; exact sext_ofNat (by omega)
  have hp := w_patch (e := e) (Φ := Φ) (n := n - 8) (f := f) (s := T4) (at_ := T3.buf.length) (t := T4.buf.length)
    (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ r11' r12' (by bi_len) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q5 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  generalize hT5 : (exec (patchTo T3.buf.length T4.buf.length) e.i T4).2 = T5 at *
  have hT5l : T5.buf.length = T4.buf.length := by rw [← hT5]; simp only [patchTo_len]
  have hT5t : T5.stype = T4.stype := by rw [← hT5]; simp only [exec_patchTo]
  bi_put T5, DIV A2 A0 A1
  sl_step Hc
  sl_step Hc
  sl_regs q6 hq6
  rcarry hq6
  bi_seg_tail (bi_pdne (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q6) (f := f) (s := s) (pc := 1073802664#64)
    (T := (exec (DIV A2 A0 A1) e.i T5).2) (m := m) (w0 := w0) (w := encI 0 A2 0 A3 0x1b) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd (by simp only [DIV, exec_put]; rw [hT5t, hS4, hS3, hS1]; exact hds)
    (by bi_len)
    (by rw [hm, ← hT5, ← hT4, ← hT3, ← hT1]; simp only [exec_bind, exec_branchFwd, exec_put, exec_patchHere]; rfl) rfl)

end SafeJIT.Jit
