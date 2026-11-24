import SafeJIT.RV.Jit.GBinopI

/-! `gen_binop_int`: the comparison segments. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSimpArgs false

variable [G : EngineGS] [GDeps]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_ltN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SLT A3 A0 A1; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803308#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pbool (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802856#64)
    (T := T) (m := m) (w0 := w0) (w := encR 0 A1 A0 2 A3 0x33) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd (by first | exact hds | (simp only [exec_put, XOR]; exact hds)) (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_gtN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SLT A3 A1 A0; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803252#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pbool (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802856#64)
    (T := T) (m := m) (w0 := w0) (w := encR 0 A0 A1 2 A3 0x33) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd (by first | exact hds | (simp only [exec_put, XOR]; exact hds)) (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_leN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SLT A3 A1 A0; XORI A3 A3 1; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803268#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_step Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pxbool (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803280#64)
    (T := T) (m := m) (w0 := w0) (w := encR 0 A0 A1 2 A3 0x33) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd hds (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_geN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do SLT A3 A0 A1; XORI A3 A3 1; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803236#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pxbool (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803280#64)
    (T := T) (m := m) (w0 := w0) (w := encR 0 A1 A0 2 A3 0x33) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd hds (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_eqN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do XOR A3 A0 A1; SLTIU A3 A3 1; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802828#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  bi_put T, XOR A3 A0 A1
  sl_step Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_pbool (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802856#64)
    (T := (exec (XOR A3 A0 A1) e.i T).2) (m := m) (w0 := w0) (w := encI 1 A3 3 A3 0x13) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 r11
    (by decide) hd (by first | exact hds | (simp only [exec_put, XOR]; exact hds)) (by bi_len)
    (by rw [hm]; simp only [exec_bind]; rfl) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_neN {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r19 : z 19 = 18446744073709551615#64)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 20 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do XOR A3 A0 A1; SLTU A3 ZERO A3; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803336#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  bi_put T, XOR A3 A0 A1
  bi_put (exec (XOR A3 A0 A1) e.i T).2, SLTU A3 ZERO A3
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_boolTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802864#64)
    (T := (exec (SLTU A3 ZERO A3) e.i (exec (XOR A3 A0 A1) e.i T).2).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [XOR, SLTU, exec_put]; exact hds) (by bi_len)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_ltS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BLT ^^^ 1 else BLT) A0 A1 t) e.i T).2)
    (hpc : pc = 1073803308#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BLT) (x := A0) (yv := A1) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_leS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BGE ^^^ 1 else BGE) A1 A0 t) e.i T).2)
    (hpc : pc = 1073803268#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BGE) (x := A1) (yv := A0) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_gtS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BLT ^^^ 1 else BLT) A1 A0 t) e.i T).2)
    (hpc : pc = 1073803252#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BLT) (x := A1) (yv := A0) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_geS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BGE ^^^ 1 else BGE) A0 A1 t) e.i T).2)
    (hpc : pc = 1073803236#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BGE) (x := A0) (yv := A1) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_eqS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BEQ ^^^ 1 else BEQ) A0 A1 t) e.i T).2)
    (hpc : pc = 1073802828#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BEQ) (x := A0) (yv := A1) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem bi_neS {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t) (ho : o < 256) (ht : t < e.i.fc.len)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BNE ^^^ 1 else BNE) A0 A1 t) e.i T).2)
    (hpc : pc = 1073803336#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  bi_br
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q3) (f := f) (s := s) (pc := 1073803388#64)
    (T := T) (m := m) (w0 := w0) (f3 := BNE) (x := A0) (yv := A1) (o := o) (t := t) (by omega) hn' hsp0 hclT r0 r3 r2 r8
    (by rw [r11]; rfl) (by rw [r12]; rfl) (by rw [r13]; rfl) r19 r21 (by decide) (by decide) (by decide) ho hl hF ht hm rfl)

end SafeJIT.Jit
