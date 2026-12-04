import sys
# group-1 ALU with immediate, register form.
OPS = {'add':0,'sbb':3,'or':1,'and':4,'sub':5,'xor':6,'cmp':7}
SPEC = {'sbb':('a - c - (f .CF).setWidth ⟪W⟫','BitVec.ofBool (a.setWidth ⟪W1⟫ < c.setWidth ⟪W1⟫ + (f .CF).setWidth ⟪W1⟫)','BitVec.ofBool ((a.signExtend ⟪W1⟫ - c.signExtend ⟪W1⟫ - (f .CF).setWidth ⟪W1⟫).msb != v.msb)'),
        'add':('a + c','BitVec.ofBool (a.uaddOverflow c)','BitVec.ofBool (a.saddOverflow c)'),
        'sub':('a - c','BitVec.ofBool (a.usubOverflow c)','BitVec.ofBool (a.ssubOverflow c)'),
        'cmp':('a - c','BitVec.ofBool (a.usubOverflow c)','BitVec.ofBool (a.ssubOverflow c)'),
        'and':('a &&& c','0','0'),'or':('a ||| c','0','0'),'xor':('a ^^^ c','0','0')}
SYM = {'add':'+','sub':'-','cmp':'-','and':'&&&','or':'|||','xor':'^^^'}
def lemma(op, pre, opc):
    n = OPS[op]
    # `04+8n`/`05+8n`: the accumulator short forms (no ModRM byte).
    short = opc < 0x40 and opc & 7 in (4, 5)
    byte = opc == 0x80 or (short and opc & 7 == 4)
    w = 8 if byte else 64 if pre=='rexw' else 32
    iw = 8 if byte or opc==0x83 else 32
    name = (f"cycle_{op}_{ {8: 'al', 32: 'eax', 64: 'rax'}[w]}_imm{iw}" if short else
            f"cycle_{op}_r{w}_imm{iw}") + ("_rex" if pre=='rex' else "")
    hbv = (0b11<<3)|n
    xs = ("(x : BitVec 8) " if pre!='none' else "") if short else "(x b : BitVec 8) " if pre!='none' else "(b : BitVec 8) "
    hx = {'rexw':"(hx : x.extractLsb' 3 5 = 0b01001#5) ", 'rex':"(hx : x.extractLsb' 3 5 = 0b01000#5) ", 'none':""}[pre]
    m = "Functions.RAX" if short else "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat" if pre!='none' else "(b.extractLsb' 0 3).toNat"
    # The model reads the accumulator with a `Nat`-indexed `getElem!` at `RAX : gpr_idx`.
    a = ("(f .GPR)[m]!" if w==64 else "(f .GPR)[m]!.setWidth 8" if w==8 else "gpr32 f m") if short else \
        "(f .GPR)[m]!" if w==64 else "gpr8 f m" if w==8 else "gpr32 f m"
    vexpr, cf, of = (e.replace('⟪W1⟫', str(w + 1)).replace('⟪W⟫', str(w)) for e in SPEC[op])
    if op=='cmp': gpr = "f .GPR"
    elif w==64: gpr = "(f .GPR).set! m v"
    elif w==8: gpr = "(f .GPR).set! m ((gprAt f m &&& ~~~0xff#64) ||| v.setWidth 64)"
    else: gpr = "(f .GPR).set! m (v.setWidth 64)"
    k = 1 if pre!='none' else 0
    L = k + (1 if short else 2) + iw//8
    def off(j): return "pc" if j==0 else f"(pc + {j})"
    evs = []; orc = []
    if pre!='none': evs.append(f".read (.AK_ifetch ()) pc 1 x"); orc.append("⟨1, x⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k)} 1 0x{opc:02x}#8"); orc.append(f"⟨1, 0x{opc:02x}#8⟩")
    if not short: evs.append(f".read (.AK_ifetch ()) {off(k+1)} 1 b"); orc.append("⟨1, b⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k+(1 if short else 2))} {iw//8} i"); orc.append(f"⟨{iw//8}, i⟩")
    pfx = {'rexw':'REX.W ','rex':'REX ','none':''}[pre]
    desc = (f"`{pfx}{opc:02X} {'ib' if iw==8 else 'id'}`: `{op} {name.split('_')[2]}, imm{iw}`" if short else
            f"`{pfx}{opc:02X} /{n} {'ib' if iw==8 else 'id'}` with `mod = 11`: `{op} r/m{w}, imm{iw}`")
    if byte and not short and pre=='none': desc += " (registers 0-3 only: without REX, 4-7 are `AH`..`BH`)"
    if pre=='rex': desc += " (`REX.W = 0`, any `REX.B`)"
    elif pre=='rexw': desc += " (any `REX.B`)"
    if op=='cmp': desc += "; only flags change"
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {xs}{hx}{'' if short else f"(hb : b.extractLsb' 3 5 = {hbv}#5) "}{"(hm : b.extractLsb' 2 1 = 0#1) " if byte and not short and pre=='none' else ''}(i : BitVec {iw}) :
    let m{' : Nat' if short else ''} := {m}
    let a := {a}
    let c := i.signExtend {w}
    let v := {vexpr}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {L} ∧
      f' .GPR = {gpr} ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = {cf} ∧ f' .OF = {of} ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orc)}] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  {f"have hcmp : (Functions.group1_op (b.extractLsb' 3 3).toNat == .ALU_CMP) = {str(op == 'cmp').lower()} := by rw [show b.extractLsb' 3 3 = {n}#3 by bv_decide]; rfl" + chr(10) + "  " if byte and not short else ""}twalk
  {"all_goals try (simp only [hcmp] at *; done)" + chr(10) + "  " if byte and not short else ""}all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, {'gpr8, gprAt, ' if byte else ''}{'Functions.RAX, ' if short else ''}m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

"""
HDR = """import SafeJIT.X86.Bridge
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! `group1_op` on a ModRM `reg` field fixed by a hypothesis (for twalk). -/

""" + "".join(f"@[twalk_rw] theorem group1_op_{o} (y : BitVec 3) (h : y = {k}#3) :\n    Functions.group1_op y.toNat = .ALU_{o.upper()} := by subst h; rfl\n" for o,k in [('add',0),('or',1),('adc',2),('sbb',3),('and',4),('sub',5),('xor',6),('cmp',7)]) + """
theorem toNat_zero_append3 (y : BitVec 3) :
    (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ 0#1 y).toNat = y.toNat := by
  erw [BitVec.toNat_append]; simp
theorem toNat_zero_append {k : Nat} (y : BitVec k) : ((0#1 : BitVec 1) ++ y).toNat = y.toNat := by
  simp [BitVec.toNat_append]
theorem toNat_zero_append' {k : Nat} (y : BitVec k) : ((0 : BitVec 1) ++ y).toNat = y.toNat := by
  simp [BitVec.toNat_append]

/-- Makes `bv_decide` create its `ALUOp` enum helpers here once (in a `theorem`:
an `example` does not keep them), so the lemma
files that use it can be imported together. -/
theorem aluOp_bv_decide_init (o : ALUOp) (h : o = .ALU_CMP) : o ≠ .ALU_ADD := by bv_decide

/-- Close an ALU leaf goal (result, flag, or event list). -/
macro "alu_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.compute_PF, Functions.juicy_access_kind,
    List.cons.injEq, MemEv.read.injEq, Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_decide)))

"""
if __name__ == '__main__':
    if sys.argv[1] == 'base':
        print(HDR.replace("import SafeJIT.X86.Bridge\n", "import SafeJIT.X86.Bridge\n\n/-! Shared helpers for the ALU bridge lemmas. -/\n", 1) + "end SafeJIT.X86")
    else:
        doc = sys.argv[1]
        specs = [s.split(':') for s in sys.argv[2:]]
        body = "".join(lemma(op, pre, int(opc,16)) for op,pre,opc in specs)
        byte = any(int(o,16) == 0x80 or (int(o,16) < 0x40 and int(o,16) & 7 == 4) for _,_,o in specs)
        print("import SafeJIT.X86.BridgeAluBase\n" + ("import SafeJIT.X86.BridgeCcBase\n" if byte else "") + "namespace SafeJIT.X86\nopen LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk\n\n"
          + "set_option linter.unusedSimpArgs false\n\n/-! " + doc + " -/\n\n" + body + "end SafeJIT.X86")
