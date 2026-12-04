import sys
# ALU `op r/m, r` (and TEST), register form (mod = 11).
OPC = {'add':0x01,'sbb':0x19,'or':0x09,'and':0x21,'sub':0x29,'xor':0x31,'cmp':0x39,'test':0x85}
SPEC = {'sbb':('a - c - (f .CF).setWidth ⟪W⟫','BitVec.ofBool (a.setWidth ⟪W1⟫ < c.setWidth ⟪W1⟫ + (f .CF).setWidth ⟪W1⟫)','BitVec.ofBool ((a.signExtend ⟪W1⟫ - c.signExtend ⟪W1⟫ - (f .CF).setWidth ⟪W1⟫).msb != v.msb)'),
        'add':('a + c','BitVec.ofBool (a.uaddOverflow c)','BitVec.ofBool (a.saddOverflow c)'),
        'sub':('a - c','BitVec.ofBool (a.usubOverflow c)','BitVec.ofBool (a.ssubOverflow c)'),
        'cmp':('a - c','BitVec.ofBool (a.usubOverflow c)','BitVec.ofBool (a.ssubOverflow c)'),
        'and':('a &&& c','0','0'),'or':('a ||| c','0','0'),'xor':('a ^^^ c','0','0'),'test':('a &&& c','0','0')}
def lemma(op, pre):
    opc = OPC[op]; w = 64 if pre=='rexw' else 32
    name = f"cycle_{op}_rr{w}" + ("_rex" if pre=='rex' else "")
    xs = "(x b : BitVec 8) " if pre!='none' else "(b : BitVec 8) "
    hx = {'rexw':"(hx : x.extractLsb' 3 5 = 0b01001#5) ", 'rex':"(hx : x.extractLsb' 3 5 = 0b01000#5) ", 'none':""}[pre]
    if pre!='none':
        m = "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat"; r = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
    else:
        m = "(b.extractLsb' 0 3).toNat"; r = "(b.extractLsb' 3 3).toNat"
    rd = (lambda i: f"(f .GPR)[{i}]!") if w==64 else (lambda i: f"gpr32 f {i}")
    vexpr, cf, of = (e.replace('⟪W1⟫', str(w + 1)).replace('⟪W⟫', str(w)) for e in SPEC[op])
    if op in ('cmp','test'): gpr = "f .GPR"
    elif w==64: gpr = "(f .GPR).set! m v"
    else: gpr = "(f .GPR).set! m (v.setWidth 64)"
    k = 1 if pre!='none' else 0
    def off(j): return "pc" if j==0 else f"(pc + {j})"
    evs = []; orc = []
    if pre!='none': evs.append(".read (.AK_ifetch ()) pc 1 x"); orc.append("⟨1, x⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k)} 1 0x{opc:02x}#8"); orc.append(f"⟨1, 0x{opc:02x}#8⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k+1)} 1 b"); orc.append("⟨1, b⟩")
    pfx = {'rexw':'REX.W ','rex':'REX ','none':''}[pre]
    desc = f"`{pfx}{opc:02X} /r` with `mod = 11`: `{op} r/m{w}, r{w}`"
    if pre=='rex': desc += " (`REX.W = 0`, any `REX.R`/`REX.B`)"
    elif pre=='rexw': desc += " (any `REX.R`/`REX.B`)"
    if op in ('cmp','test'): desc += "; only flags change"
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {xs}{hx}(hb : b.extractLsb' 6 2 = 3#2) :
    let m := {m}
    let r := {r}
    let a := {rd('m')}
    let c := {rd('r')}
    let v := {vexpr}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {k+2} ∧
      f' .GPR = {gpr} ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = {cf} ∧ f' .OF = {of} ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orc)}] f cycle := by
  intro m r a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

"""
if __name__ == '__main__':
    doc = sys.argv[1]
    specs = [s.split(':') for s in sys.argv[2:]]
    body = "".join(lemma(op, pre) for op,pre in specs)
    print("import SafeJIT.X86.BridgeAluBase\nnamespace SafeJIT.X86\nopen LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk\n\n"
      + "set_option linter.unusedSimpArgs false\n\n/-! " + doc + " -/\n\n" + body + "end SafeJIT.X86")
