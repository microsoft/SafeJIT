import sys
# `neg`/`not` (`F7 /3`, `F7 /2`), 8-bit `test` (`84 /r`, `F6 /0 ib`); register form (mod = 11).
# Without REX, 8-bit register numbers 4-7 name AH..BH; the lemmas require 0-3 there,
# except `testi8h` (`test AH..BH, imm8`), which requires 4-7.
def lemma(op, pre):
    w = 64 if pre=='rexw' else (8 if op in ('test8','testi8','testi8h','cmp8') else 32)
    rex = pre!='none'
    xs = "(x b : BitVec 8) " if rex else "(b : BitVec 8) "
    hx = {'rexw':"(hx : x.extractLsb' 3 5 = 0b01001#5) ", 'rex':"(hx : x.extractLsb' 3 5 = 0b01000#5) ", 'none':""}[pre]
    if rex:
        m = "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat"; r = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
    else:
        m = "(b.extractLsb' 0 3).toNat"; r = "(b.extractLsb' 3 3).toNat"
    rd = {64: lambda i: f"(f .GPR)[{i}]!", 32: lambda i: f"gpr32 f {i}", 8: lambda i: f"gpr8 f {i}"}[w]
    lets = [f"let m := {m}"]; intro = ["m"]
    hb = "(hb : b.extractLsb' 6 2 = 3#2)"; extra = []
    imm = False
    if op in ('neg','not'):
        opc = 0xF7; n = 3 if op=='neg' else 2
        hb = f"(hb : b.extractLsb' 3 5 = 0b11{n:03b}#5)"
        lets += [f"let a := {rd('m')}", f"let v := {'0 - a' if op=='neg' else '~~~a'}"]; intro += ["a","v"]
        gpr = "(f .GPR).set! m v" if w==64 else "(f .GPR).set! m (v.setWidth 64)"
    elif op=='test8':
        opc = 0x84
        lets += [f"let r := {r}", f"let a := {rd('m')}", f"let c := {rd('r')}", "let v := a &&& c"]; intro += ["r","a","c","v"]
        gpr = "f .GPR"
        if not rex: extra = ["(hm : b.extractLsb' 2 1 = 0#1)", "(hr : b.extractLsb' 5 1 = 0#1)"]
    elif op=='cmp8':
        opc = 0x38
        lets += [f"let r := {r}", f"let a := {rd('m')}", f"let c := {rd('r')}", "let v := a - c"]; intro += ["r","a","c","v"]
        gpr = "f .GPR"
        if not rex: extra = ["(hm : b.extractLsb' 2 1 = 0#1)", "(hr : b.extractLsb' 5 1 = 0#1)"]
    elif op=='testi32':
        opc = 0xF7; imm = True
        hb = "(hb : b.extractLsb' 3 5 = 0b11000#5)"
        xs += "(i : BitVec 32) "
        lets += [f"let a := {rd('m')}", f"let v := a &&& i{'.signExtend 64' if w==64 else ''}"]; intro += ["a","v"]
        gpr = "f .GPR"
    elif op=='testi8h':
        assert not rex
        opc = 0xF6; imm = True
        hb = "(hb : b.extractLsb' 3 5 = 0b11000#5)"
        xs += "(i : BitVec 8) "
        lets = ["let m := (b.extractLsb' 0 3).toNat - 4", "let a := gpr8h f m", "let v := a &&& i"]; intro += ["a","v"]
        gpr = "f .GPR"
        extra = ["(hm : b.extractLsb' 2 1 = 1#1)"]
    else:  # testi8
        opc = 0xF6; imm = True
        hb = "(hb : b.extractLsb' 3 5 = 0b11000#5)"
        xs += "(i : BitVec 8) "
        lets += [f"let a := {rd('m')}", "let v := a &&& i"]; intro += ["a","v"]
        gpr = "f .GPR"
        if not rex: extra = ["(hm : b.extractLsb' 2 1 = 0#1)"]
    k = 1 if rex else 0
    isz = 4 if op=='testi32' else 1
    ln = k + 2 + (isz if imm else 0)
    def off(j): return "pc" if j==0 else f"(pc + {j})"
    evs = []; orc = []
    if rex: evs.append(".read (.AK_ifetch ()) pc 1 x"); orc.append("⟨1, x⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k)} 1 0x{opc:02x}#8"); orc.append(f"⟨1, 0x{opc:02x}#8⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k+1)} 1 b"); orc.append("⟨1, b⟩")
    if imm: evs.append(f".read (.AK_ifetch ()) {off(k+2)} {isz} i"); orc.append(f"⟨{isz}, i⟩")
    conj = ["Cfg f'", f"f' .RIP = pc + {ln}", f"f' .GPR = {gpr}"]
    if op != 'not':
        conj += ["f' .ZF = BitVec.ofBool (v == 0)", "f' .SF = BitVec.ofBool v.msb",
                 "f' .PF = Functions.compute_PF (v.setWidth 8)" if w!=8 else "f' .PF = Functions.compute_PF v"]
        if op=='neg': conj += ["f' .CF = BitVec.ofBool ((0 : BitVec %d).usubOverflow a)" % w, "f' .OF = BitVec.ofBool ((0 : BitVec %d).ssubOverflow a)" % w]
        elif op=='cmp8': conj += ["f' .CF = BitVec.ofBool (a.usubOverflow c)", "f' .OF = BitVec.ofBool (a.ssubOverflow c)"]
        else: conj += ["f' .CF = 0", "f' .OF = 0"]
    conj.append(f"f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]")
    pfx = {'rexw':'REX.W ','rex':'REX ','none':''}[pre]
    enc = {'neg':'F7 /3','not':'F7 /2','test8':'84 /r','testi8':'F6 /0 ib','testi8h':'F6 /0 ib','cmp8':'38 /r','testi32':'F7 /0 id'}[op]
    asm = {'neg':f'neg r{w}','not':f'not r{w}','test8':'test r/m8, r8','testi8':'test r/m8, imm8','testi8h':'test AH..BH, imm8','cmp8':'cmp r/m8, r8','testi32':f'test r/m{w}, imm32'}[op]
    desc = f"`{pfx}{enc}` with `mod = 11`: `{asm}`"
    if op=='testi8h': desc += " (`r/m` 4-7 without REX: the high byte of register `r/m` - 4)"
    elif extra: desc += " (registers 0-3 only: without REX, 4-7 are `AH`..`BH`)"
    name = f"cycle_{op}_r{w}" + ("_rex" if pre=='rex' else "")
    hyps = " ".join([hb] + extra)
    letstr = "\n    ".join(lets)
    body = " ∧\n      ".join(conj)
    refine = ", ".join(["?_"]*(len(conj)-1) + ["trivial", "?_"])
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {xs}{hx}{hyps} :
    {letstr}
    TFin (fun _ f' _ evs => {body}) orc
      [{', '.join(orc)}] f cycle := by
  intro {' '.join(intro)}
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨{refine}⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, {"gpr8h, getElem!_int_sub4, " if op == 'testi8h' else ""}{', '.join(intro)}]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

"""
if __name__ == '__main__':
    doc = sys.argv[1]
    specs = [s.split(':') for s in sys.argv[2:]]
    body = "".join(lemma(op, pre) for op,pre in specs)
    print("import SafeJIT.X86.BridgeGrp3Base\nnamespace SafeJIT.X86\nopen LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk\n\n"
      + "set_option linter.unusedSimpArgs false\n\n/-! " + doc + " -/\n\n" + body + "end SafeJIT.X86")
