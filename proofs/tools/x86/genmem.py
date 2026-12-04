#!/usr/bin/env python3
"""Generate bridge lemmas for instructions with a ModRM operand.

Usage: genmem.py DOC spec...   where spec = op:pre:mode
  op   ∈ load (8B), store (89), lea (8D), movsxd (63),
       movzb (0F B6), movzw (0F B7), movsb (0F BE), movsw (0F BF), nop (0F 1F /0),
       jmpi (FF /4: indirect near jmp), sti8 (C6 /0 ib), sti32 (C7 /0 id, sign-extended with REX.W),
       rm.ALU (`ALU r, r/m`, 03/0B/23/2B/33/3B), mr.ALU (`ALU r/m, r`, 01/…/39),
       mi8.ALU (83 /n ib), bi.ALU (80 /n ib, byte), ALU ∈ add or and sub xor cmp
  pre  ∈ rexw, rex, none, or p<hex> for literal legacy prefix bytes
       (e.g. p662e = 66 2E; register semantics as for none)
  mode ∈ m0 (mod=00, rm ∉ {100,101}), d8 (mod=01), d32 (mod=10),
       sn0/sn8/sn32 (SIB, no index), sx0/sx8/sx32 (SIB with index),
       sxd (SIB with index, no base: mod=00, base=101, [index << scale + disp32]),
       sabs (SIB, no base, no index: mod=00, [disp32]),
       rr (mod=11), rip (mod=00, rm=101: [rip + disp32])
Writes the Lean file to stdout.
"""
import sys

# For indexed operands: rewrite the scale `s.extractLsb' 6 2` with its case
# value so that `index <<< scale` becomes a constant shift. Keeps `bv_decide`
# certificates small (see `bv_decide_ac`).
SCALE = ["hsc", "BitVec.shiftLeft_eq'", "BitVec.reduceToNat"]

OPC = {"load": [0x8B], "store": [0x89], "store8": [0x88], "store8h": [0x88], "store16": [0x89], "lea": [0x8D], "movsxd": [0x63],
       "movzb": [0x0F, 0xB6], "movzbh": [0x0F, 0xB6], "movzw": [0x0F, 0xB7], "movsb": [0x0F, 0xBE], "movsw": [0x0F, 0xBF], "nop": [0x0F, 0x1F],
       "sti8": [0xC6], "sti32": [0xC7], "jmpi": [0xFF]}
ALU = {"add": 0, "or": 1, "and": 4, "sub": 5, "xor": 6, "cmp": 7}
ALU_SPEC = {"add": ("a + c", "BitVec.ofBool (a.uaddOverflow c)", "BitVec.ofBool (a.saddOverflow c)"),
            "sub": ("a - c", "BitVec.ofBool (a.usubOverflow c)", "BitVec.ofBool (a.ssubOverflow c)"),
            "cmp": ("a - c", "BitVec.ofBool (a.usubOverflow c)", "BitVec.ofBool (a.ssubOverflow c)"),
            "and": ("a &&& c", "0", "0"), "or": ("a ||| c", "0", "0"), "xor": ("a ^^^ c", "0", "0")}
SYM = {"add": "+", "sub": "-", "cmp": "-", "and": "&&&", "or": "|||", "xor": "^^^"}
for _o, _n in ALU.items():
    OPC[f"rm.{_o}"] = [8 * _n + 3]
    OPC[f"mr.{_o}"] = [8 * _n + 1]
    OPC[f"mi8.{_o}"] = [0x83]
    OPC[f"bi.{_o}"] = [0x80]
    OPC[f"mr8.{_o}"] = [8 * _n]
MOD = {"m0": 0, "d8": 1, "d32": 2}
DISP = {"m0": 0, "d8": 1, "d32": 4}
for _k in ("0", "8", "32"):
    _m = {"0": "m0", "8": "d8", "32": "d32"}[_k]
    for _p in ("sn", "sx"):
        MOD[_p + _k], DISP[_p + _k] = MOD[_m], DISP[_m]
MOD["sxd"], DISP["sxd"] = 0, 4
MOD["sabs"], DISP["sabs"] = 0, 4
MOD["rr"], DISP["rr"] = 3, 0
MOD["rip"], DISP["rip"] = 0, 4


def lemma(op, pre, mode):
    opc = OPC[op]
    lit = pre.startswith("p")
    litb = pre.split(".")[0][1:] if lit else ""
    pre = pre.split(".")[1] if "." in pre else "none" if lit else pre
    rex = pre in ("rexw", "rex")
    w64 = pre == "rexw"
    b8 = op in ("store8", "store8h") or op.startswith("mr8.")
    nop = op == "nop"
    sti = op.startswith("sti")
    jmpi = op == "jmpi"
    form, alu = op.split(".") if "." in op else (None, None)
    w = 8 if form in ("bi", "mr8") else 64 if w64 else 32
    sfx = f"{'_rex' if pre == 'rex' else ''}{'_p' + litb if lit else ''}"
    name = ({"rm": f"cycle_{alu}_r{w}_rm_{mode}", "mr": f"cycle_{alu}_rm_r{w}_{mode}",
             "mi8": f"cycle_{alu}_rm{w}_imm8_{mode}", "bi": f"cycle_{alu}_rm8_imm8_{mode}",
             "mr8": f"cycle_{alu}_rm8_r8_{mode}"}[form] + sfx if alu else
            f"cycle_{op}_{mode}{'_rex' if rex else ''}" if op in ("store8", "store8h", "store16") else
            f"cycle_jmp_ind_{mode}{'_rex' if rex else ''}" if jmpi else
            f"cycle_store_imm{op[3:]}_{'' if op == 'sti8' else 'q_' if w64 else 'l_'}{mode}{'_rex' if pre == 'rex' else ''}{'_p' + litb if lit else ''}" if sti else
            f"cycle_{op}_{mode}{'_p' + litb if lit else ''}" if nop else
            f"cycle_{op}_{'r64' if w64 else 'r32'}_{mode}{'_rex' if pre == 'rex' else ''}{'_p' + litb if lit else ''}")
    args = ["(htx : TextPC pc)"]
    bytes_ = [f"0x{litb[i:i + 2]}#8" for i in range(0, len(litb), 2)] if lit else []
    if rex:
        args.append("(x : BitVec 8)")
        args.append(f"(hx : x.extractLsb' 3 5 = {'0b01001' if w64 else '0b01000'}#5)")
        bytes_.append("x")
    bytes_ += [f"0x{o:02x}#8" for o in opc]
    args.append("(b : BitVec 8)")
    if b8 and not rex:
        # Without REX, reg numbers 4-7 name AH..BH.
        args.append(f"(hr5 : b.extractLsb' 5 1 = {1 if op == 'store8h' else 0}#1)")
    bytes_.append("b")
    sib = mode[0] == "s"
    if sib:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 = 4#3)")
        args.append("(s : BitVec 8)")
        bytes_.append("s")
        if mode[1] in ("n", "a"):
            args.append("(hs : s.extractLsb' 3 3 = 4#3)")
            if rex:
                args.append("(hxx : x.extractLsb' 1 1 = 0#1)")
        elif rex:
            # REX.X extends the index: index 100 with REX.X = 1 is `r12`.
            args.append("(hs : ¬(s.extractLsb' 3 3 = 4#3 ∧ x.extractLsb' 1 1 = 0#1))")
        else:
            args.append("(hs : s.extractLsb' 3 3 ≠ 4#3)")
        if mode in ("sxd", "sabs"):
            args.append("(hs5 : s.extractLsb' 0 3 = 5#3)")
        elif MOD[mode] == 0:
            args.append("(hs5 : s.extractLsb' 0 3 ≠ 5#3)")
    elif mode == "rip":
        args.append("(hb : b.extractLsb' 6 2 = 0#2) (hb5 : b.extractLsb' 0 3 = 5#3)")
    elif mode == "rr":
        args.append("(hb : b.extractLsb' 6 2 = 3#2)")
    else:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3)")
        if mode == "m0":
            args.append("(hb5 : b.extractLsb' 0 3 ≠ 5#3)")
    dn = DISP[mode]
    if dn:
        args.append(f"(d : BitVec {8 * dn})")
        bytes_.append("d")
    isz = 1 if form in ("mi8", "bi") else {"sti8": 1, "sti32": 4}.get(op, 0)
    if sti or form in ("mi8", "bi"):
        args.insert(args.index("(b : BitVec 8)") + 1, f"(hr : b.extractLsb' 3 3 = {ALU[alu] if alu else 0}#3)")
        args.append(f"(i : BitVec {8 * isz})")
        bytes_.append("i")
    if jmpi:
        args.insert(args.index("(b : BitVec 8)") + 1, "(hr : b.extractLsb' 3 3 = 4#3)")
    bsz = {"d": dn, "i": isz}
    bb = "s" if sib else "b"
    if rex:
        mi = f"(x.extractLsb' 0 1 ++ {bb}.extractLsb' 0 3).toNat"
        ri = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
        xi = "(x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat"
    else:
        mi = f"({bb}.extractLsb' 0 3).toNat" + (" - 4" if op == "movzbh" else "")
        ri = "(b.extractLsb' 3 3).toNat" + (" - 4" if op == "store8h" else "")
        xi = "(s.extractLsb' 3 3).toNat"
    idx = sib and mode[1] == "x"
    ln = sum(bsz.get(by, 1) for by in bytes_)
    rip = mode == "rip"
    ea_raw = f"pc + {ln} + d.signExtend 64" if rip else "d.signExtend 64" if mode == "sabs" else f"((f .GPR)[{xi}]! <<< s.extractLsb' 6 2) + d.signExtend 64" if mode == "sxd" else f"(f .GPR)[{mi}]!" + (f" + ((f .GPR)[{xi}]! <<< s.extractLsb' 6 2)" if idx else "") + (" + d.signExtend 64" if dn else "")
    ea_hyp = ea_raw
    if not rex:
        for y in ("b.extractLsb' 0 3", "s.extractLsb' 0 3", "s.extractLsb' 3 3"):
            ea_hyp = ea_hyp.replace(f"({y}).toNat", f"(0#1 ++ {y}).toNat")
    sz = 8 if w64 else 4
    data = []
    rr = mode == "rr"
    flags = "f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF"
    alets = []
    if alu:
        assert not rr
        dsz = w // 8
        rd = "(f .GPR)[r]!" if w == 64 else "gpr32 f r"
        args.append(f"(v : BitVec {w})")
        a, c = {"rm": (rd, "v"), "mr": ("v", rd), "mi8": ("v", f"i.signExtend {w}"), "bi": ("v", "i"), "mr8": ("v", "gpr8 f r")}[form]
        vexpr, cf, of = ALU_SPEC[alu]
        alets = [("a", a), ("c", c), ("res", vexpr)]
        flags = (f"f' .ZF = BitVec.ofBool (res == 0) ∧ f' .SF = BitVec.ofBool res.msb ∧\n"
                 f"      f' .PF = Functions.compute_PF (res.setWidth 8) ∧\n      f' .CF = {cf} ∧ f' .OF = {of}")
        data = [f".read akData ea {dsz} v"]
        if form == "rm" and alu != "cmp":
            gpr = "(f .GPR).set! r " + ("res" if w == 64 else "(res.setWidth 64)")
        else:
            gpr = "f .GPR"
        if form != "rm" and alu != "cmp":
            data.append(f".write ea {dsz} res")
    elif jmpi:
        gpr = "f .GPR"
        if not rr:
            args.append("(v : BitVec 64)")
            data = [".read akData ea 8 v"]
            dsz = 8
    elif rr:
        assert op in ("store", "movsxd", "movsb", "movsw", "movzb", "movzbh", "movzw")
        sx = (lambda v: f"({v}).signExtend 64") if w64 else (lambda v: f"(({v}).signExtend 32).setWidth 64")
        gpr = {"store": "(f .GPR).set! m " + ("(f .GPR)[r]!" if w64 else "((gpr32 f r).setWidth 64)"),
               "movsxd": "(f .GPR).set! r ((gpr32 f m).signExtend 64)",
               "movsb": f"(f .GPR).set! r ({sx('gpr8 f m')})",
               "movsw": f"(f .GPR).set! r ({sx('(f .GPR)[m]!.setWidth 16')})",
               "movzb": "(f .GPR).set! r ((gpr8 f m).setWidth 64)",
               "movzbh": "(f .GPR).set! r ((gpr8h f m).setWidth 64)",
               "movzw": "(f .GPR).set! r (((f .GPR)[m]!.setWidth 16).setWidth 64)"}.get(op)
        if op == "movzbh":
            args.append("(hm : b.extractLsb' 2 1 = 1#1)")
        if op in ("movsb", "movzb") and not rex:
            # Without REX, r/m numbers 4-7 name AH..BH.
            args.append("(hm : b.extractLsb' 2 1 = 0#1)")
    elif nop:
        gpr = "f .GPR"
    elif op == "lea":
        gpr = "(f .GPR).set! r ea" if w64 else "(f .GPR).set! r ((ea.setWidth 32).setWidth 64)"
    elif sti:
        gpr = "f .GPR"
        data = [f".write ea 1 i" if op == "sti8" else ".write ea 8 (i.signExtend 64)" if w64 else ".write ea 4 i"]
    elif op in ("store8", "store8h", "store16"):
        gpr = "f .GPR"
        data = [{"store8": ".write ea 1 (gpr8 f r)", "store8h": ".write ea 1 (gpr8h f r)",
                 "store16": ".write ea 2 ((f .GPR)[r]!.setWidth 16)"}[op]]
    elif op == "store":
        src = "(f .GPR)[r]!" if w64 else "gpr32 f r"
        gpr = "f .GPR"
        data = [f".write ea {sz} ({src})"]
    else:
        dsz = {"movsxd": 4, "movzb": 1, "movzw": 2, "movsb": 1, "movsw": 2}.get(op, sz)
        args.append(f"(v : BitVec {8 * dsz})")
        val = {"load": "v" if w64 else "v.setWidth 64", "movsxd": "v.signExtend 64",
               "movzb": "v.setWidth 64", "movzw": "v.setWidth 64",
               "movsb": "v.signExtend 64" if w64 else "(v.signExtend 32).setWidth 64",
               "movsw": "v.signExtend 64" if w64 else "(v.signExtend 32).setWidth 64"}[op]
        gpr = f"(f .GPR).set! r ({val})"
        data = [f".read akData ea {dsz} v"]
    if op not in ("lea", "nop") and not rr:
        args.append(f"(hea : Canonical ({ea_hyp}))")
    evs, orcs, off = [], [], 0
    for by in bytes_:
        n = bsz.get(by, 1)
        evs.append(f".read (.AK_ifetch ()) {'pc' if off == 0 else f'(pc + {off})'} {n} {by}")
        orcs.append(f"⟨{n}, {by}⟩")
        off += n
    evs += data
    if data and data[0].startswith(".read"):
        orcs.append(f"⟨{dsz}, v⟩")
    amode = "[index << scale + disp32]" if mode == "sxd" else "[disp32]" if mode == "sabs" else "r/m" if rr else "[rip + disp32]" if rip else ("[base + index << scale" if idx else "[base") + (" + disp]" if dn else "]")
    if sib and not idx and mode != "sabs":
        amode += " (SIB, no index)"
    if alu:
        opcs = f"{opc[0]:02X} /{'r' if form in ('rm', 'mr', 'mr8') else ALU[alu]}" + (" ib" if form in ("mi8", "bi") else "")
        pf = "REX.W " if w64 else "REX " if rex else ""
        doc = f"`{pf}{opcs}`: `{alu} " + {"rm": f"r{w}, {amode}", "mr": f"{amode}, r{w}",
                                           "mi8": f"{amode}, imm8", "bi": f"byte {amode}, imm8",
                                           "mr8": f"byte {amode}, r8"}[form] + "`"
        if alu == "cmp":
            doc += "; only flags change"
    else:
        doc = {"load": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}8B /r`: `mov r{64 if w64 else 32}, {amode}`",
           "store8": f"`{'REX ' if rex else ''}88 /r`: `mov byte {amode}, r8`" + ("" if rex else " (registers 0-3 only: without REX, 4-7 are `AH`..`BH`)"),
           "store8h": f"`88 /r`: `mov byte {amode}, AH..BH` (reg 4-7 without REX: the high byte of register reg - 4)",
           "store16": f"`66 {'REX ' if rex else ''}89 /r`: `mov word {amode}, r16`",
           "store": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}89 /r`: `mov {amode}, r{64 if w64 else 32}`",
           "lea": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}8D /r`: `lea r{64 if w64 else 32}, {amode}`",
           "movsxd": f"`REX.W 63 /r`: `movsxd r64, dword {amode}`",
           "movzb": f"`{'REX ' if rex and rr else ''}0F B6 /r`: `movzx r{64 if w64 else 32}, byte {amode}`" + (" (registers 0-3 only: without REX, 4-7 are `AH`..`BH`)" if rr and not rex else ""),
           "movzbh": f"`0F B6 /r`: `movzx r32, AH..BH` (`r/m` 4-7 without REX: the high byte of register `r/m` - 4)",
           "movzw": f"`0F B7 /r`: `movzx r{64 if w64 else 32}, word {amode}`",
           "movsb": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}0F BE /r`: `movsx r{64 if w64 else 32}, byte {amode}`",
           "movsw": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}0F BF /r`: `movsx r{64 if w64 else 32}, word {amode}`",
           "sti8": f"`{'REX ' if rex else ''}C6 /0 ib`: `mov byte {amode}, imm8`",
           "sti32": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}C7 /0 id`: `mov {'qword' if w64 else 'dword'} {amode}, imm32`",
           "nop": f"`0F 1F /0`: `nop {amode}` (no memory access)",
           "jmpi": f"`FF /4`: `jmp {amode}` (indirect, 64-bit target)"}[op]
    if lit:
        doc += f" With prefix bytes `{' '.join(litb[i:i + 2] for i in range(0, len(litb), 2)).upper()}`."
    nom = rip or mode in ("sxd", "sabs")
    nrip = ("(f .GPR)[m]!" if rr else "v") if jmpi else f"pc + {ln}"
    lets = ([] if nom else ["m"]) + ([] if sti or jmpi or form in ("mi8", "bi") else ["r"]) + (["ix"] if idx else []) + ([] if rr else ["ea"]) + [n for n, _ in alets]
    return f"""set_option maxHeartbeats 0 in
{"set_option linter.unusedVariables false in" + chr(10) if nop else ""}/-- {doc} ({mode}). -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    {' '.join(args)} :
    {"" if nom else f"let m := {mi}"}
    {"" if sti or jmpi or form in ("mi8", "bi") else f"let r := {ri}"}
    {f"let ix := {xi}" + chr(10) + "    " if idx else ""}{"" if rr else "let ea := " + ea_raw.replace(mi, 'm').replace(xi, 'ix')}{"".join(chr(10) + f"    let {n} := {e}" for n, e in alets)}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = {nrip} ∧
      f' .GPR = {gpr} ∧
      {flags} ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orcs)}] f cycle := by
  intro {" ".join(lets)}
  unfold TextPC at htx
  {'unfold Canonical at hea' if op not in ('lea', 'nop') and not rr else ''}
  cases h
  {f"have hop : Functions.group1_op (b.extractLsb' 3 3).toNat = .ALU_{alu.upper()} := by rw [hr]; rfl" + chr(10) + f"  have hcmp : (Functions.group1_op (b.extractLsb' 3 3).toNat == .ALU_CMP) = {str(alu == 'cmp').lower()} := by rw [hr]; rfl" + chr(10) + "  " if form in ("mi8", "bi") else ""}{"have hsc : s.extractLsb' 6 2 = 0#2 ∨ s.extractLsb' 6 2 = 1#2 ∨ s.extractLsb' 6 2 = 2#2 ∨ s.extractLsb' 6 2 = 3#2 := by bv_decide" + chr(10) + "  rcases hsc with hsc | hsc | hsc | hsc <;> (try simp only [hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat] at hea) <;> twalk" if idx else "twalk"}
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, {"?_, ?_, ?_, ?_, ?_" if alu else "trivial, trivial, trivial, trivial, trivial"}, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
{"" if jmpi else "    · simp only [BitVec.addInt]; bv_decide" + chr(10)}    all_goals (try twalk_fold) <;> (try simp only [{"Functions.zero_extend, zero_extend_eq, Int.reduceToNat, BitVec.setWidth_eq, " if jmpi else ""}{"gpr8, gpr8h, getElem!_int_sub4, " if b8 else ""}idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, {"gpr8, " if op in ("movsb", "movzb") and rr else "gpr8h, getElem!_int_sub4, " if op == "movzbh" else ""}{", ".join(lets + SCALE if idx else lets)}])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | {"alum_close" if alu else "memi_close" if sti else "mem_close"}{" | mem_close_upd" if op == "lea" and not w64 else ""}{" | movsx_close" if op in ("movsb", "movsw") else ""}
"""


def main():
    doc = sys.argv[1]
    imm = any(a.startswith("sti") for a in sys.argv[2:])
    alu = any("." in a.split(":")[0] for a in sys.argv[2:])
    sx = any(a.startswith("movs") and not a.startswith("movsxd") for a in sys.argv[2:])
    b8 = any(a.startswith(("store8", "mr8.", "movzbh")) or (a.startswith("movzb") and a.endswith(":rr")) for a in sys.argv[2:])
    print(f"""import SafeJIT.X86.{"BridgeMemAluBase" if alu else "BridgeMemImmBase" if imm else "BridgeMovsxBase" if sx else "BridgeMemBase"}{chr(10) + "import SafeJIT.X86.BridgeGrp3Base" if b8 else ""}

/-! {doc}

Generated by `proofs/tools/x86/genmem.py`; do not edit by hand. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false
""")
    for spec in sys.argv[2:]:
        print("\n".join(l for l in lemma(*spec.split(":")).split("\n") if l == "" or l.strip()))
    print("end SafeJIT.X86")


if __name__ == "__main__":
    main()
