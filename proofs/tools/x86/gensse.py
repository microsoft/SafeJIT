#!/usr/bin/env python3
"""Generate bridge lemmas for legacy SSE moves.

Usage: gensse.py DOC spec...   where spec = op:rex:mode
  op   ∈ punpckldq_rr/punpcklqdq_rr (66 0F 62/6C), movmskpd_rr (66 0F 50),
       cmpnlesd_rr (F2 0F C2 /r 06),
       cvtsi2sd_rr/_m (F2 [REX.W] 0F 2A), cvttsd2si_rr (F2 [REX.W] 0F 2C),
       ucomisd/comisd + _rr/_m (66 0F 2E/2F),
       addsd/subsd/mulsd/divsd/sqrtsd + _rr/_m (F2 0F 58/5C/59/5E/51),
       xorpd_m (66 0F 57, memory source),
       pxor_rr/andpd_rr/andnpd_rr/orpd_rr/xorpd_rr (66 0F EF/54/55/56/57, mod=11),
       movups_st (0F 11), movaps_st (0F 29), movsd_st (F2 0F 11),
       movq_st (66 0F D6), movd_st (66 0F 7E), movdqu_ld (F3 0F 6F),
       movdqa_ld (66 0F 6F), movsd_ld (F2 0F 10), movq_ld (F3 0F 7E),
       movd_ld (66 0F 6E), movhps_ld (0F 16, high qword), movapd_rr (66 0F 28, mod=11),
       movq_gx/movd_gx (66 [REX.W] 0F 6E, mod=11: GPR → XMM),
       movq_xg/movd_xg (66 [REX.W] 0F 7E, mod=11: XMM → GPR)
  rex  ∈ none, rex (REX.W = 0), rexw
  mode ∈ m0, d8, d32, sn0/sn8/sn32 (SIB, no index), sx0/sx8/sx32 (SIB with
       index), rip, rr (mod=11; only with the `_rr`/`_gx`/`_xg` ops)
Every legacy SSE instruction peeks at its ModRM byte (`check_legacy_simd`)
before decoding it, so the ModRM byte is fetched twice.
Writes the Lean file to stdout.
"""
import sys

# For indexed operands: rewrite the scale `s.extractLsb' 6 2` with its case
# value so that `index <<< scale` becomes a constant shift. Keeps `bv_decide`
# certificates small (see `bv_decide_ac`).
SCALE = ["hsc", "BitVec.shiftLeft_eq'", "BitVec.reduceToNat"]

# op: (mandatory prefix, opcode, kind, data bytes, aligned)
OPS = {
    "movups_st": (None, 0x11, "st", 16, False), "movaps_st": (None, 0x29, "st", 16, True),
    "movsd_st": (0xF2, 0x11, "st", 8, False), "movq_st": (0x66, 0xD6, "st", 8, False),
    "movd_st": (0x66, 0x7E, "st", 4, False),
    "movdqu_ld": (0xF3, 0x6F, "ld", 16, False), "movdqa_ld": (0x66, 0x6F, "ld", 16, True),
    "movsd_ld": (0xF2, 0x10, "ld", 8, False), "movq_ld": (0xF3, 0x7E, "ld", 8, False),
    "movd_ld": (0x66, 0x6E, "ld", 4, False), "movhps_ld": (None, 0x16, "lh", 8, False),
    "movapd_rr": (0x66, 0x28, "xx", 16, False),
    "movq_gx": (0x66, 0x6E, "gx", 8, False), "movd_gx": (0x66, 0x6E, "gx", 4, False),
    "movq_xg": (0x66, 0x7E, "xg", 8, False), "movd_xg": (0x66, 0x7E, "xg", 4, False),
    "pxor_rr": (0x66, 0xEF, "lg", 16, False), "andpd_rr": (0x66, 0x54, "lg", 16, False),
    "andnpd_rr": (0x66, 0x55, "lg", 16, False), "orpd_rr": (0x66, 0x56, "lg", 16, False),
    "xorpd_rr": (0x66, 0x57, "lg", 16, False), "xorpd_m": (0x66, 0x57, "lm", 16, True),
}
# scalar double arithmetic: F2 0F op; `_rr` register source, `_m` memory source
FPOP = {"addsd": (0x58, "Functions.__f64_add {a} {b}"), "mulsd": (0x59, "Functions.__f64_mul {a} {b}"),
        "subsd": (0x5C, "Functions.__f64_sub {a} {b}"), "divsd": (0x5E, "Functions.__f64_div {a} {b}"),
        "sqrtsd": (0x51, "Functions.__f64_sqrt {b}")}
OPS["cvtsi2sd_rr"] = (0xF2, 0x2A, "ig", 8, False)
OPS["cvtsi2sd_m"] = (0xF2, 0x2A, "im", 8, False)
OPS["cvttsd2si_rr"] = (0xF2, 0x2C, "tg", 8, False)
OPS["punpckldq_rr"] = (0x66, 0x62, "un", 16, False)
OPS["punpcklqdq_rr"] = (0x66, 0x6C, "un", 16, False)
OPS["movmskpd_rr"] = (0x66, 0x50, "mk", 16, False)
OPS["cmpnlesd_rr"] = (0xF2, 0xC2, "cn", 8, False)  # cmpsd with imm8 = 6
UNPACK = {"punpckldq_rr": "{b}.extractLsb' 32 32 ++ {a}.extractLsb' 32 32 ++ {b}.extractLsb' 0 32 ++ {a}.extractLsb' 0 32",
          "punpcklqdq_rr": "{b}.extractLsb' 0 64 ++ {a}.extractLsb' 0 64"}
OPS["ucomisd_rr"] = (0x66, 0x2E, "cr", 8, False)
OPS["ucomisd_m"] = (0x66, 0x2E, "cm", 8, False)
OPS["comisd_rr"] = (0x66, 0x2F, "cr", 8, False)
OPS["comisd_m"] = (0x66, 0x2F, "cm", 8, False)
for _o, (_c, _) in FPOP.items():
    OPS[_o + "_rr"] = (0xF2, _c, "fa", 8, False)
    OPS[_o + "_m"] = (0xF2, _c, "fm", 8, False)
# logic ops: result from the destination `a` and source `b` (low 128 bits)
LOGIC = {"pxor_rr": "{a} ^^^ {b}", "andpd_rr": "{a} &&& {b}", "andnpd_rr": "~~~{a} &&& {b}",
         "orpd_rr": "{a} ||| {b}", "xorpd_rr": "{a} ^^^ {b}",
         "xorpd_m": "{a} ^^^ {b}"}
MOD = {"m0": 0, "d8": 1, "d32": 2, "rr": 3, "rip": 0}
DISP = {"m0": 0, "d8": 1, "d32": 4, "rr": 0, "rip": 4}
for _k, _m in (("0", "m0"), ("8", "d8"), ("32", "d32")):
    for _p in ("sn", "sx"):
        MOD[_p + _k], DISP[_p + _k] = MOD[_m], DISP[_m]
MNEM = {"movhps_ld": "movhps xmm, {m}", "movups_st": "movups {m}, xmm", "movaps_st": "movaps {m}, xmm", "movsd_st": "movsd {m}, xmm",
        "movq_st": "movq {m}, xmm", "movd_st": "movd {m}, xmm", "movdqu_ld": "movdqu xmm, {m}",
        "movdqa_ld": "movdqa xmm, {m}", "movsd_ld": "movsd xmm, {m}", "movq_ld": "movq xmm, {m}",
        "movd_ld": "movd xmm, {m}", "movapd_rr": "movapd xmm, xmm", "movq_gx": "movq xmm, r64",
        "movd_gx": "movd xmm, r32", "movq_xg": "movq r64, xmm", "movd_xg": "movd r32, xmm",
        "pxor_rr": "pxor xmm, xmm", "andpd_rr": "andpd xmm, xmm", "andnpd_rr": "andnpd xmm, xmm",
        "orpd_rr": "orpd xmm, xmm", "xorpd_rr": "xorpd xmm, xmm",
        "xorpd_m": "xorpd xmm, {m}"}
for _o in list(FPOP) + ["ucomisd", "comisd"]:
    MNEM[_o + "_rr"], MNEM[_o + "_m"] = _o + " xmm, xmm", _o + " xmm, {m}"
MNEM["cvtsi2sd_rr"], MNEM["cvtsi2sd_m"] = "cvtsi2sd xmm, r", "cvtsi2sd xmm, {m}"
MNEM["cvttsd2si_rr"] = "cvttsd2si r, xmm"
MNEM.update({"punpckldq_rr": "punpckldq xmm, xmm", "punpcklqdq_rr": "punpcklqdq xmm, xmm",
             "movmskpd_rr": "movmskpd r32, xmm", "cmpnlesd_rr": "cmpnlesd xmm, xmm"})


def lemma(op, rexk, mode):
    mp, opc, kind, dsz, aligned = OPS[op]
    rex = rexk != "none"
    w64 = rexk == "rexw"
    rr = mode == "rr"
    assert rr == (kind in ("xx", "gx", "xg", "lg", "fa", "cr", "ig", "tg", "un", "mk", "cn"))
    if kind in ("ig", "im", "tg"):
        dsz = 8 if w64 else 4
    name = f"cycle_{op}_{mode}" + ("_rex" if rexk == "rex" else "_rexw" if w64 and not op.startswith("movq_") else "")
    args = ["(htx : TextPC pc)"]
    bytes_ = [f"0x{mp:02x}#8"] if mp else []
    if rex:
        args.append("(x : BitVec 8)")
        args.append(f"(hx : x.extractLsb' 3 5 = {'0b01001' if w64 else '0b01000'}#5)")
        bytes_.append("x")
    bytes_ += ["0x0f#8", f"0x{opc:02x}#8", "b", "b"]
    args.append("(b : BitVec 8)")
    sib = mode[0] == "s"
    rip = mode == "rip"
    if sib:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 = 4#3)")
        args.append("(s : BitVec 8)")
        bytes_.append("s")
        if mode[1] == "n":
            args.append("(hs : s.extractLsb' 3 3 = 4#3)")
            if rex:
                args.append("(hxx : x.extractLsb' 1 1 = 0#1)")
        elif rex:
            args.append("(hs : ¬(s.extractLsb' 3 3 = 4#3 ∧ x.extractLsb' 1 1 = 0#1))")
        else:
            args.append("(hs : s.extractLsb' 3 3 ≠ 4#3)")
        if MOD[mode] == 0:
            args.append("(hs5 : s.extractLsb' 0 3 ≠ 5#3)")
    elif rip:
        args.append("(hb : b.extractLsb' 6 2 = 0#2) (hb5 : b.extractLsb' 0 3 = 5#3)")
    elif rr:
        args.append("(hb : b.extractLsb' 6 2 = 3#2)")
    else:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3)")
        if mode == "m0":
            args.append("(hb5 : b.extractLsb' 0 3 ≠ 5#3)")
    dn = DISP[mode]
    if dn:
        args.append(f"(d : BitVec {8 * dn})")
        bytes_.append("d")
    if kind == "cn":
        bytes_.append("0x06#8")
    bsz = {"d": dn}
    bb = "s" if sib else "b"
    if rex:
        mi = f"(x.extractLsb' 0 1 ++ {bb}.extractLsb' 0 3).toNat"
        ri = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
        xi = "(x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat"
    else:
        mi = f"({bb}.extractLsb' 0 3).toNat"
        ri = "(b.extractLsb' 3 3).toNat"
        xi = "(s.extractLsb' 3 3).toNat"
    idx = sib and mode[1] == "x"
    ln = sum(bsz.get(by, 1) for by in bytes_) - 1  # the ModRM byte is fetched twice
    ea_raw = (f"pc + {ln} + d.signExtend 64" if rip else
              f"(f .GPR)[{mi}]!" + (f" + ((f .GPR)[{xi}]! <<< s.extractLsb' 6 2)" if idx else "")
              + (" + d.signExtend 64" if dn else ""))
    ea_hyp = ea_raw
    if not rex:
        for y in ("b.extractLsb' 0 3", "s.extractLsb' 0 3", "s.extractLsb' 3 3"):
            ea_hyp = ea_hyp.replace(f"({y}).toNat", f"(0#1 ++ {y}).toNat")
    xr = "(f .ZMM)[r]!"
    gpr, zmm, data = "f .GPR", "f .ZMM", []
    if kind == "st":
        data = [f".write ea {dsz} ({xr}.extractLsb' 0 {8 * dsz})"]
    elif kind == "ld":
        args.append(f"(v : BitVec {8 * dsz})")
        zmm = f"(f .ZMM).set! r (setXmm {xr} {'v' if dsz == 16 else f'(v.setWidth 128)'})"
        data = [f".read akData ea {dsz} v"]
    elif kind == "lh":
        args.append("(v : BitVec 64)")
        zmm = f"(f .ZMM).set! r (setXmm {xr} (v ++ {xr}.extractLsb' 0 64))"
        data = [f".read akData ea 8 v"]
    elif kind == "lm":
        args.append("(v : BitVec 128)")
        res = LOGIC[op].format(a=f"({xr}.extractLsb' 0 128)", b="v")
        zmm = f"(f .ZMM).set! r (setXmm {xr} ({res}))"
        data = [f".read akData ea {dsz} v"]
    elif kind == "xx":
        zmm = f"(f .ZMM).set! r (setXmm {xr} ((f .ZMM)[m]!.extractLsb' 0 128))"
    elif kind == "lg":
        res = LOGIC[op].format(a=f"({xr}.extractLsb' 0 128)", b="((f .ZMM)[m]!.extractLsb' 0 128)")
        zmm = f"(f .ZMM).set! r (setXmm {xr} ({res}))"
    elif kind in ("fa", "fm"):
        if kind == "fm":
            args.append("(v : BitVec 64)")
            data = [f".read akData ea 8 v"]
        res = FPOP[op.rsplit("_", 1)[0]][1].format(
            a=f"({xr}.extractLsb' 0 64)", b="v" if kind == "fm" else "((f .ZMM)[m]!.extractLsb' 0 64)")
        zmm = f"(f .ZMM).set! r (setXmm {xr} ({xr}.extractLsb' 64 64 ++ {res}))"
    elif kind in ("ig", "im"):
        w = 8 * dsz
        if kind == "im":
            args.append(f"(v : BitVec {w})")
            data = [f".read akData ea {dsz} v"]
        src = "v" if kind == "im" else "(f .GPR)[m]!" if w == 64 else "((f .GPR)[m]!.extractLsb' 0 32)"
        zmm = f"(f .ZMM).set! r (setXmm {xr} ({xr}.extractLsb' 64 64 ++ Functions.__int{w}_to_f64 {src}))"
    elif kind == "un":
        res = UNPACK[op].format(a=f"({xr}.extractLsb' 0 128)", b="((f .ZMM)[m]!.extractLsb' 0 128)")
        zmm = f"(f .ZMM).set! r (setXmm {xr} ({res}))"
    elif kind == "mk":
        gpr = "(f .GPR).set! r (((f .ZMM)[m]!.extractLsb' 127 1 ++ (f .ZMM)[m]!.extractLsb' 63 1).setWidth 64)"
    elif kind == "cn":
        c = f"Functions.__f64_compare ({xr}.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64)"
        zmm = (f"(f .ZMM).set! r (setXmm {xr} ({xr}.extractLsb' 64 64 ++ "
               f"(Functions.eval_fp_predicate ({c}) 6#4).signExtend 64))")
    elif kind == "tg":
        src = "((f .ZMM)[m]!.extractLsb' 0 64)"
        gpr = (f"(f .GPR).set! r (Functions.__f64_to_int64_trunc {src})" if dsz == 8 else
               f"(f .GPR).set! r ((Functions.__f64_to_int32_trunc {src}).setWidth 64)")
    elif kind in ("cr", "cm"):
        if kind == "cm":
            args.append("(v : BitVec 64)")
            data = [f".read akData ea 8 v"]
    elif kind == "gx":
        src = "(f .GPR)[m]!" if dsz == 8 else "(f .GPR)[m]!.setWidth 32"
        zmm = f"(f .ZMM).set! r (setXmm {xr} (({src}).setWidth 128))"
    elif kind == "xg":
        gpr = f"(f .GPR).set! m ({xr}.extractLsb' 0 64)" if dsz == 8 else f"(f .GPR).set! m (({xr}.extractLsb' 0 32).setWidth 64)"
    if aligned:
        args.append(f"(hal : ({ea_hyp}).extractLsb' 0 4 = 0#4)")
    if not rr:
        args.append(f"(hea : Canonical ({ea_hyp}))")
    evs, orcs, off = [], [], 0
    seen_b = False
    for by in bytes_:
        n = bsz.get(by, 1)
        if by == "b" and seen_b:
            off -= 1
        seen_b = seen_b or by == "b"
        evs.append(f".read (.AK_ifetch ()) {'pc' if off == 0 else f'(pc + {off})'} {n} {by}")
        orcs.append(f"⟨{n}, {by}⟩")
        off += n
    evs += data
    if kind in ("ld", "lh", "lm", "fm", "cm", "im"):
        orcs.append(f"⟨{dsz}, v⟩")
    amode = ("[rip + disp32]" if rip else ("[base + index << scale" if idx else "[base")
             + (" + disp]" if dn else "]"))
    if sib and not idx:
        amode += " (SIB, no index)"
    pf = (f"{mp:02X} " if mp else "") + ("REX.W " if w64 else "REX " if rex else "")
    doc = f"`{pf}0F {opc:02X} /r`: `{MNEM[op].format(m=amode)}`"
    if aligned and kind == "lm":
        doc += "; the address is 16-byte aligned (checked unless MXCSR.MM is set)"
    elif aligned:
        doc += "; the address must be 16-byte aligned"
    nom = rip
    lets = ([] if nom else ["m"]) + ["r"] + (["ix"] if idx else []) + ([] if rr else ["ea"])
    mlet = "" if nom else f"let m := {mi}\n    "
    ilet = f"let ix := {xi}\n    " if idx else ""
    elet = "" if rr else "let ea := " + ea_raw.replace(mi, "m").replace(xi, "ix") + "\n    "
    split = ("have hsc : s.extractLsb' 6 2 = 0#2 ∨ s.extractLsb' 6 2 = 1#2 ∨ s.extractLsb' 6 2 = 2#2 ∨ "
             "s.extractLsb' 6 2 = 3#2 := by bv_decide\n  rcases hsc with hsc | hsc | hsc | hsc <;> (try simp only [hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat] at hea) <;> twalk"
             if idx else "twalk")
    if op == "pxor_rr":
        # the lane loop of `packed_binop` is well-founded recursion: stop there,
        # rewrite it with `packed_binop_xor` and resume
        split = ('set_option twalk.stop "LeanX86.Functions.packed_binop" in twalk\n'
                 "  all_goals simp only [packed_binop_xor]\n  all_goals twalk")
    if kind in ("fa", "fm", "ig", "im", "tg", "un", "mk", "cn"):
        # twalk hangs reducing the final `PreSailME.run` match of these; the
        # walk is complete there, so it stops at it
        split = 'set_option twalk.stop "Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run.match_1" in twalk'
    if kind in ("cr", "cm"):
        # the flags depend on the opaque compare result through a match:
        # rewrite `set_eflags_fp_compare` to straight-line code
        split = ('set_option twalk.stop "LeanX86.Functions.set_eflags_fp_compare" in twalk\n'
                 "  all_goals simp only [set_eflags_fp_compare_eq]\n"
                 '  all_goals set_option twalk.stop "Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run.match_1" in twalk')
    # `66 0F 6E/7E` take the operand size from REX.W as a value
    wfix = ("""
    have hw : (Sail.BitVec.access (Functions.sail_mask 8 x) 3 == 1#1) = true := by
      simp only [sail_mask_self, access_eq_extractLsb']; bv_decide
    all_goals (try rw [hw])
    all_goals (try simp only [ite_true, Int.reduceSub, Int.reduceAdd, Int.reduceToNat])"""
            if kind in ("gx", "xg", "ig", "im", "tg") and w64 else "")
    if kind in ("cr", "cm"):
        c = ("Functions.__f64_compare ((f .ZMM)[r]!.extractLsb' 0 64) "
             + ("v" if kind == "cm" else "((f .ZMM)[m]!.extractLsb' 0 64)"))
        flags = (f"f' .ZF = cmpZF ({c}) ∧ f' .SF = 0#1 ∧ f' .PF = cmpPF ({c}) ∧\n      "
                 f"f' .CF = cmpCF ({c}) ∧ f' .OF = 0#1")
        ftriv = "?_, ?_, ?_, ?_, ?_"
    else:
        flags = "f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF"
        ftriv = "trivial, trivial, trivial, trivial, trivial"
    close = ("with_reducible rfl | cmp_close" if kind in ("cr", "cm") else
             "with_reducible rfl | fp_close | cmp_close" if kind in ("ig", "im", "tg") else
             "with_reducible rfl | sse_close2" if kind in ("un", "mk", "cn") else
             "fp_close" if kind in ("fa", "fm") else "with_reducible rfl | xmm_close")
    w32 = "    all_goals (try simp only [ext32_setWidth])\n" if kind in ("ig", "im", "tg") else ""
    if kind == "lh":
        # `movhps` leaves `idx_xreg` unfolded to `rex_r ++ reg`.
        w32 += "    all_goals (try simp only [show (Functions.default_prefixes ()).rex_r = 0#1 from rfl, sail_mask_self])\n"
    return f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- {doc} ({mode}). -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    {' '.join(args)} :
    {mlet}let r := {ri}
    {ilet}{elet}TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {ln} ∧
      f' .GPR = {gpr} ∧ f' .ZMM = {zmm} ∧
      {flags} ∧
      evs = [{', '.join(evs)}]) orc
      [{', '.join(orcs)}] f cycle := by
  intro {" ".join(lets)}
  unfold TextPC at htx
  {'unfold Canonical at hea' if not rr else ''}
  cases h
  {split}
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, {ftriv}, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt, BitVec.subInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, {", ".join(lets + SCALE if idx else lets)}])
    all_goals (try simp only [BitVec.subInt, idx_xreg0, idx_xreg]){wfix}
{w32}    all_goals first | {close} | sse_mem_close
"""


def main():
    doc = sys.argv[1]
    base = ("BridgeSseFpBase" if any(x.startswith(("ucomisd", "comisd", "cvt", "punpck", "movmsk", "cmpnle")) for x in sys.argv[2:])
            else "BridgeSseBase")
    print(f"""import SafeJIT.X86.{base}

/-! {doc}

Generated by `proofs/tools/x86/gensse.py`; do not edit by hand. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false
""")
    for spec in sys.argv[2:]:
        print("\n".join(l for l in lemma(*spec.split(":")).split("\n") if l == "" or l.strip()))
    print("end SafeJIT.X86")


if __name__ == "__main__":
    main()
