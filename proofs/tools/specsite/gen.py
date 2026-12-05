#!/usr/bin/env python3
"""Generate a static, hyperlinked website of the SafeJIT verification.

    python3 proofs/tools/specsite/gen.py [-o build/site]

Run from anywhere after `make` (it reads `safejit-riscv64` and `safejit-x86_64` at the
repository root, which must be the binaries the proofs are about). The site links

* every line of C source to the RISC-V and x86-64 instructions compiled from it (DWARF line
  tables), and every C function to its assembly, the specifications about it and, for the JIT
  backends, its transcription in the functional model (`Jit/Model.lean`);
* every function's disassembly back to the C source, interleaved with the separation-logic
  specifications that the proofs state about its entry point and its inner blocks (found from
  the `&sym+off` addresses of their `WP`s), each with links to its statement and its proof;
* every Lean file, with `&sym+off` addresses linked to the disassembly and identifiers linked
  to their declarations (proofs elided, with links to them on GitHub), and the functional JIT models linked to the C functions they
  transcribe and to the specifications that mention them.
"""

import argparse
import bisect
import html
import json
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict

from elftools.elf.elffile import ELFFile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
PROOFS = os.path.join(ROOT, 'proofs')
ASSETS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'assets')

ARCHS = {
    'rv': dict(
        title='RISC-V', elf='safejit-riscv64', objdump='riscv64-linux-gnu-objdump',
        lean='SafeJIT/RV', model='SafeJIT/RV/Jit/Model.lean', jit_c='src/jit.c',
        theorem=('SafeJIT/RV/Sep/Safe.lean', 'memory_safe')),
    'x86': dict(
        title='x86-64', elf='safejit-x86_64', objdump='objdump',
        lean='SafeJIT/X86', model='SafeJIT/X86/Jit/Model.lean', jit_c='src/x86_64/jit.c',
        theorem=('SafeJIT/X86/Sep/SafeFinal.lean', 'memory_safe_final')),
}
# Generated data files: listed, but shown as plain text without declarations.
# Generated data files (the binaries' images), linked to GitHub instead of rendered.
LEAN_RAW = {'SafeJIT/RV/Image.lean', 'SafeJIT/RV/ElfFile.lean', 'SafeJIT/X86/Image.lean'}
LEAN_BIG = 600_000  # bytes; larger files are treated likewise
GITHUB = 'https://github.com/microsoft/SafeJIT'
# Proofs (of these declarations, longer than ELIDE_MIN lines) are not shown, but linked to GitHub.
PROOF_KINDS = ('theorem', 'lemma', 'spec_holds')
ELIDE_MIN = 2
NOPROOF = ('<span class="noproof" title="no spec_holds proves this spec_theorem'
           '">no proof</span>')
# C functions of the JIT backends whose model is named differently (other names are matched by
# camel case, or by a model doc comment that starts with the C name or cites it as "(`name`)").
MODEL_ALIASES = {'jit_compile': 'compile', 'apply_fixups': 'genFixups', 'compile_pass': 'compileM'}


def esc(s):
    return html.escape(s, quote=True)


def rel(frm, to):
    """Relative URL from page `frm` to `to` (both site-relative; `to` may carry `#frag`)."""
    path, _, frag = to.partition('#')
    if '://' in path:
        return to
    r = os.path.relpath(path, os.path.dirname(frm) or '.')
    return r + ('#' + frag if frag else '')


def github_ref():
    """The commit to link GitHub to: HEAD if it was pushed, else its merge base with origin."""
    if os.environ.get('GITHUB_SHA'):  # in GitHub Actions
        return os.environ['GITHUB_SHA']
    def git(*a):
        r = subprocess.run(['git', '-C', ROOT, *a], capture_output=True, text=True)
        return r.stdout.strip() if r.returncode == 0 else ''
    head = git('rev-parse', 'HEAD')
    if head and git('branch', '-r', '--contains', head):
        return head
    return git('merge-base', head, 'origin/HEAD') or 'HEAD'


def snake_to_camel(s):
    parts = s.split('_')
    return parts[0] + ''.join(p[:1].upper() + p[1:] for p in parts[1:])


# --------------------------------------------------------------------------------------------
# Symbols (from the proofs' generated `Symbols.lean`, checked against the ELF)

SYM_RE = re.compile(r'^\s*\("((?:[^"\\]|\\.)*)", (0x[0-9a-f]+), (?:some (0x[0-9a-f]+)|none)\),?$')


class Symbols:
    def __init__(self, arch, cfg):
        self.arch = arch
        self.by_name = {}
        path = os.path.join(PROOFS, cfg['lean'], 'Symbols.lean')
        in_syms = False
        for line in open(path, encoding='utf-8'):
            if line.startswith('def symbols'):
                in_syms = True
                continue
            if in_syms and line.startswith(']'):
                break
            m = in_syms and SYM_RE.match(line)
            if m:
                self.by_name[m.group(1)] = int(m.group(2), 16)
        elf = ELFFile(open(os.path.join(ROOT, cfg['elf']), 'rb'))
        text = elf.get_section_by_name('.text')
        self.text_lo = text['sh_addr']
        self.text_hi = text['sh_addr'] + text['sh_size']
        funcs = {}
        for sym in elf.get_section_by_name('.symtab').iter_symbols():
            if sym['st_info']['type'] == 'STT_FUNC' and sym['st_size'] > 0:
                funcs[sym.name] = (sym['st_value'], sym['st_size'])
        # The proofs are about this binary only if the addresses agree.
        bad = [n for n, (a, _) in funcs.items() if n in self.by_name and self.by_name[n] != a]
        if bad:
            sys.exit(f'{cfg["elf"]} does not match {path} (e.g. `{bad[0]}`); '
                     'rebuild it with `make`')
        self.funcs = sorted((a, s, n) for n, (a, s) in funcs.items())
        self.starts = [a for a, _, _ in self.funcs]
        for a, _, n in self.funcs:
            self.by_name.setdefault(n, a)

    def func_at(self, addr):
        """(function, offset) of a code address (a function's end counts as inside it)."""
        i = bisect.bisect_right(self.starts, addr) - 1
        if i >= 0:
            a, s, n = self.funcs[i]
            if a <= addr <= a + s:
                return n, addr - a
        return None

    def resolve(self, name, off):
        a = self.by_name.get(name)
        return None if a is None else a + off


# --------------------------------------------------------------------------------------------
# DWARF: the C declaration of each function symbol

def dwarf_decls(cfg):
    elf = ELFFile(open(os.path.join(ROOT, cfg['elf']), 'rb'))
    dw = elf.get_dwarf_info()

    def decl_file(die):
        cu = die.cu
        lp = dw.line_program_for_CU(cu)
        files, dirs = lp['file_entry'], lp['include_directory']
        v5 = cu['version'] >= 5
        idx = die.attributes['DW_AT_decl_file'].value
        i = idx if v5 else idx - 1
        if not 0 <= i < len(files):
            return None
        fe = files[i]
        di = fe.dir_index if v5 else fe.dir_index - 1
        d = dirs[di].decode() if 0 <= di < len(dirs) else ''
        return os.path.normpath(os.path.join(d, fe.name.decode()))

    out = {}  # low_pc -> (name, file, line)
    for cu in dw.iter_CUs():
        for die in cu.iter_DIEs():
            if die.tag != 'DW_TAG_subprogram' or 'DW_AT_low_pc' not in die.attributes:
                continue
            d = die
            for _ in range(4):  # clones point at their origin
                if 'DW_AT_name' in d.attributes:
                    break
                ref = next((r for r in ('DW_AT_abstract_origin', 'DW_AT_specification')
                            if r in d.attributes), None)
                if ref is None:
                    break
                d = d.get_DIE_from_attribute(ref)
            if 'DW_AT_name' in d.attributes and 'DW_AT_decl_line' in d.attributes:
                out[die.attributes['DW_AT_low_pc'].value] = (
                    d.attributes['DW_AT_name'].value.decode(), decl_file(d),
                    d.attributes['DW_AT_decl_line'].value)
    return out


# --------------------------------------------------------------------------------------------
# Disassembly with line info

class Insn:
    __slots__ = ('addr', 'raw', 'text', 'src', 'inl')

    def __init__(self, addr, raw, text, src, inl):
        self.addr, self.raw, self.text, self.src, self.inl = addr, raw, text, src, inl


def disassemble(arch, cfg):
    """function -> [Insn], each with the (file, line) and inlined function it comes from."""
    cmd = [cfg['objdump'], '-d', '-l', '-j', '.text']
    if arch == 'x86':
        cmd.append('--insn-width=15')
    cmd.append(os.path.join(ROOT, cfg['elf']))
    out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
    funcs = {}
    cur = src = inl = None
    fre = re.compile(r'^[0-9a-f]+ <(.+)>:$')
    ire = re.compile(r'^\s+([0-9a-f]+):\t([0-9a-f ]+?)\s*(?:\t(.*))?$')
    lre = re.compile(r'^(\S+):(\d+)(?: \(discriminator \d+\))?$')
    for line in out.splitlines():
        m = fre.match(line)
        if m:
            cur = funcs.setdefault(m.group(1), [])
            src = inl = None
            continue
        if cur is None:
            continue
        m = ire.match(line)
        if m:
            if m.group(3) is None:  # continuation of a long instruction's bytes
                if cur:
                    cur[-1].raw += ' ' + m.group(2)
            else:
                cur.append(Insn(int(m.group(1), 16), m.group(2),
                                re.sub(r'\s+', ' ', m.group(3)).strip(), src, inl))
            continue
        if line.endswith('():') and ' ' not in line:
            inl = line[:-3]
            continue
        m = lre.match(line)
        if m:
            src = (os.path.normpath(m.group(1)), int(m.group(2)))
    return funcs


# --------------------------------------------------------------------------------------------
# Lean: tokenizer, declarations, code specifications

LEAN_KW = set('''
def theorem lemma abbrev structure inductive class instance where extends deriving
fun λ let have show from by at with match if then else do return for in unless
namespace section end open variable universe import export private protected
noncomputable partial unsafe mutual set_option attribute macro syntax macro_rules elab
notation infix infixl infixr prefix postfix calc termination_by decreasing_by omit
include opaque axiom example spec_theorem spec_holds spec_link sorry
'''.split())

ID_START = r'[A-Za-z_\u00c0-\u024f\u0370-\u03bb\u03bd-\u03ff\u1d00-\u1dbf\u2100-\u214f\U0001d400-\U0001d7ff]'
ID_REST = (r"[A-Za-z_0-9'!?\u00c0-\u024f\u0370-\u03ff\u1d00-\u1dbf\u2080-\u209c\u2100-\u214f"
           r"\U0001d400-\U0001d7ff]")
IDENT = rf'(?:{ID_START}{ID_REST}*|«[^»\n]*»)'
QIDENT = rf'{IDENT}(?:\.{IDENT})*'
ADDR_RE = rf'&(?:{IDENT}|"(?:[^"\\\n]|\\.)*")(?:\+0x[0-9a-fA-F]+)?(?:\#\d+)?'
LEAN_TOK = re.compile(rf'''
 (?P<bc>/-) |
 (?P<lc>--[^\n]*) |
 (?P<addr>(?<!&){ADDR_RE}) |
 (?P<str>"(?:[^"\\]|\\.)*") |
 (?P<num>(?:0x[0-9a-fA-F_]+|0b[01_]+|\d[\d_]*(?:\.\d+)?)(?:\#\d+)?) |
 (?P<id>{QIDENT}) |
 (?P<ws>\s+) |
 (?P<other>.)
''', re.X | re.S)


def lean_tokens(s):
    """(kind, text) tokens covering `s`; block comments nest."""
    i, n = 0, len(s)
    while i < n:
        m = LEAN_TOK.match(s, i)
        k = m.lastgroup
        if k == 'bc':
            depth, j = 1, i + 2
            while j < n and depth:
                if s.startswith('/-', j):
                    depth += 1
                    j += 2
                elif s.startswith('-/', j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            t = s[i:j]
            yield ('doc' if t.startswith(('/--', '/-!')) else 'cm'), t
            i = j
            continue
        yield k, m.group(k)
        i = m.end()


ADDR_PARSE = re.compile(r'&(«[^»]*»|[^+#"]+)(?:\+(0x[0-9a-fA-F]+))?(?:#\d+)?$')


def parse_addr(tok, syms):
    m = ADDR_PARSE.match(tok)
    if not m:
        return None
    return syms.resolve(m.group(1).strip('«»'), int(m.group(2), 16) if m.group(2) else 0)


DECL_KW = ('def', 'theorem', 'lemma', 'abbrev', 'structure', 'inductive', 'class', 'instance',
           'opaque', 'axiom', 'spec_theorem', 'spec_holds')
DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*'
    r'(' + '|'.join(DECL_KW) + r')\b\s*(' + QIDENT + r')?')
# Top-level commands that end the previous declaration.
STOP_RE = re.compile(r'^(?:end\b|namespace\b|(?:noncomputable\s+)?section\b|variable\b|universe\b|'
                     r'open\b(?!.*\bin\s*$)|set_option\b(?!.*\bin\s*$)|attribute\b|#\w|omit\b(?!.*\bin\s*$)|'
                     r'include\b|macro\b|syntax\b|elab\b|macro_rules\b|notation\b|spec_link\b|'
                     r'example\b|mutual\b|initialization\b|deriving\b|instance\b|@\[)')


class Decl:
    __slots__ = ('kind', 'name', 'full', 'file', 'line', 'end', 'doc', 'stmt', 'arch',
                 'addr', 'func', 'off', 'proof')

    def __init__(self, **kw):
        self.addr = self.func = self.off = self.proof = None
        for k, v in kw.items():
            setattr(self, k, v)


def stmt_of(text):
    """The signature of a declaration: the part before its top-level `:=`, `|` or `where`."""
    depth = pos = 0
    for k, t in lean_tokens(text):
        if k == 'other':
            if t in '([{⟨⦃':
                depth += 1
            elif t in ')]}⟩⦄':
                depth -= 1
            elif depth <= 0 and t == ':' and text.startswith(':=', pos):
                return text[:pos]
            elif depth <= 0 and t == '|' and text[:pos].rstrip(' ').endswith('\n'):
                return text[:pos]
        elif k == 'id' and t == 'where' and depth <= 0:
            return text[:pos]
        pos += len(t)
    return text


def parse_lean(relpath, text):
    lines = text.split('\n')
    decls, ns, bounds = [], [], []  # bounds: (first line, Decl or None)
    doc_start = None
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('/-'):
            j, depth = i, 0
            while True:  # to the end of the (nested) comment
                depth += lines[j].count('/-') - lines[j].count('-/')
                if depth <= 0 or j + 1 >= len(lines):
                    break
                j += 1
            if ln.startswith('/--'):
                doc_start = i
            else:
                bounds.append((i, None))
                doc_start = None
            i = j + 1
            continue
        m = re.match(r'^namespace\s+(\S+)', ln)
        if m:
            ns.append(m.group(1))
        elif re.match(r'^(?:noncomputable\s+)?section\b', ln):
            ns.append(None)
        elif re.match(r'^end\b', ln) and ns:
            ns.pop()
        m = DECL_RE.match(ln)
        if m and (m.group(2) or m.group(1) == 'instance'):
            name = m.group(2) or ''
            prefix = '.'.join(n for n in ns if n)
            full = name[7:] if name.startswith('_root_.') else (f'{prefix}.{name}' if prefix else name)
            st = doc_start if doc_start is not None else i
            while st > 0 and (re.match(r'^@\[[^\]]*\]\s*$', lines[st - 1]) or
                              re.match(r'^(set_option|open|omit)\b.*\bin\s*$', lines[st - 1])):
                st -= 1
            d = Decl(kind=m.group(1), name=name, full=full, file=relpath, line=i + 1,
                     doc=None, stmt='')
            if doc_start is not None:
                doc = '\n'.join(lines[doc_start:i])
                d.doc = re.sub(r'^/--\s*', '', doc[:doc.rfind('-/')]).strip()
            decls.append(d)
            bounds.append((st, d))
        elif STOP_RE.match(ln):
            bounds.append((i, None))
        if ln.strip() and not ln.startswith(('@[', 'set_option', 'open', 'omit')):
            doc_start = None
        i += 1
    bounds.sort(key=lambda b: b[0])
    for j, (_, d) in enumerate(bounds):
        if d is None:
            continue
        e = next((b[0] for b in bounds[j + 1:] if b[0] >= d.line), len(lines))
        while e > d.line and not lines[e - 1].strip():
            e -= 1
        d.end = e  # the last line (1-based)
        body = '\n'.join(lines[d.line - 1:e])
        m = DECL_RE.match(body)
        d.stmt = stmt_of(body[m.end():]).rstrip() if m else ''
    return decls


WP_RV = re.compile(r'AExpr\.run\s*⟨\s*(' + ADDR_RE + r'|0x[0-9a-f]+#64)\s*,')
WP_X86 = re.compile(r'WP\s*\(\s*AExpr\.run\s+(' + IDENT + r')\s*\)')


def spec_addr(d, syms):
    """The code address of the `WP` that the statement of `d` concludes with, if any."""
    st = d.stmt
    if 'WP' not in st:
        return None
    c = None
    if syms.arch == 'rv':
        ms = list(WP_RV.finditer(st))
        c = ms[-1].group(1) if ms else None
    else:
        ms = list(WP_X86.finditer(st))
        if ms:
            v = re.escape(ms[-1].group(1))
            m = re.search(r'(?<![\w.])' + v + r'\s*\.RIP\s*=\s*(' + ADDR_RE + r'|0x[0-9a-f]+#64)', st)
            c = m.group(1) if m else None
    if c is None:
        return None
    a = int(c.split('#')[0], 16) if c.startswith('0x') else parse_addr(c, syms)
    return a if a is not None and syms.text_lo <= a < syms.text_hi else None


# --------------------------------------------------------------------------------------------
# C source

C_FUNC_RE = re.compile(r'^(?!typedef\b|enum\b|union\b|#|extern\b)'
                       r'[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(')
C_ATTR_RE = re.compile(r'__attribute__\s*\(\(.*?\)\)\s*')


def c_functions(text):
    """(name, line) of the function definitions in C source `text`."""
    lines = text.split('\n')
    out = []
    for i, ln in enumerate(lines):
        m = C_FUNC_RE.match(C_ATTR_RE.sub('', ln))
        if not m or m.group(1) in ('if', 'while', 'for', 'switch', 'return', 'sizeof'):
            continue
        rest = '\n'.join(lines[i:i + 8])  # the body must come before any ';'
        b, s = rest.find('{'), rest.find(';')
        if b >= 0 and (s < 0 or b < s) and '=' not in rest[:b]:
            out.append((m.group(1), i + 1))
    return out


# --------------------------------------------------------------------------------------------
# HTML

def page(path, title, body, crumbs=()):
    root = rel(path, 'index.html')[:-len('index.html')]
    nav = ' / '.join([f'<a href="{root}index.html">SafeJIT</a>'] +
                     [f'<a href="{rel(path, u)}">{esc(t)}</a>' if u else esc(t) for t, u in crumbs])
    return f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} — SafeJIT</title>
<link rel="stylesheet" href="{root}style.css">
</head><body data-root="{root}">
<header><nav>{nav}</nav><span class="tools"><a href="{root}functions.html">functions</a>
<a href="{root}specs.html">specifications</a> <a href="{root}files.html">files</a>
<span class="search"><input id="q" type="search" placeholder="search functions, specs…"
autocomplete="off"><ul id="qr"></ul></span></span></header>
<main>{body}</main>
<script src="{root}search.js" defer></script><script src="{root}site.js" defer></script>
</body></html>
'''


def md_inline(s):
    """Doc comments: escape, then render `code` and **bold**."""
    s = esc(s)
    s = re.sub(r'`([^`]+)`', r'<code>\1</code>', s)
    return re.sub(r'\*\*([^*]+)\*\*', r'<b>\1</b>', s)


def md_block(s):
    out = []
    for p in re.split(r'\n\s*\n', s.strip()):
        if p.lstrip().startswith('```'):
            code = re.sub(r'^\s*```\w*\n?|```\s*$', '', p)
            out.append(f'<pre>{esc(code)}</pre>')
        else:
            out.append(f'<p>{md_inline(p)}</p>')
    return ''.join(out)


# Syntax classes (one letter, as they are on every token): <i class=k>…</i>.
SYN = {'kw': 'k', 'cm': 'c', 'doc': 'o', 'str': 's', 'num': 'n', 'pp': 'p', 'fn': 'f'}


def split_lines(h):
    """Split highlighted HTML into lines, closing and reopening the open tags at each newline."""
    lines, cur, stack = [], [], []
    for part in re.split(r'(<(?:span|a|i)\b[^>]*>|</(?:span|a|i)>|\n)', h):
        if part == '\n':
            lines.append(''.join(cur) + ''.join('</%s>' % re.match(r'<(\w+)', s).group(1)
                                                for s in reversed(stack)))
            cur = list(stack)
        elif part.startswith(('<span', '<a ', '<i ')):
            stack.append(part)
            cur.append(part)
        elif part in ('</span>', '</a>', '</i>'):
            stack.pop()
            cur.append(part)
        else:
            cur.append(part)
    lines.append(''.join(cur))
    return lines


TARGET_RE = re.compile(r'\b([0-9a-f]+) <([^>+]+)(\+0x[0-9a-f]+)?>')


class Site:
    def __init__(self, out):
        self.out = out
        self.syms = {a: Symbols(a, c) for a, c in ARCHS.items()}
        self.decls = []
        self.lean_files = {}
        self.gh_ref = github_ref()
        self.by_short = defaultdict(list)
        self.by_full = defaultdict(list)
        self.specs = defaultdict(list)  # (arch, function) -> [Decl] located in it

    # ---- URLs
    def arch_of(self, relpath):
        return next((a for a, c in ARCHS.items() if relpath.startswith(c['lean'] + '/')), None)

    def lean_url(self, relpath, frag=None):
        if self.lean_raw(relpath):
            return f'{GITHUB}/blob/{self.gh_ref}/proofs/{relpath}' + (f'#{frag}' if frag else '')
        return f'lean/{relpath}.html' + (f'#{frag}' if frag else '')

    def lean_raw(self, relpath):
        return relpath in LEAN_RAW or len(self.lean_files.get(relpath, '')) > LEAN_BIG

    def decl_url(self, d):
        return self.lean_url(d.file, f'L{d.line}')

    @staticmethod
    def asm_url(arch, func, addr=None):
        return f'asm/{arch}/{func}.html' + (f'#a{addr:x}' if addr is not None else '')

    @staticmethod
    def c_url(path, line=None):
        return f'c/{path}.html' + (f'#L{line}' if line else '')

    def write(self, path, content):
        full = os.path.join(self.out, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, 'w', encoding='utf-8') as f:
            f.write(content)

    # ---- loading and cross-referencing
    def load(self):
        print('disassembling…', file=sys.stderr)
        self.asm = {a: disassemble(a, c) for a, c in ARCHS.items()}
        self.dwarf = {a: dwarf_decls(c) for a, c in ARCHS.items()}
        print('reading Lean…', file=sys.stderr)
        for dp, _, fs in os.walk(os.path.join(PROOFS, 'SafeJIT')):
            for f in fs:
                if f.endswith('.lean'):
                    p = os.path.relpath(os.path.join(dp, f), PROOFS)
                    with open(os.path.join(dp, f), encoding='utf-8') as fh:
                        self.lean_files[p] = fh.read()
        for p, t in sorted(self.lean_files.items()):
            if self.lean_raw(p):
                continue
            for d in parse_lean(p, t):
                d.arch = self.arch_of(p)
                self.decls.append(d)
                self.by_short[d.full.rsplit('.', 1)[-1]].append(d)
                self.by_full[d.full].append(d)
        holds = {(d.arch, d.name): d for d in self.decls if d.kind == 'spec_holds'}
        for d in self.decls:
            if d.kind == 'spec_theorem':
                d.proof = holds.get((d.arch, d.name))
            elif d.kind in ('theorem', 'lemma'):
                d.proof = d
        self.spec_of_holds = {id(d.proof): d for d in self.decls
                              if d.kind == 'spec_theorem' and d.proof}
        insn_addrs = {a: {i.addr for insns in fs.values() for i in insns}
                      for a, fs in self.asm.items()}
        for d in self.decls:
            if d.arch and d.kind in ('spec_theorem', 'theorem', 'lemma'):
                a = spec_addr(d, self.syms[d.arch])
                fo = self.syms[d.arch].func_at(a) if a is not None else None
                if fo and a in insn_addrs[d.arch]:  # (stale addresses are not located)
                    d.addr, (d.func, d.off) = a, fo
                    self.specs[(d.arch, d.func)].append(d)
        for v in self.specs.values():
            v.sort(key=lambda d: (d.off, d.kind != 'spec_theorem', d.file, d.line))

        self.c_files = {}
        for dp, _, fs in os.walk(os.path.join(ROOT, 'src')):
            for f in fs:
                if f.endswith(('.c', '.h', '.S')):
                    p = os.path.relpath(os.path.join(dp, f), ROOT)
                    with open(os.path.join(dp, f), encoding='utf-8') as fh:
                        self.c_files[p] = fh.read()
        self.c_lines = {a: defaultdict(list) for a in ARCHS}  # (file, line) -> [(func, addr)]
        for a, funcs in self.asm.items():
            for fn, insns in funcs.items():
                for ins in insns:
                    if ins.src and ins.src[0] in self.c_files:
                        self.c_lines[a][ins.src].append((fn, ins.addr))
        self.c_defs = {}  # (file, name) -> line
        for p, t in self.c_files.items():
            if p.endswith(('.c', '.h')):
                for name, line in c_functions(t):
                    self.c_defs.setdefault((p, name), line)
        names = defaultdict(list)
        for (p, n), l in self.c_defs.items():
            names[n].append((p, l))

        # function symbol <-> C definition
        self.c_def_syms = defaultdict(lambda: defaultdict(list))  # (file, line) -> arch -> [sym]
        self.sym_c = {a: {} for a in ARCHS}
        for a in ARCHS:
            for addr, _, sym in self.syms[a].funcs:
                if sym not in self.asm[a]:
                    continue
                loc = None
                dd = self.dwarf[a].get(addr)
                if dd and (dd[1], dd[0]) in self.c_defs:
                    loc = (dd[1], self.c_defs[(dd[1], dd[0])])
                else:  # no DWARF, or it names a declaration (e.g. a prototype in a header)
                    if dd and dd[1] in self.c_files:
                        loc = (dd[1], dd[2])
                    other = 'src/jit.c' if a == 'x86' else 'src/x86_64/'
                    cands = [c for c in names.get(sym.split('.')[0], ()) if not c[0].startswith(other)]
                    if cands:  # prefer the file its instructions come from
                        files = defaultdict(int)
                        for ins in self.asm[a][sym]:
                            if ins.src:
                                files[ins.src[0]] += 1
                        loc = max(cands, key=lambda c: files.get(c[0], 0))
                if loc:
                    self.sym_c[a][sym] = loc
                    self.c_def_syms[loc][a].append(sym)

        # the functional JIT models <-> the C JIT backends
        self.model = {a: {} for a in ARCHS}  # C name -> model Decl
        self.model_c = {}                    # id(model Decl) -> (file, line)
        model_by_full = {}
        for a, c in ARCHS.items():
            mdecls = [d for d in self.decls if d.file == c['model'] and d.kind in ('def', 'abbrev')]
            for d in mdecls:
                model_by_full[(a, d.full)] = d
            short = {d.name.rsplit('.', 1)[-1]: d for d in mdecls}
            low = {k.lower(): d for k, d in short.items()}
            for (p, n), l in self.c_defs.items():
                if p != c['jit_c']:
                    continue
                d = (short.get(n) or short.get(snake_to_camel(n)) or
                     low.get(n.replace('_', '').lower()))
                if d is None:  # the model function whose doc names the C function
                    pat = re.compile(r'`' + re.escape(n) + r'(?:`|\()')
                    alias = MODEL_ALIASES.get(n)
                    d = (short.get(alias) or
                         next((md for md in mdecls if md.doc and pat.match(md.doc)), None) or
                         next((md for md in mdecls if md.doc and
                               re.search(r'\(`' + re.escape(n) + r'`[),]', md.doc)), None))
                if d is not None:
                    self.model[a][n] = d
                    self.model_c.setdefault(id(d), (p, l))
        # the specifications that mention each model function
        self.model_specs = defaultdict(list)
        for d in self.decls:
            if not d.arch or d.kind not in ('spec_theorem', 'theorem') or 'WP' not in d.stmt:
                continue
            seen = set()
            for k, t in lean_tokens(d.stmt):
                if k == 'id' and 'Jit.' in t:
                    md = model_by_full.get((d.arch, 'SafeJIT.' + t[t.index('Jit.'):]))
                    if md and id(md) not in seen:
                        seen.add(id(md))
                        self.model_specs[id(md)].append(d)
        for v in self.model_specs.values():
            v.sort(key=lambda d: (d.kind != 'spec_theorem', d.name))

    # ---- Lean
    def link_ident(self, tok, arch):
        cands = self.by_full.get(tok)
        if not cands:
            if '.' not in tok and len(tok) < 3:
                return None
            cands = [d for d in self.by_short.get(tok.rsplit('.', 1)[-1], ())
                     if d.full == tok or d.full.endswith('.' + tok)]
        if len(cands) > 1:
            cands = ([d for d in cands if d.arch == arch] or
                     [d for d in cands if d.arch is None] or cands)
        if len(cands) > 1:
            cands = [d for d in cands if d.kind != 'spec_holds'] or cands
        return cands[0] if len(cands) == 1 else None

    def lean_html(self, text, arch, page_path, defs=frozenset()):
        syms = self.syms.get(arch)
        out = []
        for k, t in lean_tokens(text):
            if k == 'ws':
                out.append(t)
            elif k == 'id':
                if t in LEAN_KW:
                    out.append(f'<i class=k>{t}</i>')
                    continue
                d = self.link_ident(t, arch)
                if d is not None and id(d) not in defs:
                    cls = ' class="spec"' if d.kind == 'spec_theorem' else ''
                    out.append(f'<a{cls} href="{rel(page_path, self.decl_url(d))}" '
                               f'title="{esc(d.full)}">{esc(t)}</a>')
                else:
                    out.append(esc(t))
            elif k == 'addr':
                a = parse_addr(t, syms) if syms else None
                fo = syms.func_at(a) if a is not None else None
                if fo and fo[0] in self.asm[arch]:
                    out.append(f'<a class="addr" href="{rel(page_path, self.asm_url(arch, fo[0], a))}" '
                               f'title="0x{a:x}">{esc(t)}</a>')
                else:
                    title = f' title="0x{a:x}"' if a is not None else ''
                    out.append(f'<span class="addr"{title}>{esc(t)}</span>')
            elif k in ('lc', 'cm'):
                out.append(f'<i class=c>{esc(t)}</i>')
            elif k in ('doc', 'str', 'num'):
                out.append(f'<i class={SYN[k]}>{esc(t)}</i>')
            else:
                out.append(esc(t))
        return ''.join(out)

    def render_lean_file(self, p, text, decls):
        path = self.lean_url(p)
        arch = self.arch_of(p)
        crumbs = [('Lean', 'files.html#lean'), (p, None)]
        lines = split_lines(self.lean_html(text, arch, path, frozenset(id(d) for d in decls)))
        # Proofs are elided, with a link to them on GitHub: line -> its last line (0-based)
        elide = {}
        for d in decls:
            if d.kind in PROOF_KINDS:
                a = d.line + d.stmt.count('\n')  # the first line after the statement's
                if d.end - a >= ELIDE_MIN:
                    elide[a] = d.end - 1
        ann = defaultdict(list)
        anchors = defaultdict(list)
        for d in decls:
            anchors[d.line - 1].append(d.name)
            links = []
            if d.addr is not None:
                links.append(f'<a href="{rel(path, self.asm_url(d.arch, d.func, d.addr))}">'
                             f'{ARCHS[d.arch]["title"]} code: {esc(d.func)}'
                             f'{"+0x%x" % d.off if d.off else ""}</a>')
                loc = self.sym_c[d.arch].get(d.func)
                if loc:
                    links.append(f'<a href="{rel(path, self.c_url(*loc))}">C: {esc(loc[0])}:{loc[1]}</a>')
            if d.kind == 'spec_theorem':
                links.append(f'<a href="{rel(path, self.decl_url(d.proof))}">proof</a>'
                             if d.proof else NOPROOF)
            if d.kind == 'spec_holds' and id(d) in self.spec_of_holds:
                links.append(f'<a href="{rel(path, self.decl_url(self.spec_of_holds[id(d)]))}">'
                             'statement</a>')
            if id(d) in self.model_c:
                cp, cl = self.model_c[id(d)]
                links.append(f'transcribes <a href="{rel(path, self.c_url(cp, cl))}">'
                             f'{esc(cp)}:{cl}</a>')
            ss = self.model_specs.get(id(d))
            if ss:
                more = f' (+{len(ss) - 10} more)' if len(ss) > 10 else ''
                links.append('used in: ' + ', '.join(
                    f'<a class="spec" href="{rel(path, self.decl_url(s))}">{esc(s.name)}</a>'
                    for s in ss[:10]) + more)
            if links:
                ann[d.line - 1].append(' · '.join(links))
        # One <div id=Ln> per line (numbered by a CSS counter; site.js makes the numbers links),
        # as this is most of the site.
        rows = []
        gh = f'{GITHUB}/blob/{self.gh_ref}/proofs/{p}'
        i = 0
        while i < len(lines):
            if i in elide:
                e = elide[i]
                n = e - i + 1
                rows.append(f'<div class=el style="counter-increment:ln {n}">'
                            f'<a href="{gh}#L{i + 1}-L{e + 1}">⋯ proof ({n} lines)</a></div>')
                i = e + 1
                continue
            ln = lines[i]
            for a in ann.get(i, ()):
                rows.append(f'<div class=ann>{a}</div>')
            ids = ''.join(f'<a id="{esc(n)}"></a>' for n in anchors.get(i, ()))
            rows.append(f'<div id=L{i + 1}>{ids}{ln}</div>')
            i += 1
        body = f'<h1>{esc(p)}</h1><div class=lines>' + '\n'.join(rows) + '</div>'
        self.write(path, page(path, p, body, crumbs))

    # ---- C
    def render_c_file(self, p, text):
        from pygments import lex
        from pygments.lexers import CLexer, GasLexer
        from pygments.token import Comment, Keyword, Name, Number, String
        path = self.c_url(p)
        parts = []
        for tt, v in lex(text, GasLexer() if p.endswith('.S') else CLexer()):
            cls = ('pp' if tt in Comment.Preproc or tt in Comment.PreprocFile else
                   'cm' if tt in Comment else 'kw' if tt in Keyword else
                   'str' if tt in String else 'num' if tt in Number else
                   'fn' if tt in Name.Function else None)
            parts.append(f'<i class={SYN[cls]}>{esc(v)}</i>' if cls else esc(v))
        lines = split_lines(''.join(parts))
        if lines and lines[-1] == '':
            lines.pop()
        defs = {l: n for (fp, n), l in self.c_defs.items() if fp == p}
        def_lines = sorted(defs)
        data, rows = {}, []
        for i, ln in enumerate(lines, 1):
            if i in defs:
                rows.append(f'<tr class="ann fn"><td colspan="2"></td><td>'
                            f'{self.c_banner(path, p, i, defs[i])}</td></tr>')
            j = bisect.bisect_right(def_lines, i) - 1
            home = self.c_def_syms.get((p, def_lines[j]), {}) if j >= 0 else {}
            gut = []
            for a in ARCHS:
                locs = self.c_lines[a].get((p, i))
                if not locs:
                    gut.append('<span class="b none"></span>')
                    continue
                byf = {}
                for fn, ad in sorted(locs, key=lambda x: x[1]):
                    byf.setdefault(fn, ad)
                own = [fn for fn in byf if fn in home.get(a, ())]
                first = own[0] if own else min(byf, key=byf.get)
                order = [first] + [f for f in byf if f != first]
                data.setdefault(i, {})[a] = [[f, f'{byf[f]:x}'] for f in order]
                extra = f'<sup>+{len(byf) - 1}</sup>' if len(byf) > 1 else ''
                gut.append(f'<a class="b {a}" data-l="{i}" data-a="{a}" '
                           f'href="{rel(path, self.asm_url(a, first, byf[first]))}" '
                           f'title="{ARCHS[a]["title"]}: {esc(", ".join(order))}">{a}{extra}</a>')
            rows.append(f'<tr id="L{i}"><td class="ln"><a href="#L{i}">{i}</a></td>'
                        f'<td class="gut">{"".join(gut)}</td><td class="code">{ln}</td></tr>')
        body = (f'<h1>{esc(p)}</h1><p class="note">The <span class="b rv">rv</span> and '
                f'<span class="b x86">x86</span> badges link each line to the instructions compiled from '
                f'it; <sup>+n</sup> marks lines that were also inlined elsewhere (click for the list).</p>'
                f'<table class="src c" data-locs="{esc(json.dumps(data, separators=(",", ":")))}">'
                f'{"".join(rows)}</table>')
        self.write(path, page(path, p, body, [('C', 'files.html#c'), (p, None)]))

    def c_banner(self, path, p, line, name):
        out = [f'<b class="fname">{esc(name)}</b>']
        syms = self.c_def_syms.get((p, line), {})
        for a, c in ARCHS.items():
            for s in syms.get(a, ()):
                specs = self.specs.get((a, s), ())
                ent = [d for d in specs if d.off == 0 and d.kind == 'spec_theorem']
                out.append(f'<a class="b {a}" href="{rel(path, self.asm_url(a, s))}">'
                           f'{c["title"]}: {esc(s)}</a>')
                if ent:
                    out.append(', '.join(f'<a class="spec" href="{rel(path, self.decl_url(d))}">'
                                         f'{esc(d.name)}</a>' for d in ent))
                if len(specs) > len(ent):
                    out.append(f'<a class="cnt" href="{rel(path, self.asm_url(a, s))}">'
                               f'{len(specs) - len(ent)} block spec{"s" if len(specs) - len(ent) > 1 else ""}</a>')
            if p == c['jit_c'] and name in self.model[a]:
                md = self.model[a][name]
                out.append(f'<a class="model" href="{rel(path, self.decl_url(md))}">model: '
                           f'{esc(md.full.removeprefix("SafeJIT."))}</a>')
        if not syms:
            out.append('<span class="note">no symbol of its own (inlined)</span>')
        return ' '.join(out)

    # ---- assembly
    def render_asm(self, arch, fn, insns):
        path = self.asm_url(arch, fn)
        specs = self.specs.get((arch, fn), [])
        addrs = [i.addr for i in insns]
        at = defaultdict(list)
        for d in specs:
            k = min(bisect.bisect_left(addrs, d.addr), len(addrs) - 1)
            at[addrs[k]].append(d)
        other = 'x86' if arch == 'rv' else 'rv'
        title = ARCHS[arch]['title']
        head = [f'<h1><span class="b {arch}">{title}</span> {esc(fn)} '
                f'<span class="note">0x{insns[0].addr:x}, {len(insns)} instructions</span></h1>']
        info = []
        loc = self.sym_c[arch].get(fn)
        osyms = self.c_def_syms.get(loc, {}).get(other, []) if loc else \
            ([fn] if fn in self.asm[other] else [])
        if loc:
            info.append(f'C: <a href="{rel(path, self.c_url(*loc))}">{esc(loc[0])}:{loc[1]}</a>')
        for s in osyms:
            info.append(f'<a class="b {other}" href="{rel(path, self.asm_url(other, s))}">'
                        f'{ARCHS[other]["title"]}: {esc(s)}</a>')
        if loc and loc[0] == ARCHS[arch]['jit_c'] and fn.split('.')[0] in self.model[arch]:
            md = self.model[arch][fn.split('.')[0]]
            info.append(f'<a class="model" href="{rel(path, self.decl_url(md))}">functional model: '
                        f'{esc(md.full.removeprefix("SafeJIT."))}</a>')
        if info:
            head.append('<p class="info">' + ' · '.join(info) + '</p>')
        if specs:
            items = ''.join(
                f'<li><a href="#a{d.addr:x}">{"entry" if d.off == 0 else "+0x%x" % d.off}</a> '
                f'<a class="spec" href="{rel(path, self.decl_url(d))}">{esc(d.name)}</a>'
                + (f' (<a href="{rel(path, self.decl_url(d.proof))}">proof</a>)'
                   if d.proof and d.proof is not d else '' if d.proof else ' ' + NOPROOF)
                + '</li>' for d in specs)
            head.append(f'<details class="speclist"{" open" if len(specs) <= 12 else ""}><summary>'
                        f'{len(specs)} specification{"s" if len(specs) != 1 else ""} about this '
                        f'code</summary><ul>{items}</ul></details>')
        else:
            head.append('<p class="note">No specification states a WP at an address in this '
                        'function.</p>')
        head.append('<p class="toggles"><label><input type="checkbox" data-hide="nosrc" checked> '
                    'C source</label> <label><input type="checkbox" data-hide="nospec" checked> '
                    'specifications</label> <label><input type="checkbox" data-hide="noraw"> '
                    'encodings</label></p>')
        rows, last = [], None
        for ins in insns:
            for d in at.get(ins.addr, ()):
                rows.append(self.spec_box(path, d))
            key = (ins.src, ins.inl)
            if ins.src and key != last:
                p, l = ins.src
                code = ''
                if p in self.c_files:
                    ls = self.c_files[p].split('\n')
                    code = ls[l - 1].strip() if 0 < l <= len(ls) else ''
                    link = f'<a href="{rel(path, self.c_url(p, l))}">{esc(os.path.basename(p))}:{l}</a>'
                else:
                    link = f'{esc(p)}:{l}'
                inl = (f' <span class="inl">inlined {esc(ins.inl)}()</span>'
                       if ins.inl and ins.inl != fn.split('.')[0] else '')
                rows.append(f'<tr class="srcrow"><td colspan="4">{link}{inl} '
                            f'<code>{esc(code)}</code></td></tr>')
            last = key
            mn, _, ops = ins.text.partition(' ')
            parts, pos = [], 0
            for m in TARGET_RE.finditer(ops):
                parts.append(esc(ops[pos:m.start()]))
                f = m.group(2)
                if f in self.asm[arch]:
                    parts.append(f'<a href="{rel(path, self.asm_url(arch, f, int(m.group(1), 16)))}">'
                                 f'{esc(m.group(0))}</a>')
                else:
                    parts.append(esc(m.group(0)))
                pos = m.end()
            parts.append(esc(ops[pos:]))
            cls = ' class="hasspec"' if ins.addr in at else ''
            rows.append(f'<tr id="a{ins.addr:x}"{cls}><td class="ad"><a href="#a{ins.addr:x}">'
                        f'{ins.addr:x}</a></td><td class="off">+{ins.addr - insns[0].addr:x}</td>'
                        f'<td class="raw">{esc(ins.raw)}</td><td class="ins"><span class="mn">'
                        f'{esc(mn)}</span> {"".join(parts)}</td></tr>')
        body = ''.join(head) + f'<table class="asm">{"".join(rows)}</table>'
        self.write(path, page(path, f'{fn} ({title})', body,
                              [(title, f'functions.html#{arch}'), (fn, None)]))

    def spec_box(self, path, d):
        kind = ('specification' if d.kind == 'spec_theorem' else 'lemma') + \
            (', entry' if d.off == 0 else f' at +0x{d.off:x}')
        links = [f'<a href="{rel(path, self.decl_url(d))}">statement</a>']
        if d.proof is d:
            links.append('proved in place')
        elif d.proof:
            links.append(f'<a href="{rel(path, self.decl_url(d.proof))}">proof</a>')
        else:
            links.append(NOPROOF)
        links.append(f'<span class="note">{esc(d.file)}:{d.line}</span>')
        doc = f'<div class="docs">{md_block(d.doc)}</div>' if d.doc else ''
        stmt = self.lean_html(d.stmt.strip(), d.arch, path)
        open_ = ' open' if d.off == 0 and d.kind == 'spec_theorem' else ''
        return (f'<tr class="specrow"><td colspan="4"><div class="specbox">'
                f'<div class="sh"><span class="kind">{kind}</span> '
                f'<a class="spec" href="{rel(path, self.decl_url(d))}">{esc(d.name)}</a> · '
                f'{" · ".join(links)}</div>{doc}<details{open_}><summary>statement</summary>'
                f'<pre class="lean"><i class=k>{d.kind}</i> {esc(d.name)} {stmt}</pre>'
                f'</details></div></td></tr>')

    # ---- index pages
    def render_indexes(self):
        path = 'functions.html'
        secs = []
        for a, c in ARCHS.items():
            rows = []
            for addr, size, fn in self.syms[a].funcs:
                if fn not in self.asm[a]:
                    continue
                loc = self.sym_c[a].get(fn)
                specs = self.specs.get((a, fn), [])
                ent = [d for d in specs if d.off == 0 and d.kind == 'spec_theorem']
                md = self.model[a].get(fn.split('.')[0]) if loc and loc[0] == c['jit_c'] else None
                rows.append(
                    f'<tr><td><a href="{self.asm_url(a, fn)}">{esc(fn)}</a></td>'
                    f'<td class="ad">{addr:x}</td><td class="r">{size}</td><td>' +
                    (f'<a href="{self.c_url(*loc)}">{esc(loc[0])}:{loc[1]}</a>' if loc else '') +
                    '</td><td>' + ', '.join(f'<a class="spec" href="{self.decl_url(d)}">{esc(d.name)}</a>'
                                            for d in ent) +
                    f'</td><td class="r">{len(specs) or ""}</td><td>' +
                    (f'<a href="{self.decl_url(md)}">{esc(md.full.removeprefix("SafeJIT."))}</a>'
                     if md else '') + '</td></tr>')
            secs.append(f'<h2 id="{a}">{c["title"]}: {len(rows)} functions</h2><table class="list">'
                        f'<tr><th>function</th><th>address</th><th>bytes</th><th>C definition</th>'
                        f'<th>entry specification</th><th>all specs</th><th>JIT model</th></tr>'
                        f'{"".join(rows)}</table>')
        self.write(path, page(path, 'Functions', '<h1>The functions of the two binaries</h1>' +
                              ''.join(secs), [('functions', None)]))

        path = 'specs.html'
        secs = []
        for a, c in ARCHS.items():
            rows = []
            for d in sorted((d for d in self.decls if d.arch == a and d.kind == 'spec_theorem'),
                            key=lambda d: d.name.lower()):
                where = (f'<a href="{self.asm_url(a, d.func, d.addr)}">{esc(d.func)}'
                         f'{"+0x%x" % d.off if d.off else ""}</a>') if d.addr is not None else ''
                rows.append(f'<tr><td><a class="spec" href="{self.decl_url(d)}">{esc(d.name)}</a></td>'
                            f'<td>{where}</td><td>' +
                            (f'<a href="{self.decl_url(d.proof)}">{esc(d.proof.file)}</a>'
                             if d.proof else NOPROOF) +
                            f'</td><td class="doc1">{md_inline((d.doc or "").split(chr(10))[0][:200])}'
                            f'</td></tr>')
            secs.append(f'<h2 id="{a}">{c["title"]}: {len(rows)} specifications</h2><table class="list">'
                        f'<tr><th>specification</th><th>code</th><th>proof</th><th>description</th></tr>'
                        f'{"".join(rows)}</table>')
        self.write(path, page(path, 'Specifications',
                              '<h1>Specifications</h1><p class="note">Every <code>spec_theorem</code>: '
                              'stated in an interface module (<code>Intf/</code>) and proved by a '
                              '<code>spec_holds</code> in the module of the third column. Specifications '
                              'without a code address are about JIT-generated code or are '
                              'propositions. Lemmas about inner blocks of a function are listed on its '
                              'assembly page.</p>' + ''.join(secs), [('specifications', None)]))

        path = 'files.html'
        groups = defaultdict(list)
        for p in sorted(self.c_files):
            groups[os.path.dirname(p)].append(p)
        cl = ''.join(f'<h3>{esc(dn)}</h3><ul class="cols">' + ''.join(
            f'<li><a href="{self.c_url(p)}">{esc(os.path.basename(p))}</a></li>' for p in ps) + '</ul>'
            for dn, ps in sorted(groups.items()))
        groups = defaultdict(list)
        for p in sorted(self.lean_files):
            groups[os.path.dirname(p)].append(p)
        ll = ''.join(f'<h3>{esc(dn)}</h3><ul class="cols">' + ''.join(
            f'<li><a href="{self.lean_url(p)}">{esc(os.path.basename(p))}</a>'
            f'{" <span class=note>(generated data, on GitHub)</span>" if self.lean_raw(p) else ""}</li>'
            for p in ps) + '</ul>'
            for dn, ps in sorted(groups.items()))
        self.write(path, page(path, 'Files', f'<h1>Files</h1><h2 id="c">C sources</h2>{cl}'
                              f'<h2 id="lean">Lean proofs</h2>{ll}', [('files', None)]))

        path = 'index.html'
        nspec = sum(1 for d in self.decls if d.kind == 'spec_theorem')
        nloc = sum(len(v) for v in self.specs.values())
        thms = []
        for a, c in ARCHS.items():
            f, n = c['theorem']
            d = next((d for d in self.decls if d.file == f and d.name == n), None)
            if d:
                thms.append(f'<li>{c["title"]}: <a class="spec" href="{self.decl_url(d)}">'
                            f'<code>{esc(n)} : BinarySafe</code></a> in {esc(f)}</li>')
        groups = defaultdict(list)
        for p in sorted(self.c_files):
            groups[os.path.dirname(p)].append(p)
        cfiles = ''.join(f'<h3>{esc(dn)}</h3><ul class="cols">' + ''.join(
            f'<li><a href="{self.c_url(p)}">{esc(os.path.basename(p))}</a></li>' for p in ps) + '</ul>'
            for dn, ps in sorted(groups.items()))
        models = ''.join(
            f'<li>{c["title"]}: <a href="{self.c_url(c["jit_c"])}">{c["jit_c"]}</a> is transcribed '
            f'by <a href="{self.lean_url(c["model"])}">{c["model"]}</a> '
            f'({len(self.model[a])} C functions matched to their model)</li>' for a, c in ARCHS.items())
        examples = []
        for a, fn in (('rv', 'malloc'), ('x86', 'malloc'), ('rv', 'jit_compile'), ('x86', 'vm_call_body')):
            if fn in self.asm[a]:
                examples.append(f'<a href="{self.asm_url(a, fn)}">{fn} ({ARCHS[a]["title"]})</a>')
        body = f'''<h1>SafeJIT: the verification, hyperlinked</h1>
<p>SafeJIT is a small JavaScript engine with a speculating JIT compiler, together with a Lean 4 proof
that its statically linked RISC-V and x86-64 binaries never crash on any input, including while they
run the code that the JIT generates. The proofs are about the machine code, against the Sail ISA
models, in Iris separation logic. This site connects the levels:</p>
<ul>
<li><b>C source</b>: each line links to the instructions compiled from it on both architectures
(<span class="b rv">rv</span>, <span class="b x86">x86</span>); each function to its disassembly, its
specifications and, for the JIT backends, its functional model.</li>
<li><b>Assembly</b>: each function of both binaries, with its C source interleaved and the
separation-logic specifications about its entry point and inner blocks shown at their addresses,
with links to their statements and proofs. For example: {", ".join(examples)}.</li>
<li><b>Lean</b>: each proof file, with code addresses such as <code>&amp;malloc+0x1c#64</code> linked
to the disassembly and identifiers linked to their declarations.</li>
</ul>
<h2>Main theorems</h2><ul>{"".join(thms)}</ul>
<h2>Functional JIT models</h2><ul>{models}</ul>
<h2>Overview</h2><ul>
<li><a href="specs.html">{nspec} specifications</a>; {nloc} specifications and lemmas are located at
code addresses</li>
<li><a href="functions.html">{sum(len(v) for v in self.asm.values())} functions</a> in the two
binaries</li>
<li><a href="files.html#lean">{len(self.lean_files)} Lean files</a></li></ul>
<h2>C sources</h2>{cfiles}
'''
        self.write(path, page(path, 'SafeJIT', body))

        entries = []
        for a in ARCHS:
            for fn in self.asm[a]:
                entries.append([fn, ARCHS[a]['title'], self.asm_url(a, fn)])
        for d in self.decls:
            if d.kind == 'spec_theorem':
                entries.append([d.name, 'spec ' + (ARCHS[d.arch]['title'] if d.arch else ''),
                                self.decl_url(d)])
            elif id(d) in self.model_c:
                entries.append([d.full.removeprefix('SafeJIT.'), 'model ' + ARCHS[d.arch]['title'],
                                self.decl_url(d)])
        for (p, n), l in sorted(self.c_defs.items()):
            entries.append([n, p, self.c_url(p, l)])
        self.write('search.js', 'window.SEARCH=' + json.dumps(entries, separators=(',', ':')) + ';\n')

    def run(self):
        self.load()
        print('rendering…', file=sys.stderr)
        if os.path.isdir(self.out):
            shutil.rmtree(self.out)
        os.makedirs(self.out)
        for f in os.listdir(ASSETS):
            shutil.copy(os.path.join(ASSETS, f), os.path.join(self.out, f))
        self.render_indexes()
        for p, t in self.c_files.items():
            self.render_c_file(p, t)
        for a in ARCHS:
            for fn, insns in self.asm[a].items():
                if insns:
                    self.render_asm(a, fn, insns)
        by_file = defaultdict(list)
        for d in self.decls:
            by_file[d.file].append(d)
        for p, t in self.lean_files.items():
            if not self.lean_raw(p):
                self.render_lean_file(p, t, by_file.get(p, []))
        print(f'wrote {os.path.join(self.out, "index.html")}', file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-o', '--out', default=os.path.join(ROOT, 'build', 'site'),
                    help='output directory (default: build/site; it is replaced)')
    args = ap.parse_args()
    for c in ARCHS.values():
        if not os.path.exists(os.path.join(ROOT, c['elf'])):
            sys.exit(f'{c["elf"]} not found; run `make` first')
    Site(os.path.abspath(args.out)).run()


if __name__ == '__main__':
    main()
