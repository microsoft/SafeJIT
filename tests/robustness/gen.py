#!/usr/bin/env python3
"""Generates hostile inputs for tests/robustness/run.sh into the directory argv[1].

The engine must never crash on any of them: it either runs the program or
exits cleanly with an error (SyntaxError, RangeError, ...). The output is
not checked; only that the process exits normally."""
import os
import random
import sys

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
cases = {}

# Parser recursion.
cases["nest_parens"] = "print(" + "(" * 200000 + "1" + ")" * 200000 + ");"
cases["nest_parens_ok"] = "print(" + "(" * 900 + "1" + ")" * 900 + ");"
cases["nest_not"] = "print(" + "!" * 100000 + "1);"
cases["nest_neg"] = "print(" + "- " * 100000 + "1);"
cases["nest_arrays"] = "print(" + "[" * 100000 + "]" * 100000 + ");"
cases["nest_if"] = "if(1)" * 100000 + "print(1);"
cases["nest_blocks"] = "{" * 100000 + "}" * 100000
cases["nest_while"] = "while(0)" * 100000 + ";"
cases["nest_ternary"] = "print(1?" * 50000 + "1" + ":0" * 50000 + ");"
cases["nest_assign"] = "let x; x=" * 50000 + "1;"
cases["nest_index"] = "let a=[1]; print(a" + "[0" * 50000 + "]" * 50000 + ");"
cases["nest_calls"] = "print(" + "sqrt(" * 50000 + "4" + ")" * 50000 + ");"
cases["nest_for_update"] = "for(let i=0;i<1;" + "(" * 50000 + "i++" + ")" * 50000 + ") print(i);"
# Operand stack depth: deep but within MAX_DEPTH, and beyond it.
cases["stack_wide_array"] = "print([" + ",".join(["1"] * 20000) + "].length);"
cases["stack_nested_calls"] = "function f(){return 1;} print(" + ("f(" + "1," * 200) * 100 + "1" + ")" * 100 + ");"
cases["stack_nested_calls_deep"] = "function f(){return 1;} print(" + ("f(" + "1," * 250) * 150 + "1" + ")" * 150 + ");"
cases["stack_ternary_loop"] = ("function g(a,b){ let s=0; for(let i=0;i<300;i++){ s = s + (i%3 ? (i%2 ? a : [a,b,a][1]) : b) + (a&&b) + (a||i); } return s; }"
                               "for(let k=0;k<50;k++) print(g(k,2));")

# Lexer edge cases.
cases["unterminated_escape"] = 'let s = "abc\\'
cases["unterminated_string"] = 'let s = "abc'
cases["unterminated_comment"] = "/* abc"
cases["empty"] = ""
cases["nul_bytes"] = "print(1);\0print(2);"
cases["garbage"] = "".join(chr(random.Random(1).randrange(1, 256)) for _ in range(5000))
cases["long_string"] = 'print("' + "x" * 3000000 + '".length);'
cases["many_strings"] = "".join('"%d";' % i for i in range(20000))
cases["number_literals"] = "print(0x, 0xffffffffffffffffffff, 0x1p3, 1e999999999, 1e-999999999, .5e, 5.e+);"

# Runtime limits.
cases["cyclic_print"] = "let a=[1]; a[0]=a; print(a, a+1, -a, a<a);"
cases["deep_array_print"] = "let b=[0]; for(let i=0;i<100000;i++) b=[b]; print(b);"
cases["deep_recursion"] = "function f(n){ return f(n+1); } f(0);"
cases["deep_recursion_args"] = "function f(a,b,c,d,e,g,h){ let x,y,z; return f(a,b,c,d,e,g,h)+1; } f();"
cases["mutual_recursion"] = "function f(n){ return g(n); } function g(n){ return f(n)+1; } f(0);"
cases["string_doubling"] = 'let s="ab"; for(let i=0;i<40;i++) s=s+s; print(s.length);'
cases["array_join_huge"] = 'let s="x"; for(let i=0;i<29;i++) s=s+s; let a=[s,s,s]; print((a+"").length);'
cases["array_index_huge"] = "let a=[]; a[99999999]=1; print(a.length); a[100000000]=1;"
cases["array_index_weird"] = "let a=[1]; a[-1]=2; a[1.5]=3; a['x']=4; a[0/0]=5; print(a, a[-1], a[1.5], a[1e300]);"
cases["array_ctor"] = "print(Array(-1));"
cases["array_ctor_big"] = "let a=Array(100000000); print(a.length); a[5]=1; print(a[5]);"
cases["not_a_function"] = "let x=1; x();"
cases["undefined_index"] = "let x; x[0];"
cases["undefined_set"] = "let x; x[0]=1;"
cases["null_length"] = "null.length;"
cases["many_args"] = "print(" + ",".join(["1"] * 255) + ");"
cases["too_many_args"] = "print(" + ",".join(["1"] * 300) + ");"
cases["many_locals"] = "function f(){ " + "".join("let v%d=%d;" % (i, i) for i in range(1100)) + " } f();"
cases["many_globals"] = "".join("g%d=%d;" % (i, i) for i in range(5000))
cases["many_consts"] = "function f(){ let x; " + "".join("x=%d.5;" % i for i in range(30000)) + "} f();"
cases["big_function"] = "function f(){ let x=0; " + "x=x+1;" * 40000 + " return x; } print(f());"
cases["big_array_literal"] = "let a=[" + ",".join(["1"] * 20000) + "]; print(a.length);"
cases["many_breaks"] = "while(1){ " + "if(0) break; " * 2000 + " break; }"

# JIT stress: type changes everywhere, deopt storms, OSR with values on the stack.
cases["jit_type_flip"] = """
function f(a, b) { return a + b * 2 - (a < b ? 1 : 0); }
let vals = [1, 2.5, "s", true, null, undefined, [1], 2147483647, -2147483648, 0/0, -0];
let r = 0;
for (let i = 0; i < 3000; i++) { r = f(vals[i % 11], vals[(i * 7) % 11]); }
print(r);
"""
cases["jit_array_oob"] = """
function g(a, i) { return a[i]; }
function s(a, i, v) { a[i] = v; return a.length; }
let a = [1, 2, 3];
for (let i = 0; i < 5000; i++) { g(a, i % 5 - 1); s(a, i % 7, i); g("str", i % 4); s(i, 0, 0); }
print(a, a.length);
"""
cases["jit_osr_stack"] = """
let x = 0;
for (let i = 0; i < 100000; i++) { x = x + [i, i + 1, i * 2][i % 3] + (i < 50000 ? 1 : 0.5); }
print(x);
"""
cases["jit_int_edges"] = """
function h(a, b) { return [a + b, a - b, a * b, a / b, a % b, a & b, a | b, a ^ b, a << b, a >> b, a >>> b, -a, ~a, a++, a--]; }
let e = [0, 1, -1, 2147483647, -2147483648, 31, 32, 33, -0, 0.5, 1e300];
for (let i = 0; i < 2000; i++) h(e[i % 11], e[(i * 3) % 11]);
print(h(-2147483648, -1));
"""
cases["jit_recursive_deopt"] = """
function f(n) { if (n <= 0) return 0; let r = f(n - 1); return n % 3 == 0 ? r + 0.5 : r + 1; }
for (let i = 0; i < 300; i++) f(i);
print(f(500));
"""

# Random token soup (seeded): mostly syntax errors, sometimes odd programs.
toks = ["let", "x", "y", "f", "function", "(", ")", "{", "}", "[", "]", ";", ",", "=", "+=", "+",
        "-", "*", "/", "%", "<", "<=", "==", "===", "!", "~", "&&", "||", "?", ":", "1", "0",
        "2.5", '"s"', "if", "else", "while", "for", "return", "break", "continue", "print",
        "push", "Array", ".length", "++", "--", "null", "undefined", "true", ">>>", "<<"]
rng = random.Random(12345)
for k in range(150):
    n = rng.randrange(1, 200)
    cases["fuzz%03d" % k] = " ".join(rng.choice(toks) for _ in range(n))

for name, src in cases.items():
    with open(os.path.join(out, name + ".js"), "w", encoding="latin-1") as f:
        f.write(src)
