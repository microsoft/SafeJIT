function lt(a, b) { return a < b; }
function cmpall(a, b) { return [a < b, a <= b, a > b, a >= b, a == b, a != b, a === b, a !== b] + ""; }
let n = 0;
for (let i = 0; i < 1000; i++) { if (lt(i, 500)) n++; if (i >= 990 || i <= 2) n += 10; }
print(n);
for (let i = 0; i < 300; i++) cmpall(i, 150);
print(cmpall(1, 2), cmpall(2, 2));
print(cmpall(1.5, 2), cmpall(0 / 0, 0 / 0), cmpall(0, -0));
print(cmpall("a", "b"), cmpall("10", 9), cmpall(null, undefined), cmpall(true, 1));
let s = 0;
for (let i = 0; i < 100; i++) { if (i % 3 == 0 && i % 5 == 0) s += i; else if (!(i % 7)) s -= 1; }
print(s, 0 || "x", 3 && 4, null && 1, "" || 0, !0, !"", !"a");
