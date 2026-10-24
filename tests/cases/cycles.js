// Array -> string conversion with shared and cyclic structure.
let a = [1, 2];
let b = [a, 3, a];
print(b);
push(a, a);
print(a);
print(b);
let c = [[1, [2, [3, []]]], null, undefined, "x"];
print(c);
let d = [0];
d[0] = d;
print(d, d + "!", d.length);
let e = [1];
let f = [e];
e[0] = f;
print(e, f);
