function g(a, b) { return (a & b) + "," + (a | b) + "," + (a ^ b) + "," + (a << b) + "," + (a >> b) + "," + (a >>> b) + "," + (~a); }
let x = 0;
for (let i = 0; i < 2000; i++) x = (x + ((i * 2654435761) | 0) ^ (x << 3)) | 0;
print(x);
for (let i = 0; i < 300; i++) g(i, i & 31);
print(g(-1, 0));
print(g(-8, 33));
print(g(1.9, 2.5));
print(g(4294967296 + 5, 1));
print(g("12", "2"));
