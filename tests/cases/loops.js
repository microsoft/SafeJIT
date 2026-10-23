let total = 0;
for (let i = 0; i < 300; i++) {
  for (let j = 0; j < 300; j++) {
    if (j > i) break;
    if ((i + j) % 2) continue;
    total += i * j;
  }
}
print(total);
let k = 0, w = 0;
while (true) { k++; if (k % 2 == 0) continue; w += k; if (k > 10000) break; }
print(k, w);
// loop counter that overflows int32 -> deopt mid-loop, then double code
let big = 2147483000, steps = 0;
for (let i = 0; i < 2000; i++) { big = big + 1; steps++; }
print(big, steps);
let f = 0; for (;;) { if (++f >= 1000) break; } print(f);
