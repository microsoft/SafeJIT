function sieve(n) {
  let p = Array(n + 1), count = 0;
  for (let i = 2; i <= n; i++) p[i] = true;
  for (let i = 2; i * i <= n; i++) if (p[i]) for (let j = i * i; j <= n; j += i) p[j] = false;
  for (let i = 2; i <= n; i++) if (p[i]) count++;
  return count;
}
let c = 0;
for (let r = 0; r < 10; r++) c = sieve(200000);
print(c);
