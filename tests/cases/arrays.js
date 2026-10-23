function sum(a) { let s = 0; for (let i = 0; i < a.length; i++) s += a[i]; return s; }
let a = [];
for (let i = 0; i < 1000; i++) a[i] = i;
print(sum(a), a.length);
a[5] = 0.5;            // double element: deopts the int add in sum
print(sum(a));
a[2000] = 1;           // grow with holes
print(a.length, a[1500], sum([1, 2, 3]));
print(sum("abc"));     // not an array at all
let b = Array(5);
for (let i = 0; i < 5; i++) b[i] = i * i;
push(b, "end");
print(b, b.length, b[-1], b[10], [1, [2, 3], null, undefined]);
// sieve
function sieve(n) {
  let p = Array(n + 1), count = 0;
  for (let i = 2; i <= n; i++) p[i] = true;
  for (let i = 2; i * i <= n; i++) if (p[i]) for (let j = i * i; j <= n; j += i) p[j] = false;
  for (let i = 2; i <= n; i++) if (p[i]) count++;
  return count;
}
print(sieve(10000));
let m = [[1, 2], [3, 4]];
m[1][0] += 10; m[0][1]++;
print(m, m[1][0]++, m[1][0], --m[0][0], m[0][0]);
print("hello"[1], "hello".length);
