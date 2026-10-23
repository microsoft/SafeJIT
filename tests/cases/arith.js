// int fast paths and every way they can fail over to doubles
function add(a, b) { return a + b; }
function sub(a, b) { return a - b; }
function mul(a, b) { return a * b; }
function div(a, b) { return a / b; }
function mod(a, b) { return a % b; }
function neg(a) { return -a; }
function inc(a) { a++; return a; }
let acc = 0;
for (let i = 0; i < 1000; i++) {
  acc = add(acc, mul(i, 3));
  acc = sub(acc, div(i * 4, 2));
  acc = add(acc, mod(i, 7));
}
print(acc);
// now break each speculation
print(add(2147483647, 1), sub(-2147483648, 1), mul(65536, 65536));
print(mul(0, -5), mul(-3, 0), div(7, 2), div(0, -3), div(-2147483648, -1));
print(mod(-4, 2), mod(5, 0), mod(-7, 3), neg(0), neg(-2147483648), inc(2147483647));
print(add("a", 1), add(1, "a"), sub("10", 3), mul(true, 4), add(null, 1), add(undefined, 1));
print(1 / 0, -1 / 0, 0 / 0, 0.1 + 0.2, 1e21, 1e-7, 123456789012, -1.5e-10);
