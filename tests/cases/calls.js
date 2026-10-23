function fib(n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
print(fib(22));
function ack(m, n) { if (m == 0) return n + 1; if (n == 0) return ack(m - 1, 1); return ack(m - 1, ack(m, n - 1)); }
print(ack(2, 3));
function noret() {}
function args(a, b, c) { return a + "," + b + "," + c; }
print(noret(), args(1), args(1, 2, 3, 4));
var counter = 0;
function bump() { counter = counter + 1; return counter; }
for (let i = 0; i < 1000; i++) bump();
print(counter);
// a function whose argument types change after it was compiled
function poly(x) { return x + x; }
for (let i = 0; i < 1000; i++) poly(i);
print(poly(3), poly(1.25), poly("ab"), poly(true), poly([1]));
print(later(4));
function later(x) { return x * x; }
print(sqrt(16), floor(-2.5), floor(7.9));
