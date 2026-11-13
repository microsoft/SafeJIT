// Object literals, property get/set, hidden classes and inline caches.
var o = { x: 1, y: 2 };
print(o.x, o.y, o.z);
o.z = 3;
print(o.z, o.x + o.y + o.z);
o.x = 10;
print(o.x);
var e = {};
print(e.foo, e);
print({ "a b": 5, default: 6, if: 7 }.default);
print("" + o, o + 1, [o]);

// Compound assignment and ++/-- on properties.
var c = { n: 0 };
c.n += 5;
c.n -= 1;
c.n *= 3;
print(c.n);
print(c.n++, c.n, ++c.n, c.n--, --c.n, c.n);
c.s = "a";
c.s += "b";
print(c.s);

// A shared shape: the same IC sees many objects.
function mk(i) { return { a: i, b: i * 2 }; }
function sum(n) {
  var t = 0;
  for (var i = 0; i < n; i++) {
    var p = mk(i);
    p.c = p.a + p.b;
    t += p.c;
  }
  return t;
}
print(sum(1000));

// Different shapes at one site (polymorphic: the IC is refilled).
function getx(p) { return p.x; }
var objs = [{ x: 1 }, { y: 0, x: 2 }, { x: 3, y: 0 }, { z: 0 }, 5, "s"];
var r = [];
for (var i = 0; i < 300; i++) r[i] = getx(objs[i % 6]);
print(r[0], r[1], r[2], r[3], r[4], r[5], r[299]);

// Growing beyond the initial slot capacity.
var g = {};
g.p0 = 0; g.p1 = 1; g.p2 = 2; g.p3 = 3; g.p4 = 4; g.p5 = 5; g.p6 = 6; g.p7 = 7; g.p8 = 8;
print(g.p0 + g.p1 + g.p2 + g.p3 + g.p4 + g.p5 + g.p6 + g.p7 + g.p8);
function grow() {
  var q = {};
  q.p0 = 0; q.p1 = 1; q.p2 = 2; q.p3 = 3; q.p4 = 4; q.p5 = 5;
  return q.p5;
}
var gs = 0;
for (var i = 0; i < 100; i++) gs += grow();
print(gs);

// Objects referencing objects, kept alive across many collections.
var list = null;
for (var i = 0; i < 300000; i++) {
  var junk = { v: [i], s: "x" + i };
  if (i % 1000 == 0) list = { head: junk, tail: list };
}
var n = 0, tot = 0;
for (var l = list; l != null; l = l.tail) { n++; tot += l.head.v[0]; }
print(n, tot, list.head.s);

// .length on objects is an ordinary property.
print({ length: 7 }.length, {}.length, [1, 2].length, "abc".length);

// Equality is identity.
var a1 = { k: 1 }, a2 = { k: 1 };
print(a1 == a1, a1 == a2, a1 === a1, a1 != a2, !a1);
