function get(a, i) { return a[i]; }
for (let i = 0; i < 500; i++) get([1, 2, 3], 1);
print(get([1, 2, 3], 2));
print(get(undefined, 0));
print("not reached");
