let s = "";
for (let i = 0; i < 10; i++) s = s + i;
print(s, s.length, 'single "quoted"\ttab', "esc\\n");
let n = 0;
for (let i = 0; i < 500; i++) n = n + i;
n = n + "!";
print(n, "5" * "2", "5" + 2, 5 + "2", "x" - 1, +"  42 ", +"0x10", +"", +"abc", +[], +[7]);
print(1 + 2 + "3" + 4 + 5, [1, 2] + [3], null + "", true + "");
