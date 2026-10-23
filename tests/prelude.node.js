// Node.js definitions of juicy-steak's builtins, used to generate expected output.
globalThis.print = (...a) => console.log(a.map(String).join(" "));
globalThis.sqrt = Math.sqrt;
globalThis.floor = Math.floor;
globalThis.push = (a, v) => a.push(v);
globalThis.clock = () => performance.now();
