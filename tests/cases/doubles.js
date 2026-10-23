function mandel() {
  let count = 0;
  for (let y = -1; y < 1; y += 0.05) {
    for (let x = -2; x < 0.5; x += 0.05) {
      let zr = 0, zi = 0, k = 0;
      while (k < 100 && zr * zr + zi * zi < 4) {
        let t = zr * zr - zi * zi + x;
        zi = 2 * zr * zi + y;
        zr = t;
        k++;
      }
      if (k == 100) count++;
    }
  }
  return count;
}
print(mandel());
let h = 0.5; for (let i = 0; i < 1000; i++) h = h * 1.001 - 0.0001;
print(h);
let z = 0; for (let i = 0; i < 1000; i++) z = -z + 0.5; print(z);
