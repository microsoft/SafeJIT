function mandel(size) {
  let count = 0;
  for (let py = 0; py < size; py++) {
    for (let px = 0; px < size; px++) {
      let x = px * 3 / size - 2, y = py * 2 / size - 1;
      let zr = 0, zi = 0, k = 0;
      while (k < 200 && zr * zr + zi * zi < 4) {
        let t = zr * zr - zi * zi + x;
        zi = 2 * zr * zi + y;
        zr = t;
        k++;
      }
      count += k;
    }
  }
  return count;
}
print(mandel(160));
