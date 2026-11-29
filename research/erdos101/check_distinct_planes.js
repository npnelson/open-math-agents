// Exact maximum number of coplanar permutations of 0,...,d-1.
// Usage: node check_distinct_planes.js 7
"use strict";

const d = Number(process.argv[2] || 7);
if (!Number.isInteger(d) || d < 3 || d > 8) {
  throw new RangeError("Choose a dimension from 3 through 8.");
}

// The last coordinate is determined by the coordinate sum. Put the identity
// word at the origin and generate all other difference vectors in lexical order.
const vectors = [];
const word = [];
function generate(mask) {
  if (word.length === d) {
    if (word.some((v, i) => v !== i)) {
      vectors.push(word.slice(0, -1).map((v, i) => v-i));
    }
    return;
  }
  for (let v = 0; v < d; v++) {
    if (!(mask & (1 << v))) {
      word.push(v);
      generate(mask | (1 << v));
      word.pop();
    }
  }
}
generate(0);

const bound = 2*(d-1)**2;
const radix = 2*bound+1;
if (!Number.isSafeInteger(radix**(d-2))) throw new Error("Packed key exceeds exact integer range.");
const gcd = Array.from({length: bound+1}, (_, a) =>
  Array.from({length: bound+1}, (_, b) => {
    let x = a, y = b;
    while (y) [x, y] = [y, x % y];
    return x;
  }));

const maxProfile = new Map();
const residual = new Int32Array(d-1);
for (let i = 0; i < vectors.length; i++) {
  const u = vectors[i];
  const p = u.findIndex(x => x !== 0);
  const classes = new Map();
  for (let j = i+1; j < vectors.length; j++) {
    const v = vectors[j];
    let divisor = 0;
    let sign = 0;
    for (let h = 0; h < d-1; h++) {
      const a = u[p]*v[h]-v[p]*u[h];
      residual[h] = a;
      if (divisor !== 1) divisor = gcd[divisor][Math.abs(a)];
      if (!sign && a) sign = Math.sign(a);
    }
    if (!sign) throw new Error("Unexpected collinear triple");
    let key = 0;
    for (let h = 0; h < d-1; h++) {
      if (h !== p) key = key*radix + bound + sign*residual[h]/divisor;
    }
    classes.set(key, (classes.get(key) || 0)+1);
  }
  for (const n of classes.values()) {
    maxProfile.set(n, (maxProfile.get(n) || 0)+1);
  }
}
// A k-point plane through the base contributes one class of each size
// 1,...,k-2, as its successive nonbase vectors become the pivot vector.
const maximum = Math.max(...maxProfile.keys())+2;
let pairs = 0;
for (let k = 3; k <= maximum; k++) {
  const through = (maxProfile.get(k-2) || 0) - (maxProfile.get(k-1) || 0);
  pairs += through*(k-1)*(k-2)/2;
  if (through) console.log(`d=${d} k=${k} planes through identity=${through}`);
}
if (pairs !== vectors.length*(vectors.length-1)/2) throw new Error("Pair count mismatch");
console.log(`Maximum ${maximum} among ${vectors.length+1} permutations.`);
