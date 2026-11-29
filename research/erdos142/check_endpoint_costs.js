// Test every three-state ternary automaton as a candidate endpoint cost.
// Node.js, no dependencies. All arithmetic through rank 30 is exact.
"use strict";

const maxRank = 30;
const pairs = [[0,0], [0,1], [0,2], [1,1], [1,2], [2,2]];
const pairBit = Array.from({length: 3}, () => Array(3));
pairs.forEach(([a,b], i) => { pairBit[a][b] = pairBit[b][a] = 1 << i; });

// After shifting and scaling a nonconstant cost, its three values are
// 0, a, 2. The least endpoint pair cost is linear between a=0,1,2.
const costs = [];
for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) for (let c = 0; c < 3; c++) {
  if (Math.min(a,b,c) === 0 && Math.max(a,b,c) === 2) costs.push([a,b,c]);
}
const costTables = costs.map(cost => Array.from({length: 64}, (_, mask) =>
  Math.min(...pairs.flatMap(([a,b], i) => (mask & (1 << i)) ? [cost[a]+cost[b]] : []))));

// For each direction and boundary carry, the three possibilities are
// equiprobable for a uniform middle word and an independent fair low carry.
const forward = [[[0,2],[0,4],[1,1]], [[0,3],[1,0],[1,2]]];
const backward = [[[0,2],[0,4],[1,3]], [[0,1],[1,0],[1,2]]];

function search(table, choices, name) {
  const reachable = [1,65]; // carry times 64 plus mask for pair (0,0)
  const index = new Int16Array(128).fill(-1);
  index[1] = 0; index[65] = 1;
  const edges = [];
  for (let i = 0; i < reachable.length; i++) {
    const node = reachable[i], mask = node & 63, carry = node >> 6;
    for (const [next, sum] of choices[carry]) {
      let nextMask = 0;
      for (let p = 0; p < pairs.length; p++) {
        if (!(mask & (1 << p))) continue;
        const [a,b] = pairs[p];
        for (let x = Math.max(0,sum-2); x <= Math.min(2,sum); x++) {
          nextMask |= pairBit[table[3*a+x]][table[3*b+sum-x]];
        }
      }
      const key = 64*next+nextMask;
      if (index[key] < 0) { index[key] = reachable.length; reachable.push(key); }
      edges.push(index[key]);
    }
  }
  let records = new Float64Array(reachable.length);
  let nextRecords = new Float64Array(reachable.length);
  records[0] = records[1] = 1;
  let uniform = [1,0,0];
  for (let r = 1; r <= maxRank; r++) {
    nextRecords.fill(0);
    for (let i = 0; i < records.length; i++)
      for (let d = 0; d < 3; d++) nextRecords[edges[3*i+d]] += records[i];
    [records,nextRecords] = [nextRecords,records];
    const u = [0,0,0];
    for (let s = 0; s < 3; s++) for (let d = 0; d < 3; d++) u[table[3*s+d]] += uniform[s];
    uniform = u;
    for (let c = 0; c < costs.length; c++) {
      let minCost = 0;
      for (let i = 0; i < records.length; i++)
        minCost += records[i]*costTables[c][reachable[i] & 63];
      const expected = 4*(costs[c][0]*u[0]+costs[c][1]*u[1]+costs[c][2]*u[2]);
      if (minCost > expected) throw Error(JSON.stringify({name,r,table,cost:costs[c],minCost,expected}));
    }
  }
}

for (let code = 0; code < 3**9; code++) {
  let rest = code;
  const table = Array.from({length: 9}, () => {
    const digit = rest % 3; rest = Math.floor(rest/3); return digit;
  });
  search(table,forward,"low to high");
  search(table,backward,"high to low");
}
console.log(`No strict separator: ${3**9} transition tables, both directions, all terminal costs, ranks 1 through ${maxRank}.`);
