'use strict';

// Optional post-check. The main certificate must first establish that
// table.bin gives min(16, F). The digest identifies that specific table.
const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');
const { createHash } = require('node:crypto');
const { join } = require('node:path');
const table = readFileSync(process.argv[2] || join(__dirname, 'table.bin'));
assert.equal(table.length, 2851200, 'Incorrect table size');
assert.equal(createHash('sha256').update(table).digest('hex'),
  '80b165e28e44111db2c6f8f2a4f9917bd4bc7d3e0a56d3a24c826535163a092c',
  'Expected the clipped table from the main certificate');

// On this slice min(b,d) = b and d-b is the only coordinate needing reduction.
function clipped(a, b, c, d, h) {
  assert(0 <= a && a <= 2 && 0 <= b && b <= 1 && 0 <= c && c <= 1);
  assert(d >= b && 0 <= h && h <= 119);
  const gap = d - b;
  const q = gap < 24 ? gap : 24 + (gap - 24) % 12;
  const value = table[129600*b + 3240*(35-q) + 360*c + 120*a + h];
  assert(value <= 16);
  return value;
}

// From (a,0,0,d;119) a move retaining the hub is in a fork or on
// the handle. A detached nimber below 16 preserves the high/low split.
function highChildren(a, d) {
  assert(d > 0);
  const high = [];
  if (clipped(a,   0, 0, d-1, 119) === 16) high.push('x2');
  if (clipped(a+1, 0, 0, d-1, 119) === 16) high.push('x3');
  if (clipped(a,   1, 0, d-1, 119) === 16) high.push('x4');
  if (clipped(a,   0, 1, d-1, 119) === 16) high.push('leaf');
  for (let r = 0; r <= 117; ++r)
    if (clipped(a, 0, 0, d, r) === 16) high.push('handle ' + (r+2));
  return high;
}

function exact(n) {
  const g = clipped(0, 0, 0, n, 119);
  if (g < 16) return g;
  assert.deepEqual(highChildren(0, n), ['x3'], 'Unexpected high option at n=' + n);
  // The x3 move has tail 0. Its child has value >=16 and only low options,
  // so its mex is exactly 16. The original position therefore has mex 17.
  assert.deepEqual(highChildren(1, n-1), [], 'Unexpected high grandchild at n=' + n);
  return 17;
}

// Every table query has gap n-j, 0 <= j <= 3. For n >= 27 the entire
// calculation repeats modulo 12. The last complete block is 27..38.
const prefix = [2, 1, 9, 1, 17, 1, 17, 1, 10, 1, 17];
const cycle = [1, 17, 1, 10];
const lifted = [];
for (let n = 1; n <= 38; ++n) {
  const g = exact(n);
  assert.equal(g, n < 12 ? prefix[n-1] : cycle[n%4], 'Mismatch at n=' + n);
  if (g > 16) lifted.push(n);
}
console.log('PASS. Exact h=119 values for n=1..11:', prefix.join(' '));
console.log('Cycle beginning at n=12:', cycle.join(' '));
console.log('Entries resolved to 17 for n=1..38:', lifted.join(' '));
