'use strict';

// Finite induction certificate for Node-Kayles on T(1^h,n,1,1,1,2).
// Run with Node.js 18+ as "node certificate.js". No packages or input files.
const H = 119;
const W = H + 1;
const TOP = 16;
const UNSET = 255;
const CANONICAL = 3 * 9 * 22 * 40;
const PADDED = 4 * 10 * 23 * 44;
function check(condition, message) {
  if (!condition) throw new Error(message);
}

// A move at vertex i of P_k leaves paths of lengths i-2 and k-i-1.
// A nonpositive path length always means the empty graph.
const path = [0];
for (let k = 1; k <= H; ++k) {
  const options = new Set();
  for (let i = 1; i <= k; ++i) {
    options.add(path[Math.max(0,i-2)] ^ path[Math.max(0,k-i-1)]);
  }
  let value = 0;
  while (options.has(value)) ++value;
  check(value < TOP, 'Detached path outside proved range');
  path.push(value);
}

function cap(x, start, period) {
  return x < start ? x : start + (x - start) % period;
}

// a,b,c count ordinary arms of lengths 1,2,3. d counts the fork arms.
// Each address points to a row of W consecutive handle lengths.
function address(a,b,c,d) {
  const u = cap(Math.min(b,d),14,8);
  const v = b >= d ? cap(b-d,3,2) : -cap(d-b,24,12);
  return (((u*40 + v+35)*9 + cap(c,7,2))*3 + cap(a,1,2))*W;
}
const table = new Uint8Array(CANONICAL*W).fill(UNSET);

// Only bits 0..15 occur in a mask. TOP represents the whole interval [16,infinity).
function shifted(entry, tail) {
  if (entry === UNSET) throw new Error('Forward reference');
  return entry === TOP ? 0 : 1 << (entry ^ tail);
}
function evaluate(a,b,c,d, writing) {
  const here = address(a,b,c,d);
  if (writing) check(table[here] === UNSET, 'Duplicate canonical row');
  const hub = (b&1) ^ (c&1) ^ (3*(d&1));
  const all = (a&1) ^ (b&1) ^ (2*(c&1));
  const b0 = b && address(a,b-1,c,d);
  const c0 = c && address(a,b,c-1,d);
  const c1 = c && address(a+1,b,c-1,d);
  const d0 = d && address(a,b,c,d-1);
  const d1 = d && address(a+1,b,c,d-1);
  const d2 = d && address(a,b+1,c,d-1);
  const d3 = d && address(a,b,c+1,d-1);
  for (let h = 0; h <= H; ++h) {
    // Hub and moves adjacent to the hub.
    let seen = 1 << (hub ^ path[Math.max(0,h-1)]);
    if (a || b || d) seen |= 1 << (all ^ 1 ^ path[h]);
    if (c) seen |= 1 << (all ^ 3 ^ path[h]);
    if (h) seen |= 1 << (all ^ path[Math.max(0,h-2)]);
    // Internal arm moves.
    if (b) seen |= shifted(table[b0+h],0);
    if (c) seen |= shifted(table[c0+h],0) | shifted(table[c1+h],0);
    if (d) seen |= shifted(table[d0+h],2) | shifted(table[d1+h],0)
                   | shifted(table[d2+h],0) | shifted(table[d3+h],1);
    // Internal handle moves.
    for (let r = 0; r <= h-2; ++r)
      seen |= shifted(table[here+r], path[Math.max(0,h-3-r)]);
    if (writing) {
      // Low zero bit of seen, including position 16 when all low bits are set.
      table[here+h] = 31 - Math.clz32((seen+1) & ~seen);
    } else {
      // Validate directly by both defining conditions of truncated mex.
      const g = table[here+h];
      if (g > TOP || (seen & (1<<g)) || (seen & ((1<<g)-1)) !== (1<<g)-1)
        throw new Error('Local recurrence failed at ' + [a,b,c,d,h].join(','));
    }
  }
}

// Construct a proposed table. Sort first by d, then c, b, a and h.
let built = 0;
for (let d = 0; d <= 56; ++d)
  for (let c = 0; c <= 8; ++c)
    for (let b = Math.max(0,d-35); b <= d+4 && Math.min(b,d) <= 21; ++b)
      for (let a = 0; a <= 2; ++a) {
        evaluate(a,b,c,d,true);
        ++built;
      }
check(built === CANONICAL && table.every(x => x <= TOP),'Incomplete table');

// Verify ALL rows, with simultaneous padding in the four independent coordinates.
// Nothing is written during verification.
let tested = 0;
for (let u = 0; u <= 22; ++u)
  for (let v = -37; v <= 6; ++v)
    for (let c = 0; c <= 9; ++c)
      for (let a = 0; a <= 3; ++a) {
        evaluate(a,u+Math.max(0,v),c,u+Math.max(0,-v),false);
        ++tested;
      }
check(tested === PADDED,'Incomplete boundary verification');

function value(h,n) { return table[address(0,0,0,n)+h]; }
function predicted110(n) {
  if (n === 0) return 3;
  if (n % 2) return 4;
  return n >= 14 && n % 4 === 2 ? 3 : 7;
}
for (let n = 0; n <= 35; ++n)
  check(value(110,n) === predicted110(n),'Wrong value at handle 110');
// n>=24 is represented by one of 24..35, preserving residues mod 4.
for (let h = 0; h <= H; ++h)
  for (let n = 24; n <= 35; ++n) {
    const g = value(h,n);
    if (h === 119)
      check(g === [1,TOP,1,10][n%4],'Wrong residue class at handle 119');
    else if (h !== 110)
      check(g < TOP && g === value(h,n+2),'Unexpected exception at handle ' + h);
  }

console.log('Maximum detached path value', Math.max(...path));
console.log('Canonical rows',built,'entries',built*W);
console.log('Verified rows',tested,'local identities',tested*W);
for (const h of [110,119])
  console.log('h =',h,'n = 0..35',Array.from({length:36},(_,n)=>
    value(h,n) === TOP ? '>=16' : value(h,n)).join(' '));
console.log('PASS. Least handle with a failure of eventual period two is 110 for this fork.');

// Optional raw export for independent verifiers. No header or padding.
if (process.argv.includes('--write-table')) {
  const file = require('node:path').join(__dirname, 'table.bin');
  require('node:fs').writeFileSync(file,table);
  console.log('Wrote',file);
}
