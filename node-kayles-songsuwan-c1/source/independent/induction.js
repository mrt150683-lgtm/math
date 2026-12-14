// Normal play Node-Kayles. Run with Node >=18. No input files or dependencies.
// h edges to the hub, d identical arms with four stem vertices and two
// terminal leaves, and a,b,c ordinary arms of length one, two, three.
'use strict';
const assert=require('node:assert/strict');

const H=119, T=H+1, LOW=16;
const cap=(x,k,m)=>x<k ? x : k+(x-k)%m;
const pos=v=>Math.max(0,v);
const split=(a,c,u,v)=>[a,u+pos(v),c,u+pos(-v)];

// Every successor keeping the hub changes a,c,u by at most one and v by
// at most two. In (u,v) coordinates a change (db,dd) gives
//   du = min(max(v,0)+db, max(-v,0)+dd),  dv = db-dd.
// Thus du depends only on the region v<=-2, v=-1,0,1 or v>=2.
// Keeping one or two extra boundary values on the inward side of every
// periodic interval preserves the canonical index of every successor.
// Periods are even, so the detached xors survive. The padded reduction
// preserves zeros and signs, hence exactly the same move types exist.
function rows(pad) {
  const list=[];
  for(let a=0;a<3+pad;a++)
    for(let c=0;c<9+pad;c++)
      for(let u=0;u<22+pad;u++)
        for(let v=-35-2*pad;v<=4+2*pad;v++)
          list.push(split(a,c,u,v));
  return list;
}
function index(a,b,c,d) {
  const v=b-d;
  const w=v>=0 ? cap(v,3,2) : -cap(-v,24,12);
  return (((cap(a,1,2)*9+cap(c,7,2))*22+cap(Math.min(b,d),14,8))*40+w+35)*T;
}

// x is a bitset of available options. Its first missing low bit is the
// clipped mex, with 16 returned when all sixteen low bits are set.
function mex(x) {
  const bit=(~x & (x+1)) & 65535;
  return bit===0 ? LOW : 31-Math.clz32(bit);
}
const P=[0];
for(let h=1;h<=H;h++) {
  const values=new Set();
  for(let j=0;j<h;j++) values.add(P[pos(j-1)]^P[pos(h-2-j)]);
  let x=0;
  while(values.has(x))x++;
  assert(x<LOW);
  P.push(x);
}
// Bare forks with 1,2,3,4 stem vertices have values 2,1,3,0.
// See the literal graph computation in forks.js.
const representatives=rows(0);
representatives.sort(([a,b,c,d],[A,B,C,D])=>d-D||c-C||b-B||a-A);
const padded=rows(1);
assert.equal(representatives.length,23760);
assert.equal(padded.length,40480);
const db=new Uint8Array(T*representatives.length).fill(255);

// Cross-check the padding argument without evaluating any Grundy values.
// For each padded representative increase each saturated coordinate once
// by its period, testing all enabled successor indices and detached data.
// The check persists for further repetitions: signs stay fixed in the two
// unbounded v regions, and a move cannot cross the whole padding interval.
function signature([a,b,c,d]) {
  const result=[index(a,b,c,d)];
  for(const t of [a,b,c,d]) result.push(t===0?-1:t%2);
  if(b)result.push(index(a,b-1,c,d));
  if(c)result.push(index(a,b,c-1,d),index(a+1,b,c-1,d));
  if(d)result.push(index(a,b,c,d-1),index(a+1,b,c,d-1),
                   index(a,b+1,c,d-1),index(a,b,c+1,d-1));
  return result.join(',');
}
let signatures=0;
for(const row of padded) {
  const [a,b,c,d]=row, u=Math.min(b,d), v=b-d;
  const compare=r=>{
    assert.equal(signature(r),signature(row));
    signatures++;
  };
  if(a>=2)compare(split(a+2,c,u,v));
  if(c>=8)compare(split(a,c+2,u,v));
  if(u>=15)compare(split(a,c,u+8,v));
  if(v>=5)compare(split(a,c,u,v+2));
  if(v<=-26)compare(split(a,c,u,v-12));
}
console.log('Verified',signatures,'outward shifts of padded move signatures.');

// Build and then test the recurrence. The validation pass reads only
// the final table, even when a transition stays in the same row.
function checkRow(row,build) {
  const [a,b,c,d]=row, id=index(a,b,c,d);
  const lower=[];
  if(b) lower.push([index(a,b-1,c,d),0]);
  if(c) lower.push([index(a,b,c-1,d),0],[index(a+1,b,c-1,d),0]);
  if(d) lower.push([index(a,b,c,d-1),2],[index(a+1,b,c,d-1),0],
                   [index(a,b+1,c,d-1),0],[index(a,b,c+1,d-1),1]);
  if(build) assert.equal(db[id],255);
  for(const [target] of lower) assert(db[target+H]<=LOW);
  const deleteHub=(b&1)^(c&1)^((d&1)*3);
  const dropHub=(a&1)^(b&1)^((c&1)*2);
  for(let h=0;h<=H;h++) {
    let opts=1<<(deleteHub^P[pos(h-1)]);
    if(h) opts|=1<<(dropHub^P[pos(h-2)]);
    const base=dropHub^P[h];
    if(a||b||d) opts|=1<<(base^1);
    if(c) opts|=1<<(base^3);
    // Only low bits affect mex up to 16. A high class xored with a
    // number below 16 still gives an index between 16 and 31.
    for(const [target,z] of lower) opts|=1<<(db[target+h]^z);
    for(let j=0;j<=h-2;j++) opts|=1<<(db[id+j]^P[pos(h-3-j)]);
    const g=mex(opts);
    if(build) db[id+h]=g;
    else if(g!==db[id+h]) {
      throw Error('recurrence mismatch at '+JSON.stringify({a,b,c,d,h,g,stored:db[id+h]}));
    }
  }
}

for(const r of representatives)checkRow(r,true);
assert(!db.includes(255));
for(const r of padded)checkRow(r,false);
console.log('Verified',db.length,'clipped entries and',T*padded.length,'local recurrence identities.');

// An incorrect period-two entry in place of the first drop must fail.
const damaged=[0,0,0,14], key=index(...damaged)+110;
assert.equal(db[key],3);
db[key]=7;
assert.throws(()=>checkRow(damaged,false),/recurrence mismatch/);
db[key]=3;
checkRow(damaged,false);
console.log('Negative control rejected at h=110, n=14 after replacing 3 by 7.');

// With a=b=c=0, the table is 12-periodic in n starting at 24.
// Testing a whole period proves the assertions about the infinite tail.
for(let h=0;h<=H;h++) {
  const g=n=>db[index(0,0,0,n)+h];
  const first=p=>{
    let start=0;
    for(let i=0;i<36;i++) if(g(i)!==g(i+p))start=i+1;
    return start<=24 ? start : Infinity;
  };
  if(h<110) {
    assert(first(2)<=24);
    for(let n=24;n<36;n++)assert(g(n)<LOW);
  }
  if(h===110||h===119) {
    for(let n=0;n<36;n++) {
      const expected=h===110
        ? n===0 ? 3 : n%2 ? 4 : n>=14&&n%4===2 ? 3 : 7
        : n===0 ? 3 : n%2===0 ? 1 : n===1 ? 2 : n===3 ? 9 :
          n===9 || n>=15&&n%4===3 ? 10 : LOW;
      assert.equal(g(n),expected);
    }
    assert.equal(first(2),Infinity);
    assert.equal(first(4),h===110?11:12);
    console.log({h,period:4,first:first(4),clipped:h===119});
  }
}
console.log('Lag two holds eventually with exact tail values for every 0 <= h < 110.');
