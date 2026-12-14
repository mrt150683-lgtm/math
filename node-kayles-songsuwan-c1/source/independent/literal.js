// Direct graph solver, independent of the branch decomposition.
'use strict';
const assert=require('node:assert/strict');
const {solve}=require('./forks');

function literal(n,h,a,b,c) {
  const adj=[1];
  function add(parent) {
    const v=adj.length;
    assert(v<=29);
    adj.push((1<<v)|(1<<parent));
    adj[parent]|=1<<v;
    return v;
  }
  function path(k) {
    let p=0;
    for(let i=0;i<k;++i)p=add(p);
    return p;
  }
  path(h);
  for(let i=0;i<n;++i){const p=path(4);add(p);add(p)}
  for(let i=0;i<a;++i)path(1);
  for(let i=0;i<b;++i)path(2);
  for(let i=0;i<c;++i)path(3);
  const cache=new Map();
  function mex(mask) {
    if(cache.has(mask))return cache.get(mask);
    let choices=0;
    for(let k=0;k<adj.length;++k)if(mask&(1<<k))
      choices|=1<<mex(mask&~adj[k]);
    const g=31-Math.clz32(~choices&(choices+1));
    cache.set(mask,g);
    return g;
  }
  const mask=(1<<adj.length)-1;
  return {
    value:mex(mask),
    followers:new Set(adj.map(neighborhood=>mex(mask&~neighborhood)))
  };
}

const {at}=solve(9,12);
// A path with j vertices is a bare hub and a handle of j-1 vertices.
const path=[0];
for(let j=1;j<=12;j++)path[j]=at(0,j-1);

// Direct transcription of Fork.opts. The uncapped solver supplies the
// exact values of the smaller positions. Multiplicities do not affect mex.
function options(a,b,c,d,h) {
  const off=a%2 ^ b%2 ^ (2*(c%2));
  const hub=b%2 ^ c%2 ^ (3*(d%2));
  const opts=[hub ^ path[Math.max(0,h-1)]];
  if(h)opts.push(off ^ path[Math.max(0,h-2)]);
  if(a||b||d)opts.push(off ^ 1 ^ path[h]);
  if(c)opts.push(off ^ 3 ^ path[h]);
  if(b)opts.push(at(d,h,a,b-1,c));
  if(c)opts.push(at(d,h,a,b,c-1),at(d,h,a+1,b,c-1));
  if(d)opts.push(at(d-1,h,a,b,c) ^ 2,at(d-1,h,a+1,b,c),
                 at(d-1,h,a,b+1,c),at(d-1,h,a,b,c+1) ^ 1);
  for(let r=0;r<h-1;r++)opts.push(at(d,r,a,b,c) ^ path[Math.max(0,h-3-r)]);
  return new Set(opts);
}

let tested=0;
for(let n=0;n<=3;n++)for(let h=0;h<=12;h++)for(let a=0;a<=4;a++)
for(let b=0;b<=4;b++)for(let c=0;c<=4;c++) {
  if(6*n+h+a+2*b+3*c>19||n+a+b+c>9)continue;
  const {value,followers}=literal(n,h,a,b,c);
  const label=JSON.stringify({n,h,a,b,c});
  assert.equal(at(n,h,a,b,c),value,'Grundy value mismatch at '+label);
  assert.deepEqual(options(a,b,c,n,h),followers,'Follower set mismatch at '+label);
  ++tested;
}
assert.equal(tested,1454);
console.log('Literal graph comparisons:',tested,'Grundy values matched.');
console.log('Literal graph comparisons:',tested,'sets of follower Grundy values matched.');
