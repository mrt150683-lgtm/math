// Standalone, uncapped dynamic programming for normal-play Node-Kayles.
// The hub has one long path of h edges, n forks and a,b,c ordinary arms
// of lengths 1,2,3. A fork is four stem vertices and two leaves at its tip.
'use strict';
const assert = require('node:assert/strict');

function solve(N,H) {
  assert(Number.isInteger(N) && N>=0 && Number.isInteger(H) && H>=0 && H<=230);
  const paths = [0], seen = new Int32Array(256);
  for (let h=1; h<=H+4; ++h) {
    const opts = new Set();
    for (let j=1; j<=h; ++j)
      opts.add(paths[Math.max(0,j-2)] ^ paths[Math.max(0,h-j-1)]);
    let g=0;
    while (opts.has(g)) ++g;
    paths.push(g);
  }

  // Unattached forks with 1,2,3,4 stem vertices. Use literal neighborhoods.
  function fork(k) {
    const nb=Array.from({length:k+2}, (_,i)=>1<<i);
    for (let i=1;i<k+2;++i) {
      const p=Math.min(i-1,k-1);
      nb[i]|=1<<p;
      nb[p]|=1<<i;
    }
    function evaluate(mask) {
      const opts = new Set();
      for (let i=0;i<nb.length;++i)
        if(mask&(1<<i)) opts.add(evaluate(mask&~nb[i]));
      let g=0;
      while (opts.has(g)) ++g;
      return g;
    }
    return evaluate((1<<nb.length)-1);
  }
  const [F1,F2,F3,F4]=[1,2,3,4].map(fork);
  const stride=H+1;
  // Enumerate by total number of branches, then nested partial sums.
  const rank=(n,a,b,c)=>{
    const d=n+a+b+c, e=d-a, f=e-b;
    return stride*((d+3)*(d+2)*(d+1)*d/24+(e+2)*(e+1)*e/6+(f+1)*f/2+n);
  };
  const G=new Uint8Array(rank(0,N+1,0,0));
  for(let d=0;d<=N;d++)for(let e=0;e<=d;e++)for(let f=0;f<=e;f++)for(let n=0;n<=f;n++){
    const a=d-e,b=e-f,c=f-n;
    const base=rank(n,a,b,c);
    const noHub=(a%2)*paths[1]^(b%2)*paths[2]^(c%2)*paths[3]^(n%2)*F4;
    const pickHub=(b%2)*paths[1]^(c%2)*paths[2]^(n%2)*F3;
    const short=[];
    for (let j=1;j<=3;j++) {
      if (![a,b,c][j-1]) continue;
      for (let i=2;i<=j;++i)
        short.push([rank(n,a+(i===3),b-(j===2),c-(j===3)),paths[Math.max(0,j-i-1)]]);
    }
    if (n) {
      short.push([rank(n-1,a,b,c),F1]);   // second stem vertex
      short.push([rank(n-1,a+1,b,c),0]); // third, leaves two isolated vertices
      short.push([rank(n-1,a,b+1,c),0]); // fourth, both leaves removed
      short.push([rank(n-1,a,b,c+1),1]); // leaf, leaves its sibling isolated
    }
    for(const [s] of short) assert(s<base);
    for(let h=0;h<=H;h++) {
      const mark=base+h+1;
      seen[pickHub ^ paths[Math.max(0,h-1)]]=mark;
      if(h) seen[noHub ^ paths[Math.max(0,h-2)]]=mark;
      const gone=noHub ^ paths[h];
      if(n) seen[gone ^ F4 ^ F2]=mark;
      if(a) seen[gone ^ paths[1]]=mark;
      if(b) seen[gone ^ paths[2]]=mark;
      if(c) seen[gone ^ paths[3] ^ paths[1]]=mark;
      for(const [s,x] of short) seen[G[s+h]^x]=mark;
      for(let j=2;j<=h;++j)
        seen[G[base+j-2]^paths[Math.max(0,h-j-1)]]=mark;
      let value=0;
      while(seen[value]===mark) value++;
      G[base+h]=value;
    }
  }
  return {at:(n,h,a=0,b=0,c=0)=>G[rank(n,a,b,c)+h],count:G.length};
}

if (require.main===module) {
  const N=Number(process.argv[2]||42),H=Number(process.argv[3]||119);
  const {at,count}=solve(N,H);
  console.log('positions',count);
  for(let h=0;h<=H;++h) {
    const seq=Array.from({length:N+1},(_,n)=>at(n,h));
    const last=p=>{for(let i=N-p;i>=0;--i)if(seq[i+p]!==seq[i])return i;return -1;};
    if(h===110 || h===119 || last(2)>=N-12)
      console.log('h',h,'last_tested_lag2_mismatch',last(2),'last_tested_lag4_mismatch',last(4),'G',seq.join(' '));
  }
}
module.exports={solve};
