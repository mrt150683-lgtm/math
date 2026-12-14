// Exact Node-Kayles fixed-handle ray and fork search.
// T(1^h,n,1^(m-2),s), with h>=0 and s=1 or 2.
'use strict';
function bit(x){
  if (x > 31) throw Error('mex mask overflow');
  return 1<<x;
}
function mex(mask){if(mask===-1)throw Error('all nimbers below 32 present');return 31 - Math.clz32(mask^(mask+1));}
const path=[0], fork=[0,0];
for(let k=1;k<=1024;k++){
  let opts=0;
  for(let i=1;i<=k;i++)opts|=bit(path[Math.max(0,i-2)] ^ path[Math.max(0,k-i-1)]);
  path.push(mex(opts));
  if(k>1){
    opts=bit(1^path[k-2]);
    for(let i=1;i<k;i++)opts|=bit(path[Math.max(0,i-2)] ^ fork[k-i-1]);
    fork.push(mex(opts));
  }
}
function run(m,N,H,s=1){
  const rays = s===2?fork:path;
  const d=m-1,c=Array(d).fill(0),stride=H+1;
  const C=Array.from({length:N+d+1},()=>Array(d+1).fill(0));
  for(let i=0;i<C.length;i++){
    C[i][0]=1;
    for(let j=1;j<=i&&j<=d;j++) C[i][j]=C[i-1][j-1]+C[i-1][j];
  }
  function rank(){
    let x=0, t=0;
    for(let j=0;j<d;j++){
      t+=c[d-1-j];
      x+=C[t+j][j+1];
    }
    return x;
  }
  const table=new Uint8Array(stride*C[N+d][d]);
  const targets=Array.from({length:H+1},()=>[]);
  const delta=[], tail=[], first=[];
  let next=0;
  function process(){
    const row=rank();
    if(row!==next++)throw Error('ranking');
    let hub=0, detached=0, arms=0, nopts=0;
    for(let j=0;j<d;j++)if(c[j]){
      const top=j===d-1, len=top?m:j+1, g=top?rays:path;
      if(c[j]&1){
        hub ^= g[len-1];
        detached ^= g[len];
      }
      first[arms++]=g[len]^g[Math.max(0,len-2)];
      c[j]--;
      for(let r=0;r<=len-2;r++){
        if(r)c[r-1]++;
        const before=rank();
        if(before>=row) throw Error('no descent');
        if(r)c[r-1]--;
        delta[nopts]=stride*before;
        tail[nopts++]=r===len-2 ? (top?s-1:0) : g[len-3-r];
      }
      c[j]++;
    }
    const base=row*stride;
    for(let h=0;h<=H;h++){
      let opts=bit(hub^path[Math.max(0,h-1)]);
      if(h)opts|=bit(detached^path[Math.max(0,h-2)]);
      for(let j=0;j<arms;j++)opts|=bit(detached^path[h]^first[j]);
      for(let j=0;j<nopts;j++)opts|=bit(table[delta[j]+h]^tail[j]);
      for(let r=0;r<=h-2;r++)opts|=bit(table[base+r]^path[Math.max(0,h-3-r)]);
      table[base+h]=mex(opts);
    }
    if(c.slice(0,d-1).every(x=>x===0)){
      for(let h=0;h<=H;h++)targets[h].push(table[base+h]);
    }
  }
  function visit(j,left){
    if(j===d-1){c[j]=left;process();return;}
    for(let k=left;k>=0;k--){c[j]=k;visit(j+1,left-k);}
  }
  for(let n=0;n<=N;n++)visit(0,n);
  if(next*stride!==table.length)throw Error('cardinality');
  for(let h=0;h<=H;h++){
    if(targets[h][0]!==path[h+1]||targets[h][1]!==rays[h+1+m])throw Error('singleton check');
    if(s===1&&h===0&&targets[h][2]!==path[2*m+1])throw Error('two rays check');
  }
  return targets;
}
function summarize(m,N,H,s){
  const t=run(m,N,H,s);
  let worst=-1,witness=[], candidates=[];
  for(let h=0;h<=H;h++){
    let onset=0, onset4=0;
    for(let n=0;n+2<=N;n++)if(t[h][n]!==t[h][n+2])onset=n+1;
    for(let n=0;n+4<=N;n++)if(t[h][n]!==t[h][n+4])onset4=n+1;
    if(onset>worst){worst=onset;witness=[];}
    if(onset===worst)witness.push(h);
    if(onset>=N-2 && onset4<=N-7)candidates.push(h);
  }
  console.log({m,N,H,s,worst,h:witness.slice(0,4),example:t[witness[0]].join(''),candidates});
}
if(require.main===module){
  const args=process.argv.slice(2).map(Number);
  if(args.length)summarize(...args);
  else for(const [m,n,h] of [[4,40,55],[5,27,50],[6,19,40],[7,15,40],[8,13,35],[9,11,34],[10,10,31],[11,9,25],[12,8,25],[13,8,23],[14,7,23],[15,7,22]])
    for(const s of [1,2])summarize(m,n,h,s);
}
module.exports={path,fork,run,mex,bit};
