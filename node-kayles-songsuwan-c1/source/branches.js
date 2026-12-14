'use strict';
const {path,mex,bit}=require('./rays');
const sigs=[{f:0,g:0}], keys=new Map(), forests=new Map();
// f: value after removal of root alone, a: option at root,
// q: other options (resulting rooted component and nimber off it).
function graft(children){
  children=children.filter(x=>x).sort((x,y)=>x-y);
  const key=children.join(',');
  if(forests.has(key))return forests.get(key);
  let f=0,a=0;
  for(const c of children){f^=sigs[c].g;a^=sigs[c].f;}
  let moves=new Set(), mask=bit(a);
  for(let i=0;i<children.length;i++){
    const c=children[i];
    if(i&&c===children[i-1])continue;
    const child=sigs[c];
    const detached=f^child.g^child.a;
    moves.add(detached); mask|=bit(detached);
    for(const [id,x] of child.q){
      let next=children.slice();next[i]=id;
      const b=graft(next);
      moves.add(32*b+x);
      mask|=bit(sigs[b].g^x);
    }
  }
  const list=[...moves].sort((a,b)=>a-b), signature=[f,a,...list].join(':');
  if(!keys.has(signature)){
    keys.set(signature,sigs.length);
    sigs.push({f,a,g:mex(mask),q:list.map(t=>[t>>5,t&31])});
  }
  const result=keys.get(signature);
  forests.set(key,result);
  return result;
}
function closure(id){
  const seen=new Set();
  function visit(x){
    if(!x||seen.has(x))return;
    seen.add(x);
    for(const [y] of sigs[x].q)visit(y);
  }
  visit(id);
  const order=[...seen].sort((x,y)=>x-y);
  return order.map(x=>({...sigs[x],q:sigs[x].q.map(([y,c])=>[order.indexOf(y),c])}));
}
function run(types,N,H,details=false){
  const states=[],ids=[];
  const d=types.length,c=Array(d).fill(0),stride=H+1;
  const C=Array.from({length:N+d+1},()=>Array(d+1).fill(0));
  for(let i=0;i<C.length;i++){
    C[i][0]=1;
    for(let j=1;j<=i&&j<=d;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
  }
  function rank(){
    let x=0,t=0;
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
      const {f,g,a,q}=types[j];
      if(c[j]&1){hub^=f;detached^=g;}
      first[arms++]=g^a;
      c[j]--;
      for(let k=0;k<q.length;k++){
        const r=q[k][0];
        if(r>=0)c[r]++;
        const before=rank();
        if(before>=row) throw Error('no descent');
        if(r>=0)c[r]--;
        delta[nopts]=stride*before;
        tail[nopts++]=q[k][1];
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
    if(details)states.push({counts:c.slice(),detached,hub,first:first.slice(0,arms),tail:tail.slice(0,nopts),delta:delta.slice(0,nopts).map(x=>x/stride)});
    if(c.slice(0,d-1).every(x=>x===0)){
      ids.push(row);
      for(let h=0;h<=H;h++)targets[h].push(table[base+h]);
    }
  }
  function visit(j,left){
    if(j===d-1){c[j]=left;process();return;}
    for(let k=left;k>=0;k--){c[j]=k;visit(j+1,left-k);}
  }
  for(let n=0;n<=N;n++)visit(0,n);
  if(next*stride!==table.length)throw Error('cardinality');
  return details?{states,ids,table}:targets;
}
function branch(suffix){
  let id=graft([]);
  for(let i=suffix.length-1;i>=0;i--)id=graft(Array(suffix[i]).fill(id));
  return id;
}
function scan(){
  const seen=new Set(), results=[];
  function gen(id,suffix){
    if(seen.has(id))return;
    seen.add(id);
    const types=closure(id);
    const d=types.length;
    if(d>10)return;
    if(suffix.some((x,i)=>x>1&&i+1<suffix.length)){
      const N=[0,22,22,21,17,13,11,10,9,8,8][d], H=40;
      const t=run(types,N,H);
      let max=0,h0=0;
      for(let h=0;h<=H;h++){
        let onset=0,onset4=0;
        for(let n=0;n+2<=N;n++)if(t[h][n]!==t[h][n+2])onset=n+1;
        for(let n=0;n+4<=N;n++)if(t[h][n]!==t[h][n+4])onset4=n+1;
        if(onset>max){max=onset;h0=h;}
        if(onset>=N-2&&onset4<=N-6)console.log('Candidate',suffix.join(''),h,t[h].join(','));
      }
      results.push({suffix:suffix.join(''),d,N,max,h:h0,v:t[h0].join(',')});
    }
    if(d>=8||suffix.length>=7)return;
    for(let k=1;k<=(suffix.length?4:2);k++){
      gen(graft(Array(k).fill(id)),[k,...suffix]);
    }
  }
  gen(graft([]),[]);
  console.log(results.length,results.filter(x=>x.max>=6).sort((a,b)=>b.max-a.max).slice(0,20));
}
if(require.main===module){
  if(process.argv.length===2)scan();
  else if(process.argv[2]==='--witness'){
    // Exact, untruncated recurrence over all ordinary and fork arm counts
    // summing to at most 21, with handles 0..98. No count reductions.
    const types=closure(branch([1,1,1,2]));
    const {states,table}=run(types,21,98,true);
    for(const [b,expected] of [[12,17],[10,19]]){
      const sought=[0,b,2,7];
      const row=states.findIndex(s=>s.counts.join(',')===sought.join(','));
      if(row<0||table[row*99+98]!==expected)throw Error('Exact witness failed');
      console.log('F('+sought.join(',')+';98) =',table[row*99+98]);
    }
  }
  else{
    let [, ,s,n,h]=process.argv;
    const types=closure(branch([...s].map(Number)));
    const t=run(types,Number(n),Number(h));
    console.log('dimensions',types.length,'nimbers',t[h].join(','));
  }
}
module.exports={graft,closure,run,branch};
