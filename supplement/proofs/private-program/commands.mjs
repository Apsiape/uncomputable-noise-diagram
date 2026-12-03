// Executable guarded commands. The manifest, operands, vote and schedules are independent of the subject.
export const messages = 'X I0 I1 I2 O0 O1 O2 ML MR V0 V1 Y J0 J1 J2'.split(' ');
export const fields = messages.flatMap(m => [[m+'.h','token'],[m+'.b',1],[m+'.t','token']]);
for (let j=0;j<3;j++) fields.push(['tag'+j,3],['nz'+j,1],['bad'+j,1]);
fields.push(['seed','token'],['out.b',1],['out.t','token'],['mem','word'],['mem.t','token'],['pc',24]);
for (const r of ['a','b','c']) fields.push([r,'word'],[r+'.t','token']);
export const names=fields.map(([n])=>n);
export const odd=new Set(fields.filter(([,w])=>w==='token').map(([n])=>n));
export const blank=()=>Object.fromEntries(names.map(n=>[n,0n]));
export const reflect=f=>Object.fromEntries(names.map(n=>[n,odd.has(n)?-f[n]:f[n]]));
export function body(file,W) {
  const result=[];
  for (const [name,width] of fields.slice(1)) {
    if (width==='token') result.push([0n,file[name]]);
    else for(let j=0;j<Number(width==='word'?W:width);j++) result.push([(file[name]>>BigInt(j))&1n,0n]);
  }
  return result;
}
export const ops='lit lda ldb ldc sta read emit rom alu jz jump stop'.split(' ');
export const emits=['out.b','out.t','seed'];
export const alunames='add and or xor not shl1 shr1 eq lt tokEq mux voteT join'.split(' ');
export const vote=(a,b,c)=>a===b||a===c?a:b===c?b:a;
const even=w=>[w,0n];
export function operate(j,[a,s],[b,t],[c,u],W) {
  const mask=(1n<<W)-1n;
  switch(j) {
    case 0:return even((a+b)&mask); case 1:return even(a&b); case 2:return even(a|b);
    case 3:return even(a^b); case 4:return even(mask^a); case 5:return even((a*2n)&mask);
    case 6:return even(a/2n); case 7:return even(BigInt(a===b)); case 8:return even(BigInt(a<b));
    case 9:return even(BigInt(s===t)); case 10:return a===0n?[c,u]:[b,t];
    case 11:return [0n,vote(s,t,u)]; case 12:return [a,t];
    default:throw Error('undefined ALU');
  }
}
export function column(rows,i,j) {
  if(j>1n) return 0n;
  if(i>=BigInt(rows.length)) return j===0n?11n:0n;
  return BigInt(rows[Number(i)][Number(j)]);
}
export function spans(P0,E) {
  const plan=[];
  function add(op,count=1n,more={}) {plan.push({op,count,...more})}
  function route(dir,src,dst,dist,bank) {
    const data={dir,src,dst,dist,bank};
    if (!dist) add('local',1n,data);
    else {add('inject',1n,data);add('shift',BigInt(Math.abs(dist))*P0,data);add('receive',1n,data)}
  }
  add('empty');
  for(let s=-1;s<=1;s++) for(let f=1;f<=3;f++) route('in',f,2+s,2+s-f-5*s,'I'+(f-1));
  add('vote');add('validate',P0);
  for (const f of [1,3]) route('gather',f,2,2-f,f===1?'I0':'I2');
  add('init');add('load');add('loadShift',2n);add('eval',E);add('spread',P0);add('form');
  for(let f=0;f<5;f++) route('out',2,f,f-2);
  return plan;
}
export function clockCommand(t,g) {
  if(t===g.T-1n)return {op:'ballot'};
  if(t%g.d0!==g.d0-1n)return {op:'hold'};
  for(let rep=0;rep<3;rep++){
    const origin=g.rep0+BigInt(rep)*(g.P+g.C);
    let index=t/g.d0-origin;
    if(index<0n||index>=g.C)continue;
    for(const span of g.plan){if(index<span.count)return {...span,rep};index-=span.count}
  }
  return {op:'hold'};
}
const hom=(a,b)=>!!a&&!!b&&a.tau===b.tau;
export const linked=(a,b,g)=>hom(a,b)&&(a.pi+1n===b.pi||
  (2n*a.pi>g.P&&2n*b.pi<g.P&&(b.pi-a.pi-1n)%g.P===0n));
export const strict=(a,b,g)=>hom(a,b)&&0n<=a.pi&&b.pi<g.P&&a.pi+1n===b.pi;
export const central=(a,g)=>!!a&&2n*g.P0<=a.pi&&a.pi<3n*g.P0;
const pair=(f,n)=>[f[n],f[n+'.t']];
function writePair(dst,n,v){dst[n]=v[0];dst[n+'.t']=v[1]}
// C8. Source intents, with source-local effects independent of delivery.
export function intent(f,p,g,rows) {
  const write={};
  if(!central(p,g)||f.pc<2n)return {write};
  const pc=f.pc, instr=ops[Number(column(rows,pc,0n))], imm=column(rows,pc,1n);
  let a=pair(f,'a'),b=pair(f,'b'),c=pair(f,'c');
  const target=['lda','ldb','ldc','sta'].includes(instr)?imm:['read','emit'].includes(instr)?b[0]:p.pi;
  if(target!==p.pi)return {write,direction:target<p.pi?-1:1,pc,a,b,c};
  let after=pc+1n;
  switch(instr) {
    case 'stop':return {write};
    case 'lit':a=even(imm);break;
    case 'lda':a=pair(f,'mem');break;case 'ldb':b=pair(f,'mem');break;case 'ldc':c=pair(f,'mem');break;
    case 'sta':writePair(write,'mem',a);break;
    case 'read':{const n=names[Number(imm)];a=odd.has(n)?[0n,f[n]]:even(f[n]);break}
    case 'emit':{const n=emits[Number(imm)];write[n]=n==='out.b'?a[0]%2n:a[1];break}
    case 'rom':a=even(column(rows,a[0],b[0]));break;
    case 'alu':a=operate(Number(imm),a,b,c,g.W);break;
    case 'jz':if(a[0]===0n)after=imm;break;
    case 'jump':after=imm;break;
  }
  return {write,direction:0,pc:after,a,b,c};
}
export function command(pub,files,live,g,rows){
  const [left,center,right]=pub;
  if(!live||!center)return blank(); // C1. Result mask / birth.
  const old=files[1],out={...old},s=clockCommand(center.tau,g);
  const fifth=center.pi<0n||center.pi>=g.P?-1:Number(center.pi/g.P0);
  const copy=(to,f,from)=>{for(const e of ['h','b','t'])out[to+'.'+e]=f?.[from+'.'+e]??0n};
  const ballot=(dst,src)=>{for(const e of ['h','b','t'])out[dst+'.'+e]=vote(...[0,1,2].map(i=>old[src+i+'.'+e]))};
  if(s.op==='ballot'){Object.assign(out,blank());ballot('X','O');return out} // C2
  const bank='O'+s.rep;
  if(s.op==='empty')copy(bank,null); // C3
  if(s.dir){ // C4. Every transfer uses old values.
    const lane=s.dir==='gather'?'V1':s.dist<0?'ML':'MR';
    const payload={in:'X',gather:'V0',out:'Y'}[s.dir];
    const dest=s.dir==='out'?bank:s.bank;
    if(s.op==='local'&&fifth===s.dst)copy(dest,old,payload);
    if(s.op==='inject')copy(lane,fifth===s.src?old:null,payload);
    if(s.op==='shift')copy(lane,s.dist>0?(linked(left,center,g)?files[0]:null):(linked(center,right,g)?files[2]:null),lane);
    if(s.op==='receive'&&fifth===s.dst)copy(dest,old,lane);
  }
  if(s.op==='vote'&&[1,2,3].includes(fifth))ballot('V0','I'); // C5
  if(s.op==='init'){ // C6
    for(const n of names.slice(names.indexOf('J0.h')))out[n]=0n;
    copy('Y',null);
    if(fifth===2){
      const letters=[center.inputs[0],center.validationLetter[0],center.inputs[2]];
      for(let i=0;i<3;i++){
        copy('J'+i,old,['I0','V0','I2'][i]);
        out['tag'+i]=BigInt(letters[i]?.[0]??0);out['nz'+i]=BigInt(!!letters[i]?.[1]);
        out['bad'+i]=BigInt([center.invalid,...center.validationBit][i]);
      }
    }
    out.pc=center.pi===g.u?2n:0n;
  }
  if(s.op==='eval'){ // C7-C8
    const intents=pub.map((p,i)=>intent(files[i],p,g,rows));
    Object.assign(out,intents[1].write);
    const win=[1,0,2].find(i=>central(center,g)&&intents[i].direction===1-i&&
      (i===1||(i===0?strict(left,center,g):strict(center,right,g))));
    const h=intents[win];out.pc=h?.pc??0n;
    for(const n of ['a','b','c'])writePair(out,n,h?.[n]??[0n,0n]);
  }
  if(s.op==='spread'&&fifth===2&&center.pi!==g.u){ // C9
    const i=center.pi<g.u?2:0;
    out.seed=central(pub[i],g)&&(i===2?strict(center,right,g):strict(left,center,g))?files[i].seed:0n;
  }
  if(s.op==='form'){ // C10
    copy('Y',null);
    if(fifth===2&&center.invalid){
      out['Y.h']=old.seed;
      if(center.pi>=g.sStart&&center.pi<g.sStart+g.L){out['Y.b']=old['out.b'];out['Y.t']=old['out.t']}
    }
  }
  return out; // C11. Every unassigned field holds.
}
