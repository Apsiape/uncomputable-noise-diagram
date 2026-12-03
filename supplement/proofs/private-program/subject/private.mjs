import {zeroFile,slots,ports,privilegedPorts,operations,alus,alu} from './layout.mjs';
import {build,literal} from './program.mjs';
export const code=build();
export const table=g=>code.rows.map(([op,arg])=>[BigInt(op),literal(arg,g)]);
const zero=()=>[0n,0n];
const load=(s,n)=>slots[ports.indexOf(n)].width==='odd'?[0n,s[n]]:[s[n],0n];
const reg=(s,n)=>[s[n],s[n+'.t']];
const store=(s,n,v)=>{s[n]=v[0];s[n+'.t']=v[1]};
export function column(rows,i,j){const row=rows[Number(i)];return j===0n?(row?.[0]??11n):j===1n?(row?.[1]??0n):0n}
export function cpu(s,pi,g,rows){
  const writes={},pc=s.pc;
  if(pc<2n)return {writes};
  const op=operations[Number(column(rows,pc,0n))],arg=column(rows,pc,1n);
  const regs={a:reg(s,'a'),b:reg(s,'b'),c:reg(s,'c')};
  const target=['lda','ldb','ldc','sta'].includes(op)?arg:['read','emit'].includes(op)?regs.b[0]:pi;
  if(target!==pi)return {writes,pc,regs,move:target>pi?1:-1};
  let next=pc+1n;
  switch(op){
    case 'stop':return {writes};
    case 'lit':regs.a=[arg,0n];break;
    case 'lda':case 'ldb':case 'ldc':regs[op[2]]=reg(s,'mem');break;
    case 'sta':store(writes,'mem',regs.a);break;
    case 'read':regs.a=load(s,ports[Number(arg)]);break;
    case 'emit':{const n=privilegedPorts[Number(arg)];writes[n]=n==='out.b'?regs.a[0]&1n:regs.a[1];break}
    case 'alu':regs.a=alu(alus[Number(arg)],regs.a,regs.b,regs.c,g.W);break;
    case 'rom':regs.a=[column(rows,regs.a[0],regs.b[0]),0n];break;
    case 'jump':next=arg;break;
    case 'jz':if(!regs.a[0])next=arg;break;
  }
  return {writes,pc:next,regs,move:0};
}
const scalar=(site,n)=>BigInt(site?.[n]??0);
const mid=(a,g)=>!!a&&a.pi>=2n*g.P0&&a.pi<3n*g.P0;
const strict=(a,b,g)=>!!a&&!!b&&a.tau===b.tau&&a.pi>=0n&&b.pi<g.P&&b.pi===a.pi+1n;
const bon=(a,b,g)=>!!a&&!!b&&a.tau===b.tau&&(b.pi===a.pi+1n||
  (a.pi>g.P/2n&&b.pi<g.P/2n&&(b.pi-a.pi-1n)%g.P===0n));
export function privateTick(pub,files,liveResult,clock,g,rows){
  if(!liveResult||!pub[1])return zeroFile();
  const s=files.map((v,i)=>pub[i]?v:zeroFile()), [l,c,r]=pub, old=s[1];let out={...old};
  const {op,program,repetition}=clock.decode(c.tau);
  const fifth=c.pi<0n||c.pi>=g.P?-1:Number(c.pi/g.P0);
  const msg=(to,src,from)=>{for(const e of ['h','b','t'])out[to+'.'+e]=src?src[from+'.'+e]:0n};
  const vote=(to,from)=>{for(const e of ['h','b','t']){
    const [a,b,c]=[0,1,2].map(i=>old[from+i+'.'+e]);out[to+'.'+e]=b===c?b:a}};
  if(op==='ballot'){out=zeroFile();vote('X','O');return out}
  if(!program)return out;
  const {route,op:p,direction}=program;
  const bank='O'+repetition;
  if(p==='empty_output')msg(bank,null);
  if(p==='route_local'&&fifth===route.dest)msg(direction==='input'?'I'+route.bank:bank,old,direction==='input'?'X':'Y');
  if(p==='inject'||p==='shift'||p==='overwrite'){
    const gather=direction==='gather',lane=gather?'V1':route.k<0?'ML':'MR';
    if(p==='inject')msg(lane,fifth===route.source?old:null,gather?'V0':direction==='input'?'X':'Y');
    if(p==='shift'){const src=route.k>0?(bon(l,c,g)?s[0]:null):(bon(c,r,g)?s[2]:null);msg(lane,src,lane)}
    if(p==='overwrite'&&fifth===route.dest)msg(gather?(route.source===1?'I0':'I2'):direction==='input'?'I'+route.bank:bank,old,lane);
  }
  if(p==='vote_validate'&&fifth>=1&&fifth<=3)vote('V0','I');
  if(p==='init_tape'){
    for(const f of slots.slice(slots.findIndex(f=>f.name==='J0.h')))out[f.name]=0n;
    msg('Y',null);
    const items=[c.inputs[0],c.validationLetter[0],c.inputs[2]],bits=[c.invalid,...c.validationBit];
    for(let j=0;j<3;j++){
      msg('J'+j,fifth===2?old:null,['I0','V0','I2'][j]);
      if(fifth===2){out['tag'+j]=BigInt(items[j]?.[0]??0);out['nz'+j]=BigInt(!!items[j]?.[1]);out['bad'+j]=BigInt(bits[j])}
    }
    if(c.pi===g.u)out.pc=2n;
  }
  if(p==='eval'){
    const req=pub.map((a,i)=>mid(a,g)&&a.tau===c.tau?cpu(s[i],a.pi,g,rows):{writes:{}});
    Object.assign(out,req[1].writes);
    let win;
    if(mid(c,g))win=[[1,0,true],[0,1,strict(l,c,g)],[2,-1,strict(c,r,g)]].find(([i,dx,ok])=>ok&&req[i].move===dx);
    const h=win&&req[win[0]];out.pc=h?.pc??0n;
    for(const n of ['a','b','c'])store(out,n,h?.regs[n]??zero());
  }
  if(p==='result_flag'&&fifth===2&&c.pi!==g.u)
    out.seed=c.pi<g.u?(mid(r,g)&&strict(c,r,g)?s[2].seed:0n):(mid(l,g)&&strict(l,c,g)?s[0].seed:0n);
  if(p==='form_result'){
    msg('Y',null);if(fifth===2&&scalar(c,'invalid')){
      out['Y.h']=old.seed;
      if(c.pi>=g.sStart&&c.pi<g.sStart+g.L){out['Y.b']=old['out.b'];out['Y.t']=old['out.t']}
    }
  }
  return out;
}
export function serialized(s,fallbackW){
  const a=[];for(const f of slots){if(f.name==='X.h')continue;
    if(f.width==='odd'){a.push([0n,s[f.name]]);continue}
    const w=f.width==='W'?fallbackW:BigInt(f.width);
    for(let i=0n;i<w;i++)a.push([(s[f.name]>>i)&1n,0n]);
  }return a;
}
export function physicalPort(token,oldSpin,raw){return [Number(token!==0n), token|| (raw?-oldSpin:oldSpin)]}

