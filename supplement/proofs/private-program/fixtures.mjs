import {supp} from './subject-loader.mjs';
import {body,blank,fields,names,odd,spans} from './commands.mjs';
const {packetCodec}=await import(new URL('packet-machine.mjs',supp));
const {makeClock}=await import(new URL('native-machine.mjs',supp));
export const clock=makeClock(12n,{q:4n,A:8n,B:2n,v:8n,J0:2n,evaluatorSteps:123n});
const {P0,P,T,M,H0,d0,C,evaluatorSteps}=clock;
export const W=48n;
export const codec=packetCodec({P0,T,M,Q:44392,F:10368,K:9,width:32});
const L=BigInt(body(blank(),W).length),J=BigInt(codec.bodyLength);
export const g={P0,P,T,M,H0,d0,C,evaluatorSteps,W,L,J,u:P/2n,rep0:clock.sc/d0+4n*clock.w**6n,
  pStart:2n*P0+codec.start,sStart:2n*P0+(P0-L)/2n,piBias:11n*P/10n,plan:spans(P0,evaluatorSteps)};
for(const [n,size] of Object.entries({T,Prange:16n*P0,Q:44392n,F:10368n,bit:2n,counter:M+1n})){
  g['size_'+n]=size;g['len_'+n]=BigInt((size-1n).toString(2).length);
}
export function generator(initial){
  let state=initial>>>0;
  function next(){
    state=(state+0x9e3779b9)>>>0;
    let x=Math.imul(state^(state>>>16),0x21f0aaad);
    x=Math.imul(x^(x>>>15),0x735a2d97);
    return (x^(x>>>15))>>>0;
  }
  return n=>{
    const size=Math.floor(2**32/n);let x;
    do{x=next()}while(x>=size*n);
    return Math.floor(x/size);
  };
}
export function randomFile(draw){
  return Object.fromEntries(fields.map(([n,w])=>[n,w==='token'?BigInt(draw(3)-1):
    w==='word'?(BigInt(draw(65536))<<32n)+BigInt(draw(2**32)):BigInt(draw(2**w))]));
}
export function makeCase(id,tau,pos=g.u) {
  const seed=[...id].reduce((s,c)=>Math.imul(16777619,s^c.charCodeAt(0))>>>0,2166136261);
  const draw=generator(seed);
  const pub=[-1n,0n,1n].map(dx=>{
    const p=codec.defaultState();p.pi=pos+dx;p.tau=tau;p.invalid=draw(2);p.validationBit=[draw(2),draw(2)];
    for(const list of ['inputs','validationLetter'])p[list]=p[list].map(()=>draw(4)?[1+draw(5),BigInt(draw(3))]:null);
    return p;
  });
  return {id,pub,files:pub.map(()=>randomFile(draw))};
}
export function dateOf(index,rep=0,tail=false){
  const elapsed=g.plan.slice(0,index).reduce((x,s)=>x+s.count,0n);
  return (g.rep0+BigInt(rep)*(C+P)+elapsed+(tail?g.plan[index].count:1n))*d0-1n;
}
export function prepare(q){
  const packets=q.pub.map(p=>codec.packBody(p));
  const flags=[false,false,false];
  q.edit?.(packets,flags);
  const pub=packets.map((pkt,i)=>codec.unpackBody(pkt,flags[i]).value);
  const tape=Array.from({length:names.length},()=>new Map());
  const put=(n,pos,v)=>tape[names.indexOf(n)].set(Number(pos),odd.has(n)?[0n,v]:[v,0n]);
  for(let i=0;i<3;i++){
    put('J'+i+'.h',g.u,q.files[i]['X.h']);put('bad'+i,g.u,BigInt(flags[i]));
    packets[i].forEach(([tag,w],j)=>{
      put('tag'+i,g.pStart+BigInt(j),BigInt(tag));put('nz'+i,g.pStart+BigInt(j),BigInt(w!==0n));
    });
    body(q.files[i],W).forEach(([b,t],j)=>{
      put('J'+i+'.b',g.sStart+BigInt(j),b);put('J'+i+'.t',g.sStart+BigInt(j),t);
    });
  }
  return {pub,read:(n,p)=>tape[n].get(p)??[0n,0n]};
}
export function unpackOutput(out){
  const file=blank();file['X.h']=out.get(Number(g.u))?.[2]??0n;
  let pos=Number(g.sStart);
  for(const [n,width] of fields.slice(1)){
    if(width==='token')file[n]=out.get(pos++)?.[1]??0n;
    else for(let j=0;j<Number(width==='word'?W:width);j++)
      file[n]|=(out.get(pos++)?.[0]??0n)<<BigInt(j);
  }
  // Check every cell on which the machine emitted, including pads and unused tracks.
  const packed=body(file,W);
  for(const [i,v] of out){
    const p=packed[i-Number(g.sStart)]??[0n,0n];
    if(v[0]!==p[0]||v[1]!==p[1]||v[2]!== (i===Number(g.u)?file['X.h']:0n))
      throw Error('noncanonical publication at '+i);
  }
  return file;
}
