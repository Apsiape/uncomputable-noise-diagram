// Finite domains and symbolic word literals. No production-sized integer is allocated by the generator.
export const supplement = '../../../';
export const messageNames = ['X','I0','I1','I2','O0','O1','O2','ML','MR','V0','V1','Y'];
export const slots = [];
const add = (name, width, radix) => slots.push({name,width,radix});
for (const m of [...messageNames,'J0','J1','J2']) {
  add(m+'.h','odd',3); add(m+'.b',1,2); add(m+'.t','odd',3);
}
for(let i=0;i<3;i++){
  // 3 bits, including two unused tag codes which can occur on forged tape.
  add('tag'+i,3,8); add('nz'+i,1,2); add('bad'+i,1,2);
}
add('seed','odd',3); add('out.b',1,2); add('out.t','odd',3);
add('mem','W','word'); add('mem.t','odd',3);
add('pc',24,2**24);
for(const a of ['a','b','c']) {add(a,'W','word');add(a+'.t','odd',3)}
export const ports = slots.map(s=>s.name);
export const zeroFile = () => Object.fromEntries(ports.map(s=>[s,0n]));
export const publicFields=[
 ['tau',1,'T'],['pi',1,'Prange'],['X',1,'required'],['cn',1,'bit'],['temp',1,'bit'],
 ['inputs',3,'letter'],['outputs',3,'letter'],['mail',2,'letter'],['Y',1,'letter'],
 ['validationLetter',2,'letter'],['validationBit',2,'bit'],['invalid',1,'bit'],
 ['tape.head',1,'Q'],['tape.flags',1,'F'],['tape.words',8,'word'],['external',3,'word'],
 ['parameter',9,'word'],['active',1,'bit'],['rightLane',1,'bit'],['leftLane',1,'bit'],
 ['fromLeft',1,'counter'],['fromRight',1,'counter']
];
export const privilegedPorts=['out.b','out.t','seed'];
export const operations=['lit','lda','ldb','ldc','sta','read','emit','rom','alu','jz','jump','stop'];
export const alus=['add','and','or','xor','not','shl1','shr1','eq','lt','tokEq','mux','voteT','join'];
export const lengthOf = n=>BigInt(n.toString(2).length);
export function geometry(clock,W) {
  const {P0,P,T,M,H0,d0,sc,C,evaluatorSteps}=clock;
  const upper={T,Prange:16n*P0,Q:44392n,F:10368n,bit:2n,counter:M+1n};
  const widths=Object.fromEntries(Object.entries(upper).map(([k,v])=>[k,lengthOf(v-1n)]));
  let J=1n;
  for(const [,cnt,kind] of publicFields) J+=BigInt(cnt)*(widths[kind]??(kind==='word'?2n:5n));
  const L=slots.filter(s=>s.name!=='X.h').reduce((a,s)=>a+(s.width==='W'?W:s.width==='odd'?1n:BigInt(s.width)),0n);
  const u=P/2n, rep0=sc/d0+4n*clock.w**6n;
  return {P0,P,T,H0,d0,C,W,u,J,L,evaluatorSteps,rep0,piBias:11n*P/10n,
    pStart:2n*P0+(P0-J)/2n,sStart:2n*P0+(P0-L)/2n,
    ...Object.fromEntries(Object.entries(upper).map(([k,v])=>['size_'+k,v])),
    ...Object.fromEntries(Object.entries(widths).map(([k,v])=>['len_'+k,v]))};
}
export function alu(name,a,b,c,W){
  const v = x=>[BigInt.asUintN(Number(W),x),0n];
  switch(name){
    case 'add':return v(a[0]+b[0]);case 'not':return v(~a[0]);
    case 'and':return v(a[0]&b[0]);case 'or':return v(a[0]|b[0]);case 'xor':return v(a[0]^b[0]);
    case 'shl1':return v(a[0]<<1n);case 'shr1':return v(a[0]>>1n);
    case 'eq':return v(BigInt(a[0]===b[0]));case 'lt':return v(BigInt(a[0]<b[0]));
    
    case 'tokEq':return v(BigInt(a[1]===b[1]));
    case 'join':return [a[0],b[1]];case 'mux':return a[0]?b:c;
    case 'voteT':return [0n,b[1]===c[1]?b[1]:a[1]];
    default:return [0n,0n];
  }
}


