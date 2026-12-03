// Generator for p. Rows are (opcode, argument), numbered from 2.
// Each static variable is one cell on a work track, addressed relative to u.
import fs from 'node:fs';
import {slots,ports,operations,alus,privilegedPorts,publicFields,supplement} from './layout.mjs';
const rep=JSON.parse(fs.readFileSync(new URL(supplement+'LISTINGS/repetition.json',import.meta.url)));
export const plan=[];
function route(r,dir){
  if(!r.k) plan.push({op:'local',r,dir,count:1});
  else for(const op of ['inject','shift','overwrite']) plan.push({op,r,dir,count:op==='shift'?['P0',Math.abs(r.k)]:1});
}
for(const s of rep.instructions){
  if(s.op==='input_routes') for(const r of rep.inputRoutes)route(r,'input');
  else if(s.op==='output_routes') for(const r of rep.outputRoutes)route(r,'output');
  else if(s.op==='gather_route')route(s,'gather');
  else if(s.op!=='idle_remainder')plan.push({op:s.op,count:s.repeat==='P0'?['P0',1]:s.repeat==='w^64'?['evaluatorSteps',1]:s.repeat??1});
}
export function build(){
  const rows=[['stop',0],['stop',0]], labels=new Map(),vars=new Map(); let seq=0;
  const fresh=prefix=>prefix+(seq++), label=s=>{if(labels.has(s))throw Error(s);labels.set(s,rows.length)};
  const ins=(op,arg=0)=>{rows.push([op,arg])};
  const addr=v=>{if(!vars.has(v))vars.set(v,vars.size+1);return ['slot',vars.get(v)]};
  const lit=(v,x)=>{ins('lit',x);ins('sta',addr(v))};
  const ld=(v,r='a')=>ins('ld'+r,addr(v));
  const put=v=>ins('sta',addr(v));
  const cp=(v,x)=>{ld(x);put(v)};
  const primitive=(v,op,x,y,z)=>{ld(x);if(y!==undefined)ld(y,'b');if(z!==undefined)ld(z,'c');
    const n=alus.indexOf(op);if(n<0)throw Error(op);ins('alu',n);put(v)};
  function calc(v,op,x,y,z){
    if(op==='sub'){primitive('minus.tmp','not',y);primitive('minus.tmp','add',x,'minus.tmp');
      primitive(v,'add','minus.tmp','1');return}
    if(op==='shl'||op==='shr'){
      cp('shift.value',x);cp('shift.count',y);const h=fresh('shift'),e=fresh('shiftDone');label(h);
      ld('shift.count');ins('jz',['label',e]);primitive('shift.value',op+'1','shift.value');
      calc('shift.count','sub','shift.count','1');ins('jump',['label',h]);label(e);cp(v,'shift.value');return;
    }
    if(op==='div'||op==='mod'){
      cp('div.num',x);cp('div.den',y);cp('div.r','0');cp('div.q','0');
      const h=fresh('divide'),e=fresh('divDone'),skip=fresh('keepRem');
      ld('div.den');ins('jz',['label',e]);cp('div.count','W');label(h);
      ld('div.count');ins('jz',['label',e]);primitive('div.low','lt','div.num',K(['highBit']));
      primitive('div.bit','eq','div.low','0');primitive('div.num','shl1','div.num');
      primitive('div.r','shl1','div.r');primitive('div.r','or','div.r','div.bit');
      primitive('div.q','shl1','div.q');primitive('div.less','lt','div.r','div.den');
      primitive('div.take','eq','div.less','0');ld('div.take');ins('jz',['label',skip]);
      calc('div.r','sub','div.r','div.den');primitive('div.q','or','div.q','1');label(skip);
      calc('div.count','sub','div.count','1');ins('jump',['label',h]);label(e);
      cp(v,op==='div'?'div.q':'div.r');return;
    }
    primitive(v,op,x,y,z);
  }
  const cond=(x,body,other)=>{const e=fresh('else'),f=fresh('fi');ld(x);ins('jz',['label',e]);body();
    if(other)ins('jump',['label',f]);label(e);if(other){other();label(f)}};
  const loop=(index,bound,body)=>{const h=fresh('loop'),e=fresh('done');cp(index,'0');label(h);
    calc('loop.test','lt',index,bound);ld('loop.test');ins('jz',['label',e]);body();
    calc(index,'add',index,'1');ins('jump',['label',h]);label(e)};
  const cons=new Map();
  function K(x){const key=JSON.stringify(x);if(!cons.has(key))cons.set(key,'#'+key);return cons.get(key)}
  const eq=(v,x,y)=>calc(v,'eq',x,y);
  function read(v,pos,field){ld(pos,'b');ins('read',ports.indexOf(field));put(v)}
  function emit(pos,field,v){ld(pos,'b');ld(v);ins('emit',privilegedPorts.indexOf(field))}
  // Literal initialization is prepended with a jump. All labels remain stable after resolution.
  ins('jump',['label','constants']);label('begin');
  for(const n of [0,1,2,3,4,5,6,8])lit(String(n),n);
  for(const n of ['u','W','P','P0','T','piBias','L','J','pStart','sStart','d0','H0','C','rep0'])
    lit(n,['geo',n]);
  function forBits(width,body){ if(typeof width==='number'&&width===1){body('0');return}
    loop('bit',typeof width==='number'?K(width):width,()=>body('bit'))}
  for(let side=0;side<3;side++){
    const pub=n=>'p'+side+'/'+n, s=n=>'s'+side+'/'+n, j='J'+side;
    read('bad','u','bad'+side);cp('ptr','pStart');
    function next(){read('tag','ptr','tag'+side);read('nz','ptr','nz'+side);calc('ptr','add','ptr','1')}
    function failIf(x){calc('bad','or','bad',x)}
    function scalar(v,width){cp(v,'0');forBits(width,i=>{next();eq('set','tag','3');eq('clear','tag','2');
      calc('ok','or','set','clear');eq('err','ok','0');failIf('err');failIf('nz');
      calc('piece','shl','set',i);calc(v,'or',v,'piece')})}
    function word(v){next();eq('err','tag','4');eq('err','err','0');failIf('err');cp(v,'nz');
      next();eq('err','tag','5');eq('err','err','0');failIf('err');calc(v,'or',v,'nz')}
    scalar(pub('live'),1);
    for(const [name,count,kind] of publicFields)for(let m=0;m<count;m++){
      const field=pub(name+(count>1?m:''));
      if(kind==='required'||kind==='letter'){
        scalar(field,3);word(field+'.nz');calc('err','lt','5',field);failIf('err');
        eq('empty',field,'0'); if(kind==='required')failIf('empty');
        calc('err','and','empty',field+'.nz');failIf('err');
      } else if(kind==='word')word(field+'.nz');
      else if(kind==='bit')scalar(field,1);
      else {scalar(field,K(['geo','len_'+kind]));calc('ok','lt',field,K(['geo','size_'+kind]));
        eq('err','ok','0');failIf('err')}
    }
    eq('ok','bad','0');calc(pub('live'),'and',pub('live'),'ok');
    cp('ptr','sStart');
    for(const f of slots){
      const v=s(f.name);
      if(f.name==='X.h'){read(v,'u',j+'.h');continue}
      if(f.width==='odd'){read(v,'ptr',j+'.t');calc('ptr','add','ptr','1')}
      else {cp(v,'0');forBits(f.width,i=>{read('bval','ptr',j+'.b');
        calc('piece','shl','bval',i);calc(v,'or',v,'piece');calc('ptr','add','ptr','1')})}
    }
    // Only gated operands can be used. This includes odd tokens on a forged public vacancy.
    cond(pub('live'),()=>{},()=>{for(const f of slots)cp(s(f.name),'0')});
    calc(pub('pi0'),'sub',pub('pi'),'piBias');
    calc(pub('ordinary'),'lt',pub('pi0'),'P');
    calc(pub('fifth'),'div',pub('pi0'),'P0');
    calc(pub('mid'),'eq',pub('fifth'),'2');
    // A wrapped negative pi is outside the ordinary range. Keep the biased code for bonds.
  }
  for(const [a,b,side] of [[0,1,'left'],[1,2,'right']]){
    const p=(s,v)=>'p'+s+'/'+v;
    calc('same','and',p(a,'live'),p(b,'live'));eq('clock',p(a,'tau'),p(b,'tau'));calc('same','and','same','clock');
    calc('next','add',p(a,'pi'),'1');eq('exact','next',p(b,'pi'));
    calc(side+'Strict','and',p(a,'ordinary'),p(b,'ordinary'));calc(side+'Strict','and',side+'Strict','same');
    calc(side+'Strict','and',side+'Strict','exact');
    calc('aResid','mod',p(a,'pi'),'P');calc('aResid','add','aResid','1');calc('aResid','mod','aResid','P');
    calc('bResid','mod',p(b,'pi'),'P');eq('res','aResid','bResid');
    calc('half','div','P','2');calc('half','add','half','piBias');
    calc('wrapA','lt','half',p(a,'pi'));calc('wrapB','lt',p(b,'pi'),'half');
    calc('wrap','and','wrapA','wrapB');calc('wrap','and','wrap','res');calc('bond','or','exact','wrap');
    calc(side+'Bond','and','bond','same');
  }
  const V=(s,f)=>'s'+s+'/'+f, O=f=>'new/'+f, C=f=>V(1,f);
  const setDefault=()=>{for(const f of slots)cp(O(f.name),'0')};
  const msg=(to,side,from,gate)=>{for(const e of ['h','b','t']){
    if(from===null)cp(O(to+'.'+e),'0');else if(gate)calc(O(to+'.'+e),'mux',gate,V(side,from+'.'+e),'0');
    else cp(O(to+'.'+e),V(side,from+'.'+e))}};
  const vote=(to,base)=>{for(const e of ['h','b','t']){
    const xs=[0,1,2].map(i=>C(base+i+'.'+e));
    if(e==='b'){eq('sameBits',xs[1],xs[2]);calc(O(to+'.b'),'mux','sameBits',xs[1],xs[0])}
    else calc(O(to+'.'+e),'voteT',...xs)}};
  for(const f of slots)cp(O(f.name),C(f.name));
  ld('p1/live');ins('jz',['label','publish']); // input was gated to the all-default file.
  calc('fine','add','p1/tau','1');calc('last','mod','fine','d0');
  ld('last');ins('jz',['label','main']);ins('jump',['label','publish']);label('main');
  eq('ballot','fine','T');cond('ballot',()=>{setDefault();vote('X','O');ins('jump',['label','publish'])});
  calc('date','div','p1/tau','d0');
  for(let repNo=0;repNo<3;repNo++){
    calc('base','add','rep0',K(['repDelta',repNo]));calc('phase','sub','date','base');
    calc('inside','lt','phase','C');
    cond('inside',()=>{lit('rep',repNo);ins('jump',['label','dispatch'])});
  }
  ins('jump',['label','publish']);label('dispatch');
  const entries=plan.map((s,i)=>'step'+i);
  for(let i=0;i<plan.length;i++){
    const count=plan[i].count,n=K(Array.isArray(count)?['multiple',...count]:count);
    calc('inside','lt','phase',n);cond('inside',()=>ins('jump',['label',entries[i]]));
    calc('phase','sub','phase',n);
  }
  ins('jump',['label','publish']);
  function outBank(action){for(let i=0;i<3;i++){eq('which','rep',K(i));cond('which',()=>action('O'+i))}}
  function requestKernel(){emitMicroKernel({calc,eq,cond,cp,K,lit,ins,ld,put,V,O,C,addr});}
  for(const [i,s] of plan.entries()){
    label(entries[i]);const {op,r,dir}=s;
    if(r){const lane=r.k<0?'ML':'MR', src=r.k>0?0:2, link=r.k>0?'leftBond':'rightBond';
      const isFifth=f=>eq('inF','p1/fifth',K(f));
      if(op==='local'||op==='overwrite'){isFifth(r.dest);cond('inF',()=>{
        const from=op==='local'?(dir==='input'?'X':'Y'):(dir==='gather'?'V1':lane);
        if(dir==='output')outBank(b=>msg(b,1,from));else msg('I'+(dir==='gather'?(r.source===1?0:2):r.bank),1,from)})}
      if(op==='inject'){isFifth(r.source);msg(dir==='gather'?'V1':lane,1,dir==='gather'?'V0':dir==='input'?'X':'Y','inF')}
      if(op==='shift')msg(dir==='gather'?'V1':lane,src,dir==='gather'?'V1':lane,link);
    }else if(op==='empty_output')outBank(b=>msg(b,1,null));
    else if(op==='vote_validate'){calc('few','lt','p1/fifth','4');calc('pos','lt','0','p1/fifth');
      calc('inF','and','few','pos');cond('inF',()=>vote('V0','I'))}
    else if(op==='init_tape'){
      for(const f of slots.slice(slots.findIndex(f=>f.name==='J0.h')))cp(O(f.name),'0');
      msg('Y',1,null);
      for(let j=0;j<3;j++){
        const pre=['inputs0','validationLetter0','inputs2'][j];
        msg('J'+j,1,['I0','V0','I2'][j],'p1/mid');
        for(const [n,field] of [['tag',pre],['nz',pre+'.nz'],['bad',['invalid','validationBit0','validationBit1'][j]]])
          calc(O(n+j),'mux','p1/mid','p1/'+field,'0');
      }
      eq('anchor','p1/pi0','u');calc(O('pc'),'mux','anchor','2','0');
    }else if(op==='eval')requestKernel();
    else if(op==='result_flag'){
      cond('p1/mid',()=>{calc('left','lt','p1/pi0','u');calc('right','lt','u','p1/pi0');
        for(const [g,side,other,bond] of [['left',2,'p2/mid','rightStrict'],['right',0,'p0/mid','leftStrict']]){
          calc('hop','and',bond,other);cond(g,()=>calc(O('seed'),'mux','hop',V(side,'seed'),'0'))}})}
    else if(op==='form_result'){
      calc('formed','and','p1/mid','p1/invalid');msg('Y',1,null);
      cond('formed',()=>{cp(O('Y.h'),C('seed'));calc('off','sub','p1/pi0','sStart');calc('used','lt','off','L');
        cond('used',()=>{cp(O('Y.b'),C('out.b'));cp(O('Y.t'),C('out.t'))})})}
    ins('jump',['label','publish']);
  }
  label('publish');emit('u','seed',O('X.h'));cp('ptr','sStart');
  for(const f of slots){if(f.name==='X.h')continue;
    if(f.width==='odd'){emit('ptr','out.t',O(f.name));calc('ptr','add','ptr','1')}
    else forBits(f.width,i=>{calc('piece','shr',O(f.name),i);calc('piece','and','piece','1');
      emit('ptr','out.b','piece');calc('ptr','add','ptr','1')})}
  ins('stop');label('constants');for(const [key,v] of cons)lit(v,JSON.parse(key));ins('jump',['label','begin']);
  const final=rows.map(([op,a])=>[operations.indexOf(op),Array.isArray(a)&&a[0]==='label'?labels.get(a[1]):a]);
  return {rows:final,cells:vars.size,labels};
}
export function literal(x,g){if(!Array.isArray(x))return BigInt(x);
  if(x[0]==='highBit')return 1n<<(g.W-1n);
  if(x[0]==='slot')return g.u+BigInt(x[1]);if(x[0]==='geo')return g[x[1]];
  if(x[0]==='repDelta')return BigInt(x[1])*(g.C+g.P);
  if(x[0]==='multiple')return g[x[1]]*BigInt(x[2]);
  throw Error('unknown literal '+x)}


function emitMicroKernel({calc,eq,cond,cp,K,ins,ld,put,V,O,C}){
  for(const n of ['pc','a','a.t','b','b.t','c','c.t'])cp(O(n),'0');
  const rom=(v,x,y)=>{ld(x);ld(y,'b');ins('rom');put(v)};
  const split=(name,value)=>{calc(O(name),'add',value,'0');calc(O(name+'.t'),'voteT',value,value,value)};
  // Overwrite in reverse priority. Source writes to its own cell are independent of arbitration.
  for(const [side,desired,link] of [[2,0,'rightStrict'],[0,2,'leftStrict'],[1,1,null]]){
    const v=f=>V(side,f), pc=v('pc'), pi='p'+side+'/pi0';
    calc('present','lt','1',pc);calc('go','and','present','p'+side+'/mid');
    calc('go','and','go','p1/mid');if(link)calc('go','and','go',link);
    cond('go',()=>{
      rom('op',pc,'0');rom('arg',pc,'1');
      for(const r of ['a','b','c'])calc('reg'+r,'join',v(r),v(r+'.t'));
      cp('dest',pi);cp('dir','1');calc('npc','add',pc,'1');
      for(const name of ['lda','ldb','ldc','sta','read','emit']){
        eq('is','op',K(operations.indexOf(name)));cond('is',()=>cp('dest',name==='read'||name==='emit'?v('b'):'arg'))}
      eq('here',pi,'dest');
      cond('here',()=>{
        for(const [i,op] of operations.entries()){
          eq('is','op',K(i));cond('is',()=>{
            if(op==='lit')cp('rega','arg');
            if(['lda','ldb','ldc'].includes(op))calc('reg'+op[2],'join',v('mem'),v('mem.t'));
            if(op==='sta'&&side===1)split('mem','rega');
            if(op==='read'){
              cp('rega','0');
              // ROM read rows only use these input selectors.
              for(const n of ports.filter(x=>x.startsWith('J')||/^(tag|nz|bad)/.test(x))){
                eq('sel','arg',K(ports.indexOf(n)));cond('sel',()=>cp('rega',v(n)))}
            }
            if(op==='emit'&&side===1)for(const [j,n] of privilegedPorts.entries()){
              eq('sel','arg',K(j));cond('sel',()=>n==='out.b'?calc(O(n),'and','rega','1'):
                calc(O(n),'voteT','rega','rega','rega'))}
            if(op==='rom')rom('rega',v('a'),v('b'));
            if(op==='alu')for(const [j,n] of alus.entries()){
              eq('sel','arg',K(j));cond('sel',()=>calc('rega',n,'rega','regb','regc'))}
            if(op==='jz'){eq('zero',v('a'),'0');cond('zero',()=>cp('npc','arg'))}
            if(op==='jump')cp('npc','arg');if(op==='stop')cp('npc','0');
          })
        }
      },()=>{cp('npc',pc);calc('back','lt','dest',pi);calc('dir','mux','back','0','2')});
      eq('arrived','dir',K(desired));calc('has','lt','1','npc');calc('arrived','and','arrived','has');
      cond('arrived',()=>{cp(O('pc'),'npc');for(const r of ['a','b','c'])split(r,'reg'+r)})
    })
  }
}


