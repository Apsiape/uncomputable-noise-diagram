// Match primitive loop bodies and branch targets in the disassembly, then verify every packet and publish field.
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {here} from './subject-loader.mjs';
import {codec} from './fixtures.mjs';
import {fields} from './commands.mjs';
const lines=fs.readFileSync(new URL('results/annotated.txt',here),'utf8').split(/\r?\n/);
const rows=new Map();
for(const line of lines){
  const m=/^\s*(\d+)\.\.(\d+)\s+(.+)$/.exec(line);
  if(m)rows.set(+m[1],{next:+m[2]+1,text:m[3]});
}
let pc=0,shifts=0,divisions=0,scans=0;
const text=()=>rows.get(pc).text;
function take(expected){assert.equal(text(),expected,'PC '+pc);pc=rows.get(pc).next}
function dest(prefix){assert(text().startsWith(prefix),'PC '+pc);const t=Number(text().slice(prefix.length));take(prefix+t);return t}
const cond=n=>dest('if word('+n+') = 0 goto ');
const sub=(out,x,y)=>{take('minus.tmp := not '+y);take('minus.tmp := add '+x+' minus.tmp');take(out+' := add minus.tmp 1')};
const compact=[];
for(const [p,row] of rows){
  pc=p;
  if(row.text.startsWith('shift.value := ')&&!row.text.includes('shl1')&&!row.text.includes('shr1')){
    const x=row.text.slice(15);take(row.text);
    const i=text().split(' := ')[1];take('shift.count := '+i);
    const head=pc,exit=cond('shift.count'),op=text().split(' ')[2];assert(['shl1','shr1'].includes(op));
    take('shift.value := '+op+' shift.value');sub('shift.count','shift.count','1');take('goto '+head);assert.equal(pc,exit);
    take('piece := shift.value');compact.push([p,pc,'piece := '+op.slice(0,3)+' '+x+' '+i]);shifts++;
  }
  if(row.text.startsWith('div.num := ')&&!row.text.includes('shl1')){
    const x=row.text.split(' := ')[1];take(row.text);
    const y=text().split(' := ')[1];take('div.den := '+y);take('div.r := 0');take('div.q := 0');
    const done=cond('div.den');take('div.count := W');const head=pc;assert.equal(cond('div.count'),done);
    for(const line of ['div.low := lt div.num #["highBit"]','div.bit := eq div.low 0','div.num := shl1 div.num',
      'div.r := shl1 div.r','div.r := or div.r div.bit','div.q := shl1 div.q','div.less := lt div.r div.den',
      'div.take := eq div.less 0'])take(line);
    const skip=cond('div.take');sub('div.r','div.r','div.den');take('div.q := or div.q 1');assert.equal(pc,skip);
    sub('div.count','div.count','1');take('goto '+head);assert.equal(pc,done);
    const [v,from]=text().split(' := ');assert(['div.r','div.q'].includes(from));take(v+' := '+from);
    compact.push([p,pc,v+' := '+(from==='div.r'?'mod':'div')+' '+x+' '+y]);divisions++;
  }
}
for(const [p,n,t] of compact)rows.set(p,{next:n,text:t});
function bits(width,fn){
  if(width==='1'){fn('0');return}
  take('bit := 0');const h=pc;take('loop.test := lt bit '+width);const end=cond('loop.test');
  fn('bit');take('bit := add bit 1');take('goto '+h);assert.equal(pc,end);scans++;
}
const inc=()=>take('ptr := add ptr 1');
for(let side=0;side<3;side++){
  pc=47+5526*side;
  const p='p'+side+'/',s='s'+side+'/',j='J'+side;
  take('bad := read bad'+side+' at u');take('ptr := pStart');
  function next(){take('tag := read tag'+side+' at ptr');take('nz := read nz'+side+' at ptr');inc()}
  function scalar(n,width){
    take(n+' := 0');bits(width,i=>{next();
      for(const l of ['set := eq tag 3','clear := eq tag 2','ok := or set clear','err := eq ok 0',
        'bad := or bad err','bad := or bad nz','piece := shl set '+i,n+' := or '+n+' piece'])take(l);
    });
  }
  function word(n){for(const k of [4,5]){next();take('err := eq tag '+k);take('err := eq err 0');
    take('bad := or bad err');take(n+(k===4?' := nz':' := or '+n+' nz'))}}
  scalar(p+'live','1');
  for(const f of codec.fields)for(let k=0;k<f.count;k++){
    const n=p+f.name+(f.count>1?k:'');
    if(f.type==='word')word(n+'.nz');
    if(f.type==='letter'){
      scalar(n,'#3');word(n+'.nz');take('err := lt 5 '+n);take('bad := or bad err');take('empty := eq '+n+' 0');
      if(f.required)take('bad := or bad empty');take('err := and empty '+n+'.nz');take('bad := or bad err');
    }
    if(f.type==='scalar'){
      const domain=({pi:'Prange',
        fromLeft:'counter',fromRight:'counter',tau:'T','tape.head':'Q','tape.flags':'F'})[f.name];
      scalar(n,domain?'#["geo","len_'+domain+'"]':'1');
      if(domain){take('ok := lt '+n+' #["geo","size_'+domain+'"]');take('err := eq ok 0');take('bad := or bad err')}
    }
  }
  take('ok := eq bad 0');take(p+'live := and '+p+'live ok');take('ptr := sStart');
  for(const [n,w] of fields){
    if(n==='X.h'){take(s+n+' := read '+j+'.h at u');continue}
    if(w==='token'){take(s+n+' := read '+j+'.t at ptr');inc();continue}
    take(s+n+' := 0');bits(w==='word'?'W':w===1?'1':'#'+w,i=>{
      take('bval := read '+j+'.b at ptr');take('piece := shl bval '+i);take(s+n+' := or '+s+n+' piece');inc();
    });
  }
  const clear=cond(p+'live'),resume=dest('goto ');assert.equal(pc,clear);
  for(const [n] of fields)take(s+n+' := 0');assert.equal(pc,resume);
  sub(p+'pi0',p+'pi','piBias');take(p+'ordinary := lt '+p+'pi0 P');take(p+'fifth := div '+p+'pi0 P0');
  take(p+'mid := eq '+p+'fifth 2');assert.equal(pc,5573+5526*side);
}
pc=21689;take('emit seed at u <- new/X.h');take('ptr := sStart');
for(const [n,w] of fields.slice(1)){
  if(w==='token'){take('emit out.t at ptr <- new/'+n);inc();continue}
  bits(w==='word'?'W':w===1?'1':'#'+w,i=>{
    take('piece := shr new/'+n+' '+i);take('piece := and piece 1');take('emit out.b at ptr <- piece');inc();
  });
}
take('stop');assert.equal(pc,23064);assert.equal(scans+shifts+divisions,300);
// Every named constant has exactly its symbolic literal, then the unique return to begin.
while(pc<23168){const [dst,raw]=text().split(' := literal ');assert.equal(dst,'#'+raw);take(dst+' := literal '+raw)}
take('goto 3');
console.log('All',shifts,'variable shifts,',divisions,'restoring divisions and',scans,'outer scans matched with exact loop exits.');
console.log('All three public grammar walks, private body walks, complete vacancy clears, address projections, publication and constant-pool initializers matched to symbolic fields.');
