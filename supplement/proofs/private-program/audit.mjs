import fs from 'node:fs';
import assert from 'node:assert/strict';
import {here,archive,useSubject,fromHex} from './subject-loader.mjs';
import {ops,names,alunames,emits,odd} from './commands.mjs';
const use=useSubject(archive,true);
const compiled=(await use('program.mjs')).build(),rows=fromHex(),meta=JSON.parse(fs.readFileSync(new URL('p.rows.json',archive)));
assert.deepEqual(rows,meta.rows);assert.deepEqual(rows,compiled.rows);
assert.deepEqual(meta.opcodes,ops);assert.deepEqual(meta.readPorts,names);assert.deepEqual(meta.alus,alunames);assert.deepEqual(meta.emitPorts,emits);
const slots=Object.fromEntries([...compiled.vars].map(([k,v])=>[v,k])),labels=Object.fromEntries(compiled.labels);
const labelsAt=Object.groupBy([...compiled.labels],e=>e[1]);
const listing=[],cuts=[],enc=s=>JSON.stringify(s);
const name=a=>Array.isArray(a)&&a[0]==='slot'?slots[a[1]]:null;
let loops=[],preamble=0;
for(let i=0;i<rows.length;i++){
  const [op,arg]=rows[i];assert(op>=0&&op<ops.length);
  if(op>=1&&op<=4)assert(name(arg));
  if(op===5)assert(/^(J[012]\.[hbt]|(?:tag|nz|bad)[012])$/.test(names[arg]));
  if(op===6)assert(emits[arg]);if(op===8)assert(alunames[arg]);
  if(op===9||op===10){
    assert(Number.isInteger(arg)&&arg>=2&&arg<rows.length);
    if(arg<=i){
      assert.equal(op,10);
      if(i===rows.length-1){assert.equal(arg,3);preamble++}
      else loops.push([arg,i]);
    }
  }
}
assert.equal(preamble,1);
let depth=0;
for(const [a,b] of loops){
  const tags=labelsAt[a]?.map(([s])=>s);
  assert(tags?.some(n=>/^(loop|shift|divide)\d+$/.test(n)));
  for(const [c,d] of loops)assert(!(a<c&&c<=b&&b<d));
  depth=Math.max(depth,loops.filter(([c,d])=>c<=a&&b<=d).length);
}
assert.equal(depth,2);
const jumps=new Set(rows.filter(([o])=>o===9||o===10).map(([,a])=>a));
function pattern(i,opcodes){
  return opcodes.every((op,j)=>rows[i+j]?.[0]===op&&(!j||!jumps.has(i+j)));
}
for(let i=0;i<rows.length;){
  let size=1,line;const at=j=>rows[i+j][1],v=j=>name(at(j));
  if(pattern(i,[0,4])){size=2;line=v(1)+' := literal '+enc(at(0))}
  else if(pattern(i,[2,1,6])){size=3;line='emit '+emits[at(2)]+' at '+v(0)+' <- '+v(1)}
  else if(pattern(i,[2,5,4])){size=3;line=v(2)+' := read '+names[at(1)]+' at '+v(0)}
  else if(pattern(i,[1,2,7,4])){size=4;line=v(3)+' := column '+v(0)+' '+v(1)}
  else if(pattern(i,[1,4])){size=2;line=v(1)+' := '+v(0)}
  else if(pattern(i,[1,9])){size=2;line='if word('+v(0)+') = 0 goto '+at(1)}
  else if(rows[i][0]===1){
    let seq=[1];if(rows[i+1]?.[0]===2){seq.push(2);if(rows[i+2]?.[0]===3)seq.push(3)}
    const arity=seq.length;seq.push(8,4);
    assert(pattern(i,seq),'unclassified row '+i);
    const op=alunames[at(arity)];size=seq.length;
    // Unused machine registers are unconstrained. These listed operations do not consult them.
    const required=['mux','voteT'].includes(op)?3:['not','shl1','shr1'].includes(op)?1:2;
    assert(arity>=required);line=v(arity+1)+' := '+op+' '+Array.from({length:arity},(_,j)=>v(j)).join(' ');
  }else if(rows[i][0]===10)line='goto '+at(0);
  else {assert.equal(rows[i][0],11);line='stop'}
  if(labelsAt[i])listing.push('    '+labelsAt[i].map(([s])=>s).join(' / '));
  listing.push(String(i).padStart(5)+'..'+String(i+size-1).padEnd(5)+' '+line);cuts.push([i,i+size,line]);i+=size;
}
const write=(n,t)=>fs.writeFileSync(new URL('results/'+n,here),t);
write('annotated.txt',listing.join('\n')+'\n');
write('coordinates.json',JSON.stringify({slots,labels},null,1)+'\n');
const puts=cuts.filter(x=>/ := /.test(x[2]));
const first=(name,substring='')=>puts.find(([, ,l])=>l.startsWith(name+' := ')&&l.includes(substring))?.[0];
console.log('Decoded and matched all',rows.length,'rows;',compiled.cells,'scratch cells;',cuts.length,'straight-line groups.');
console.log(loops.length,'back edges, nesting',depth,'plus final constant-preamble return.');
for(let s=0;s<3;s++)console.log('side',s,first('p'+s+'/live'),first('s'+s+'/X.h'),first('p'+s+'/pi0'),first('p'+s+'/mid'));
for(const n of ['same','leftStrict','leftBond','rightStrict','rightBond','new/X.h','fine','date','phase','rep'])console.log(n,first(n));
console.log('major labels',JSON.stringify(Object.fromEntries([...compiled.labels].filter(([s])=>/^(begin|main|dispatch|step\d+|publish|constants)$/.test(s)))));
console.log('EVAL copies',cuts.filter(([, ,l])=>l.startsWith('present := ')).map(([p])=>p).join(','));
const selectors=rows.filter(([o])=>o===8).map(([,j])=>alunames[j]);console.log('actual ALUs',Array.from(new Set(selectors)).sort().join(','));
const w=10n**10n,W=2n**36n,J=3n*w+229n,L=4n*W+90n;
const span=J+L+2n*BigInt(compiled.cells)+16n,time=2n*BigInt(rows.length)*(W+1n)**2n*span;
assert(span<2n**40n&&2n*w+10n<W&&time<w**64n);
console.log('span+1 bound',String(span),'cycles',String(time),'bits',time.toString(2).length,'reservation bits',(w**64n).toString(2).length);
