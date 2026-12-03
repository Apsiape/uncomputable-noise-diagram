import fs from 'node:fs';
import {registerHooks} from 'node:module';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
export const here=new URL('./',import.meta.url);
const installed=new URL('../../',here);
export const supp=installed;
if(!fs.existsSync(new URL('LISTINGS/repetition.json',supp)))throw new Error('proofs/private-program must sit two levels below the supplement root');
export const archive=new URL('subject/',here);
export function useSubject(folder=archive,annotate=false,edit=null){
  registerHooks({load(url,context,next){
    if(!url.startsWith(folder.href)||!url.endsWith('.mjs'))return next(url,context);
    let source=fs.readFileSync(new URL(url),'utf8');
    if(edit&&url===new URL(edit.file,folder).href){
      if(edit.find!==undefined){ // replace the unique occurrence of a source fragment
        const n=source.split(edit.find).length-1;
        if(n!==1)throw Error('edited fragment occurs '+n+' times in '+edit.file);
        source=source.replace(edit.find,()=>edit.replace);
      }else source=source.slice(0,edit.at)+edit.insert+source.slice(edit.at+edit.remove);
    }
    if(url===new URL('layout.mjs',folder).href)
      source=source.replace(/export const supplement = '[^']+';/,'export const supplement = '+JSON.stringify(supp.href)+';');
    if(annotate&&url===new URL('program.mjs',folder).href)
      source=source.replace('return {rows:final,cells:vars.size,labels}','return {rows:final,cells:vars.size,labels,vars}');
    return {format:'module',source,shortCircuit:true};
  }});
  return n=>import(new URL(n,folder).href);
}
export function asDir(path){return pathToFileURL(resolve(path)+'/')}
export function fromHex() {
  const hex=fs.readFileSync(new URL('p.hex',archive),'utf8').replace(/\s/g,'');
  if(!/^(?:[a-f\d]{32})+$/i.test(hex))throw Error('incomplete row encoding');
  const buf=Buffer.from(hex,'hex'),pool=JSON.parse(fs.readFileSync(new URL('literals.json',archive)));
  const rows=[];
  for(let i=0;i<buf.length;i+=16){
    const k=buf[i+1],n=buf.readUInt32LE(i+4);
    if(k>1||buf[i+2]||buf[i+3]||!buf.subarray(i+8,i+16).every(b=>b===0)||(k&&n>=pool.length))
      throw Error('bad encoding at '+i/16);
    rows.push([buf[i],k?pool[n]:n]);
  }
  return rows;
}
export function resolved(rows,g){
  function val(v){
    if(!Array.isArray(v))return BigInt(v);
    const [kind,x,y]=v;
    switch(kind){
      case 'geo':return g[x];case 'slot':return g.u+BigInt(x);
      case 'repDelta':return BigInt(x)*(g.P+g.C);case 'multiple':return g[x]*BigInt(y);
      case 'highBit':return 2n**(g.W-1n);default:throw Error('unknown pool expression');
    }
  }
  return rows.map(([op,arg])=>[op,val(arg)]);
}
