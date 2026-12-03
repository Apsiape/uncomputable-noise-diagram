// Projection convention of supplement/physical-rule.mjs. Passing the public projections as
// arguments permits exact mathematical implementations and finite toy environments alike.
import {ports,zeroFile} from './layout.mjs';
import {privateTick,physicalPort} from './private.mjs';
import {wrapper} from './wrapper.mjs';
export function combined({k,publicRule,clock,g,rows,equalPublic}){
  const stride=publicRule.offsets.D;
  function same(a,b){
    if(a.spin!==b.spin||a.enabled!==b.enabled)return false;
    for(const f of ports)if(f!=='X.h'&&a.file[f]!==b.file[f])return false;
    for(const f of publicRule.fields())if(f!=='raw'&&!equalPublic(a.public(f),b.public(f)))return false;
    return true;
  }
  function F(decoded,raw,x){
    const read=(pos,field)=>field==='raw'?raw(pos):decoded(pos).public(field);
    const data=publicRule.proposeField(read,x,0n);
    const old=[-stride,0n,stride].map(delta=>decoded(x+delta));
    const files=old.map(a=>({...a.file,'X.h':a.enabled?a.spin:0n}));
    const file=privateTick(old.map(a=>a.public(0n)),files,data!==null,clock,g,rows);
    const [enabled,spin]=physicalPort(file['X.h'],old[1].spin,raw(x));
    const {'X.h':effective,...record}=file;
    return {enabled,spin,file:record,public:f=>f===0n?data:publicRule.proposeField(read,x,f)};
  }
  return wrapper(k,same,F);
}
export function reverse(a){
  return {public:a.public,spin:-a.spin,enabled:a.enabled,file:Object.fromEntries(
    Object.entries(a.file).map(([n,v])=>[n,isOdd(n)?-v:v]))};
}
import {slots} from './layout.mjs';
const odd=new Set(slots.filter(s=>s.width==='odd').map(s=>s.name));
const isOdd=n=>odd.has(n);

