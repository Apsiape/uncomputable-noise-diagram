// Factored constructor. Production integers are mathematical integers. The exact tuple exceeds
// the JavaScript host's single-BigInt size; leave literals symbolic when counting it.
import {supplement,geometry} from './layout.mjs';
import {table} from './private.mjs';
import {combined} from './physical.mjs';
import {isDeepStrictEqual} from 'node:util';
const {makePhysicalRule}=await import(supplement+'physical-rule.mjs');
const {makeClock}=await import(supplement+'native-machine.mjs');
const {compactEnvironment}=await import(supplement+'compact-evaluator.mjs');
export const listed={w:10000000000n,n0:1000000n,bh:1000100n,vh:1000100n,sh:4000101n,
  mh:1280137602001n,word:1280137602005,W:2n**36n,k:64016881052n};
export function rule(pars=listed,overrides={}){
  const clock=makeClock(pars.w,overrides),g=geometry(clock,pars.W);
  const env={...clock,...compactEnvironment(clock,pars.word),mode:'SEARCH',
    parameterWords:[0n,0n,pars.mh/2n,0n,0n,0n,0n,0n,0n]};
  const publicRule=makePhysicalRule(pars,env);
  return combined({k:pars.k,publicRule,clock,g,rows:table(g),equalPublic:isDeepStrictEqual});
}

