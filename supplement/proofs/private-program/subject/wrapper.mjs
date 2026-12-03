// Coordinates and copy ordinals are BigInts. A physical letter can be supplied by projections.
export function wrapper(k,same,F){
  function decode(at,y){
    let best,top=-1n;
    for(let j=-k;j<=k;j++){
      const a=at(y-j,j);let count=0n;
      for(let i=-k;i<=k;i++)if(same(a,at(y-i,i)))count++;
      if(count>top){top=count;best=a}
      if(2n*count>2n*k+1n)return a;
    }
    return best;
  }
  function syn(at,x){for(let j=-k;j<=k;j++)if(!same(at(x,j),decode(at,x+j)))return 1;return 0}
  function propose(at,x,j){return F(y=>decode(at,y),y=>syn(at,y),x+j)}
  return {decode,syn,propose};
}
export function resetFlag(intendedSpin,fairSpin){return Number(intendedSpin!==fairSpin)}
export function mark(upper,x,k){let total=0n;for(let i=x-2n*k;i<=x+2n*k;i++)total+=BigInt(upper(i));return total>k}


