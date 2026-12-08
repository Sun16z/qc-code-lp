// Exact small synthetic double-circulant graph-code audit. Node.js, no dependencies.
function verify() {
  const assert = (condition, msg) => { if (!condition) throw new Error(msg); };
  function choose(n,k) { let v=1; for(let i=1;i<=k;i++) v=v*(n-i+1)/i; return Math.round(v); }
  function primitive2(p) {
    let x=1;
    for(let i=1;i<p;i++){x=2*x%p;if(x===1)return i===p-1;}
    return false;
  }
  for(const p of [3,5,11]){
    assert(primitive2(p), "2 must have order p-1");
    const size=1<<p, J=size-1, M=size/2-1, side=p+1;
    const weights=Array.from({length:size},(_,x)=>{let n=0;while(x){x&=x-1;n++;}return n;});
    const rot=x=>((x<<1)&J)|(x>>>(p-1));
    const totals=[new Array(side*side).fill(0),new Array(side*side).fill(0)];
    const hist=[{},{}], counts=[0,0];
    for(let h=1;h<J;h++){
      const eps=weights[h]&1; counts[eps]++;
      const prod=new Uint16Array(size), coeff=new Uint16Array(p);
      coeff[0]=h; for(let i=1;i<p;i++)coeff[i]=rot(coeff[i-1]);
      const A=new Uint32Array(side*side); let d=2*p+1;
      for(let x=0;x<size;x++){
        if(x){const bit=x&-x;prod[x]=prod[x^bit]^coeff[31-Math.clz32(bit)];}
        const a=weights[x],b=weights[prod[x]]; A[a*side+b]++;
        if(x)d=Math.min(d,a+b);
      }
      hist[eps][d]=(hist[eps][d]??0)+1;
      for(let a=0;a<=p;a++)for(let b=0;b<=p;b++){
        const c=A[a*side+b], fixed=(a===0&&b===0?1:0)+(a===p&&b===eps*p?1:0);
        assert(c>=fixed&&(c-fixed)%p===0, "orbit congruence");
        assert(c===A[(p-a)*side+(eps?p-b:b)], "translation symmetry");
        assert(c===0||b%2===eps*(a%2), "parity");
        totals[eps][a*side+b]+=c;
      }
    }
    for(let eps=0;eps<=1;eps++){
      assert(counts[eps]===M, "ensemble size");
      assert(totals[eps].reduce((a,b)=>a+b,0)===M*size,"total mass");
      for(let a=0;a<=p;a++)for(let b=0;b<=p;b++){
        const fixed=(a===0&&b===0?1:0)+(a===p&&b===eps*p?1:0);
        const want=M*fixed+(a>0&&a<p&&b>0&&b<p&&b%2===eps*(a%2)?choose(p,a)*choose(p,b):0);
        assert(totals[eps][a*side+b]===want,`ensemble formula p=${p} eps=${eps} a=${a} b=${b}`);
      }
      const bounds=[];
      for(let t=1;t<p;t++){
        let B=0;
        for(let a=0;a<=p;a++)for(let b=0;b<=p;b++)if(a+b>0&&a+b<=t)B+=totals[eps][a*side+b];
        const bad=Object.entries(hist[eps]).reduce((acc,[d,c])=>acc+(Number(d)<=t?c:0),0);
        assert(B%p===0 && bad<=B/p,"orbit-refined union bound");
        if(B/p<M) bounds.push({t,bad,upper:B/p});
      }
      console.log(JSON.stringify({p,eps,codes:M,words:M*size,hist:hist[eps],bounds}));
    }
  }
  console.log("PASS: all per-code orbit, symmetry, parity, ensemble and distance-bound assertions.");
}
verify();
