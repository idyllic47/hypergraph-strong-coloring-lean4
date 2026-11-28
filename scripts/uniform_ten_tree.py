"""Adversarial third/fourth-anchor search for ten-uniform hypergraphs."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations
import numpy as np
from anchor_table_search import PALETTES, MEMBER, OUTSIDE


def candidates(anchors, word, known, lower):
    n=len(word)
    masks=[sum(1<<i for i in a) for a in anchors]
    reps={}
    for p in PALETTES:
        pool=[i for i,c in enumerate(word) if c in p]
        if 6 in p and all(len(set(pool)&a)>=lower for a in anchors):
            return None
        for subset in combinations(pool,10):
            e=sum(1<<i for i in subset)
            hits=[(e&a).bit_count() for a in masks]
            if min(hits)<lower or set(hits)&known:
                continue
            key=tuple(sorted(tuple(i in a for a in anchors) for i in subset))
            reps[key]=set(subset)
    return list(reps.values())


def table(anchors, known, lower, seed, rounds=230):
    n=max(max(a) for a in anchors)+1
    rng=np.random.default_rng(seed)
    pop=rng.integers(0,7,(64,n))
    minimum=10**6
    best=None
    for _ in range(rounds):
        hits=[MEMBER[pop[:,sorted(a)]].sum(axis=1,dtype=np.int16) for a in anchors]
        total=MEMBER[pop].sum(axis=1,dtype=np.int16)+10*OUTSIDE
        slack=np.minimum(total-9,np.minimum.reduce(hits)-lower+1)
        for h in hits:
            # Possible overlap with a ten-set ranges from max(lower,10-out) to h.
            # If all values lie in the closed overlap set, discard the palette.
            for k in known:
                slack=np.where((h==k)&(total-h<=10-k),0,slack)
        score=(np.maximum(slack,0)*(1+15*OUTSIDE)).sum(axis=1)
        i=score.argmin()
        if score[i]<minimum:
            best=pop[i].copy()
            minimum=score[i]
            if minimum==0:
                break
        elite=pop[np.argsort(score,kind="stable")[:8]]
        pop=elite[rng.integers(0,8,len(pop))].copy()
        pop=np.where(rng.random(pop.shape)<rng.choice([.08,.18,.32],(len(pop),1)),
                     rng.integers(0,7,pop.shape),pop)
        pop[0]=elite[0]
    return best,candidates(anchors,best,known,lower)


def certify(anchors, known, lower, seed, depth, log):
    if depth==0:
        return False
    for trial in range(3):
        word,kids=table(anchors,known,lower,seed+trial*300)
        if kids is None or len(kids)>5 or (kids and depth==1):
            continue
        if any(e in anchors for e in kids):
            continue
        subtree=[]
        if all(certify(anchors+[e],known,lower,seed+30+i,depth-1,subtree)
               for i,e in enumerate(kids)):
            log.append((len(anchors),"".join(map(str,word)),len(kids)))
            log.extend(subtree)
            return True
    return False


if __name__=="__main__":
    for lower in (3,4):
        known={5}
        for r in (6,4,3):
            if r<lower:
                continue
            a=set(range(10))
            b=set(range(r))|set(range(10,20-r))
            log=[]
            ok=certify([a,b],known,lower,100*r,3,log)
            if ok:
                known.add(r)
            print("minimum overlap >=",lower,"pair",r,"closed",ok,"certificates",log)

