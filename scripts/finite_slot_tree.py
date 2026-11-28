"""Finite 24-slot template search with exact verification of every accepted branch."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations
import numpy as np
from anchor_table_search import MEMBER, PALETTES


def shapes(pool, a, m):
    h=len(pool&a)
    return {(r,k) for r in range(3,h+1) for k in range(m,r+len(pool)-h+1)}


def options(anchors,word,m,known):
    reps={}
    for p in PALETTES:
        pool={i for i,c in enumerate(word) if c in p}
        if not shapes(pool,anchors[0],m)-known or any(len(pool&a)<3 for a in anchors):
            continue
        for k in range(m,len(pool)+1):
            for sub in combinations(sorted(pool),k):
                e=set(sub)
                if any(len(a)==m and (len(e&a),k) in known for a in anchors):
                    continue
                if any(len(e&a)<3 or e<a or a<e for a in anchors):
                    continue
                key=tuple(sorted(tuple(i in a for a in anchors) for i in e))
                reps[key]=e
    return list(reps.values())


def select(n,m,anchors,known,seed):
    rng=np.random.default_rng(seed)
    # Precompute whether a palette can contain any unresolved witness.
    penalty=np.zeros((n+1,n+1),dtype=np.int16)
    for h in range(m+1):
        for o in range(n-m+1):
            vals=[k for r in range(3,h+1) for k in range(m,r+o+1)
                  if (r,k) not in known and (r<m or k==m)]
            if vals:
                penalty[h,o]=1+h+o-min(vals)
    pop=rng.integers(0,7,(64,n))
    best_score=10000
    for _ in range(220):
        total=MEMBER[pop].sum(axis=1,dtype=np.int16)
        hits=[MEMBER[pop[:,sorted(a)]].sum(axis=1,dtype=np.int16) for a in anchors]
        slack=np.minimum.reduce([penalty[h,total-h] for a,h in zip(anchors,hits) if len(a)==m])
        score=np.minimum(slack,np.maximum(0,np.minimum.reduce(hits)-2)).sum(axis=1)
        i=score.argmin()
        if score[i]<best_score:
            best_score=score[i]
            word=pop[i].copy()
            if best_score==0:
                break
        elite=pop[np.argsort(score,kind="stable")[:8]]
        pop=elite[rng.integers(0,8,len(pop))].copy()
        pop=np.where(rng.random(pop.shape)<rng.choice([.08,.18,.3],(len(pop),1)),
                     rng.integers(0,7,pop.shape),pop)
        pop[0]=elite[0]
    return word


def tree(n,m,anchors,known,seed,depth,record=None):
    for trial in range(2):
        word=select(n,m,anchors,known,seed+trial)
        kids=options(anchors,word,m,known)
        if not kids:
            if "--trace" in sys.argv:
                print("leaf", [sorted(a) for a in anchors], "".join(map(str,word)))
            if record is not None:
                record.append((sum(1<<i for i in anchors[-1]), "".join(map(str,word)), []))
            return 1
        if "--trace" in sys.argv:
            print("attempt", [sorted(a) for a in anchors], "".join(map(str,word)),len(kids))
        if depth>1 and len(kids)<=4 and not any(e in anchors for e in kids):
            children=[]
            leaves=[tree(n,m,anchors+[e],known,seed+35+j,depth-1,children) for j,e in enumerate(kids)]
            if all(leaves):
                if record is not None:
                    record.append((sum(1<<i for i in anchors[-1]), "".join(map(str,word)), children))
                return 1+sum(leaves)
    return 0


def run(n,m,record=None):
    a=set(range(m))
    known={(r,k) for r in range(3,6 if m==9 else 5)
           for k in range(m,11)} if m<=9 else set()
    if m==10:
        known.update({(4,10),(5,10)})
    for step in range(4):
        choices=[]
        for inner in range(1,8):
            for outer in range(1,8):
                word=[i%inner for i in range(m)]+[6-i%outer for i in range(n-m)]
                missing=set().union(*(shapes({i for i,c in enumerate(word) if c in p},a,m)
                                      for p in PALETTES))-known
                missing={s for s in missing if s[0]<m or s[1]==m}
                if (m,m) not in missing:
                    choices.append(missing)
        targets=min(choices,key=lambda s:(len(s),sum(k for r,k in s),sorted(s)))
        if not targets:
            print(n,m,"closed")
            return
        progress=False
        alternatives = sorted(choices,key=lambda s:(len(s),sum(k for r,k in s),sorted(s)))
        test = targets | (set.union(*[s for s in alternatives if len(s)<=len(targets)+2]) if n==24 else set())
        for r,k in sorted(test):
            b=set(range(r))|set(range(m,m+k-r))
            nodes=tree(n,m,[a,b],known,300*r+k,3,record)
            if nodes:
                known.add((r,k))
                progress=True
        if not progress:
            break
    print(n,m,"remaining",sorted(targets-known))


if __name__=="__main__":
    for n in (22,23,24):
        for m in range(7, 1+sum(sorted([n//7+(i<n%7) for i in range(7)], reverse=True)[:3])):
            run(n,m)

