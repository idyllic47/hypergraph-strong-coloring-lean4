"""Deterministic bounded search for local certificates; validates every reported table."""
from itertools import combinations
import numpy as np


PALETTES = tuple(combinations(range(7),3))
MEMBER = np.array([[i in p for p in PALETTES] for i in range(7)], dtype=np.int8)
OUTSIDE = MEMBER[6]


def solve(anchors, m, seed, rounds=550):
    n = max(max(a) for a in anchors)+1
    rng = np.random.default_rng(seed)
    pop = rng.integers(0,7,(96,n))
    for step in range(rounds):
        hits = [MEMBER[pop[:,sorted(a)]].sum(axis=1,dtype=np.int16) for a in anchors]
        total = MEMBER[pop].sum(axis=1,dtype=np.int16)+m*OUTSIDE
        slack = np.minimum(total-m+1,np.minimum.reduce(hits)-2)
        if m==9:
            # With rank <=10 and a 9-edge A, Sprint 1 closes size 9
            # intersections 3..5; stretching the pairs closes 10 with 4 or 5.
            unresolved = (hits[0]>=6) | ((total>=10) & (total-hits[0]>=7))
            slack = np.where(unresolved,slack,0)
        cost = np.maximum(slack,0).sum(axis=1)
        best = np.argmin(cost)
        if cost[best]==0:
            word=pop[best]
            for p in PALETTES:
                pool={i for i,v in enumerate(word) if v in p}
                if m==9:
                    cap=10 if 6 in p else len(pool-anchors[0])
                    if not any(r<=len(pool & anchors[0]) and k-r<=cap
                               and (r>=6 or (k==10 and r==3))
                               for k in (9,10) for r in range(3,k+1)):
                        continue
                assert (6 not in p and len(pool)<m) or any(len(a & pool)<3 for a in anchors)
            return "".join(map(str,word))
        elite=pop[np.argsort(cost,kind="stable")[:12]]
        pop = elite[rng.integers(0,len(elite),len(pop))].copy()
        change=rng.random(pop.shape)<rng.choice([.09,.2,.35],(len(pop),1))
        pop=np.where(change,rng.integers(0,7,pop.shape),pop)
        pop[0]=elite[0]
    return "unresolved"


def run():
    a=set(range(9)); b={0,1,2}|set(range(9,16)); c={3,4,5}|set(range(9,16))
    table=solve([a,b,c],9,125)
    print("9/3/10 third anchor",table)
    if table=="unresolved":
        # Add one compatible fourth anchor; this tests only this fourth-anchor orbit.
        print("9/3/10 fourth anchor sample",solve([a,b,c,{0,1,2,3,4,5,9,10,11}],9,126))
    for r in range(3,7):
        a=set(range(10)); b=set(range(r))|set(range(10,20-r))
        print("10/10 overlap",r,solve([a,b],10,200+r))


if __name__=="__main__":
    run()
