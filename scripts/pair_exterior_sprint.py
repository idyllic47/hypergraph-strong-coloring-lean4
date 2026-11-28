"""Exhaustive seven-color histogram test for the 9/3/9 pair on an unlimited exterior."""
from itertools import combinations, combinations_with_replacement
import numpy as np


def check():
    palettes = list(combinations(range(7),3))
    matrix = np.array([[i in p for p in palettes] for i in range(7)],dtype=np.int16)
    bits = 1 << np.arange(len(palettes),dtype=np.int64)
    h = np.array([np.bincount(x,minlength=7) for x in combinations_with_replacement(range(7),6)])
    exterior = [sum(1<<j for j,p in enumerate(palettes) if a in p) for a in range(7)]
    count = static = sequential = 0
    example = None
    for z in ([3,0,0,0,0,0,0],[2,1,0,0,0,0,0],[1,1,1,0,0,0,0]):
        side = (h+z) @ matrix
        flags = (side>=3) @ bits
        for i,x in enumerate(h):
            possible = flags[i] & flags
            big = ((x @ matrix + side)>=9) @ bits
            ok = (possible & big)==0
            count += len(h)
            static += sum(np.count_nonzero(ok & ((possible & a)==0)) for a in exterior)
            for a,b in combinations(range(7),2):
                candidates = np.flatnonzero(ok & ((possible & (exterior[a] & exterior[b]))==0))
                for j in candidates:
                    f = int(possible[j])
                    u = x+h[j]+z
                    left = [p for t,p in enumerate(palettes) if a in p and f>>t&1]
                    right = [p for t,p in enumerate(palettes) if b in p and f>>t&1]
                    if all(sum(u[k] for k in set(p)&set(q))<=1 for p in left for q in right):
                        sequential += 1
                        if example is None:
                            example = (z,x.tolist(),h[j].tolist(),a,b)
    print('histograms',count,'static choices',static,'split certificates',sequential)
    if example is not None:
        print(example)


if __name__ == '__main__':
    check()
