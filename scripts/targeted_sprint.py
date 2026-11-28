"""Noncyclic, witness-directed searches. Run with python -B to suppress import caches."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations
from random import Random
from search import mask, members, color


def seed_family(n, size, kind, rng):
    full = list(range(n))
    if kind == "affine":
        # One hyperplane from each parallel class of affine 5-space over F_2.
        edges = []
        for normal in range(1,32):
            side = rng.randrange(2)
            edges.append(mask(v for v in full if ((v & normal).bit_count() % 2) == side))
    else:
        edges = []
    for _ in range(18000):
        e = mask(rng.sample(full, size))
        if permitted(e, edges, kind):
            edges.append(e)
    return edges


def permitted(e, edges, kind):
    return ((kind != "three-cover" or e & 7) and
            all((e & f).bit_count() >= 3 and (e & f) not in (e,f) for f in edges))


def run(n, size, kind):
    rng = Random(n * 100 + size)
    edges = seed_family(n,size,kind,rng)
    additions = 0
    for step in range(17):
        c = color(n, edges)
        if c is None:
            assert min((e & f).bit_count() for e in edges for f in edges) >= 3
            raise RuntimeError(("unrestricted infeasible",n,edges))
        assert all(len({c[i] for i in members(e)}) >= 4 for e in edges)
        if step == 16:
            break
        pools = [tuple(i for i in range(n) if c[i] in p) for p in combinations(range(7),3)]
        rng.shuffle(pools)
        found = None
        for pool in pools:
            if len(pool) < size:
                continue
            for _ in range(100):
                e = mask(rng.sample(pool,size))
                if permitted(e,edges,kind):
                    found = e
                    break
            if found is not None:
                break
        if found is None:
            break
        edges.append(found)
        additions += 1
    lower = all(any((s & e).bit_count() < 3 for e in edges)
                for s in map(mask,combinations(range(n),6)))
    meet = min((e & f).bit_count() for e in edges for f in edges)
    assert meet>=3 and lower
    print(kind,n,len(edges),min(e.bit_count() for e in edges),meet,
          'tau3>=7', 'added',additions,'witness',''.join(map(str,c)))


if __name__ == "__main__":
    run(24,10,"three-cover")
    run(23,10,"asymmetric")
    run(32,11,"affine")
