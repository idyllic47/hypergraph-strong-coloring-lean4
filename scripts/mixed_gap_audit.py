"""Bounded witness-directed mixed-rank searches. All checks use integer masks."""
from itertools import combinations
from functools import lru_cache
from random import Random


def mask(points):
    return sum(1 << v for v in points)


def compatible(e, family):
    return all((e & f).bit_count() >= 3 and (e & f) not in (e, f) for f in family)


def small_cover(family, j, budget):
    @lru_cache(None)
    def visit(s):
        for e in family:
            need = j - (s & e).bit_count()
            if need > 0:
                if need + s.bit_count() > budget:
                    return False
                free = [i for i in range(e.bit_length()) if e & ~s & (1 << i)]
                return any(visit(s | mask(part)) for part in combinations(free, need))
        return True
    return visit(0)


def run(n, kind, three_cover=False):
    rng = Random(1900+n)
    vertices = range(n)
    family = []
    if kind == "Fano":
        blocks = [list(range(i, n, 7)) for i in range(7)]
        family = [mask(v for d in (0, 1, 3) for v in blocks[(i+d) % 7]) for i in range(7)]
        family.append(mask(range(7)))
    elif kind in ("Johnson","Johnson-Kneser"):
        for base in combinations(range(11), 7):
            if kind=="Johnson-Kneser":
                pairs=list(combinations(range(5),2))
                disjoint=[(i,j) for i,j in combinations(range(10),2)
                          if set(pairs[i]).isdisjoint(pairs[j])]
                tail={11+h%(n-11) for h,(i,j) in enumerate(disjoint) if i not in base and j not in base}
            else:
                tail=rng.sample(range(11,n),rng.randrange(4))
            family.append(mask(base) | mask(tail))
    else:
        family = [mask(rng.sample(range(11), 7))]
        for normal in range(1, 32):
            sides = [mask(v for v in vertices if (v & normal).bit_count() % 2 == b)
                     for b in (0, 1)]
            rng.shuffle(sides)
            family.extend(next(([e] for e in sides if compatible(e, family)), []))

    required = mask((0,1,3)) if three_cover else (1 << n)-1
    assert all(e & required for e in family)
    for k in (8, 9, 10, 7):
        for _ in range(1600):
            window = range(rng.choice([11, n])) if kind != "Fano" else vertices
            e = mask(rng.sample(window, k))
            if e & required and compatible(e, family):
                family.append(e)
    added = 0
    for step in range(9):
        for trial in range(3000):
            c = [i % 7 for i in vertices]
            rng.shuffle(c)
            classes = [mask(v for v in vertices if c[v] == i) for i in range(7)]
            pools = [a | b | d for a, b, d in combinations(classes, 3)]
            if all(all(e & pool != e for e in family) for pool in pools):
                break
        else:
            raise AssertionError("color sampler exhausted")
        if step == 8:
            break
        rng.shuffle(pools)
        for pool in pools:
            points = [v for v in vertices if pool >> v & 1]
            for trial in range(80):
                k = rng.choice((7, 8, 9, 10))
                if k <= len(points):
                    e = mask(rng.sample(points, k))
                    if e & required and compatible(e, family):
                        family.append(e)
                        break
            else:
                continue
            break
        else:
            break
        added += 1
    assert {7,8,9} <= {e.bit_count() for e in family} and max(map(int.bit_count,family)) >= 10
    assert all(compatible(e, family[:i]) for i,e in enumerate(family))
    covers = [small_cover(sorted(family, key=int.bit_count), j, k)
              for j,k in [(1,2), (2,4), (3,6)]]
    assert not any(covers), covers
    print(kind+("-3cover" if three_cover else ""), n, len(family), "tau2>=6", not small_cover(sorted(family,key=int.bit_count),2,5), "added", added, "witness", "".join(map(str,c)))


if __name__ == "__main__":
    for n, kind in [(n,"Johnson" if n in (22,26,30,34) else "affine" if n==32 else "Fano") for n in range(22,37)]:
        run(n, kind)

    run(28,"Fano",three_cover=True)
    run(27,"Johnson-Kneser")
