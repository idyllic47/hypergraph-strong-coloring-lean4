"""Deterministic CP-SAT separation, exact cyclic orbit generation and template audit."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random

from ortools.sat.python import cp_model


def mask(points):
    return sum(1 << v for v in points)


def members(edge):
    while edge:
        bit = edge & -edge
        yield bit.bit_length() - 1
        edge ^= bit


def color(n, edges, anchor=()):
    """Solve a relaxation, add violated edges, return only independently checked witnesses."""
    model = cp_model.CpModel()
    x = [[model.new_bool_var(f"x_{v}_{i}") for i in range(7)] for v in range(n)]
    for row in x:
        model.add_exactly_one(row)
    for i, v in enumerate(anchor):
        model.add(x[v][i] == 1)
    for v, row in enumerate(x):
        for i, var in enumerate(row):
            model.add_hint(var, int(i == v % 7))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    while True:
        status = solver.solve(model)
        if status == cp_model.INFEASIBLE:
            return None
        assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        c = tuple(next(i for i, var in enumerate(row) if solver.value(var)) for row in x)
        bad = [e for e in edges if len({c[v] for v in members(e)}) < min(4, e.bit_count())]
        if not bad:
            return c
        for e in bad[:32]:
            seen = [model.new_bool_var("") for _ in range(7)]
            for i, var in enumerate(seen):
                model.add_bool_or([x[v][i] for v in members(e)]).only_enforce_if(var)
            model.add(sum(seen) >= min(4, e.bit_count()))


def orbit(n, seed):
    full = (1 << n) - 1
    x = seed
    result = []
    while not result or x != seed:
        result.append(x)
        x = ((x << 1) & full) | (x >> (n - 1))
    return tuple(result)


def cyclic_candidates(n):
    groups = []
    for k in (7, 8, 9):
        if k * (k - 1) < 3 * (n - 1):
            continue
        seen = set()
        for tail in combinations(range(1, n), k-1):
            e = 1 | mask(tail)
            if e in seen:
                continue
            o = orbit(n, e)
            seen.update(o)
            if all((e & f).bit_count() >= 3 for f in o):
                groups.append(o)
    return groups


def cegar(n, groups, anchor=(), limit=40):
    """Search a union of groups blocking every (optionally precolored) witness."""
    master = cp_model.CpModel()
    pick = [master.new_bool_var("") for _ in groups]
    master.minimize(sum(pick))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1

    witness = tuple(i % 7 for i in range(n))
    cuts = 0
    for step in range(limit):
        classes = [mask(v for v in range(n) if witness[v] == i) for i in range(7)]
        pools = [a | b | c for a, b, c in combinations(classes, 3)]
        pools = [p for p in pools if p.bit_count() >= 7]
        master.add_bool_or([pick[i] for i, group in enumerate(groups)
                            if any(e & p == e for e in group for p in pools)])
        while True:
            status = solver.solve(master)
            if status == cp_model.INFEASIBLE:
                return f"exhausted witnesses={step+1} conflicts={cuts}"
            assert status == cp_model.OPTIMAL
            chosen = [i for i, var in enumerate(pick) if solver.value(var)]
            conflicts = [(i, j) for i, j in combinations(chosen, 2)
                         if any((a & b).bit_count() < 3 for a in groups[i] for b in groups[j])]
            if not conflicts:
                break
            for i, j in conflicts:
                master.add_bool_or([~pick[i], ~pick[j]])
            cuts += len(conflicts)
        edges = [e for i in chosen for e in groups[i]]
        witness = color(n, edges, anchor)
        if witness is None:
            raise RuntimeError(("infeasible coloring", n, anchor, edges))
    return f"iteration limit={limit} conflicts={cuts}"


def design(name, n, edges, anchor=()):
    edges = sorted(set(edges))
    intersection = min((e & f).bit_count() for e in edges for f in edges)
    if intersection < 3:
        print(name, n, len(edges), "excluded min-intersection", intersection)
        return
    c = color(n, edges, anchor)
    assert c is not None
    print(name, n, len(edges), "min-intersection", intersection, "witness", "".join(map(str,c)))


def designs():
    for q in (2, 3, 5):
        # Affine points (x,y), one infinity point per slope including vertical.
        lines = [{x*q + (m*x+b) % q for x in range(q)} | {q*q+m}
                 for m in range(q) for b in range(q)]
        lines += [{x*q+y for y in range(q)} | {q*q+q} for x in range(q)]
        lines.append(set(range(q*q,q*q+q+1)))
        n = q*q+q+1
        design(f"PG(2,{q}) complements", n, [((1<<n)-1) ^ mask(line) for line in lines])
        design(f"PG(2,{q}) tripled", 3*n, [mask(3*v+i for v in line for i in range(3)) for line in lines])
        if q >= 3:
            petals = [mask(7+3*v+i for v in line for i in range(3)) for line in lines]
            triples = [mask(t) for t in combinations(range(7),3)]
            edges = [127] + [t | petal for t in triples for petal in petals]
            design(f"exact tau3=7 PG(2,{q})", 7+3*n, edges, range(7))
    for p in (11, 19, 23, 31):
        seed = mask({i*i % p for i in range(1,p)})
        design(f"Paley {p}", p, orbit(p,seed))
        design(f"Paley {p} complements", p, orbit(p,((1<<p)-1)^seed))
    base = [mask(e) for e in combinations(range(9),6)]
    design("two-fold vertex blow-up",18,[mask(2*v+i for v in members(e) for i in range(2)) for e in base])
    design("two disjoint copies joined by all unions",18,[a | b<<9 for a in base for b in base])
    # Two nine-point supports overlap in eight points. Mandatory private vertices
    # 10,11,12 give all cross-pairs at least three common vertices.
    design("overlapping padded copies",13,[e | (7<<10) for a in base for e in (a,a<<1)])


def boundary():
    # Exhaust all assignments to the 15 vertices of two 9-edges intersecting in 3,
    # up to permutation within each region and relabeling the six inside colors.
    # The seventh color is reserved for the common exterior.
    k = 9
    pairs = list(combinations(range(6),2))
    triples = list(combinations(range(6),3))
    def sums(counts, subsets):
        return [sum(counts[i] for i in p) for p in subsets]
    hist = [tuple(row.count(i) for i in range(6)) for row in combinations_with_replacement(range(6),6)]
    for shared in ((3,0,0,0,0,0),(2,1,0,0,0,0),(1,1,1,0,0,0)):
        side = [tuple(a+b for a,b in zip(shared,x)) for x in hist]
        large = [sum(1<<i for i,v in enumerate(sums(z,pairs)) if v>=3) for z in side]
        for i,x in enumerate(hist):
            for j,y in enumerate(hist):
                if large[i] & large[j]:
                    continue
                union = tuple(a+b for a,b in zip(side[i],y))
                if any(u>=k and a>=3 and b>=3 for u,a,b in zip(
                        sums(union,triples),sums(side[i],triples),sums(side[j],triples))):
                    continue
                raise AssertionError((shared,x,y))
    print("9/9 intersection 3: exhausted",3*len(hist)**2,"six-color interior histograms")


if __name__ == "__main__":
    boundary()
    designs()
    for n in range(10, 36):
        groups = cyclic_candidates(n)
        counts = Counter(group[0].bit_count() for group in groups)
        print("cyclic", n, sorted(counts.items()), cegar(n,groups),flush=True)
    for n in (16, 19, 23, 30, 35):
        rng = Random(4000+n)
        outside = range(7,n)
        generated = {mask(rng.sample(range(7),3) + rng.sample(outside,6)) for _ in range(512)}
        groups = [(e,) for e in sorted(generated)]
        print("rainbow anchor",n,len(groups),cegar(n,groups,range(7)),flush=True)

