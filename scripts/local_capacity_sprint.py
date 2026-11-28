"""Exact finite certificates for rank nine, short subedges and 21 vertices in P04."""
from itertools import combinations, product

COLORS = range(7)
PALETTES = tuple(frozenset(p) for p in combinations(COLORS,3))
assert all(any(set(p) <= q for q in PALETTES) for p in product(COLORS,repeat=3))

# The strings give colors on the intersection, first difference, second difference.
# Coordinates in all union tables use that block order. The exterior has color 6.
ROWS = {
    (7,3,8): ("012","0123","34455"),
    (7,4,8): ("0123","012","4455"),
    (7,3,9): ("012","0123","344445"),
    (7,4,9): ("0123","445","01235"),
    (8,3,9): ("012","01233","444555"),
    (8,4,9): ("0123","0123","44455"),
    (9,3,9): ("012","012334","345555"),
    (9,4,9): ("0123","01234","45555"),
    (9,5,9): ("01234","0123","5555"),
    (9,4,10): ("0123","01234","455555"),
}


def possible(minimum, anchors, colors, exterior):
    """All compatible bad sets, conditional on every exterior palette failing a hit."""
    edges = set()
    for p in PALETTES:
        pool = {i for i,x in enumerate(colors) if int(x) in p}
        if any(len(a & pool)<3 for a in anchors):
            continue
        assert exterior not in p
        for size in range(minimum,len(pool)+1):
            for points in combinations(pool,size):
                e = frozenset(points)
                if all(len(a & e)>=3 for a in anchors):
                    edges.add(e)
    return edges


def pairs():
    for (m,r,k),blocks in ROWS.items():
        assert tuple(map(len,blocks))==(r,m-r,k-r)
        a = set(range(m))
        b = set(range(r)) | set(range(m,m+k-r))
        bad = possible(m,[a,b],''.join(blocks),6)
        shapes = {(len(a&e),len(e)) for e in bad}
        expected = {(7,3,9): {(3,7),(3,8),(4,7),(4,8)},
                    (9,3,9): {(3,9),(4,9)}, (9,4,10): {(3,9),(4,9)}}
        assert shapes == expected.get((m,r,k),set())
        if (m,r,k)==(9,3,9):
            exceptional = [e for e in bad if len(a&e)==3]
            assert len(exceptional)==1 and exceptional[0]==(b-a)|{6,7,8}
            # For the third template reorder A minus B to put its chosen triple first.
            c = (b-a) | {3,4,5}
            assert not possible(9,[a,b,c],"333610121045546",2)
        print(f'pair {m}/{r}/{k}: {len(bad)} compatible bad sets')
    print('third anchor: PASS')


def slots():
    for m,inside,outside in [(7,[2,2,2,1],[5,5,4]),(8,[2,2,2,2],[5,4,4]),
                              (9,[2,2,2,2,1],[6,6])]:
        assert sum(inside)==m and sum(outside)==21-m
        shapes=set()
        for p in PALETTES:
            a=sum(inside[i] for i in p if i<len(inside))
            b=sum(outside[i-len(inside)] for i in p if i>=len(inside))
            shapes.update((r,k) for r in range(3,a+1) for k in range(m,r+b+1))
        for r,k in shapes:
            assert any((m,r,h) in ROWS for h in range(k,11))
        print('21 slots',m,sorted(shapes))


if __name__ == '__main__':
    pairs()
    slots()
