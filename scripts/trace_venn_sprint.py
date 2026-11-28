"""Palette checks for Colucci-Gyarfas Theorem 2 and the ordered deletion lemma."""
from itertools import combinations,product


def cg():
    for priv,outer in [((1,2,3),(1,2)),((1,3),(2,)),((2,),(1,)),((),(1,))]:
        # One representative per uniform block; only labels marked '*' have
        # unbounded positive multiplicity. Singleton labels give exact hit caps.
        blocks=[({1,3},1,1),({1,3},3,2),({1,2},2,1),({1,2},4,2),({2,3},5,2)]
        blocks.extend(({i},i,2) for i in priv)
        anchors=[{j for j,(s,_,_) in enumerate(blocks) if i in s} for i in (1,2,3)]
        assert all(len({blocks[j][1] for j in a})>=3 for a in anchors)
        left=[]
        for pair in combinations(range(1,6),2):
            p=set(pair)
            pool={j for j,(_,c,_) in enumerate(blocks) if c in p}
            if any(sum(blocks[j][2] for j in a & pool)<2 for a in anchors):
                continue
            # Test the inside-only case independently of extension policy.
            subset=any(pool < a for a in anchors)
            smaller=any(not (pool & a & b) and (pool|a|b)!=set(range(len(blocks)))
                        for a,b in combinations(anchors,2))
            if not (subset or smaller):
                assert priv==(2,) and pair==(2,3)
                a,b=anchors[1:]
                assert not(pool&a&b) and len(a-b-pool)>0 and len(b-a-pool)>0
            if p.intersection(outer):
                left.append(pair)
        assert left==([(1,5),(2,3)] if len(priv)==3 else [])
    print('CG four private-part cases, ten palettes each: PASS')


def ordered():
    # By intersecting each input with T, testing full T covers every relative order.
    subsets=range(1<<7)
    for j in (1,2,3):
        prefix=[sum(1<<i for i in [k for k in range(7) if e>>k&1][:j]) for e in subsets]
        assert all(((e&f)&(prefix[e]|prefix[f])).bit_count()<=j for e,f in product(subsets,repeat=2))
    print('ordered prefix loss, 7 positions, 49152 comparisons: PASS')


def venn():
    p,q,r=[set(range(i,i+4)) for i in (0,4,8)]
    anchors=[p|q,p|r,q|r]
    for core in (0,1):
        z={12} if core else set()
        a,b,c=[e|z for e in anchors]
        d=({0,1,2,4,5,6,8,9,10} if core else {0,1,2,4,5,6,13,14,15})
        family=[a,b,c,d]
        triples=list(combinations(family,3))
        assert min(len(e&f) for e,f in product(family,repeat=2))>=3
        assert (core,len(a|b|c))==min((len(e&f&g),len(e|f|g)) for e,f,g in triples)
        assert all(not(e<f) for e,f in product(family,repeat=2))
        types={tuple(v in e for e in (a,b,c)) for v in d}
        assert len(types)==3
    print('minimum-union triples, core 0 and 1, three-region obstruction: PASS')


def small_edges():
    # Exercise the lifting step itself, for every permitted residual coloring.
    for t in (2,3):
        for j in range(1,t+1):
            for T in range(16):
                for e in range(16):
                    inside=[i for i in range(4) if (e&T)>>i&1]
                    if e.bit_count()<t or len(inside)<j:
                        continue
                    tail=e ^ sum(1<<i for i in inside[:j])
                    for c in product(range(3),repeat=4):
                        if len({c[i] for i in range(4) if tail>>i&1})<min(t+1-j,tail.bit_count()):
                            continue
                        assert len({3+i if T>>i&1 else c[i] for i in range(4) if e>>i&1})>=min(t+1,e.bit_count())
    print('short edges and ordered recoloring on four slots: PASS')

if __name__=='__main__':
    cg()
    ordered()
    small_edges()
    venn()

