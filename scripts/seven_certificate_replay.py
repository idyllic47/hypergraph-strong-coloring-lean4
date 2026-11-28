"""Fixed seven-color proof tables. Pure standard library, no search or solver."""
from itertools import combinations

PALETTES = list(combinations("0123456", 3))
FINITE = {
    9: [(65039, '35220404651531630124640', [(6884082, '21240550641366133400255',
         [(7095538, '05664322134211065634150', [])])])],
    10: [(130055, '60514452132056362140341', [(6725945, '62152500164043345634213', [])]),
         (130063, '51364424006135225060134', [(4793265, '10351535264443006022146', []),
          (4924337, '34562110052342365400611', [(7096801, '52501132036666044154432', [])])])],
    11: [(522247, '25604650010112353364442', [(3884440, '41130115653442002562634',
          [(6298735, '16443304626105515225203', [])])])]
}


def first(k):
    return (1 << k)-1


def signature(edge, anchors):
    return sorted(tuple(bool(a & (1 << i)) for a in anchors)
                  for i in range(edge.bit_length()) if edge >> i & 1)


def replay(m, anchors, word, children, known, outside="6", rank=None):
    assert set(word)<=set("0123456") and all(a<=first(len(word)) for a in anchors)
    for p in PALETTES:
        pool = [i for i,c in enumerate(word) if c in p]
        bits = sum(1<<i for i in pool)
        if any((bits&a).bit_count()<3 for a in anchors):
            continue
        assert outside not in p
        for k in range(m,1+min(len(pool),rank or len(pool))):
            for sub in combinations(pool,k):
                e=sum(1<<i for i in sub)
                if any((a&e).bit_count()<3 or (e!=a and a&e in (e,a)) for a in anchors):
                    continue
                if any(min(k,a.bit_count())==m and
                       ((e&a).bit_count(),max(k,a.bit_count())) in known for a in anchors):
                    continue
                assert any(signature(e,anchors)==signature(c,anchors) for c,_,_ in children), (
                    m,anchors,word,sub)
    for c,w,subtree in children:
        replay(m,anchors+[c],w,subtree,known,outside,rank)


def pair(m,r,k,word,known,children=(),rank=None):
    a=first(m)
    b=first(r) | first(k-r)<<m
    replay(m,[a,b],word,children,known,rank=rank)
    known.add((r,k))


def pair_tables():
    result={m:set() for m in range(7,12)}
    # Each string is in common, first-only, second-only order.
    for m,r,word in [(7,3,"012012334455"),(7,4,"01230124455"),
                     (8,3,"0120123344555"),(8,4,"012301234445"),
                     (7,3,"0120123344445"),(7,4,"012344501235"),
                     (8,3,"01201233444555"),(8,4,"0123012344455"),
                     (9,4,"01230123445555"),(9,5,"0123401235555"),
                     (7,3,"01201233444454"),(7,4,"0123445012355"),
                     (8,3,"012012334445553"),(8,4,"01230123444554"),
                     (9,5,"01234012355555")]:
        for k in range(m,len(word)-m+r+1):
            if (r,k) not in result[m]:
                pair(m,r,k,word[:m+k-r],result[m])
    for k,w,cw,ext in [(9,"012012334345555","333610121045546","2"),
                         (10,"0120123343455555","4021314030525554","6")]:
        if k==10:
            pair(9,4,10,"012301234455555",result[9])
        c=56 | first(k-3)<<9
        if ext!="6":
            cw=cw.translate(str.maketrans(ext+"6","6"+ext))
        pair(9,3,k,w,result[9],[(c,cw,[])])
    pair(10,5,10,"301254444405132",result[10])
    pair(10,4,10,"1235032501444404",result[10],[(64920,"0112513554240343",[])])
    uniform=result[10].copy()
    pair(10,3,10,"15322222404413005",uniform,[(52216,"44432203100535155",[])],10)
    return result


def slots(known):
    n=23
    for m in range(7,12):
        a=first(m)
        for e,w,children in FINITE.get(m,[]):
            r=(a&e).bit_count()
            k=e.bit_count()
            replay(m,[a,e],w,children,known[m],None)
            known[m].add((r,k))
        for inner,outer in ((i,j) for i in range(1,8) for j in range(1,8)):
            word="".join(str(i%inner) for i in range(m))+"".join(str(6-i%outer) for i in range(n-m))
            # Test the root using capacities, avoiding enumeration of large losing pools.
            for p in PALETTES:
                h=sum(c in p for c in word[:m])
                o=sum(c in p for c in word[m:])
                if any((r,k) not in known[m] for r in range(3,h+1)
                       for k in range(m,r+o+1) if r<m or k==m):
                    break
            else:
                print("23-slot root",m,word)
                break
        else:
            raise AssertionError(m)


if __name__=="__main__":
    known=pair_tables()
    print("unlimited exterior pair and third-anchor certificates: PASS")
    slots(known)
