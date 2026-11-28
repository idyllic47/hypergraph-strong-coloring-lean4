"""Seven-color checks for the five-point two-cover and bounded anchor templates."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations, product

from local_capacity_sprint import ROWS, PALETTES


def borrowed():
    # All locally possible relations with one minimum exterior E.
    count = 0
    S = {0, 1}
    for T in map(set, combinations(range(5),2)):
        for size, hit, extra, xhit in product(range(2,9),range(9),range(9),range(2)):
            if hit > size or xhit > hit or hit-xhit > size-1:
                continue
            if hit+extra < size or hit+len(T&S)<3:
                continue
            same = hit==size and extra==0
            for multiple in (False,True):
                if same and not multiple and T!=S:
                    continue
                if multiple and hit==1:
                    continue
                colors = T.copy()
                if hit>xhit:
                    colors.add(5)
                if extra:
                    colors.add(6)
                if xhit:
                    colors.add(6 if multiple else 2)
                assert len(colors)>=4
                count+=1
    print("two-cover local relations:", count, "PASS")


def masks(blocks):
    return [sum(1 << i for i,c in enumerate(blocks) if c in p) for p in PALETTES]


def branches(n, m, anchors, colors):
    # Inclusion-minimal edges only. A failed palette yields one of these witnesses.
    answer = set()
    for pool in masks(colors):
        if pool.bit_count()<m or any((a&pool).bit_count()<3 for a in anchors):
            continue
        free = [i for i in range(n) if pool>>i&1]
        for k in range(m,len(free)+1):
            for sub in combinations(free,k):
                e=sum(1<<i for i in sub)
                if all((e&a).bit_count()>=3 and (e==a or (e&a) not in (a,e)) for a in anchors):
                    answer.add(e)
    return answer


def slots():
    for n in (22,23,24):
        closed = []
        for m in (7,8,9,10,11,12):
            if sum(sorted([n//7+(i<n%7) for i in range(7)],reverse=True)[:3]) < m:
                closed.append(m)
                continue
            for inner in range(1,7):
                colors = [i%inner for i in range(m)] + [inner+i%(7-inner) for i in range(n-m)]
                a=(1<<m)-1
                shapes=set()
                for pool in masks(colors):
                    h=(pool&a).bit_count()
                    o=(pool&~a).bit_count()
                    shapes.update((r,k) for r in range(3,h+1) for k in range(m,r+o+1))
                if all(any(mm==m and rr==r and kk>=k for mm,rr,kk in ROWS) for r,k in shapes):
                    closed.append(m)
                    break
        print("slots",n,"closed minimum sizes",closed)


def rank_ten():
    # Stretch one private block of each known pair template up to rank ten.
    # An unresolved witness is normalized by its three cell counts.
    for m,r in [(7,3),(7,4),(8,3),(8,4),(9,3),(9,4),(9,5)]:
        _,_,k=max(key for key in ROWS if key[:2]==(m,r))
        u,v,w=ROWS[m,r,k]
        n=m+10-r
        a=(1<<m)-1
        b=(1<<r)-1 | ((1<<(10-r))-1)<<m
        best=None
        for suffix in product(range(7),repeat=10-k):
            colors=list(map(int,u+v+w))+list(suffix)
            # An exterior palette capable of hitting both anchors is unbounded.
            if any(6 in p and all((h&pool).bit_count()>=3 for h in (a,b))
                   for p,pool in zip(PALETTES,masks(colors))):
                continue
            bad=branches(n,m,[a,b],colors)
            bad={e for e in bad if e.bit_count()<=10 and not any(
                mm==m and rr==(e&a).bit_count() and kk>=e.bit_count() for mm,rr,kk in ROWS)}
            shapes={(e.bit_count(),(e&a&b).bit_count(),(e&a&~b).bit_count()) for e in bad}
            if best is None or len(shapes)<len(best):
                best=shapes
                best_colors=colors
        print("rank10 pair",m,r,"remaining shapes",sorted(best) if best is not None else "unbounded", "".join(map(str,best_colors)) if best is not None else "")


if __name__=="__main__":
    borrowed()
    slots()
    rank_ten()

