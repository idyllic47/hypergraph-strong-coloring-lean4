"""P04 specialization of the Hendrey--Illingworth--Kamcev--Tan crown argument.

A split sequence meets at most t previous membership regions at each step and
contains none of them. Keep only the inclusion-minimal edges, after treating a
t-edge separately. On the last edge of any such sequence the traces of all
earlier edges are unions of the parts of at most t regions on that edge. They
are nonempty proper subsets, so there are at most q=2**t-2 distinct traces.
Select a most frequent trace and recurse backwards. F(2)=2 and
F(s)=q*(F(s-1)-1)+2 suffice to extract s edges on which the earlier traces
coincide on each later edge. These form a bromeliad (strictly nested cores
and pairwise disjoint petals), as checked in extracted().

If L split edges are already fixed, there are at most 1+t*L regions. Delete
the first small-region vertex of each edge meeting a small region (size <=t).
The residuals are (t-1)-intersecting. A t-strong coloring of them can be
refined on each large region to use at least t+1 colors, while every vertex
of each small region gets its own color. Use disjoint palettes for regions.
Every bad edge thus extends the split sequence. This costs at most
max(U[t-1],t+1)*(1+t*L) colors, independent of the number of vertices.

Set b=t+1, M=F(b), h=F(b+1). In a subfamily above the threshold, grow M
split edges after the chosen prefix and extract a compatible b-bromeliad.
Minimize its crown size among compatible b-bromeliads. Its t nonouter petals
and its outer edge are disjoint, and every edge hits the outer edge. A
(t+1)-coloring separates those t petals and their complement. Thus if all
subfamilies missing one specified petal are colorable with r colors, taking
the product uses at most (t+1)*r**t colors. Otherwise choose a nonouter edge
whose petal is avoided by a subfamily above r, and continue in that subfamily.
Only h-1 applications of pruning are needed: at the final step any nonouter
edge of the last bromeliad will do. Throughout, L <= h+M-2.

Extract a (b+1)-bromeliad from the h chosen edges. Its tail is a compatible
b-bromeliad in the family where the first chosen edge of this subsequence
was selected. Its crown is strictly smaller than the intersection of the
first two edges of the subsequence. That intersection lies inside the first
selected edge's original core (the second avoids its petal), which in turn
lies inside its original crown. This contradicts the original minimum.
"""
from itertools import combinations, permutations


def regions(seq, full):
    cells = [full]
    for e in seq:
        cells = [s for cell in cells for s in (cell & e, cell & ~e) if s]
    return cells


def extracted(seq, full, t):
    for j,e in enumerate(seq):
        cells = regions(seq[:j],full)
        hit = [c for c in cells if c&e]
        assert len(hit)<=t and all(c&~e for c in hit)
        traces = {f&e for f in seq[:j]}
        assert len(traces)<=2**t-2 and (not j or len(traces)==1)
    cores = [seq[0]&e for e in seq]
    petals = [e&~seq[0] for e in seq]
    assert cores[-1] and all(a!=b and a&b==b for a,b in zip(cores,cores[1:]))
    assert all(not (a&b) for a,b in combinations(petals,2))


def replay():
    # Exhaust ordered triples of equal-size edges on 7 points, using ordinary
    # intersection here so the small universe admits several distinct traces.
    family=[sum(1<<v for v in s) for s in combinations(range(7),3)]
    red=0
    for seq in permutations(family,3):
        if not all(a&b for a,b in combinations(seq,2)):
            continue
        if any(not(c&~e) or sum(bool(d&e) for d in regions(seq[:j],127))>3
               for j,e in enumerate(seq) for c in regions(seq[:j],127)):
            continue
        if (seq[0]&seq[2])==(seq[1]&seq[2]):
            extracted(seq,127,3)
            red+=1
    # Positive example with five edges, a three-point final core and distinct petals.
    seq=[(1<<(7-i))-1 | (0 if not i else 1<<(7+i)) for i in range(5)]
    full=(1<<13)-1
    extracted(seq,full,3)
    assert all((a&b).bit_count()>=3 for a,b in combinations(seq,2))
    f=[2]
    for _ in range(3):
        f.append(6*(f[-1]-1)+2)
    base=5*(1+3*(f[-1]+f[-2]-2))
    assert (f,base)==([2,8,44,260],4535)
    print('homogeneous split triples:',red,'; length-five witness: PASS')
    print('F(2..5) =',f,'base =',base,'prunings =',f[-1]-1)


if __name__=='__main__':
    replay()
