"""Independent enumeration of the local capacity and 19-position certificates."""
from itertools import combinations, combinations_with_replacement, product


def hist(labeling):
    return [labeling.count(i) for i in range(6)]


def find_template(m, r, size):
    """Search one representative for each partition of the shared vertices.
    Colors 0..5 are available inside the union. Color 6 is reserved for its exterior.
    """
    choices = range(6)
    palettes = [(p, False) for p in combinations(choices, 3)]
    palettes += [(p, True) for p in combinations(choices, 2)]
    left = [(a, hist(a)) for a in combinations_with_replacement(choices, m-r)]
    right = [(b, hist(b)) for b in combinations_with_replacement(choices, size-r)]
    for shared in combinations_with_replacement(choices, r):
        common = hist(shared)
        if common != sorted(common, reverse=True):
            continue
        for (x, cx), (y, cy) in product(left, right):
            for p, exterior in palettes:
                s_count = sum(common[i] + cx[i] for i in p)
                f_count = sum(common[i] + cy[i] for i in p)
                union_count = s_count + sum(cy[i] for i in p)
                if min(s_count, f_count) >= 3 and (exterior or union_count >= m):
                    break
            else:
                return shared, x, y
    return None


if __name__ == "__main__":
    for m, r, size in [(7,3,8), (7,4,8), (8,3,8), (8,4,8), (9,4,9)]:
        template = find_template(m, r, size)
        assert template
        print(m, r, size, *("".join(map(str,block)) for block in template))

    trials = {7: ([2,2,2,1], [4,4,4]), 8: ([2,2,2,2], [4,4,3]), 9: ([2,2,2,2,1], [5,5])}
    for m, (inside, outside) in trials.items():
        assert sum(inside) == m and sum(outside) + m == 19
        shapes = set()
        for p in combinations(range(7),3):
            s_cap = sum(inside[i] for i in p if i < len(inside))
            f_cap = sum(outside[i-len(inside)] for i in p if i >= len(inside))
            for r in range(3, s_cap+1):
                for k in range(m, r+f_cap+1):
                    shapes.add((r,k))
        assert all((r in (3,4) and k <= 8) if m < 9 else (r,k) == (4,9) for r,k in shapes)
        print("19 slots, shortest edge", m, "possible (intersection,size)", sorted(shapes))
