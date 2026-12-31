"""Finite checks for the 19-layer, eight-matching 3-Partition reduction.

Run with python3 -B scripts/ppds_matching19_audit.py.  Only the initial
stacked triangulation is built.  All lifted lists are exact histograms.
The identity matrices below test the source problem by exhaustive packing,
not the trace polynomial or planarity of the enormous lifted graphs.

The older 87-layer type-census construction has a different skeleton,
two markers per edge and no item-selection bit. It is not used here.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations


# One pair of disjoint role sets per matching. Test left before right.
MATCHINGS = (
    ({"A", "X0"}, {"X1", "Y1", "Y2", "Y3"}),
    ({"X1"}, {"X2"}),
    ({"X2"}, {"X3"}),
    ({"X3"}, {"X0"}),
    ({"Y1", "Y2", "Y3"}, {"I"}),
    ({"Y1"}, {"R"}),
    ({"Y2"}, {"R"}),
    ({"Y3"}, {"R"}),
)
ROUNDS = 3 + 2 * len(MATCHINGS)
assert ROUNDS == 19


def base_counts(items, B):
    """Return multiplicities of (original role, original degree)."""
    m = len(items) // 3
    assert m >= 1 and len(items) == 3*m and sum(items) == m*B
    assert all(B < 4*w < 2*B for w in items)
    q = 4*m + 3
    corners = {4*j + a for j in range(m) for a in (0, 1, 3)}
    hist = Counter()
    for i in range(q):
        # One R, two I and one first chain vertex at every used Q corner.
        d = min(i, 3) + min(q-1-i, 3) + 4*(i in corners)
        hist["Q", d] += 1
    hist["R", 12+4*B] = m
    hist.update(("I", 5+4*w) for w in items)
    hist["A", 4] = 3*m
    for j in range(4):
        hist[f"X{j}", 4] = m*B
    for j in range(1, 4):
        hist[f"Y{j}", 3] = m
    assert sum(hist.values()) == 4*m*B + 14*m + 3
    return hist


def check_base_graph(triples, B):
    """Verify by insertion into actual faces, independently of the lift."""
    q = 4*len(triples) + 3
    vertices = {("Q", i) for i in range(4)}
    faces = set(map(frozenset, combinations(vertices, 3)))

    def stack(v, a, b, c):
        assert v not in vertices
        vertices.add(v)
        faces.remove(frozenset((a, b, c)))
        faces.update(frozenset((v, x, y)) for x, y in combinations((a, b, c), 2))

    for i in range(4, q):
        stack(("Q", i), *(("Q", j) for j in range(i-3, i)))
    for j, triple in enumerate(triples):
        assert len(triple) == 3 and sum(triple) == B
        corners = [("Q", 4*j + offset) for offset in (0, 1, 3)]
        root = ("R", j)
        stack(root, *corners)
        for index, w in enumerate(triple):
            u = corners[index]
            item = ("I", 3*j+index)
            stack(item, root, u, corners[(index+1) % 3])
            previous = ("A", item)
            stack(previous, root, item, u)
            for t in range(1, 4*w+1):
                new = (f"X{t % 4}", item, t)
                stack(new, root, item, previous)
                previous = new
            stack((f"Y{index+1}", j), root, item, previous)

    assert len(faces) == 2*len(vertices)-4
    degree = Counter(v for face in faces for v in face)
    edges = Counter(frozenset(pair) for face in faces for pair in combinations(face, 2))
    assert set(edges.values()) == {2}
    items = tuple(w for triple in triples for w in triple)
    assert all(degree["I", i] == 5+4*w for i, w in enumerate(items))
    assert Counter((v[0], degree[v]) for v in vertices) == base_counts(items, B)
    covered = set()
    for left, right in MATCHINGS:
        group = {e for e in edges if any(v[0] in left for v in e)
                 and any(v[0] in right for v in e)}
        assert group.isdisjoint(covered)
        covered.update(group)
        assert Counter(v for e in group for v in e) == Counter(
            v for v in vertices if v[0] in left | right)
    return len(vertices)


def check_histogram(hist, n):
    assert all(3 <= d < n and c > 0 for d, c in hist.items())
    assert sum(hist.values()) == n
    assert sum(d*c for d, c in hist.items()) == 6*n-12


def encode(items, B):
    """Generate, peel and check all layers without expanding multiplicities."""
    m = len(items) // 3
    counts = base_counts(items, B)
    sizes = (m*B + 3*m, m*B, m*B, m*B, 3*m, m, m, m)
    tests = [None]*3
    for j, (left, right) in enumerate(MATCHINGS):
        assert left.isdisjoint(right)
        for side in (left, right):
            assert sum(c for (role, _), c in counts.items() if role in side) == sizes[j]
            tests.append((j, side))
    skipped = [0 if test is None else sizes[test[0]] for test in tests]

    # Each record is [role, degree, multiplicity]. Distinct second-round
    # marker cohorts survive both tests. Other new vertices can be selected
    # only as auxiliaries in the round immediately after birth.
    records = [[role, d, count] for (role, d), count in counts.items()]
    n0 = n = sum(counts.values())
    histograms = []
    for r in range(1, ROUNDS+2):
        hist = Counter()
        for role, d, count in records:
            hist[d] += count
        check_histogram(hist, n)
        histograms.append(hist)
        if r == ROUNDS+1:
            break
        t = skipped[r-1]
        assert 3*t <= n
        selected = set()
        if t:
            j, side = tests[r-1]
            selected = side | {("marker", j), ("aux", r)}
        assert sum(c for role, _, c in records if role in selected) == 3*t
        for record in records:
            record[1] = 2*record[1] - (record[0] in selected)
        born = 2*n-4-t
        n += born
        if r == 2:
            for j, size in enumerate(sizes):
                records.append([("marker", j), 3, size])
                born -= size
        if r < ROUNDS and skipped[r]:
            records.append([("aux", r+1), 3, skipped[r]])
            born -= skipped[r]
        assert born >= 0
        if born:
            records.append(["ordinary", 3, born])

    assert n == 2 + 3**ROUNDS*(n0-2) - sum(
        t*3**(ROUNDS-r) for r, t in enumerate(skipped, 1))
    output = histograms[-1]
    peeled = output
    for r in range(ROUNDS, 0, -1):
        previous = Counter()
        odd = 0
        for d, count in peeled.items():
            if d != 3:
                previous[(d+1)//2] += count
                odd += (d % 2)*count
        assert odd == 3*skipped[r-1]
        assert peeled[3] == 2*sum(previous.values()) - 4 - skipped[r-1]
        assert previous == histograms[r-1]
        peeled = previous

    # Test 13 is the I side of matching 5. The negative residue is
    # unique to items, so read them back without any vertex labels.
    scale, offset = 2**19, 2**6
    item_hist = Counter({d: c for d, c in output.items() if (d+offset) % scale == 0})
    assert item_hist == Counter(scale*(5+4*w) - offset for w in items)
    common = output - item_hist
    # Q types, nine other original types, 35 non-marker births, eight markers.
    assert len(common) == (7 if m >= 2 else 6) + 9 + 35 + 8
    return n, common


@lru_cache(maxsize=None)
def pack(sorted_items, B):
    """Exhaust all triples containing a fixed first remaining item."""
    if not sorted_items:
        return True
    for i, j in combinations(range(1, len(sorted_items)), 2):
        if sorted_items[0]+sorted_items[i]+sorted_items[j] == B:
            rest = sorted_items[1:i] + sorted_items[i+1:j] + sorted_items[j+1:]
            if pack(rest, B):
                return True
    return False


def check_identity(k):
    groups = defaultdict(list)
    for subset in combinations(range(1, 2*k+1), k):
        groups[sum(subset)].append(subset)
    choices = max(groups.values(), key=len)
    reference = None
    rows, columns = {}, {}
    B = 52*k
    for S in choices:
        for T in choices:
            items = tuple(13*k+i for i in S) + tuple(19*k-j for j in T) + (20*k,)*k
            assert pack(tuple(sorted(items)), B) == (S == T)
            n, common = encode(items, B)
            # Check the cut in the sorted degree list without expanding it.
            degree = lambda w: 2**19*(5+4*w)-2**6
            full = common + Counter(map(degree, items))
            row = Counter()
            for a in sorted(full, reverse=True):
                row[a] = min(full[a], 3*k-sum(row.values()))
                if sum(row.values()) == 3*k:
                    break
            column = full-row
            assert sum(row.values()) == 3*k and min(row) > max(column)
            assert row == rows.setdefault(T, row)
            assert column == columns.setdefault(S, column)
            if reference is None:
                reference = n, common
            assert reference == (n, common)
    for blocks in (rows, columns):
        assert len({tuple(sorted(h.items())) for h in blocks.values()}) == len(choices)
    print(f"k={k}  source support=I_{len(choices)}  pairs={len(choices)**2}"
          f"  N19={n}  distinct common degrees={len(common)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for B, triples in [(3, [(1, 1, 1)]), (15, [(4, 5, 6), (6, 4, 5)]),
                       (35, [(10, 11, 14)]*2), (156, [(39+i, 57-i, 60) for i in (1, 3, 6)])]:
        n0 = check_base_graph(triples, B)
        _, common = encode(tuple(w for triple in triples for w in triple), B)
        print(f"verified initial stacked witness  B={B}  N0={n0}"
              f"  distinct common degrees={len(common)}")
    for B, yes, no in [(15, [4, 4, 5, 5, 6, 6], [4, 4, 4, 6, 6, 6]),
                       (35, [10, 10, 11, 11, 14, 14], [10, 10, 10, 12, 14, 14])]:
        assert pack(tuple(yes), B) and not pack(tuple(no), B)
        assert encode(yes, B) == encode(no, B)
        print(f"verified positive/negative pair and common histogram  B={B}")
    for k in range(2, 6):
        check_identity(k)
