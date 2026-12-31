"""Construct the disks of Proposition 4.4 and test every boundary identification.

Run with python3 -E -B scripts/ppds_disk_audit.py. Both sides use the same
outer labels. Only the outer cycle is shared. The programs check the links
of the boundary through edge incidence and count degrees from the face lists.
"""
from collections import Counter
from itertools import combinations, permutations, product

def edge(a, b):
    return tuple(sorted((a, b)))


class Disk:
    def __init__(self, b):
        self.b = b
        self.faces = set()
        self.n = b

    def triangle(self, *abc):
        face = tuple(sorted(abc))
        assert len(set(abc)) == 3 and face not in self.faces
        self.faces.add(face)

    def stack(self, *abc):
        self.faces.remove(tuple(sorted(abc)))
        v = self.n
        self.n += 1
        for a, b in combinations(abc, 2):
            self.triangle(a, b, v)
        return v

    def describe(self):
        n, b = self.n, self.b
        edges = Counter(edge(i, j) for f in self.faces for i, j in combinations(f, 2))
        boundary = {edge(i, (i+1) % b) for i in range(b)}
        assert {e for e in edges if edges[e] == 1} == boundary
        assert {e for e in edges if max(e) < b} == boundary
        assert all(c in (1, 2) for c in edges.values())
        assert n-len(edges)+len(self.faces) == 1
        degrees = Counter(i for e in edges for i in e)
        assert set(degrees) == set(range(n))
        return tuple(degrees[i] for i in range(b)), Counter(degrees[i] for i in range(b, n))


def ring(word):
    b = len(word)
    disk = Disk(b)
    for z in range(b):
        disk.n += b
        for i in range(b):
            p, q = z*b+i, z*b+(i+1) % b
            disk.triangle(p, q, p+b)
            disk.triangle(q, p+b, q+b)
    cone = disk.n
    disk.n += 1
    for i, x in enumerate(word):
        disk.triangle(cone, b*b+i, b*b+(i+1) % b)
        if x:
            disk.stack(i, (i+1) % b, b+i)
    result = disk.describe()
    assert result[0] == tuple(4+word[i]+word[i-1] for i in range(b))
    return result


def slots(counts, r):
    k = len(counts)
    A, B, C = 0, 1, 2
    disk = Disk(3)
    disk.triangle(A, B, C)
    p = C
    for i, count in enumerate(counts, 1):
        for j in range(r):
            q = disk.stack(A, B, p)
            u = disk.stack(A, p, q)
            v = disk.stack(p, q, u)
            last = disk.stack(q, u, v)
            for _ in range(10*k+4*i+2*(j < count)):
                last = disk.stack(u, v, last)
            p = q
    result = disk.describe()
    assert result[0] == (2+2*k*r, 2+k*r, 5)
    return result


def symmetries(b):
    return [tuple((a+j*d) % b for j in range(b)) for a in range(b) for d in (1, -1)]


def glue(D, E, order):
    a, left = D
    b, right = E
    # The two edges incident to a boundary vertex are shared.
    return left+right+Counter(a[i]+b[j]-2 for i, j in enumerate(order))


def audit(pairs, n):
    b = len(pairs[0][0][0])
    orders = symmetries(b)
    if b == 3:
        assert set(orders) == set(permutations(range(3)))
    target = glue(*pairs[0], orders[0])
    assert sum(target.values()) == n
    assert sum(d*c for d, c in target.items()) == 6*n-12
    for i, (D, _) in enumerate(pairs):
        for j, (_, E) in enumerate(pairs):
            matches = [glue(D, E, z) == target for z in orders]
            assert any(matches) == (i == j)
            assert matches[0] == (i == j)
    print(f"b={b}  n={n}  j={len(target)}  I_{len(pairs)}  checks={len(orders)*len(pairs)**2}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for b in (5, 7, 9, 11):
        pairs = []
        for ones in combinations(range(b), b//2):
            x = tuple(int(i in ones) for i in range(b))
            if x == min(tuple(x[j] for j in z) for z in symmetries(b)):
                pairs.append((ring(x), ring(tuple(1-i for i in x))))
        assert all(D[1] == pairs[0][0][1] for D, _ in pairs)
        audit(pairs, 2*b*b+2*b+2)
    for k, r in ((2, 1), (4, 2), (6, 1), (4, 3), (2, 5), (2, 6), (2, 7), (2, 8)):
        pairs = []
        for word in product(range(r+1), repeat=k//2):
            c = tuple(a for digit in word for a in (digit, r-digit))
            pairs.append((slots(c, r), slots(tuple(r-v for v in c), r)))
        assert len(pairs) == (r+1)**(k//2)
        assert len({D[0] for D, _ in pairs}) == 1
        assert len({tuple(sorted(D[1].items())) for D, _ in pairs}) == len(pairs)
        audit(pairs, 24*r*k*k+14*r*k+3)
