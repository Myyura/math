"""Reproduce the computational checks in "Smallest Three-Connected Disk-Fullerenes of Prescribed Boundary Length".

Run `python3 replay.py` to check the constructions for h = 12 through 100.
Run `python3 replay.py --witness 13` to print the 26-vertex adjacency list.
Run `python3 replay.py --plantri /path/to/plantri` with plantri 5.8 to
reproduce Table 1 as well. The Python code uses only the standard library.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import subprocess


def cap(tag, x, y):
    """The seam is xy. Its end quotas are 2 at x and 3 at y."""
    boundary = [x, y] + [f"{tag}b{i}" for i in range(2, 6)]
    rim = [f"{tag}r{i}" for i in range(5)]
    faces = []
    for i in range(5):
        faces.append((f"{tag}c", rim[i - 1], rim[i]))
        shared = boundary[5 if i == 0 else i]
        faces.append((rim[i - 1], rim[i], shared))
    # The rim vertex r0 spans the two boundary edges b5-b0 and b0-b1.
    for i in range(6):
        faces.append((rim[i % 5], boundary[i], boundary[(i + 1) % 6]))
    return faces


def edge_counts(faces):
    return Counter(
        tuple(sorted(edge)) for face in faces for edge in combinations(face, 2)
    )


def triangulation(h):
    keep, drop = "x", "y"
    faces = cap("L", keep, drop)
    for i in range(h - 10):
        new = f"t{i}"
        faces.append((keep, drop, new))
        keep, drop = new, keep
    faces.extend(cap("R", drop, keep))
    boundary = [edge for edge, count in edge_counts(faces).items() if count == 1]
    faces.extend(("peak", a, b) for a, b in boundary)
    return faces


def connected(neighbors):
    reached = set()
    todo = [next(iter(neighbors))]
    while todo:
        v = todo.pop()
        if v not in reached:
            reached.add(v)
            todo.extend(neighbors[v] - reached)
    return len(reached) == len(neighbors)


def verify(h, faces):
    triangles = {frozenset(face) for face in faces}
    if len(triangles) != len(faces) or any(len(f) != 3 for f in triangles):
        raise ValueError(f"h={h}: repeated or degenerate triangle")
    edges = edge_counts(faces)
    if set(edges.values()) != {2}:
        raise ValueError(f"h={h}: edge without two incident faces")
    links = defaultdict(lambda: defaultdict(set))
    for a, b, c in faces:
        for v, u, w in [(a, b, c), (b, c, a), (c, a, b)]:
            links[v][u].add(w)
            links[v][w].add(u)
    for v, link in links.items():
        if any(len(row) != 2 for row in link.values()) or not connected(link):
            raise ValueError(f"h={h}: invalid vertex link at {v}")
    if not connected({v: set(link) for v, link in links.items()}):
        raise ValueError(f"h={h}: disconnected triangulation")
    if len(links) - len(edges) + len(faces) != 2:
        raise ValueError(f"h={h}: wrong Euler characteristic")
    degrees = Counter(len(link) for link in links.values())
    if len(links["peak"]) != h or degrees != {5: h + 6, 6: 6, h: 1}:
        raise ValueError(f"h={h}: unexpected degrees {degrees}")


def matching_exists(adj, remaining):
    if not remaining:
        return True
    x = min(remaining)
    return any(matching_exists(adj, remaining - {x, y})
               for y in adj[x] & remaining)


def dual_graph(h, faces):
    """Translate the appendix labels to those used in the strip proof."""
    labels = {"peak": "w", "y": "v0", "x": "v1"}
    labels.update({f"t{i}": f"v{i+2}" for i in range(h - 10)})
    adj = defaultdict(set)
    for a, b in edge_counts(faces):
        x, y = labels.get(a, a), labels.get(b, b)
        adj[x].add(y)
        adj[y].add(x)
    six = {v for v, row in adj.items() if len(row) == 6}
    if len(six) != 6 or matching_exists(adj, six) != (h in (12, 13)):
        raise ValueError(f"h={h}: unexpected matching criterion")
    return adj


def witness(m):
    """The spanning subgraph in Corollary 7, with one vertex of degree m."""
    h = m if m <= 13 else m + 2
    k = h - 10
    faces = triangulation(h)
    verify(h, faces)
    adj = dual_graph(h, faces)
    remove = [("Lr0", "v0"), ("Rr0", f"v{k+1}")]
    if m <= 13:
        remove.append(("v1", f"v{k}"))
    else:
        remove.extend([("w", "v1"), ("w", f"v{k}")])
    for u, v in remove:
        adj[u].remove(v)
        adj[v].remove(u)
    if (len(adj) != h + 13 or len(adj["w"]) != m
            or any(len(adj[x]) != 5 for x in adj if x != "w")):
        raise ValueError(f"m={m}: unexpected order or degrees after edge deletion")
    if not connected(adj):
        raise ValueError(f"m={m}: disconnected subgraph after edge deletion")
    if not any(adj[x] & adj[y] for x in adj for y in adj[x]):
        raise ValueError(f"m={m}: no triangle remains after edge deletion")
    return adj


def check_constructions():
    for h in range(12, 101):
        faces = triangulation(h)
        verify(h, faces)
        dual_graph(h, faces)
    print("Verified 89 triangulated spheres and matching tests for h=12,...,100.")
    for m in range(12, 99):
        witness(m)
    print("Verified 87 connected subgraphs with degree set {5,m} and girth 3 for m=12,...,98.")


def census(program):
    targets = {
        (5,) * (h + 6) + (6,) * s + (h,): (h, s)
        for h in range(11, 15)
        for s in range(7)
    }
    matches = Counter()
    # The target degree sequence has h + s + 7 vertices.
    expected_totals = (12, 23, 73, 192, 651, 2070, 7290, 25381, 91441, 329824)
    for order, expected in enumerate(expected_totals, start=18):
        total = 0
        with subprocess.Popen([program, "-am5", str(order)], stdout=subprocess.PIPE) as run:
            for line in run.stdout:
                n, rotation = line.split()
                degrees = tuple(sorted(map(len, rotation.split(b","))))
                if int(n) != order or len(degrees) != order:
                    raise ValueError(f"malformed plantri record at order {order}")
                total += 1
                if degrees in targets:
                    matches[targets[degrees]] += 1
            if run.wait() != 0:
                raise RuntimeError(f"plantri failed at order {order}")
        if total != expected:
            raise ValueError(f"order {order}: counted {total}, expected {expected}")
    print(f"Enumerated {sum(expected_totals):,} triangulations of orders 18 through 27.")
    for h in range(11, 15):
        print(f"h={h}, matches for s=0,...,6: {[matches[h, s] for s in range(7)]}")
    if matches != {(12, 6): 1, (13, 6): 1, (14, 6): 1}:
        raise ValueError("census differs from the reference counts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plantri", metavar="PATH", help="also enumerate orders 18 to 27")
    parser.add_argument("--witness", metavar="M", type=int, help="print a degree-set example")
    args = parser.parse_args()
    if args.witness is not None:
        if args.witness < 12 or args.plantri:
            parser.error("--witness needs M >= 12 and cannot be used with --plantri")
        for vertex, row in sorted(witness(args.witness).items()):
            print(vertex, *sorted(row))
        raise SystemExit(0)
    check_constructions()
    if args.plantri:
        census(args.plantri)
