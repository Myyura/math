# Computational verification

Run these commands in this directory. The script uses Python 3 and its standard library. Only the census requires an external program.

## Construction and Corollary 7

```sh
python3 replay.py
python3 replay.py --witness 12
python3 replay.py --witness 13
```

The first command checks the 89 triangulated spheres for $12\le h\le100$ against the incidence, link, Euler and degree requirements. It also tests all possible pairings as needed to decide whether the six vertices of degree six admit a perfect matching.

For $12\le m\le98$ the script checks 87 spanning subgraphs obtained by deleting edges. After each construction it verifies the order, checks that `w` has degree $m$ and all other vertices have degree five, tests connectivity and finds a triangle to confirm girth three. The largest host has $h=100$.

The other two commands print the [25-vertex](m12.adj) and [26-vertex](m13.adj) adjacency lists. Each row starts with one vertex followed by its neighbors. The pole is `w`, the two marked rim vertices are `Lr0` and `Rr0`, and the spine runs from `v0` to `v(k+1)`. The option accepts any integer $m\ge12$.

[extremal-faces.csv](extremal-faces.csv) contains the triangular faces of the 89 hosts as unordered triples. For a fixed $h$ the pole is `peak`, and the spine vertices in order are `y`, `x`, `t0`, `t1`, and so on. The map has $2h+22$ triangles.

## Table 1

```sh
python3 replay.py --plantri /path/to/plantri
```

Use [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/). The script runs `plantri -am5 n` for each order from 18 through 27, counting mirror images together. Of 456,957 triangulations, three match the requested sequences. They correspond to $s=6$ and $h=12,13,14$. The [order totals](census-by-order.csv) precede the degree filter. The [individual counts](table-1.csv) use one row for each $(h,s)$, at order $h+s+7$.

These finite checks are independent of the [Lean proofs](../lean/README.md).
