# Replaying the equality classification

The [project guide](../README.md) lists the build commands. The entry points are [AllOrders.lean](lean/AllOrders.lean) for all orders, [Direct.lean](lean/Direct.lean) for the direct proof and [StreamStats.lean](lean/StreamStats.lean) for the seven-register recognizer. All local imports are relative to this project and its sibling library.

## How a list reaches the checker

1. [Reduction](lean/Reduction.lean) constructs the skeleton and handles the one-vertex case. [Proof](lean/Proof.lean) and [Finish](lean/Finish.lean) turn each successful cost test into an actual planar realization. [Stability](lean/Stability.lean) bounds the entire order unless the number of cubic pairs suffices without any computation on groups.
2. [Filters](lean/Filters.lean) defines the three tests. [Screen](lean/Screen.lean) checks that every allowed state passes a test or belongs to the displayed list of groups. Each row of [groups.txt](groups.txt) is $(N,x,b,y)$, with $p=N+2x+b+2y$. The independent program [screen.cpp](screen.cpp) reproduces that file.
3. [StrictRuntime](lean/StrictRuntime.lean) enumerates small orders and residual lists. Lean proves coverage in [Cover](lean/Cover.lean). The generator [generate.cpp](generate.cpp) writes a stream of weighted face insertions. The independent [checker](check.cpp) verifies degrees, weights, costs and group counts. [Data](lean/Data.lean) performs both native checks. [Finite](lean/Finite.lean) and [Wide](lean/Wide.lean) rule out all unlisted maximizers in the wide case.
4. [NarrowGraph](lean/NarrowGraph.lean) treats lists with $p-2\lfloor a/2\rfloor\le5$ from order ten on. [Tie](lean/Tie.lean) checks the extra order-nine list separately, including its obstruction at cost one.
5. [LowOrders](lean/LowOrders.lean) settles orders four to seven directly from the two sparse boundary theorems. [AllOrders](lean/AllOrders.lean) combines this with [Final](lean/Final.lean) and the fixed-order construction to give the full spectrum and the classification.

## Which operations are needed?

[Mixed](lean/Mixed.lean) puts pairs of fives inside strips with cubic ends. [Apex](lean/Apex.lean) combines triangles with subdivided icosahedra at one vertex. These constructions enter the [arithmetic for the stability proof](lean/SpliceStability.lean). The direct run also checks [the common seven-vertex cut](lean/SevenCut.lean). See its [separate log](direct.log).

Gluing icosahedra along existing edges and raising extra cubic pairs to fours are used only to shorten the residual enumeration. With all other settings fixed, changing `glue_limit` in [screen.cpp](screen.cpp) gives the following comparison for orders 16 through 69. The outputs for two and four agree byte for byte.

| Maximum copies | Groups | Lists |
| ---: | ---: | ---: |
| 0 | 3,638 | 3,870,829 |
| 1 | 2,828 | 2,935,076 |
| 2 | 2,823 | 2,934,493 |
| 4 | 2,823 | 2,934,493 |

## Four twos suffice for lists with entries in $\{3,4,5\}$

The construction in Lemma 2.3 also gives the following sharp uniform bound. Four additional twos suffice for every even-sum list with entries in $\{3,4,5\}$. See [`four_twos_iff`](lean/Four.lean).

**Proof.** The list $(5,5)$ needs at least six vertices. For sufficiency, start with an even-sum list and set aside pairs of threes and pairs of fours until at most one of each remains. A three remains exactly when the number of fives is odd.

If there are no fives, use a four-cycle, or two triangles meeting at one vertex if a four is needed. Otherwise start with $K_4$ minus an edge, or the cone over $P_4$ if a four is needed. Either graph has two twos and an adjacent cubic pair.

Write the number of fives as $2i+2$ or $2i+1$. Glue $i$ tetrahedra in succession as in Lemma 2.3. Each step produces two fives and a new adjacent cubic pair. In the even case, add two paths of length two beside the last edge to raise both endpoints to five. In the odd case, attach a triangle at one endpoint to raise it to five and leave the other cubic. Both operations bring the number of twos to four.

Finally, apply Lemma 2.3 with $g=4$ and $i=0$ to restore each reserved pair of fours. For each reserved cubic pair, first subdivide one edge and then apply the lemma with $g=3$ and $i=0$. The number of twos returns to four after every insertion.

## Stability for a real tolerance

For a real $\delta\ge0$, suppose $p\le2T(h)+5+2\delta$. Write $x$ for the number of disjoint pairs of threes. The proof of Theorem 5.6 gives $T(h)\le x$ or $p\le74+12\delta$. Only the last estimate in the proof uses the integrality of $\delta$. Keeping $k+d-t-\delta\le9/2$ instead of rounding down to four adds five to the constant.

The formal proof [`bounds_slack`](lean/Stability.lean) works with integer slack $D=\lfloor2\delta\rfloor$. The hypothesis is unchanged because $p$ and $T(h)$ are integers, and the bound $74+6D$ is at most $74+12\delta$.

## Checksums and trust

The [log](replay.log) records both stream hashes and the exact axiom lists. The three additional dependencies reported for the final theorems correspond to the group scan and two stream traversals. The Python driver rejects a mismatch between the expected and actual dependency sets. An individual realization proves only a sufficient budget. The lower bounds for the named lists are separate proofs.

The short proofs of the sparse constructions coexist with the original library. In particular the alternative common residuals and the two remaining small graphs are checked directly. The older boundary theorem can still be loaded with its original dependencies. No archived computation of the weaker maximum is required for the new result.
