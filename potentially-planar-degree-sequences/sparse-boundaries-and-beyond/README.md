# Planar realizations of degree sequences at the sparse boundary and beyond

Zhe Zhang and Renwen Tian · Lean 4.34.1

The main theorem solves the extremal problem posed in Section 5 of the [combined preprint](https://arxiv.org/abs/2611.32060v2). The proof of Theorem 1.4 is in [AllOrders.lean](equality/lean/AllOrders.lean). The [direct proof](equality/lean/Direct.lean) from order 70 onwards is independent of the finite calculations. The [Chinese guide](verification/lean-sparse.md) maps the manuscript to the proofs.

## Results

For a graphic list of length $p\ge4$, minimum entry at least three and sum $6p-12$, let $T$ denote the minimum number of twos needed for a simple planar realization. Disconnected realizations are allowed. In the namespace `HalfBound.Strict` the primary declarations are as follows.

| Declaration | Result |
| --- | --- |
| `maximum_all`, `realization_all` | The greatest minimum is $\lfloor(p-4)/2\rfloor+\mathbf 1_{p=7}$. Every admissible list can be realized at this cost. |
| `classification_all` | The symmetric list $((p-1)^3,3^{p-3})$ always maximizes. Its only ties are $((p-1)^2,p-2,4,3^{p-4})$ for odd $p\ge9$, $(5,4^4,3)$ at six and $(6^5,3^4)$ at nine. |
| `spectrum_all` | Every integer between zero and the maximum occurs as the minimum of some list at this order. |
| `bounds` | If $p\le2T+5+2\delta$ for $\delta\in\mathbb N$, then $T\le\lfloor a/2\rfloor$ or $p\le69+12\delta$, where $a$ counts the threes. |
| `bounds_slack` | For integer slack $D\ge0$ in $p\le2T+5+D$, the alternative to $T\le\lfloor a/2\rfloor$ is $p\le74+6D$. The [supplement](equality/README.md) explains the choice $D=\lfloor2\delta\rfloor$ for real tolerances. |
| `stability_gap` | At gap $\delta=M(p)-T$, at most $69+12\delta$ entries exceed three. For $p>69+12\delta$ the bound becomes $5+2\delta$. |
| `direct_maximum`, `direct_classification` | The maximum and equality statements for $p\ge70$ without a finite search. |
| `four_twos_iff` | [Supplementary application of Lemma 2.3](equality/README.md). Four twos suffice for every even-sum list of threes, fours and fives. The list $(5,5)$ attains this bound. |

The original sparse classifications are in [FullBoundary](lean-eg/FullBoundary.lean). [CommonLift](equality/lean/CommonLift.lean), [DirectRepairs](equality/lean/DirectRepairs.lean), [SevenCut](equality/lean/SevenCut.lean) and [GapPairs](equality/lean/GapPairs.lean) verify the shorter local arguments separately. [StreamStats](equality/lean/StreamStats.lean) proves that seven registers suffice and checks every prefix. [StreamLower](lean-eg/StreamLower.lean) gives the space lower bound. The earlier exact operation count in `WordCost` refers to the ten-register algorithm.

## Reproduction

Run the commands from the directory containing this README. Use elan with the pinned Lean toolchain, Python 3.9 or newer, and a C++17 compiler called `c++`. The cache command fetches the pinned mathlib dependencies if necessary. On Linux, you can use `sha256sum -c SHA256SUMS` for the checksum step.

~~~sh
shasum -a 256 -c SHA256SUMS
(cd lean-eg && lake exe cache get)
(cd lean-eg && lake build $(cat ../equality/build-targets.txt) +HalfBound.ExactStackRuntime:dynlib +HalfBound.ExactGroupsRuntime:dynlib)
python3 equality/run.py --lean lean-eg
~~~

Use `python3 equality/run.py --lean lean-eg --direct` for the part independent of the finite calculations. This checks the streamlined sparse constructions, [orders four through seven](equality/lean/LowOrders.lean), the symmetric witness at every order, stability and the large-order theorems. Without `--lean`, only the C++ and Python checks run. The optional `--no-plugin` flag disables precompilation of the two library runtimes and the local traversal. Runs use a fresh temporary directory. The generated certificates and Lean objects are omitted from the distribution.

The build targets include the rotation library for the 27 certificates in `Seeds.lean`. For this paper use `equality/run.py` as above. The older `verification/verify.sh` script follows the previous finite calculation.

The additional command `python3 verification/verify_sparse.py --out verification/rerun` builds and audits the underlying `lean-eg` modules and runs `leanchecker`. The recorded [type and axiom audit](verification/axioms-sparse.log) covers 107 declarations and the [kernel replay](verification/kernel-sparse.log) covers 95 modules. See [REPLAY.md](verification/REPLAY.md) for the base graph library. The older `lean-eg/FiniteChecks` calculation is retained for reproducibility of the previous argument. It is not run or imported by the new classification.

## Trust and coverage

[Replay log](equality/replay.log) · [Enumeration and construction checks](equality/README.md)

The small-order, stability and large-order theorems use only `propext`, `Classical.choice` and `Quot.sound`. The all-order theorems additionally use three `native_decide` checks and therefore trust Lean's native compiler. One check covers integer parameters. The two streams contain 11,055 lists at orders 8 through 15 and 2,934,493 lists in 2,823 groups at orders 16 through 41. Lean checks coverage, order, the full stream length and each bound. The C++ generator is outside the trusted proof. Its output alone cannot discharge a theorem.

The 27 non-chain realizations are checked by kernel reduction using [Seeds.lean](equality/lean/Seeds.lean) and independently via oriented faces in [seeds.py](equality/seeds.py). The streams use the same marker for these 27 cases. They are included in the counts above.

## Model, earlier results and attribution

[Graph.Planar](lean/SparseBoundary/Graph.lean) expresses the absence of the two forbidden minors in a finite simple graph. As in the base library, identifying this predicate with a crossing-free plane drawing uses Wagner's theorem. The general topological equivalence is not formalized in this development. [PlanarDegreeSequences](lean-eg/PlanarDegreeSequences/Budget.lean) defines the minimum and [Spectrum](lean-eg/PlanarDegreeSequences/Spectrum.lean) gives the fixed-order construction.

[AtlasEG.lean](lean-eg/AtlasEG.lean) retains its original copyright notice and [license](lean-eg/LICENSE.atlas). The [LeanPool source note](lean-eg/LeanPool/README.md) describes the included modules and their [Apache 2.0 license](lean-eg/LeanPool/LICENSE).
