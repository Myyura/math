# 稀疏边界稿的核验入口

当前论文的定理 1.4 在 [AllOrders.lean](../equality/lean/AllOrders.lean) 中给出。`HalfBound.Strict.maximum_all` 同时证明上界、最大值取到以及三极点序列取到该值。`classification_all` 是所有 $p\ge4$ 阶的充要条件，按排列等价，含六阶和九阶的额外并列。`spectrum_all` 给出从零到最大值的完整区间。[完整回放日志](../equality/replay.log)列出每个模块及最终公理依赖。

## 论文与代码

| 位置 | Lean 入口 | 核对内容 |
| --- | --- | --- |
| 定理 1.1、1.2 | [FullBoundary](../lean-eg/FullBoundary.lean) | 原有上下两层稀疏边界分类，覆盖任意个叶子和二度点 |
| 引理 2.2 | [Support](../lean-eg/PlanarDegreeSequences/Support.lean) | 约化多重图的支撑边、自环与最少细分代价 |
| 引理 2.3 及补充结果 | [Chain](../equality/lean/Chain.lean) 与 [Four](../equality/lean/Four.lean) | 沿一对相邻三度点反复接入四面体。`four_twos_iff` 验证四个二度点这一统一界及其最优性，另附[简短证明](../equality/README.md) |
| 引理 2.4 | [GraphMultipartite](../lean/SparseBoundary/GraphMultipartite.lean) | `cross_pairing` 将按部排列的关联位置两两配对，每对来自不同的部 |
| 第 3 节、附录 A | [CommonLift](../equality/lean/CommonLift.lean)、[DirectRepairs](../equality/lean/DirectRepairs.lean)、[SevenCut](../equality/lean/SevenCut.lean)、[GapPairs](../equality/lean/GapPairs.lean) | 五个共同残余各自给出叶子与三度点两种恢复。另两图直接构造。双扇用相邻差值配对。七核的两个例外共用三点割证明 |
| 第 4 节小阶 | [LowOrders](../equality/lean/LowOrders.lean) | 四至七阶的极值与全部等号情形。`symmetric_minimum_all` 给出三极点序列在所有阶的最少追加量 |
| 命题 4.1、4.2 | [Spectrum](../lean-eg/PlanarDegreeSequences/Spectrum.lean) 与 [Tie](../equality/lean/Tie.lean) | 追加量的全区间构造和九阶例外。后者的下界由 $K_5$ 子式排除一个二度点 |
| 引理 5.1、5.2 | [NarrowGraph](../equality/lean/NarrowGraph.lean) 与 [One](../equality/lean/One.lean) | 至多五个位置在三度对之外的情形，以及只有一个骨架顶点的情形 |
| 引理 5.3 至 5.5 | [Reduction](../equality/lean/Reduction.lean)、[Proof](../equality/lean/Proof.lean)、[Finish](../equality/lean/Finish.lean) | [Mixed](../equality/lean/Mixed.lean) 和 [Apex](../equality/lean/Apex.lean) 验证混合条带和顶点处的复合构造，共有三种预算判据。局部图构造见 [ChainPatch](../lean-eg/HalfBound/ChainPatch.lean) 和 [Splice](../equality/lean/Splice.lean) |
| 定理 5.6、推论 5.7 | [Stability](../equality/lean/Stability.lean)、[Direct](../equality/lean/Direct.lean) | `bounds` 直接界定总阶数。`stability_gap` 给出 $69+12\delta$ 与长序列的 $5+2\delta$ 界。`direct_maximum` 与 `direct_classification` 对 $p\ge70$ 不依赖有限枚举 |
| 第 6 节与定理 1.4 | [Screen](../equality/lean/Screen.lean)、[Finite](../equality/lean/Finite.lean)、[Wide](../equality/lean/Wide.lean)、[AllOrders](../equality/lean/AllOrders.lean) | 有限参数覆盖、严格上界、全阶精确值和等号分类 |
| 定理 7.1 | [StreamStats](../equality/lean/StreamStats.lean) 与 [StreamLower](../lean-eg/StreamLower.lean) | 七个统计量的在线更新、所有前缀不溢出、判定正确性和确定性空间下界 |

[补充材料](../equality/README.md)另给出实数容差的推广。取 $D=\lfloor2\delta\rfloor$，由 `bounds_slack` 得 $T(h)\le x$ 或 $p\le74+12\delta$。正文使用整数差距，保留 $69+12\delta$ 的界。

## 如何复核

在解压目录或本地 `supporting` 下执行以下命令。工程固定 Lean 4.34.1 和 Mathlib 版本。若已有缓存，可跳过第一行。

~~~sh
(cd lean-eg && lake exe cache get)
(cd lean-eg && lake build $(cat ../equality/build-targets.txt) +HalfBound.ExactStackRuntime:dynlib +HalfBound.ExactGroupsRuntime:dynlib)
python3 equality/run.py --lean lean-eg
~~~

在最后一行追加 `--direct` 可只验不依赖有限枚举的部分。只运行 `python3 equality/run.py` 则执行 C++ 和 Python 的独立核查。普通模块的核查命令为 `python3 verification/verify_sparse.py --out verification/rerun`。底层库沿用已通过的 [107 项声明的类型和公理核验](axioms-sparse.log)以及 [95 个 lean-eg 模块的内核回放](kernel-sparse.log)。独立稿的 38 个模块由 `equality/run.py` 在临时目录单独编译，记录见[回放日志](../equality/replay.log)。

## 核验边界

- 直接证明使用 Lean 标准逻辑公理。全阶定理额外依赖三次 `native_decide`，分别核验参数覆盖、8 至 15 阶的小序列和 2,823 组剩余序列，因此还信任 Lean 的本地编译器。C++ 负责找构造，Lean 自行枚举待检序列并验证构造。27 张额外小图已包含在 11,055 个小阶情形内。余下 2,934,493 个序列最高 41 阶。第 42 至 69 阶用参数覆盖排除。[直接证明日志](../equality/direct.log)只覆盖无需参数扫描与逐例检查的部分。
- 原稀疏分类总定理保留原有依赖。附录按最小核心度重排的归纳沿用该总定理，七个局部图、双扇和新七核障碍另有短证。原十寄存器版本的精确操作计数不用于新的七寄存器实现。
- [Graph.Planar](../lean/SparseBoundary/Graph.lean) 用排除 $K_5,K_{3,3}$ 子式刻画平面性。与拓扑平面嵌入等价使用 Wagner 定理，这个一般等价定理未在此工程内重证。
- `lean-eg/FiniteChecks` 的旧计算保留供历史复查，新版定理 1.4 无须运行它。
