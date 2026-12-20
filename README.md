# 三元立方体的精确双覆盖

**Lower bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。**任意维的条件性结果：若坐标投影的相互影响图中每个强连通分量至多含 4 个坐标，则盒数至少为 $2^d$。** 另有一条对反例的限制：当 $d\ge1024$ 时，反例必须有超过 $(23/20)^d$ 种不同的双元素侧支撑。九维无条件下界仍为 **489**，距 512 差 23。无条件的任意维统一下界为

$4(4d+57)f(d)\ge297\cdot2^d.$

**原猜想尚未解决。** 目前在 $1\le d\le8$ 已严格证明 $f(d)>2^d$。下列结论均不需要 Python、外部证书或未经证明的分类假设。

## 最新结果和证明边界

$f(d)$ 是用非空真子集的笛卡尔积恰好覆盖 $\{0,1,2\}^d$ 中每个点两次时，所需的最少盒数。按出现次数计，允许重复。

| 维数 $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean 下界 | 3 | 6 | 11 | 21 | 41 | 76 | 141 | 262 | 489 | 916 | 1724 | 3261 | 6185 |
| 猜想阈值 $2^d$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 |

### 任意维：反例必须同时满足什么？

[Obstructions.lean](Ternary/Obstructions.lean) 把下列条件合并为一个定理 `Ternary.obstructions`。这里把固定一个字母或取全部三个字母得到的乘积称为窗口，$m$ 是盒数，$N(C)$ 是与窗口 $C$ 恰好相交于一点的盒数。$N(C)=0$ 不表示该窗口未被覆盖。

1. **坐标间必须有足够强的相互影响（[附录 L](paper/active.tex)）。** 对每个坐标 $i$，取在该处使用双元素侧的所有盒子，删去该坐标。令 $G_i(C)$ 是这些投影在余下窗口内的覆盖次数之和模二。若沿某条 $G_i=1$ 的 $i$ 方向窗口线改变第 $i$ 个选择能改变 $G_j$，则连边 $i\to j$。设最大强连通分量大小为 $h$，则 [ActivePairRank](Ternary/ActivePairRank.lean) 证明 $(h+5)m\ge9\cdot2^d$。反例不仅要求 $h\ge5$，还须在同一条线上出现高于三倍当前并列数的新增反馈坐标。若全局只有至多四个 $G_i$ 不恒为零且 $d\ge3$，则 [ActiveStrict](Ternary/ActiveStrict.lean) 给出更强的 $32m\ge33\cdot2^d$。
2. **所有分配方案都必须高度重叠（[附录 M](paper/dispatch.tex)）。** 记 $Z$ 为 $N=0$ 的窗口数。每个这样的窗口将 $M$ 个单位分给经过它且 $G_i=1$ 的各方向线，每条线把分到的数量分别送给其余三个窗口。若接收量的平方和不超过 $9M^2 Z$，则 [Dispatch](Ternary/Dispatch.lean) 证明 $m\ge2^d$。这只限制总体重叠，不限制单个窗口收到多少。
3. **每个参照词都必须多次命中某个盒子的单元素侧（[附录 N](paper/root.tex)）。** 若有一个词与每个盒子的单元素侧至多吻合一处，则 [Root](Ternary/Root.lean) 给出 $m>2^d$。
4. **必须有指数多种二元模式（[附录 O](paper/diversity.tex)）。** 在任意 $s$ 个坐标各选一个窗口符号，逐坐标记录盒子与它的交集大小是否为一。若 $m\le 2^d$，则不同记录数 $r$ 满足 $r(d+1)^{257}\ge(31/25)^s$。选取所有坐标并一律使用全字母窗口，就得到双元素侧支撑的补集。[Diversity](Ternary/Diversity.lean) 另用四次幂版本证明 $d\ge1024$ 时 $r>(23/20)^d$，不要求线性空间或最小距离条件。

上述条件尚未被证明互相矛盾。仅有等号 $m=2^d$ 时，并不要求满足全部反例条件。

### 为什么逐个切片检查还不够

把一个盒子取两个字母的坐标集合叫作它的支撑。记 $x_k$ 为支撑恰有 $k$ 个坐标的盒子数，$z_{ik}$ 为其中支撑含坐标 $i$ 的盒子数。

1. **九维的新不等式（[附录 I](paper/joint.tex)）。** [JointSlack](Ternary/JointSlack.lean) 证明 $285x_0+148x_1+230x_2+24x_3\ge2898$。附录 E 的整个定价系统在同一个左端上至多给出 2732。若前三项为 $(0,11,0)$，则 $x_3\ge54$，排除了旧检验向量的 46。
2. **即使 27 个八维切片都通过也不够。** [JointModel](Ternary/JointModel.lean) 给出另一份 489 盒的整数计数表，逐片满足指定的分层、投影与边际计数检验。[ModelGap](Ternary/ModelGap.lean) 证明其八个非中心坐标必须两两配对，每对至少需要五个支撑避开中心的三阶盒。四对需要 20 个，而表中只有 16 个。[NeighbourPrice](Ternary/NeighbourPrice.lean) 进一步证明在该表的低阶条件下，单个非中心坐标就需要 $z_{i3}\ge13$，而表中只有 11。**这排除了这份联合表，不是排除所有大小为 489 的覆盖。**
3. **九维的部分阈值结论。** [AxisPrice](Ternary/AxisPrice.lean) 证明任意坐标都有 $m+\sum_{k=6}^9 z_{ik}\ge527$，其中 $m$ 为盒子总数。因此只要有一个坐标在至多 15 个六阶及以上盒子的支撑中出现，即已证明 $m\ge512$。
4. **任意维的支撑限制（[附录 H](paper/matching.tex)）。** [MatchPairs](Ternary/MatchPairs.lean) 证明 $x_0=0,x_1=3$ 时 $x_2\ge2(d-1)$，等号强制非中心坐标构成完美匹配。[MatchFive](Ternary/MatchFive.lean) 证明五维 $(0,3,8)$ 强制 $x_3\ge14$。
5. **两个任意维结果。** [GramBound](Ternary/GramBound.lean)（[附录 J](paper/gram.tex)）用十一组边标记的平方项把统一下界的领先常数从 $147/8$ 提高到 $297/16$；未取整时从 $d=11$ 起更强，考虑取整后从 $d=424$ 起严格超过附录 E 的上限。[SupportMixed](Ternary/SupportMixed.lean)（[附录 K](paper/code.tex)）只用四阶及以上盒子的支撑生成二元线性空间；若每个非零向量的重量至少为 4，且每个生成支撑都不真包含另一个非零向量的支撑，则 $m>2^d$。不限制三阶及以下盒子的支撑。

### 先前结果与方法边界

- **四维完整分类（[附录 C](paper/cut.tex)）。** [Four](Ternary/Four.lean) 和 [Exclusion](Ternary/Exclusion.lean) 证明 $f(4)=21$，最优解按二元侧数分类的计数必为 $(0,9,0,6,6)$。[OptimalSupport](Ternary/OptimalSupport.lean) 恢复支撑，[Letters](Ternary/Letters.lean) 与 [Normal](Ternary/Normal.lean) 恢复标号并确定等价关系。[fourteen_classes](Ternary/Fourteen.lean) 给出从 14 个代表到全部最优覆盖等价类的双射，允许坐标置换、每个坐标独立换字母以及盒子重排，保留重数。另一个数值 104976 是论文的带标号计数，不是单独的 Lean 定理。
- **低维下界（[附录 A](paper/triangles.tex)、[B](paper/layers.tex)、[C](paper/cut.tex)、[F](paper/nonlinear.tex)）。** [Five](Ternary/Five.lean) 核验 [PatternBoost 附录 E](https://arxiv.org/pdf/2411.00566#page=31) 的上界构造；[Verified](Ternary/Verified.lean) 证明 $f(5)=41$ 及前八维的严格下界。[StepNine](Ternary/StepNine.lean) 和 [StepFurther](Ternary/StepFurther.lean) 将每个端点的预算均分给符合条件的方向，得到新的分层不等式。[ProjectedBounds](Ternary/ProjectedBounds.lean) 进一步保留低维切片的非恒定价格。
- **这种方法的极限（[附录 E](paper/limit.tex)、[F](paper/nonlinear.tex)）。** [Tower](Ternary/Tower.lean)、[Attain](Ternary/Attain.lean) 证明所定义的定价系统在 $2^d/d$ 尺度上的最优渐近常数是 18。即使加入附录 F 的分层不等式、上表各下界和四、六维两条非恒定价格，允许反复切片、非负有理组合和最终取整，但不增加新的中间取整或几何约束，[FiniteCeiling](Ternary/FiniteCeiling.lean) 证明该系统在九至十一维最高只能给出 489、916、1724，在任何 $d\ge9$ 都推不出 $2^d$。[NineLimit](Ternary/NineLimit.lean) 另讨论改变端点支付规则的情形。**检验向量不是实际覆盖，不是反例。**
- **跨窗口的几何信息（[附录 D](paper/squares.tex)、[G](paper/flags.tex)）。** 从 [Squares](Ternary/Squares.lean) 的正方形计数出发，比较平移前后的边标记，区分重复方向；乘积在求和后形成非负平方。[FlagBound](Ternary/FlagBound.lean) 将旧的统一下界提高了 $1/97$（相对增幅），领先常数从 $291/16$ 升至 $147/8=18.375$。[Separation](Ternary/Separation.lean) 证明从 $d=624$ 起，即使考虑最终取整，新界也严格超过附录 E 系统能证明的任何整数下界。它与 $2^d$ 仍相差一个随维数线性增长的因子。

## 已解决的骨架问题

在 $\{0,1,2\}^j$ 中，盒子的每一维只能取一个或两个字母。先放置 $S>0$ 个每维都取两个字母的盒子，使每个点被盖零次或两次；再用 $c$ 个互不相交的盒子恰好填满未覆盖的点。White 在[备注 8.3](https://arxiv.org/pdf/2607.09014v1#page=9)问：能否有 $S+c=2^j$？

**不能。** 对任意维数都有

$ S+c\ge 2^j+1. $

证明只考察自由坐标数为偶数的子立方体。对这样的子立方体，每个骨架盒的交集大小模 4 只可能是 0 或 1；每个补洞盒至少有一个单元素侧，恰好一半的奇交测试有偶数个自由坐标。双计数即得不等式。
对每个 $j\ge2$，扭转循环构造给出 $S=2j$、$c=2^j-2j+1$，说明不能再加强这个总数下界。

## 对一般问题的推进

令 $f(d)$ 是恰好覆盖每个点两次所需的最少盒数，重复盒子按出现次数计。一般双覆盖不必有上述骨架结构。

| 结果 | 证明位置 |
| --- | --- |
| 否定骨架等号问题 | [Wall.barrier](Ternary/Wall.lean)、[no_threshold](Ternary/Sharp.lean) |
| 构造达到总数下界，给定骨架的补洞数最优 | [Cycle.certificate](Ternary/Cycle.lean)、[sharp、optimal_masks](Ternary/Sharp.lean) |
| $f(r+j)\le 2j\,2^r+(2^j-2j+1)f(r)$ | [lift_bound](Ternary/Lift.lean) |
| $d\ge2j\,2^j,\ j\ge2$ 时 $f(d)/2^d\le 1+1/(2j-2)$，因此上极限至多为 1 | [quantitative、asymptotic_upper](Ternary/Bounds.lean) |
| $f(d)\ge12\cdot 2^d/(d+12)$ | [加权不等式](Ternary/Lower.lean)、[explicit_lower_bound](Ternary/Explicit.lean) |
| $f(d)\ge36\cdot 2^d/(2d+27)$ | [triangle_sharp、appendix_bound](Ternary/Incidence.lean) |
| $f(d)\ge291\cdot 2^d/[16(d+14)]$ | [square_sharp](Ternary/Squares.lean) |
| $f(d)\ge147\cdot 2^d/[8(d+14)]$ | [flag_bound](Ternary/FlagBound.lean) |
| $f(d)\ge297\cdot2^d/[4(4d+57)]$ | [gram_bound](Ternary/GramBound.lean) |
| 前八维严格下界，九至十三维新下界 | [through_eight_verified](Ternary/Verified.lean)、[step_nine、step_ten](Ternary/StepNine.lean)、[projected_eleven 至 projected_thirteen](Ternary/ProjectedBounds.lean) |

上极限至多为 1 并不推出每一维的比值都至少为 1。即便每个固定宽度骨架的极限系数都大于 1，允许宽度随维数增长，仍可把上界系数逼近 1。

## 复现

在安装了 elan 的环境中进入项目根目录。主项目固定为 Lean 4.37.1，只使用随 Lean 提供的标准库，不需要 Mathlib。

```sh
lake build
lake env lean Check.lean
```

以上两条命令即可完成主项目的证明核验。`Check.lean` 检查 197 个声明的公理依赖。189 个使用 `propext`、`Classical.choice` 和 `Quot.sound`，1 个仅用 `propext` 和 `Quot.sound`，2 个仅用 `propext` 和 `Classical.choice`，1 个仅用 `propext`，4 个不依赖任何公理。另有明确的类型检查，包括联合计数、单坐标阈值和统一下界。

以下是**可选的独立交叉检验**（Python 3.10+ 标准库）。最后两个脚本分别按支撑和点集重新排除四维候选，最后一个耗时较长。所有脚本都不向 Lean 提供证明数据。

```sh
python scripts/verify.py
python scripts/appendix.py
python scripts/layers.py
python scripts/recheck.py
python scripts/flags.py
python scripts/supports.py
python scripts/four_cut.py
```

重新生成论文（仓库已含成品）：

```sh
tectonic -o output/pdf paper/ternary-covers.tex
```

## 可选：对接外部 Lean 题目

[单文件反证](submission/lean/proofs/proposition/Solution.lean)使用 Lean4Human 的有限集命题，不属于主项目默认编译目标。已在单独的 Lean 4.35.0 环境通过本地核验，测试副本仅把总导入缩到所需的 Mathlib 模块。[环境与核验方法](submission/README.md)。尚未提交或取得上游 CI 回执。

### English summary

For every nonempty all-pair skeleton with a proper partition of its holes we prove $S+c\ge2^j+1$, answering White's Remark 8.3 negatively. A twisted binary cycle attains equality for every $j\ge2$. The resulting unbounded family yields $\limsup f(d)/2^d\le1$. The main Lean project classifies all optimal four-dimensional covers into exactly fourteen equivalence classes and proves $4(4d+57)f(d)\ge297\cdot2^d$. It gives $f(4)=21$, $f(5)=41$ and lower bounds of 76, 141, 262, 489, 916, 1724, 3261 and 6185 in dimensions six through thirteen. No Python is needed. In the specified layer-and-slice proof system the leading constant on the $2^d/d$ scale is exactly 18 and the ceilings in dimensions nine through eleven are exactly 489, 916 and 1724. These are limits on a method, not upper bounds on $f$. A joint price separates the old nine-dimensional profile; a second integer model passes one-step tests on all 27 sections but fails their shared-support constraints. A binary-span condition on large supports suffices for the strict threshold in every dimension. For a cover of size $m$ whose largest strongly connected component in the projection graph has $h$ axes, we obtain $(h+5)m\ge9\cdot2^d$. We also give a second-moment criterion for intersections of chosen lines, a signed inequality for each root and an exponential diversity condition: for $d\ge1024$, any cover with $m\le2^d$ uses more than $(23/20)^d$ distinct pair supports. The unrestricted conjecture $f(d)\ge2^d$ remains unresolved here.

**Publication status.** AI-generated research draft for independent review. No external upload or prior-rights certification. Check the bibliography, proof scope, attribution and applicable submission terms before publishing.
