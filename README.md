# 三元立方体的精确双覆盖

**Triangle bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。**以两套有限计算配合 Lean 证明，得到 $1\le d\le8$ 时 $f(d)>2^d$。** 不使用外部计算的 Lean 证明覆盖前七维。任意维数的猜想仍未解决。

## 最新结果和证明边界

$f(d)$ 是用非空真子集的笛卡尔积恰好覆盖 $\{0,1,2\}^d$ 中每个点两次时，所需的最少盒数。按出现次数计，允许重复。

| 下界 | $d=1$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean 无条件证明 | 3 | 6 | 11 | 21 | 39 | 72 | 133 | 248 |
| 加入四维有限排除 | 3 | 6 | 11 | 21 | 41 | 76 | 140 | 260 |
| 猜想阈值 $2^d$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 |

- [附录 A](paper/triangles.tex)：上版的 $18\cdot2^d/(d+14)$ 已完成 Lean 证明，并加强为 **$36\cdot2^d/(2d+27)$**。见 [Incidence](Ternary/Incidence.lean) 和 [Envelope](Ternary/Envelope.lean)。
- [附录 B](paper/layers.tex)：分别给自由坐标数不同的窗口定价，保留三角形的三个子窗口之间的兼容性。从 [整数证书](Ternary/Numbers.lean)、[四维整数约束](Ternary/Four.lean) 和 [切片递推](Ternary/Recursion.lean) 得到第一行。四维上界也为 21。若只用七维下界 133、体积和这些分层检验，248 已是方法上限，见 [Barrier](Ternary/Barrier.lean)；其中的计数向量不是覆盖。
- [附录 C](paper/cut.tex)：设 $x_k$ 为恰有 $k$ 个二元侧的盒数。维数四时，$59x_0+52x_1+38x_2+23x_3\ge606$。两个独立的 Python 标准库程序分别按[点集与补全](scripts/four_cut.py)和[二元侧坐标集](scripts/supports.py)排除 18 个候选分布。**这一步不是 Lean 内核证明**。[Propagation](Ternary/Propagation.lean) 将这个不等式作为显式前提，证明第二行的改进。[Five](Ternary/Five.lean) 还对 [PatternBoost 附录 E](https://arxiv.org/pdf/2411.00566#page=31) 的 41 盒构造逐点做了无条件验证，因而结合计算得到 $f(5)=41$。原构造归原作者。
- [附录 D](paper/squares.tex)：进一步比较同一盒子的二维、三维面，得到 $(179d+2582)f(d)\ge3240\cdot2^d$，渐近常数从 18 提至 $3240/179>18.1$。这是**论文证明**，不用于前三个附录。

## 已解决的骨架问题

在 $\{0,1,2\}^j$ 中，盒子的每一维只能取一个或两个字母。先放置 $S>0$ 个每维都取两个字母的盒子，使每个点被盖零次或两次；再用 $c$ 个互不相交的盒子恰好填满未覆盖的点。White 在[备注 8.3](https://arxiv.org/pdf/2607.09014v1#page=9)问：能否有 $S+c=2^j$？

**不能。** 对任意维数都有

$$ S+c\ge 2^j+1. $$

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
| 前七维严格下界及第八维的条件推导 | [through_seven](Ternary/Dimensions.lean)、[through_eight](Ternary/Five.lean) |

上极限至多为 1 并不推出每一维的比值都至少为 1。即便每个固定宽度骨架的极限系数都大于 1，允许宽度随维数增长，仍可把上界系数逼近 1。

## 复现

在安装了 elan 的环境中进入项目根目录。主项目固定为 Lean 4.37.1，只使用随 Lean 提供的标准库，不需要 Mathlib。

```sh
lake build
lake env lean Check.lean
python scripts/verify.py
python scripts/appendix.py
python scripts/layers.py
python scripts/supports.py
python scripts/four_cut.py
```

Python 3.10+，只用标准库。前两个脚本复核显式构造和附录 A 的整数计算；第三个复算证书、方法上限及条件推导。最后两个脚本分别运行附录 C 的两种有限排除，最后一个耗时较长。无需线性规划求解器。CI 还检查 `Check.lean` 中 34 个定理的依赖，预期仅有 `propext`、`Classical.choice`、`Quot.sound`。公理检查不能代替验证定理的前提。

重新生成论文（仓库已含成品）：

```sh
tectonic -o output/pdf paper/ternary-covers.tex
```

## 可选：对接外部 Lean 题目

[单文件反证](submission/lean/proofs/proposition/Solution.lean)使用 Lean4Human 的有限集命题，不属于主项目默认编译目标。已在单独的 Lean 4.35.0 环境通过本地核验，测试副本仅把总导入缩到所需的 Mathlib 模块。[环境与核验方法](submission/README.md)。尚未提交或取得上游 CI 回执。

### English summary

For every nonempty all-pair skeleton with a proper partition of its holes we prove $S+c\ge2^j+1$, answering White's Remark 8.3 negatively. A twisted binary cycle attains equality for every $j\ge2$. The resulting unbounded family yields $\limsup f(d)/2^d\le1$. The unconditional Lean results include $f(d)\ge36\cdot2^d/(2d+27)$, $f(4)=21$, $f(7)\ge133$ and $f(8)\ge248$. With an independently reproducible, non-Lean four-dimensional exclusion we obtain $f(5)=41$, $f(6)\ge76$, $f(7)\ge140$ and $f(8)\ge260$. The general conjecture $f(d)\ge2^d$ remains unresolved here.

**Publication status.** AI-generated research draft for independent review. No external upload or prior-rights certification. Check the bibliography, proof scope, attribution and applicable submission terms before publishing.
