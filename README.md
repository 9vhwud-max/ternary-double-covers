# 三元立方体的精确双覆盖

**Lower bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。**Lean 已无条件证明 $1\le d\le8$ 时 $f(d)>2^d$。** 八维下界是 **262**，不依赖 Python、外部证书或未证明的四维假设。任意维数的猜想仍未解决。

## 最新结果和证明边界

$f(d)$ 是用非空真子集的笛卡尔积恰好覆盖 $\{0,1,2\}^d$ 中每个点两次时，所需的最少盒数。按出现次数计，允许重复。

| 维数 $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean 下界 | 3 | 6 | 11 | 21 | 41 | 76 | 141 | 262 | 488 | 914 |
| 猜想阈值 $2^d$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 |

- [附录 A](paper/triangles.tex) 和 [附录 B](paper/layers.tex)：三角形兼容性给出 $36\cdot2^d/(2d+27)$，进一步用分层定价和切片得到小维数证书。[Four](Ternary/Four.lean) 证明 $f(4)=21$。
- [附录 C](paper/cut.tex)：设 $x_k$ 为恰有 $k$ 个二元侧的盒数。[Exclusion](Ternary/Exclusion.lean) 证明任意四维最优覆盖的分布为 $(0,9,0,6,6)$，从而四维总有 $59x_0+52x_1+38x_2+23x_3\ge606$。[OptimalSupport](Ternary/OptimalSupport.lean) 进一步证明这 9 个盒子的二元侧集中在同一坐标上，6 个三元支撑恰在其补集上。附录末尾对字母标号的分类和 14 个等价类计数是**额外的纸面推论**，不作为下界前提。
- [Verified](Ternary/Verified.lean) 汇总五至十维结果。五维上界来自 [PatternBoost 附录 E](https://arxiv.org/pdf/2411.00566#page=31) 的已有构造，[Five](Ternary/Five.lean) 逐点核验，配合下界得 $f(5)=41$。[Integral](Ternary/Integral.lean) 证明六维非恒定价格 $(5,5,4,3,2,1,0)$ 的总价至少为 167，排除七维 140 盒，继而改善八至十维。后两维仍未达到阈值。
- [附录 D](paper/squares.tex)：[Squares](Ternary/Squares.lean) 中的 **square_sharp** 给出 $16(d+14)f(d)\ge291\cdot2^d$，推出旧稿的 $(179d+2582)f(d)\ge3240\cdot2^d$（**appendix_D**）。局部不等式由 [CubeTest](Ternary/CubeTest.lean) 对三维布尔立方体的 4096 种边配置作内核归约。新界从 $d=35$ 起严格强于附录 A 的公式。
- [附录 E](paper/limit.tex)：[Tower](Ternary/Tower.lean) 与 [Attain](Ternary/Attain.lean) 给出线性分层、切片定价方法在 $2^d/d$ 尺度上的最优渐近常数 **18**。即使给定上表所有低维下界和两条非恒定价格约束，允许反复切片，但不增加新的中间取整或几何约束，该系统在 $d\ge11$ 时仍推不出 $2^d$。这是**方法限制，不是覆盖反例**。附录 D 的常数 $291/16=18.1875$ 已超过它。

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
| $f(d)\ge291\cdot 2^d/[16(d+14)]$ | [square_sharp](Ternary/Squares.lean) |
| 前八维严格下界，以及九、十维下界 | [through_eight_verified、nine_verified、ten_verified](Ternary/Verified.lean) |

上极限至多为 1 并不推出每一维的比值都至少为 1。即便每个固定宽度骨架的极限系数都大于 1，允许宽度随维数增长，仍可把上界系数逼近 1。

## 复现

在安装了 elan 的环境中进入项目根目录。主项目固定为 Lean 4.37.1，只使用随 Lean 提供的标准库，不需要 Mathlib。

```sh
lake build
lake env lean Check.lean
```

以上两条命令即可完成主项目的证明核验。`Check.lean` 检查 55 个声明的公理依赖，其中 54 个只使用 `propext`、`Classical.choice`、`Quot.sound`，立方体枚举不使用任何公理。另以明确类型检查四维价格、八维结论和附录 D 的两个公式，避免将条件定理误当无条件结论。

以下是**可选的独立交叉检验**（Python 3.10+ 标准库）。最后两个脚本分别按支撑和点集重新排除四维候选，最后一个耗时较长。所有脚本都不向 Lean 提供证明数据。

```sh
python scripts/verify.py
python scripts/appendix.py
python scripts/layers.py
python scripts/recheck.py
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

For every nonempty all-pair skeleton with a proper partition of its holes we prove $S+c\ge2^j+1$, answering White's Remark 8.3 negatively. A twisted binary cycle attains equality for every $j\ge2$. The resulting unbounded family yields $\limsup f(d)/2^d\le1$. The Lean results include $16(d+14)f(d)\ge291\cdot2^d$, $f(4)=21$, $f(5)=41$ and lower bounds of 76, 141, 262, 488 and 914 for dimensions six through ten. Neither the finite exclusion nor the cube bound requires Python. We also prove a sharp asymptotic ceiling of 18 on the $2^d/d$ scale for a specified linear layer-and-slice proof system. The general conjecture $f(d)\ge2^d$ remains unresolved here.

**Publication status.** AI-generated research draft for independent review. No external upload or prior-rights certification. Check the bibliography, proof scope, attribution and applicable submission terms before publishing.
