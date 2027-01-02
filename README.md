# 三元立方体的精确双覆盖

**Lower bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。**[六维 $f(6)\ge79$](Ternary/GalahSeventyNine.lean)；[八维 $f(8)\ge277$、九维 $f(9)\ge519$、十维 $f(10)\ge974$](Ternary/DarterNine.lean)**。设 $m$ 是精确双覆盖的盒数。

**[允许负系数的二维切片锐下界](Ternary/RanunculusNarrowNegative.lean)**：保留两轴并对其余坐标做有符号收缩。若 $p$ 是正项数，$n$ 是保留了至少一个单元素侧的负项数，则 $p\ge3,\ 4p+n\ge15$。仅有三个正项时，[它们必须都是双元素侧矩形且系数至少为二](Ternary/RanunculusBoundLine.lean)，另有至少三个带单元素侧的负项。对任意普通双覆盖，若能[用点和边铺满布尔立方体](Ternary/RanunculusFinaleEdge.lean)，使正项都来自本块，就有 $m>2^d$，不限制负项。还没有证明每个覆盖都有这样的铺砌。

**[用同一参考词两端的计数换算实际盒数](Ternary/QuinceBalanceIdentity.lean)**：记每个盒子与参考词匹配的单元素侧、双元素侧数为 $k,l$，$q=k+l$。若两类都有匹配，计入 $J$；若只有一类匹配，向 $X$ 加 $2^{q-1}-1$。则 $m+X=2^d+J+W/2$。全选查询还强制[额外的平方余量](Ternary/QuinceMixedLoss.lean)。只要有一个参考词使 $X\le J$，就有[严格下界](Ternary/QuinceStrictStrict.lean) $m>2^d+2^{d+1}/(d+4)$。当每个盒子 $q\le3$ 时，[判据等价于](Ternary/QuinceGramIdentity.lean) $\sum(k-l)^2\le\sum q$。没有证明所有覆盖都存在这样的参考词。

**[任意参考词上的有向布尔双覆盖](Ternary/PulsatillaChooseChoose.lean)**：对任意精确双覆盖和参考词 $e$，只保留双元素侧都包含对应参考字母的盒子。设 $k_B$ 是匹配参考字母的单元素侧数。每个保留盒给出一个布尔面，向双元素侧方向扩张一层后，所有子集至少被盖两次，且[扩张前重数为偶数](Ternary/PulsatillaDirectionDirection.lean)。因此[有](Ternary/PulsatillaCreditMoment.lean) $(d+2)(d+6)\sum_B 2^{k_B}\ge4(d+4)2^d$，还可加上偏离中心双元素侧数的平方余量。[无冲突且这些 $k_B$ 有界](Ternary/PulsatillaReserveSurplus.lean)时，$m-2^d=\Omega(2^d/d)$。前两个结论不要求同步；最后一步仍有条件。

**[同步双覆盖的完整最小值](Ternary/PrimulaMainExact.lean)**：首类各侧为 $\{2\}$ 或 $\{0,1\}$，次类各侧恰含 $0,1$ 中的一个。首类必须覆盖含少于 $k$ 个 2 的所有点。令 $j=\max(1,k)$，若 $j\le d$，则最少恰为 $2^{d+1}-2^{d-j}$ 个盒子；若 $j>d$，恰为 $2^{d+1}$。[显式取等](Ternary/PrimulaOptimumOptimum.lean)：长度 $j$ 的闭合二状态路径在全特殊角点覆盖两次，其余点一次；用删除该角点的划分补齐，再对两类各自增加互补切分。[无全通过坐标时的 $7/4$ 也达到](Ternary/PrimulaEqualitySecond.lean)。该结论不假定任意覆盖均能同步。

**[同步覆盖的浅层指数补偿](Ternary/PrimroseHolePrice.lean)**：令 $T=2^d$，首类各侧为 $\{2\}$ 或 $\{0,1\}$，次类各侧恰含 $0,1$ 中的一个。若首类覆盖每个含少于 $k$ 个 2 的点，则 $m\ge (2-2^{-k})T$。[反过来](Ternary/PrimrosePhysicalDepth.lean)，每次 $m<2T$ 时都存在深度 $h$ 的最浅漏点，$2^h(2T-m)\le T$，其严格下方每个状态上两类各覆盖一次。[低于 $7T/4$ 时有全通过坐标，低于 $15T/8$ 且无全通过时有两个相同的公平测试](Ternary/PrimroseActualPair.lean)。这些结论只要求两类在该切片内同步，不要求盒子无重复。

**[截顶整除样本的锐指数界](Ternary/ProteaMainPower.lean)**：若每个选位 $S$ 的 $2^{|S|}|X[S]|/|X|$ 都在 $\{0,1,2\}$ 中，且取到 2 时 $|S|\ge k$，则对任何有理 $0\le z\le1$，总有 $|X|^{-1}\sum_X\prod_i(1+z\chi_i)\le1+z^k$。[单枢轴取等](Ternary/ProteaMainSharp.lean)。[扇形](Ternary/ProteaStarBound.lean)至多一个负因子；[交叉对费用](Ternary/ProteaCompareActual.lean)各由两端的半份费用吸收，[三角形末项](Ternary/ProteaThreeExpansion.lean)非正。不假定所有三元双覆盖都能归约到此类样本。

**[一次消去全部外部自由位](Ternary/PoppyPivotRealized.lean)**：令 $\chi_i$ 在测试通过时为 $1$，否则为 $-1$。对有倍增的截顶整除样本，$|X|^{-1}\sum_X\prod_i(1+z\chi_i)$ 对每个有理 $z$ 都等于 $L_D(\varnothing)+zL_D(R)$，其中 $L_\varnothing(S)=z^{|S|}$，[加入第 $i$ 个记录](Ternary/PoppyNextValue.lean)只需减去 $z^{v_i}L_D(S\mathbin{\triangle}A_i)$。[符号矩归纳](Ternary/PoppyAverageInduction.lean)直接在原样本成立，不假设各个剩余测试独立。

**[内臂分类与成对费用](Ternary/PetuniaGeneralFull.lean)**：在最短倍增的 $h$ 个位置上，所有内臂至多反向一个就能两两不交，例外只有[两条交叉臂或三臂三角形](Ternary/PetuniaAlternativesActual.lean)，空臂可保留。令 $v_i$ 为外腿长加一，$s$ 为两臂对称差大小。对每个交叉对，用两个实际行分别支撑两条奇偶关系，得到[同时成立的界](Ternary/PetuniaMainJoint.lean) $h-s\le v_i+v_j$ 与 $s\le v_i+v_j$。扇形中[至多一臂](Ternary/PetuniaStarOriented.lean)的定向长度超过其 $v_i$。

**[最短倍增处的联合奇偶结构](Ternary/PeonyOverallModel.lean)**：对非空样本及任一选位归一化费用均为 $0,1,2$ 的测试族，若有倍增，则取一个最短倍增 $p,R$，补全 $R$ 为公平基 $R,B$。其余每个测试恰好在内臂和外腿合计失败数为奇数时通过。[外腿两两不交](Ternary/PeonyBillsPair.lean)，[内臂关联矩阵添加全零行后直径至多二](Ternary/PeonySaleDistance.lean)。记 $r=|R|$，内臂大小为 $a_j$，则 $\sum_j a_j\le2r$，且[同时有](Ternary/PeonyOverallPrice.lean) $\sum_j a_j(r-a_j)\le r(r-1)$。这些结构适用于同步切片中的中间样本，不预设所有覆盖均同步。

**[任意两个外轴不受同步限制](Ternary/OrchidActualGeneral.lean)**：只要求其余 $d-2$ 个坐标上每个盒子要么全部使用指定标签、要么全部不用，即有 $12m\ge13\cdot2^d$。从第二类列表 $Y$ 中[一次选出共同样本](Ternary/OrchidLiftCommon.lean)，同时代表外部九个格子。关键是恰有三个样本矩形覆盖全平面时，[两普通点的共同测试费用](Ternary/OrchidMassLine.lean)由漏掉第三点的实际盒子支付，再将三行三列的费用按[两个端点同时计数](Ternary/OrchidBorderGlobal.lean)。此时[更有](Ternary/OrchidBillSheet.lean) $9m\ge36\cdot2^{d-2}+|Y|$。一般双覆盖还没有这个同步假设。

**[同步标签类的锐下界](Ternary/OleariaMainSize.lean)**：若每个盒子在所有轴上要么全用各自指定的标签，要么全不用，则 $2m\ge3\cdot2^d$，常数可取到。若后一类在每个轴上都有盒子不接受指定字母，则[进一步有](Ternary/OleariaBonusNoUniversal.lean) $3m\ge5\cdot2^d$。在后一类有 $T=2^d$ 个盒子时，令 $b_S$ 为该类在 $S$ 上都接受指定字母的比例乘 $2^{|S|}$，$Z$ 为 $b_S=0$ 的子集数。若 $b_S=2$ 需要至少 $k$ 位，则[有](Ternary/OleariaBonusGeneral.lean) $(k+1)m\ge(2k+1)T+(k+2)Z$。证明[对所有子集同时计费](Ternary/OleariaFluxBound.lean)：每个倍增格至少强制 $k$ 个位置；逐个删除这些位置得到的单位格互不重复。

**[从正交集整除推出均匀仿射分布](Ternary/NerineFibreCount.lean)**：对任意非空二元向量样本，若对每个坐标集 $S$，相应各位全为一的比例乘 $2^{|S|}$ 都是整数，则支撑对[三元异或封闭](Ternary/NerineStableClosed.lean)，且每个观测词等重。这个条件[等价于每个投影的非空单元等重](Ternary/NerineConverseIntegral.lean)。在精确双覆盖的一组同步轴上，若每个盒子在这些轴上要么全用指定标签、要么全不用，固定其余坐标后，后一类的个数只能是 $0,2^r,2^{r+1}$（$r$ 为同步轴数）。[中间情形](Ternary/NerineSignalAffine.lean)下，这些盒子是否接受指定字母的联合读数必然满足上述判据。不假设原来的盒子有仿射编号。

**[二元仿射标签的最小维数与长度分类](Ternary/NemesiaDimensionRigidity.lean)**：给每次盒子出现分配一个互异的 $n$ 位标签。若每个坐标是否接受每个字母都可表示为标签的仿射函数，则 $n\ge d+1$；取等时**只能有** $m=2^{d+1}$ 或 $2m=3\cdot2^d$。因此 [所有 $2m<3\cdot 2^d$ 的覆盖都至少需要 $d+2$ 位](Ternary/NemesiaLengthCounterexample.lean)。证明没有假定闲置标签也是合法盒子，而是[找出某个全零读数](Ternary/NemesiaResidueExhaust.lean)，再分[全双元素侧](Ternary/NemesiaUniformThree.lean)和[全零、全一同时出现](Ternary/NemesiaMatchingSymmetric.lean)两种情形。这是任意维数的条件分类，不是对任意盒子编号都成立的结论。

**[短覆盖中同时出现许多精确偶数重数](Ternary/MagnoliaDepthSimultaneous.lean)**：设 $dm\le a2^d$，$M=2^d m$，$\Lambda_b=\max(2,a)^{2^{10b}}$。当 $b\ge1$、$d\ge\Lambda_b$ 时，[标记数超过 $b$ 的窗口至少有 $M/\Lambda_b$ 个](Ternary/MagnoliaCoverArbitrary.lean)。更强地，令 $s=2\lfloor b/2\rfloor+1$，则[存在同一个偶数 $b<t\le 2\Lambda_b-s-1$](Ternary/MagnoliaTailCommon.lean)，恰有 $t$ 个标记的窗口至少有 $M/(\Lambda_b(\Lambda_b-s))$ 个。令 $b_0=1,\ b_{i+1}=2\Lambda_{b_i}$，若 $d\ge b_n$，则同一覆盖中有至少 $n$ 个不同的偶数重数各出现至少 $4M/b_n^2$ 次。维数门槛很高，尚未排除这种短覆盖。

**[任意行数的共享定表递归](Ternary/LantanaLiftSupersaturation.lean)**：对超额的每个签名位置[单独收取一对](Ternary/LantanaRepresentativesUnit.lean)，把递归中的颜色数固定在 2。对任意 $r\ge1$，[可取阵列矩阶数](Ternary/LantanaSquareRule.lean) $2^{2r+2}E\le 2^{5\cdot 2^{r-1}}$，系数至多 $E^2 2^{E^2}$。若 $H_r$ 指至少有 $2^r$ 个标记的窗口数且 $dH_r=O(m2^d)$，则 $m=\Omega(2^d/d^{1-1/p})$。[三行](Ternary/LantanaEightTail.lean)把 $p$ 从 4830 改进到 4356，[四行](Ternary/LantanaFourTail.lean)可取 $p=1055812800$。两者都给出保留高重数窗口费用的无条件版本；尚不能把这些费用直接去掉。

**[三行共享表与八标记尾部](Ternary/KolkwitziaTailwindAll.lean)**：三行阵列不再逐层扩大色表。先让每个首位独立选择中行对，再用[四位置签名预算](Ternary/KolkwitziaPairSurplus.lean)选出可以同时补全的两个首位。设 $H$ 计至少有八个标记的窗口，$M=m2^d$。对整数 $0\le n\le d$ 和 $u\ge0$，若 $nH\le uM$，则[有](Ternary/KolkwitziaTailwindThin.lean) $n(5\cdot2^d)^{4830}\le(24dm)^{4830}K_*(4718629+4096u)$，其中 $K_*=128800\cdot2^{262430}$。若 $dH=O(M)$，特别是[每窗至多六标记](Ternary/KolkwitziaIndexSix.lean)，则 $m=\Omega(2^d/d^{1-1/4830})$。这改进的是带尾部条件的幂次，尚未去掉该条件。

**[共同标记盒对的加性平衡](Ternary/JasmineGlobalFrequency.lean)**：取整数 $q\ge2,\ i,b\ge0$，设 $H=2^{iq},\ M=m2^n$，$T_h$ 为标记数超过 $h+1$ 的窗口中的标记总数。任意盒表若 $n\ge144q^2(iq+q+3)$ 且 $H(T_H+T_{2H+1})\le bM$，则除至多 $(qb+1)M/2^i$ 个窗口外，每对共同标记盒的单元素侧异色数与单元素侧变为双元素侧的轴数之差的绝对值均小于 $n/q$，两种次序同时成立。只需检验一个 $H$。[精确保留截断量](paper/jasminedrift.tex)并在[所有整数门槛上迭代](Ternary/JasmineReleaseTail.lean)，[反方向只追加更高一档尾部费用](Ternary/JasmineReachSum.lean)。仍未证明任意精确双覆盖都满足所需尾界。

**[所有位移尺度上的双向比较](Ternary/IberisPairSimultaneous.lean)**：对任意 $n$ 维 $m$ 个盒的列表，取 $R=\lceil\sqrt n\rceil\ge1$，$b\ge1$ 为整数。除至多 $m2^n/b$ 个窗口外，每对共同标记盒都满足 $1/(8b+5)\le(w+R)/(\Delta+R)\le4b+2$。其中 $w$ 是双方都取单元素侧但颜色不同的轴数，$\Delta$ 是两盒的双元素侧支撑对称差大小。[按实际反向费用排序](Ternary/IberisCarryThrough.lean)只需一次漂移预算，再用[同一窗口的星号数](Ternary/IberisDriftTwo.lean)消去秩差。不要求双覆盖，也没有把重数或反向费用分段求和造成的对数损失。

**[共同标记的例外界由四次方根改进到平方根](Ternary/HyacinthBalanceDyadic.lean)**：在下述支撑分离结论中，只需 $2^{160}h^2\le n$、$2^{80}ht\le n$。更精确地，若 $F_t$ 为至少含一对违反分离条件的窗口，$M=m2^n$，则 [直接有](Ternary/HyacinthGeometrySurface.lean) $n|F_t|\le 2^{70}(560t+280\lceil\sqrt n\rceil+12)M$（$n\ge1$）。把触发关系看成标记盒之间的无向图，[合并所有度数截断](Ternary/HyacinthIntegralFinal.lean)，再用[非孤点的倒数和](Ternary/HyacinthPopulationFull.lean)支付整张图。由此还得到[任意盒表的对称图不等式](Ternary/HyacinthSieveArbitrary.lean)。仍允许线性规模的支撑位移。

**[任意重数下的支撑分离](Ternary/GentianTailwindSurface.lean)**：若 $2^{162}h^4\le n$、$2^{81}h^2t\le n$，则至多 $m2^n/h$ 个窗口例外。其余窗口的每对共同标记盒 $B,C$ 中，若 $n/4\le k(B)\le k(C)$，且至少 $(1/2-2^{-38})k(B)$ 轴同时是双元素侧但省略色不同，则从 $B$ 到 $C$ 有超过 $t$ 个单元素侧变成双元素侧。这里 $k$ 计双元素侧数，$m$ 是盒数。[有向切换](Ternary/GentianOrderGlobal.lean)与[截断名单的方差估计](Ternary/GentianDriftEstimate.lean)先给出[任意盒族的损失比较](Ternary/GentianCoverUnrestricted.lean)，再与指数估计结合。无须限制异色数。若 $t=o(n)$，例外数为 $o(m2^n)$，这是相对总标记量而非相对亮窗数的估计。

**[实际盒对的共同标记与单元素异色](Ternary/FuchsiaCoverOverlap.lean)**：令 $P=2^{36}$、$J=\lfloor n/2^{72}\rfloor$。在任意 $n$ 维精确双覆盖中，除至多 $3m2^{n-J}$ 个窗口外，所有同时标记的盒对都满足[两条严格约束](Ternary/FuchsiaEscapeActive.lean)。特别地，取双元素侧较少的一方为参照，设它有 $k\ge n/4$ 个双元素侧。如果两盒在至少 $(1/2-1/(4P))k$ 轴上都是双元素侧但省略色不同，那么它们必须在超过 $k/(140\cdot 2^{70})$ 轴上都是单元素侧但颜色不同。证明以[任意参照盒的指数尾界](Ternary/FuchsiaLedgerTail.lean)同时处理重窗和[实际点的两位覆盖者](Ternary/FuchsiaCoverTernary.lean)。例外数是相对总标记数的估计，非例外窗仍可能很多；尚未排除一般反例。

**[实际盒的二元阵列一致性定理](Ternary/FreesiaCubeCount.lean)**：先固定每个冲突词的一个实际见证，再用同色签名补回首行。[轴互异且洁净的两列一致就绪阵列可迫使同一个窗口有 $2^r$ 个互异标记](Ternary/FreesiaPaidCommon.lean)，无需假设整张大表同色。设 $H_r$ 为至少有 $2^r$ 个标记的窗口数，$M=2^dm$。[无条件权衡式](Ternary/FreesiaLimitUniform.lean)给出精确尾部代价。若 $dH_3=O(M)$（特别是每窗至多六个标记），[可取 $p=1752346656870$](Ternary/FreesiaGainSix.lean)，得到 $m=\Omega(2^d/d^{1-1/p})$。增益虽小，但常数与维数无关；尚未去掉稀疏尾条件。

**[无条件渐近下界提高到 $51/2$](Ternary/LobeliaLimitBound.lean)**：对任意三元立方体精确双覆盖，$\liminf_{d\to\infty}d f(d)/2^d\ge51/2$，比 $177/7$ 提高 $3/14$。不限制重窗或缺失字母。[在同一个格子读取横向线的奇偶性](paper/lobeliaprofile.tex)，再将[三方向的共同计费](Ternary/LobeliaAcceptAll.lean)与[逐线平方恒等式](Ternary/LobeliaRebatePool.lean)结合。47 组剩余层长度由 Lean 内核而非外部求解器判定。另有[显式有限维不等式](paper/lobelialimit.tex)。这是 $2^d/d$ 阶的下界，还不是 $2^d$。

**[正向覆盖的三分之二指数下界](Ternary/AsphodelCircuitryUniform.lean)**：若每个窗口至多有两个标记，且每条恰有三个亮点的四字母线都在星号处缺失，则 $27(2^{d+1}-m)_+^3\le 8d^2m^3$。当 $d\ge1$ 时，[直接得到](Ternary/AsphodelCircuitryExponent.lean) $m\ge 2^d/d^{2/3}$。证明利用[两个源窗共用同一实际第三盒](Ternary/AsphodelLedgeRestore.lean)，在一个目的窗中[排除两列同时出现在三行](Ternary/AsphodelPathsPairExcluded.lean)，再以[活跃列节省的费用](Ternary/AsphodelLabelsLocal.lean)吸收对角项。这两个附加条件尚未对任意覆盖去掉。

**[两列共同计数得到四次幂重窗界](Ternary/AsphodelCombineFourth.lean)**：对正整数 $t$，若 $d^4\le t^5$、$d^4 H\le t^4 M$，则 $2^d\le66tm$，其中 $M=2^dm$、$H$ 是至少有四个标记的窗口数。证明[在同一目的窗对行分四类](Ternary/AsphodelPointsCharge.lean)，控制[选线三阶矩](Ternary/AsphodelSteadyThird.lean)，再逆推[未截断的度数尾部](Ternary/AsphodelCollectAll.lean)。若 $0\le\delta\le4/5$ 且 $H=O(M/d^\delta)$，则下界中的分母指数由 $1-\delta/5$ 降至 $1-\delta/4$。[整数版](Ternary/AsphodelSummedGain.lean)不含渐近记号。尚未证明一般覆盖满足所需的重窗稀疏条件。

**[四分之三指数所需的重窗稀疏条件放宽至 $d^{-5/4}$](Ternary/AsphodelIndexRelative.lean)**：令 $M=2^d m$，$H$ 为至少有四个标记的窗口数。对正整数 $t$，若 $d^3\le t^4$、$d^5H\le t^5 M$，则 $2^d\le13000tm$。证明先得到[选线二阶矩的全尺度估计](Ternary/AsphodelOrderEnergy.lean)，再从空尾部[反向归纳](Ternary/AsphodelPriceTail.lean)。所以 $H=O(M/d^\delta)$、$0\le\delta\le5/4$ 时有 $m=\Omega(2^d/d^{1-\delta/5})$，端点此前要求 $H=O(M/d^{3/2})$。仍是有条件结果，常数较大。

**[两次沿保留线重采样得到二阶矩估计](Ternary/AsphodelShelfEnergy.lean)**：只保留三个子窗口的收据度均不超过 $R$ 的请求线。先在移动轴、再在开口轴重采样，[重窗费用](Ternary/AsphodelSpillGlobal.lean)中出现的是 $(R+1)^2d^2H$，而不是 $d^4H$。[依实际覆盖者分色](Ternary/AsphodelReverseSplit.lean)，保留每个窗口的[真实度数](Ternary/AsphodelPathsCount.lean)，并[吸收高阶项](Ternary/AsphodelSerialSelected.lean)。

**[重窗定位到两条三点线](Ternary/AsphodelStepPosition.lean)**：当两个同向扇形从终点保留同一个实际盒子，且三个局部费用为零时，四轴面内有重窗，甚至只需检查两个非对角上的六个位置。于是[三行不等式](Ternary/AsphodelClashLocalized.lean)的每个重窗项都能保留一个源字母。另给出[两个局部偶数表](Ternary/AsphodelColumnSource.lean)：三份覆盖者名单、六张双轴表完全相同，唯一重窗却落在不同源切片上。它们不是双覆盖。

**[双覆盖者分离不再要求先后顺序](Ternary/SorrelHashlessSymmetric.lean)**：设 $J(k)=\lfloor k/43200000000\rfloor$。若盒数至多 $2^n$ 且 $2r+j+8\le J(\lfloor n/6\rfloor)$，可以选出超过 $2^r$ 个不同点。每点的每位覆盖者均有少于 $\lceil5n/12\rceil$ 个单元素侧，其中超过 $j$ 个位于另外任意两位覆盖者的单元素侧集合之并以外。这两位可以来自同一个其他点，甚至可以重复。[先对照其余所有位置计费](Ternary/SorrelFaceHitTotal.lean)，再[同时删去超预算的位置](Ternary/SorrelChooseRetention.lean)。这是对高维小覆盖的必要条件，不是反例排除。

**[小覆盖必有指数多个非空单元素侧标记](Ternary/SorrelCutoffMany.lean)**：设 $J(k)=\lfloor k/43200000000\rfloor$。若 $m\le2^n$，每当 $r+3\le J(\lfloor7n/12\rfloor)$ 时，必有至少 $2^r$ 种不同的非空单元素侧轴集合，且[亮、暗空间的额外维数](Ternary/SorrelCutoffAvoid.lean)也能显式估计。另当 $2r+j+5\le J(\lfloor n/6\rfloor)$ 时，可以[依次选出 $2^r+1$ 个不同点](Ternary/SorrelBridgeSetEscape.lean)，两位覆盖者均有少于 $\lceil5n/12\rceil$ 个单元素侧，且在任意两位旧覆盖者的单元素侧集合之并以外都有超过 $j$ 个。这是必要条件，尚未排除小覆盖。

**[整张切片共同排除稀疏盒](Ternary/SorrelFamilySection.lean)**：在任意精确双覆盖中，指定 $r$ 个保留方向，设 $k=n-r$，$J(k)=\lfloor k/43200000000\rfloor$。若 $24r\le41m$ 且 $j+m+2\le J(k)$，则能固定另外 $k$ 个坐标，使整张切片无论哪一点的两位覆盖者都各有超过 $j$ 个单元素侧。[逐面体积尾界](Ternary/SorrelSliceIntegral.lean)和[异质乘积估计](Ternary/SorrelConstantTensor.lean)还给出[多张切片同时成立](Ternary/SorrelJointMany.lean)的充分条件。不要求切片独立，未假设反例。

**[分离族的显式指数上界](Ternary/SorrelSignalsExponential.lean)**：任意三个不同编号的词都能在某一坐标取齐三色时，词数 $M<6(3/2)^n(17/20)^{\lfloor n/300000000\rfloor}$，对所有 $n$ 成立。[实际覆盖在共同映射下支配的二元子盒族](Ternary/SorrelEnvelopePhysical.lean)同样满足此界。指数改进本身归于 [Girardi 等](https://arxiv.org/abs/2612.20309)；这里给出[有限参数证明](Ternary/SorrelProductSumStrict.lean)，不依赖其数值结论，不声称最优。这不是总盒数的下界。

**[用两个对角取值控制分离族的盒对质量](Ternary/SorrelDecayBudget.lean)**：构造[偶次帕斯卡筛子](Ternary/SorrelRangePascal.lean)，不用在整个区间上逼近。只需控制 $R\le j\le 2R$ 的[中间矩](Ternary/SorrelTransferLift.lean)，扩大的误差不超过 $9^R$ 倍。将其用于[同一分离族的两个非负数组](Ternary/SorrelDecayTrap.lean)，得到有限必要条件。是否足够强取决于参数和族的大小。

**[在同一排色条件下联合处理两条距离权重](Ternary/SorrelIdentityTransfer.lean)**：对 [Girardi 等的正系数多项式](https://arxiv.org/abs/2612.20309)，令 $b\ge1,\ p\ge0,\ bp\le1$。将逐项独立展开得到的系数代价 $(1+3(b-1))^{2n}$ 降至 $b^{2n}$。关键是[先固定缺失色](Ternary/SorrelLiftSplit.lean)，[仅在剩余两种颜色上同时展开](Ternary/SorrelContrastFlat.lean)。这控制了多项式之差，尚需提取空集系数。

**[同一切片中的双向奇偶配额](Ternary/SorrelLineCover.lean)**：在任一 $n$ 轴面上，选取 $M\ge4(187/125)^n$ 个活跃且自由轴全为双元素侧的盒子。必有一对，使余下盒子中，补成三元组后**恰有奇数个轴的三个遗漏色互不相同**的至少占 $5/16$，偶数的也至少占 $5/16$。使用 [Girardi 等人的方法](https://arxiv.org/abs/2612.20309)，证明[有理数版的三元组抵消界](Ternary/SorrelScatterCancellation.lean)，并把[所有盒对的绝对偏差总量](Ternary/SorrelCancelCost.lean)换成[相对偏差](Ternary/SorrelSieveBalance.lean)。这是带盒数门槛的必要条件，不是任意维数的盒数下界。

**[把相对超额上界改进到 $2^{O((\log\log d)^2)}/d$](Ternary/NardAmplifyCovers.lean)**。当 $d\le 2^{2^s}$，存在 $2^d+e$ 个盒子的精确双覆盖，其中 $e\ge0$，$de\le 2^{7+3(15s+115)(s+1)}2^d$。[只根据当前段作粗筛](Ternary/NardGuessDecode.lean)，[重试不增加已经通过粗筛后的条件失败率](Ternary/NardChooseShared.lean)，从而能在[关于分枝数的多项式维数](Ternary/NardCacheGate.lean)内保持短信号。于是[每档只需五次拼接](Ternary/NardResultSchedule.lean)。这是上界；尚未证明 $O(1/d)$ 端点或任意维数的原下界。

**[亮暗循环的精确维数差](Ternary/HemlockRegionTie.lean)**：记 $T=2^n$，$E$ 为所有窗口超过两次的标记总量。在窗口上把各轴的四项模二和相加，核中支撑于亮窗、暗窗的两个空间维数分别为 $a,b$。有 $2b+T(m+1)=T^2+E+2a$。若实际盒子出现了 $P$ 种不同的非空单元素侧轴集合，则 [$a\ge T+P$](Ternary/HemlockTellerBound.lean)。一旦 $m<T$，任意[另禁少于 $T+P+E/2$ 个窗口](Ternary/HemlockMapsRobust.lean)，仍有非零暗窗边界。这是反例的必要条件，尚未证明 $2b<E+2a$。

**[暗窗支撑的边界空间](Ternary/HemlockLowerForce.lean)**：每轴任选 32 种局部秩一算子之一，求和得平方为零的算子。若盒数至多 $2^n-k$，则支撑在暗窗上的边界至少有 $(2^n(k+1)+E)/2$ 个独立读数，$E$ 为所有窗口标记数超过二的部分之和。原链[可在零星、单星两层同时消失](Ternary/HemlockLiftedPrimitive.lean)。若少一个盒子，任意[追加少于 $2^n+E/2$ 次测试](Ternary/HemlockLowerTest.lean)仍有非零边界。这是对反例的必要条件，并未排除所有反例。

**[所有掩码上的三色线判据](Ternary/HemlockBoundCuts.lean)**：若精确双覆盖少于 $2^d$ 个盒子，则任取点集 $A$，都能找到两个线偶函数，使某条三点线上出现 $10,01,11$，但在每个实际盒子的 $A$ 部分中，三色计数的奇偶性都相同。标号可以随 $A$ 改变。[最优掩码留下的核维数](Ternary/HemlockForceOptimal.lean)恰为 $\max_Y(k(Y)-\rho_L(Y))$，其中 $\rho_L$ 是实际盒子指示函数在 $Y$ 上的二元秩。只需找到一个[排除平衡三色线的掩码](Ternary/HemlockBoundThreshold.lean)即可证明该覆盖的下界；尚未证明每个覆盖都有这种掩码。

**[上界推进到 $2^d(1+2^{O((\log\log d)^3)}/d)$](Ternary/CitrineLeafCovers.lean)**。对 $d\le 2^{2^s}$，存在 $2^d+e$ 个盒子的精确双覆盖，$e\ge0$ 且 $d e\le 2^{7+3(2s+11)(s+4)(s+1)}2^d$。[不同分枝数的层可以嵌套](Ternary/CitrineJointFold.lean)，[两项余数](Ternary/CitrineEnterColors.lean)足以给实际支撑着色，再[逐层提高分枝数](Ternary/CitrineStartInduction.lean)。取最小可用的 $s$，超过了每个固定 $\varepsilon>0$ 时的 $O_\varepsilon(d^{-1+\varepsilon})$ 相对超额估计。这不是 $O(1/d)$ 端点，也不是原下界。

**[半数以上的键同时提供指数个分枝](Ternary/MyrrhBloomHalf.lean)**：对每个正整数 $h$，可在 $d+1\le(3(h+1))^h$ 的实际分割上，使[严格超过半数的键](Ternary/MyrrhTotalsMajority.lean)各自提供 $2^h$ 个槽位，所有移动的信号增量只取 $h(h+1)+1$ 个可能值。对同一个终点，已知起点信号，再给定[共同的槽位编号或起点地址](Ternary/MyrrhSizeRecovery.lean)，就能唯一恢复起点。证明用[首个零位决定候选](Ternary/MyrrhChainStep.lean)，并且[精确计算整个栈的成功比例](Ternary/MyrrhPrefixExistence.lean)。这是上界构造，不是原下界的证明。

**[同一个区域内的单位亏损与全方向回避](Ternary/TwinstarLowerLocate.lean)**：若精确双覆盖少于 $2^n$ 盒，则存在一个区域 $X$，支撑维数恰比接触它的盒数多一。能[先指定任意非零线性读数](Ternary/TwinstarKernelSeparate.lean)，再给每个接触盒各选一个点，与指定读数一起构成观测基。剩下的非零函数 $F$ 满足[同时擦除判据](Ternary/TwinstarCriterionZeroCost.lean)：对任意 $W$，擦去 $W\cup F$ 后失去的盒数不超过单独擦去 $W$ 损失的维数。同一 $X$ 内[暗窗严格过半](Ternary/TwinstarMajorityDark.lean)，击中全部暗窗还要满足[严格的局部秩下界](Ternary/TwinstarBlockerRank.lean)。尚未排除这些条件共存。

**[无暗窗区域的两组代表基](Ternary/TwinstarDirectVisible.lean)**：偶重族上，若 $X$ 不包含完整暗窗，则能给支撑在 $X$ 上的线偶空间同时选出两组观测基。每个读数由一个包含该点的实际盒子提供，同一次出现不能重复使用，跨组也不能。一般情形有[任意删除预算的充要条件](Ternary/TwinstarLiftWorst.lean)。连通覆盖且 $X$ 为真子集时，[任删一个出现项仍足够](Ternary/TwinstarTwinsRobust.lean)。不连通时，单删能破坏两组基当且仅当存在[取等的封闭子区域](Ternary/TwinstarCutEquivalence.lean)。

**[任意区域的局部体积分数界](Ternary/SkylitSideDemand.lean)**：若区域 $X$ 内每个完全包含的窗口至少有 $q$ 个标记，则 $\sum_B |B\cap X|/|B|\ge qk(X)$，这里 $k(X)$ 是支撑在 $X$ 上的线偶函数空间维数。每个跨界盒都有[精确的外部损失](Ternary/SkylitBoundReserve.lean)。若接触盒数恰为 $q k(X)$ 且 $q>0$，就有[逐窗取等的充要条件](Ternary/SkylitPortConverse.lean)。因此任何假设反例，对于任意指定的观测秩不超过 $2^{n-1}$ 的区域，至少有 $2^{n-1}$ 个[完全避开它的暗窗](Ternary/SkylitRateEscape.lean)。

**[实际覆盖者的双重缺陷补偿](Ternary/TernDeleteThreshold.lean)**：对任意精确双覆盖，把各次出现分成两色，记录两位覆盖者同色的点。也可以对每个盒子逐轴交替赋号，任意翻转整盒符号，记录两位覆盖者异号的点。[两种缺陷](Ternary/TernEvenOwners.lean)均可免费异或一个线偶函数。若 $q$ 个任意盒的奇覆盖区能修复剩余缺陷，例外区域的观测秩为 $r$，必有 $2\cdot 2^n+|a+2b-2|\le m+2(q+r)$；$a,b$ 分别计原覆盖和修复中的全双元素侧盒。依据是[所有可见区域的支撑维数界](Ternary/TernDriftCombine.lean)。只需一次足够便宜的修复即可推出原下界；尚未证明必然存在。

**[偶网格上的满线比例障碍提高到 0.3145668](Ternary/SereinLinkPressure.lean)**：每个宽度 $u=n+1$ 上，都能构造全双元素侧盒的偶重网格，总重 $0<M\le 2\cdot3^u$，三点重数都恰为二的线有 $F$ 条，且 $6F\ge0.3145668\,uM$。对标签表逐行施加交替型的正交约束，[精确计数会破坏投影独立性的行](Ternary/SereinTailCollisions.lean)，使[全部方向共同的通过率](Ternary/SereinOrthProduct.lean)比独立列的乘积界多一个分母修正。[同一张表的每个标签类都保留全部通过的线](Ternary/SereinComboBook.lean)。这是偶重网格定价的限制，**不是**原猜想的反例。

**[奇覆盖区的独立代表点与抗删除定理](Ternary/IbisSupportTransversal.lean)**：任取一个盒族，再取覆盖次数为奇数的点所成区域的任意子集 $X$。支撑在 $X$ 上的线偶函数空间有一组点观测基，基中各点都在 $X$ 内并由不同盒子提供。全双元素侧盒的出现次数不等于一时，[任删一个盒子后仍能为原空间选出这样的基](Ternary/IbisGainUnit.lean)。一般删除预算有[充要判据](Ternary/IbisBalanceWorst.lean)。对于精确双覆盖，能选出全域观测基[等价于每个子列表双重区的支撑维数不超过子列表长度](Ternary/IbisGoalDouble.lean)。最后这个条件仍未在任意混合盒族中证明。

**[不依赖任何覆盖结构的严格支撑不等式](Ternary/IbisStrictIntegral.lean)**：给定非空三元点集 $X$，设 $k$ 为支撑在 $X$ 上的线偶函数空间维数。与 $X$ 交于奇数点的偶星窗口数 $E(X)$ 满足 $2E(X)\ge 2^n(k+1)$。对偶地，任意真子集的[双倍偶星权重和双倍奇星权重均不超过 $2^n$ 乘观测秩](Ternary/IbisProperEstimates.lean)。关键是[三片秩与奇偶投影秩的联合约束](Ternary/IbisThreeCombined.lean)以及[投影取满时的一单位增益](Ternary/IbisRangeStrict.lean)。此处控制的是窗口权重；一般双覆盖的盒数下界仍然开放。

**[任意增量观测的图秩公式](Ternary/TraceAddedExtrema.lean)**：把未封闭的盒子连为一组，每个新增双重点连接它的两个所有者。非空全双元素侧盒族上，外部连同新增点的观测秩恰为 $2^n+1-c$，其中 $c$ 是连通分量数。新增双重点的值[可预测当且仅当两端已连通](Ternary/TraceMarkerCriterion.lean)。[任意全双元素侧测试盒内都能选出一棵生成树](Ternary/TraceResidualTree.lean)。用于两份不同的实际覆盖，若余下列表的秩为 $q,z$，则[共同漏点数至少是 $(2^n-q)(2^n-z)/2$](Ternary/TraceMarginalIntersection.lean)，甚至[把相同两对所有者的接触只计一次也有二次下界](Ternary/TraceExchangeSymmetry.lean)。

**[原始盒数缺口的精确观测公式](Ternary/TraceRankOriginal.lean)**：从任意精确双覆盖分出全部全双元素侧盒，余下列表为 $R$。设 $u$ 为碰到剩余并集的分出盒数，$\delta$ 在分出族非空且 $u=0$ 时为一，否则为零。在三元线上异或为零的函数中，确定剩余并集所需的[最少点读数](Ternary/TraceVolumeExact.lean)为 $q$。则 $m+q=2^n+|R|+u+\delta$。允许在并集外读取也不能降低最少数；[存在完全在并集内的独立最优方案](Ternary/TraceSpaceMinimum.lean)。[双重区扩大而修正后的封闭盒数不变时，封闭盒并集逐点不变](Ternary/TraceResultHull.lean)。还未证明 $q\le |R|+u+\delta$。

**[双重区上全部线偶函数的显式基](Ternary/TraceEvenBasis.lean)**：取任意非空的全双元素侧盒族，逐点重数至多二，允许单重点。设有 $s$ 个盒子完全落在双重区。把双重区外的函数值补零后，每条三元线上异或为零的函数空间，维数恰为 $s$（有单重点）或 $s-1$（无单重点）。[即使三个交叠不在同一条线上](Ternary/TraceGateTriangle.lean)，边值仍满足三角方程。再用[两种候选的错误集不交](Ternary/TraceBreakErrors.lean)，证明[每个函数都由实际盒指标生成](Ternary/TraceLabelSpan.lean)。这不是对所有混合盒族的计数下界。

**[对任意固定 $\varepsilon>0$，上界改进为 $2^n(1+O_\varepsilon(n^{-1+\varepsilon}))$](Ternary/DeltaBookCovers.lean)**。新坐标的两片[采用不同的分割](Ternary/DeltaUnitsFloor.lean)，每次分枝[只增加一个支撑格](Ternary/DeltaEntryPair.lean)。因此 $2^h$ 个输出共用[仅有 $h+1$ 个值的信号](Ternary/DeltaScoreRoom.lean)。Lean 证明对任意整数 $0\le p<q$，存在常数 $C_{p,q}>0$，使每个维数 $n$ 都有一份 $2^n+e$ 盒的精确双覆盖，满足 $n^p e^q\le C_{p,q}(2^n)^q$。[论文](paper/deltabook.tex)中的常数依赖指数，不包含端点 $1$，也不是最小盒数的下界。

**[任意维上界：相对超额为 $O(n^{-87/170})$](Ternary/ReefLadderUpper.lean)**。存在固定常数 $C>0$，每个维数 $n$ 都有一份恰含 $2^n+e$ 个盒子的精确双覆盖，满足 $n^{87}e^{170}\le C(2^n)^{170}$。指数 $87/170>1/2$。由[五叉重铺](Ternary/ForkKernelZones.lean)、[多根匹配](Ternary/GroveRuleHalf.lean)和[不交着色](Ternary/ReefPairTree.lean)选出同一混合覆盖，在每次升阶时[反复使用](Ternary/ReefNoticeImprove.lean)，填满[全部维数](Ternary/ReefMatrixLadder.lean)。常数很大，原显式 $125/\sqrt n$ 界仍有用途。这个存在性结论不蕴含原下界。

**[不同根的冲突可用三个余数排除](Ternary/ReefPairTree.lean)**：第一增量能确定辅助高度增量，故[不同子块的编号区间互不相交](Ternary/ReefPulseMixed.lean)。只需 $N(kF)^h$ 色就能使同色根的预留区全部不交，其中 $N$ 与层数无关。选一个颜色类，[同一实际混合覆盖](Ternary/ReefPiecesCovers.lean)的普通盒数为 $b+r$、掩码数为 $2^d-r$，并且 $A^h b\le 2r$、$2^d\le 2N(2F)^h r$。

**[平均输出与维数的联合估计](Ternary/BraidHoldDimension.lean)**：在已有交换中替换一个活盒，[只需它的支撑区](Ternary/BraidRoomOpen.lean)，不必预留整个板。每个待续位置按下一层的平均输出计值，[逐次接入独立块](Ternary/BraidKeysAverage.lean)时平均计值不降。$h$ 层后实际平均输出至少为 $A^h$，所需维数至多 $d_0(k^h-1)$。不同根之间尚须另选不交子族。

**[至少一半的键能同时作根](Ternary/GroveRuleHalf.lean)**：给定任意有限分割和整数信号，在更大的分割上构造切片族。每个固定字母的像互不重复，而且信号增量保持不变。这使[同编号的支撑区可以恢复来源](Ternary/GroveStageAligned.lean)，并在[同一块板上保留整数幂分离](Ternary/GroveMacroParameters.lean)。不同列之间仍可能重叠，不能直接把所有行的增益相加。

**[五叉替换的总权重为 $23^h$](Ternary/ForkPartsIteration.lean)**：给出[三维八格板](Ternary/ForkBlendEight.lean)与五个活盒的[等数重铺证书](Ternary/ForkKernelZones.lean)，支撑区大小依次为 $3,6,4,5,5$。同一套标号能在五个区分别解码。迭代后有 $5^h$ 个活盒，支撑区总大小严格小于活盒数的平方（$h>0$）。选取较小的区域，得到[整数幂分离](Ternary/ForkSolutionBlock.lean) $(8kF)^{51}\le(k/2)^{100}$。这是指定根上的构造，不是一般下界。

**[只差一个盒子也必须发生的共同超支](Ternary/MaskPressNecessary.lean)**：对每个参考串，按实际盒对计算负担。一个宽低盒不论匹配轴有多少，[至多两个二进制点能免去全部费用](Ternary/MaskFreeWide.lean)。因此若 $m<2^d$，每个参考串上都必须有一次负担至少八，或两次不同的出现各至少六。负担由[逐坐标相遇判据](Ternary/MaskChargeMeet.lean)与[共同匹配轴数](Ternary/MaskPathWeight.lean)直接计算。若有一次选择使[总超支不大于未用预算和预留](Ternary/MaskValueAccount.lean)，则 $m\ge 2^d$；一般情形仍待解决。

**[满列上的单现标签不再限制串数](Ternary/MaskSplitSparse.lean)**：若每个满列都有一个字母只出现在一种投影标签串中，串数任意，仍有 $m\ge 2^d+2^r$。更一般地，[只需检验三个满列上的侧关系](Ternary/MaskStrictBonus.lean)。证明不枚举列型：选参考串 $e$，按标签匹配的位置集合分组，证明[对所有覆盖都成立的费用式](Ternary/MaskWordAccount.lean) $2\cdot 2^d+H(e)\le 2m+D(e)$。$H$ 数的是从未省去对应参考字母的盒子，$D$ 只在同一外部取值下出现[一对实际冲突盒子](Ternary/MaskListClash.lean)时收费。一般情形的 $D$ 仍待控制。

**[满列上的六个标签串保证指数盈余](Ternary/PriceSplitSurplus.lean)**：每个单元素侧用自身、每个双元素侧用缺失的字母作标签。删去所有 $r$ 个未用齐三种标签的列后，如果剩余标签串至多六种，就有 $m\ge 2^d+2^r$；不再限制各列所属的类型。[交叉下降](Ternary/PriceOffsetRich.lean)迫使第三个字母出现至少三次，故每条盈利边有[孤立端](Ternary/PriceShiftAlone.lean)。按槽位分别翻转求和，把平均盈利槽位数压到 $3/2$，从而[排除小费用](Ternary/PriceEvenCost.lean)。标签串任意多的一般情形仍未解决。

**[不限制其他列，也能同时消去两类相互作用](Ternary/PriceOrderSilent.lean)**：在每列都用齐三色的六槽位系统里，若 $m≤2^d$，则[单现标签之间无活跃连边](Ternary/PriceOrderNoLink.lean)，平衡列对在公共输入上的总二阶差分也为零。两种违反都会把任意维数的系统压到[四十八个非负数和三十四条不等式](Ternary/BalanceExtendCompact.lean)上。四份整数证书的下界均严格超过预算；Lean 直接核验，不依赖数值求解器。

**[平衡列与 4+1+1 列任意混合仍有指数盈余](Ternary/BalanceTripleSurplus.lean)**：选两种颜色，对被标记的位置作[两次清零、一次置一](Ternary/BalanceCostTriple.lean)。在标记仿射条件下，置一预留量不可能为零，否则只改一个三元字母就会让总覆盖数变奇。若有 $r$ 个非满列，且满列上的六槽位描述满足 $m<2^d+2^r$，则[必须同时有 2+2+2 和 3+2+1 两种满列](Ternary/BalanceSumsNecessary.lean)。

**[平衡六串的锐下界提高到 3/2](Ternary/BalanceSplitCore.lean)**：若只看满列可用六个槽位描述，且每个满列三个字母各占两个槽位，则 $2m≥3·2^d$。把六张表在同一布尔输入上相加，得到[二次整数表](Ternary/TagAngleQuadratic.lean)，均值只能按四分之一跳变。再在[同一实际点避开两串](Ternary/BalanceShapeStrict.lean)，排除恰好五个四分之一。[一维三个双元素侧](Ternary/BalanceLockSharpness.lean)说明这个常数不能再提高。

**[六串在每个满列都不平衡时的严格下界](Ternary/TagPackingBonus.lean)**：只看满列上的六种标记串，若每列都有一个字母只在其中一串出现，则指定 $r$ 个非满列时仍有 $m≥2^d+2^r$。证明将二阶差分的变化转化为[六张表上同时非零的三阶差分](Ternary/TagRankLocked.lean)，再把同一切片的十一份局部费用与六份镜像保底相加，得到[十七份对十六份的矛盾](Ternary/TagCutSeventeen.lean)。结合平衡情形，六串若有反例，必须[同时有两种不同类型的满列](Ternary/TagReductionMixed.lean)。

**[两个方块要求不同权重时，反而能证明抵消](Ternary/TagDensityCost.lean)**：若所有双轴投影都没有满行满列，共用一轴的两个二乘二方块在该轴排除不同字母，则在 $4m<5·2^d$ 时两对混合项都为零。故只需检查[两端都刚性的方块](Ternary/TagFibreRigid.lean)。另有一个 [36 盒的四维实际双覆盖](paper/tagexample.tex)能用平衡六串判据，却同时过不了[原来的三种检验](Ternary/TagLinksSeparation.lean)。

**[只比较满列上的标记串](Ternary/TagCrowdExcess.lean)**：删除 $r$ 个没有用齐三种标记的列后，若至多剩[五种不同的串](Ternary/TagPatternSurplus.lean)，或者每个满列中的每个字母至多对应两种不同的截短串，则精确双覆盖有 $m≥2^d+2^r$。所以当 $m≤2^d$ 时，至少要有六种截短串；恰有六种时，必须在某个满列上有[只出现一次的字母](Ternary/TagSixRare.lean)，不是每个字母各占两种。这里的次数不计串的重复。

**[五格联合抵消与 5/4 门槛](Ternary/CedarjayJoint.lean)**：每个轴对可以有传递矩阵，也可以使用以下结构。若一个标记对的两个取值总是同时出现或同时不出现，则投影至多有五格。在每个外轴上，各格至多使用两种标记，且有两格分别固定为不同的标记。此时[五个格子的联合混合项只由一个整数决定](Ternary/NightfinchNormalize.lean)：要么恒为零，要么 $4m≥5·2^d$。若每对都能使用上述一种检验，双覆盖严格超过 $2^d$。

**[全部投影共同选权](Ternary/CopperjayCriterion.lean)**：在各轴分配三个正整数权重，每个至多占一半。若每个投影的缺失图中，各连通分量的归一化行、列质量相等，则任意维精确 $k$ 重覆盖满足 $m≥2^d+k-1$（$k≥1$）。[矩阵判据的充要条件](Ternary/GulljayObstruction.lean)和[三维起与单路径判据的区别](Ternary/OspreyjayDistinction.lean)都已形式化。该条件仍非无条件下界。

**[缺失标记对的路径判据](Ternary/BayjayWall.lean)**：若能选一串 $e$，使每对坐标的缺失标记图中所选行列都连通，则双覆盖满足 $m≥2^d+2^r$，$r$ 是命中 $e$ 的两个盒子中较小的单元素侧数。[精确盈余公式](Ternary/MossjayExcess.lean)来自各盒相加后的混合差抵消。[示例](Ternary/BayjayFringe.lean)允许全部二元串再加上仅一个位置取 2、其余全零的串，共 $2^d+d$ 种。满九格投影仍可阻断全部选择。

**[达到或低于门槛至少需要六种标记串](Ternary/GoldjayStrict.lean)**：任意维精确双覆盖，只要所有盒子的标记串合计至多五种，就有 $m>2^d$。证明将[四个替代位置同时占满](Ternary/FawnjayPartners.lean)与[每张表每个四格都有盒子](Ternary/RosejayEverywhere.lean)结合，再通过[固定全同列](paper/kitejay.tex)去掉对列的额外限制。允许重盒，不要求坐标对称。

**[每对满列至多四种标记对](Ternary/CliffwingFew.lean)**：若一列出现全部三种标记，就称它为满列。只需任意两满列的联合标记至多四种，精确 $k$ 重覆盖就有 $m≥2^d+k-1$（$k≥1$）。更一般地，若满列之间通过[整数矩阵检验](paper/nightsun.tex)，其余有 $h$ 列，则[反射恒等式](Ternary/FirelarkReflection.lean)给出[下界](Ternary/ArchwingLower.lean) $2^d+(k-1)2^h$。不限制全局标记串总数。

**[任意重数的同标记覆盖：完整盒数谱](Ternary/LimebirdSpectrum.lean)**：在固定字母编号下，若每个盒子各侧的标记都相同，精确 $k$ 重覆盖的盒数恰可取 $2^{d-1}c$，其中 $d≥1$，整数 $c$ 满足 $\lceil 3k/2\rceil≤c≤3k$。不要求坐标置换对称。[唯一标准形](Ternary/GreywingClassification.lean)恢复每个盒子的重数；[一轴构造](paper/limebird.tex)能取到区间中每一种大小。

**[极值分类与精确次小值](Ternary/OceanbirdSpectrum.lean)**：六维起，坐标置换不变的精确双覆盖的头两个可取盒数是 $2^{d+1}$ 与 $2^{d+1}+d$。[每个最优解](Ternary/FinchletGap.lean)都是两套按单一字母分割的二元划分之和，允许字母相同。次小值可用[一次整轨道替换](paper/oceanbird.tex)达到；没有声称分类全部次小解。

**[坐标置换不变时的精确解](Ternary/WaterdoveOptimum.lean)**：对所有 $d≥6$，要求覆盖作为多重集在任意坐标置换下不变时，最少盒数恰为 $2^{d+1}$。若没有单色点盒，[更强的下界](Ternary/CloudlarkBarrier.lean) 为 $10m≥(15+8·3^{\lfloor d/12\rfloor})2^d$。关键是[同一计数类不能复用见证](paper/cloudwing.tex) 和[四种计数轨道的矛盾](paper/dodo.tex)。这是一个特殊类的精确结果；平均任意覆盖可能产生非整数重数，不能去掉对称性假设。

**[同标记盒与薄盒的精确极值](Ternary/GliderwingSharp.lean)**：在同一套字母编号下，单元素侧标记其唯一字母，双元素侧标记它缺的字母。若每个盒子要么各侧标记都相同，要么至多有一个双元素侧，则每个 $d≥1$ 的最小盒数恰为 $3·2^{d-1}$。[三个二元面与三个角点](paper/rustywing.tex) 还给出[一般覆盖的亏损门槛](Ternary/NightbirdBalance.lean)：若盒数小于 $2^d$，在任何编号下总亏损都至少为 $2·2^d+4$。尚不能保证存在低亏损编号。

**[任意维上界：相对超额降至平方根倒数](Ternary/JackbirdUpper.lean)**：对每个 $d≥1$ 都有 $f(d)≤(1+125/\sqrt d)2^d$。[两个余数](paper/harlequin.tex) 使整组树的[预留格不相交](Ternary/QueenbirdOrigins.lean)。由此得到的构造在 $d≥2^{26}$ 时[严格优于全部旧循环方案](Ternary/LongtailedCompare.lean)，即使旧方案允许逐步改变宽度。另有[七轴实例](paper/woodnymph.tex)和[逐点验证](scripts/recheck.py)。这是上界，原猜想的任意维下界仍未解决。

**[任意维的无条件系数提高到 $177/7$](Ternary/PapyrusBound.lean)**：[三轴联合计数](paper/bobwhite.tex)比较同一条线在两个方向上扩展得到的页面质量。[逐线求和](Ternary/AlulaPool.lean)后额外费用由平方项抵消，从而得到 $\liminf d f(d)/2^d\ge177/7$。[显式有限式](paper/papyrus.tex) 的阈值很大，结论仍是 $2^d/d$ 量级。

**[取等族：最小局部宽度为二，最少全局标签数为指数级](Ternary/BarbtailOptimal.lean)**：在 $d=4+r$ 维构造有 $b=2^r+1$ 个非空组的[实际混合覆盖](paper/greycap.tex)，总费用恰为 $2^d+b$。标记影子连成星图，任何标签列表[最少需要 $b$ 个](Ternary/PeregrinusRequired.lean)，局部宽度却只需 2。$r>0$ 时，即使重新分组、重新选标签并任意重排坐标，也过不了[旧的后缀检验](Ternary/AshwingRobust.lean)。这说明新判据的组盈余系数已最优；不是无条件原猜想的证明。

**[无全局标签数上限的混合覆盖定理](Ternary/RockpigeonSurplus.lean)**：$b$ 是非空偶数组数，$n$ 含掩码。要求两个标记影子相交时，后者可动坐标包含于前者。在当前影子的每个面上，只数可达的剩余标签投影后不同的单元素模式。这个**局部宽度**至多 4 时 $n\ge 2^d+b$，至多 5 时 $5n\ge 5\cdot2^d+2b$，均不限制组数。[论文定理](paper/rockpigeon.tex) · [联合可达测试](paper/rufftail.tex) · [Lean 判定器及正确性](Ternary/ThrushletCertificate.lean)。尚未去掉单向包含和宽度条件。

**[任意维三方向计数](Ternary/SnowcrestFine.lean)**：$m$ 是盒数，$W=4^d$，$M=2^dm$，$H$ 是至少四次标记的窗口数。证明了 $W\le 7d^{3/4}M+d^{9/4}H$。因此 $H=O(M/d^{3/2})$ 时，$m=\Omega(2^d/d^{3/4})$。**无重窗时**有显式下界 $2^d/(7d^{3/4})$。关键是[三行共有列的加权计数](paper/capercaillie.tex)与[每个收入只计一次的回传](paper/lightwing.tex)。[论文定理](paper/whistlingduck.tex) · [整数形式和逆推](Ternary/WhistlingduckSparse.lean)。一般猜想仍未解决。

**[三行共同列至多 $6q$](Ternary/RidgetopWidth.lean)**：三个方向同时开线时，在每个源位置只检验三个二维面，不再要求整个三维面干净。[同向扇的碰撞](paper/redcrest.tex)仍然需要付费，在逐行和逐对容限 $q$ 下得到[共同列上限](paper/ridgetop.tex)。这是联合计数的局部结论。

**[同样的稀疏条件，更强的任意维下界](Ternary/TawnyeyeSparse.lean)**：记 $W=4^d,M=2^dm$，有至少四次标记的窗口数为 $H$。每个双覆盖都满足 $W^5\le2d^4M^5+16d^5M^4H$。于是原来只能推出 $5/6$ 指数的 $H=O(M/d)$ 条件，现在给出 $m=\Omega(2^d/d^{4/5})$。关键是[同一条线的三个子窗共用价格](paper/tigerfinch.tex)，再[用两个阈值保住低度数贡献](paper/yellowwing.tex)。[定理与逆推](paper/tawnyeye.tex)

**[少重窗时，下界指数从 $5/6$ 改进到 $4/5$](Ternary/BluecapDensity.lean)**：若有至少四次标记的窗口数为 $O(4^d/d^2)$，则 $m=\Omega(2^d/d^{4/5})$。证明把同一位置的两次开线放到两个相交平面上联合计数，再按请求度数分摊费用。[碰撞引理](paper/specklewing.tex) · [无条件权衡式](paper/bluecap.tex)。一般猜想仍开放。

**[十二维删去 150 个窗口仍有九轴强连通源集](Ternary/BarbthroatDeletion.lean)**：在假设盒数不超过 4096 的十二维双覆盖中，即使任意删掉 150 个窗口，无论如何选取剩余压力方向，上述障碍仍存在。压力图各强连通分量至多八轴时，十、十一、十二维的下界分别提高到 **1058、2082、4115**。证明用[没有线盒的方向](Ternary/ShamaBlank.lean)给出的新不等式和[整数证明证书](Ternary/RidgetailSqueeze.lean)，把八维星号条件下的下界提高到 248。一般猜想仍开放。[证书表](paper/ridgetail.tex) · [强连通结论](paper/barbthroat.tex)

**[压力图八轴情形推进到十二维](Ternary/SunlarkNine.lean)**：若压力图的每个强连通分量至多八轴，十至十二维的盒数分别至少为 **1056、2078、4104**。关键是[含点盒的三维最小列表至多有一个满阶盒](Ternary/BlacktopPointed.lean)，从而把[放宽点窗口要求的四维下界提高到 21](Ternary/SlimbillBound.lean)。这是压力图的条件结论，不是投影活跃图或任意维数的无条件证明。[论文](paper/sunlark.tex)

**[按相交的标记区域局部定价](Ternary/BluebirdGroups.lean)**：把普通盒分成 b 个非空、各自逐点偶覆盖的组。每组固定若干坐标的侧，其他坐标允许任意双元素侧。若两组的标记区域相交就要求这两组的自由坐标集合相同，则 `|A|+|M| ≥ 2^d+b`。固定单元素侧的数量不再受限；但标记区域相交时的要求仍未去掉。[兼容性检查器](Ternary/PaintedwingCheck.lean) · [所有列序都过不了旧判据的三模板](paper/xenops.tex)

**[任意个、任意大的薄团分量都可排除](Ternary/BrushturkeyBound.lean)**：对混合覆盖，只要每个普通盒至多有一个单元素侧，且普通盒相交图的每个连通分量都是团，就有 `|A|+|M| ≥ 2^d`，普通盒非空时至少为 `2^d+1`。不限制掩码，也不要求各团的单元素侧同轴、同色或有共同消元顺序。证明在同一批奇星窗口上结算所有分量，而不是逐团估计奇偶质量。尚未涵盖一般非团分量或多个单元素侧的情形。[精确守恒式](paper/sparrowlark.tex) · [自动分离](Ternary/PotoobirdMeet.lean) · [主定理](paper/brushturkey.tex)

**[把三色短缺连在同一区域内](Ternary/HoneybuzzardJoint.lean)**：在最低维混合反例的任意坐标，任排三个字母，三个不同的短缺尾盒不能彼此孤立。换色图只在两个尾盒实际相交、指定两色的权重差严格异号时连边。新证明给出了六种顺序都必须存在的双层有向路径，抽出同一中间短缺尾盒，把三色联系起来。另有两份低维覆盖的精确费用公式。这是必要条件，**尚未排除所有路径同时存在**。[精确费用](paper/flyrobin.tex) · [双层判定](Ternary/TropicfinchOrders.lean) · [共同见证](paper/honeybuzzard.tex)

**[最低维反例的三色分离定理](Ternary/ForestfinchTriad.lean)**：若混合下界在某个维数第一次失效，则对每个坐标，三个字母必须各有一个不同的实际尾盒，使该色单元素侧的总权重严格超过其他两色单元素侧的权重之和，再加上缺该色双元素侧总权重的两倍。更一般地，在任意布尔分块上先按完整投影消去；要么出现净负类，要么 `2^d + ΣW ≤ n + ΣJ`。这允许不同子块互相补偿，**还不能推出无条件下界**。[联合补偿](paper/quelea.tex) · [跨块见证](Ternary/NestingbirdCut.lean) · [三色分离](paper/forestfinch.tex)

**[任意维数的符号面交叠定理](Ternary/CranehawkJoint.lean)**：任取根 `r`，包含掩码在内的盒数 `n` 满足 `2^d + H_r ≤ n + B_r ≤ n + 2I_r`。`H_r` 统计至少两个单元素侧与根匹配的盒子。测试顶点上只按不同的活跃自由方向集合计数，`I_r` 是每个顶点超出第一类的类数之和。即使不同方向的面相交，只要有一个根满足 `B_r ≤ H_r` 就够了。新费用不再乘以可能很大的符号项绝对值。**尚未证明总能选到这样的根。** [局部费用](paper/sapphirefly.tex) · [宽度三](Ternary/FrostwingIn.lean) · [全局证明](paper/cranehawk.tex)

**[任意维数排除七顶点分量](Ternary/TeitaEight.lean)**：约化混合覆盖中，每个非空普通盒实际相交分量现在至少有八个顶点。若七盒的支撑不能用七个掩码分割，则能在同维数内用星号截面补全为全双元素侧。这样七行的有序距离和必须在 112 到 119 之间，可是任意列只能贡献 0、30 或 32，故总和至多 96 或至少 120。这个矛盾排除了七盒反例，**不等于排除所有更大的分量**。[双切片联合掩码](paper/malimbe.tex) · [星号补全](paper/helmetshrike.tex) · [距离和](paper/eremomela.tex) · [八点下界](paper/teita.tex)

**[任意维数排除六顶点分量](Ternary/YellowfrontSeven.lean)**：约化混合覆盖的普通盒实际相交图中，每个非空分量至少有七个顶点。关键是把六盒分成三对，证明它们的奇偶分解不能独立选择，再用一个只需核验 64 种状态的恒等式构造至多六个实际掩码。无需假设分量是完全图。这里的分量不是坐标投影图的强连通分量；一般猜想仍未解决。[三对归约](paper/jackalhawk.tex) · [联合标准形](paper/rivertern.tex) · [掩码分割](paper/blackbun.tex) · [七点下界](paper/yellowfront.tex)

**[实际盒邻域的补全与整数定价](Ternary/KiwiDegree.lean)**：把测试盒遇到的全部交叠单元一次补成同键的偶重盒族。允许任意多个邻居丢失测试盒的双元素轴，按实际邻居数和双元素轴数联合估计。十个双元素轴的中心若度数超过 31，至少三个邻居必须丢失双元素轴。该定理不假设连通分量是完全图，也不排除所有高密度反例。[补全](paper/sunangel.tex) · [整数递推](paper/citrilfinch.tex) · [度数估计](paper/kiwi.tex)

**[排除五顶点分量与方向定价](Ternary/GreenfinchReduced.lean)**：约化混合覆盖的每个非空普通分量至少有六个顶点。五点将强制全部有向深度等于二，但同一键类中每条边至多有一个周长六的补全。另证一个外部盒在整个下层键类上的联合容量。普通盒平均度门槛从 $86/17$ 提高到 $360/71$；任一反例都能在原维数内约化为满足 $71e_A\ge180s+315$ 的反例，其中 $s$ 为普通盒数。**更稠密的情形尚未解决。** [精确切割成本](paper/redbird.tex) · [五点排除](paper/beecreeper.tex) · [方向定价](paper/millbird.tex) · [必要条件](paper/greenfinch.tex)

**[部分支撑与跨分量补偿](Ternary/BarnowlDensity.lean)**：对每个点覆盖零次或两次的盒族，若有 $m$ 个盒、$e$ 对相交，$\beta$ 个窗口与支撑区域相交于奇数个点，则 $9\beta\le2^d(4m+2e)$，无需覆盖补集。在总成本不增下取普通盒最少的混合覆盖，设普通盒数 $s$、掩码数 $p$、闭类顶点数 $b$。证明 $s+p+\delta\le2^d$ 时必有 $430s+756\delta+36b\le170e_A$。因此约化后普通图平均度不超过 $86/17$ 即足够，不要求连通。**一般高平均度情形尚未解决。** [部分支撑](paper/sandgrouse.tex) · [闭类补偿](paper/quailthrush.tex) · [独立集替换](paper/coucal.tex) · [约化判据](paper/barnowl.tex)

**[连通交叠图与任意掩码](Ternary/KingeiderConnected.lean)**：在 $n_A+2n_M=2$ 的混合覆盖中，只在普通盒 $A$ 中统计相交对 $e_A$。证明 $9\cdot2^d\le 2e_A+4|A|+9|M|$，所以普通盒平均度至多五时 $|A|+|M|\ge2^d$。若普通盒交叠图连通，平均度上限提高到 $86/17$，不要求最大度或二阶矩有界。一般情形还保留封闭类修正项，**未无条件解决原猜想**。[连通图](paper/heronbill.tex) · [掩码退费](paper/skuabird.tex) · [联合判据](paper/kingeider.tex)

**[邻居对的共同支撑和度数二阶矩](Ternary/KnotLogarithmic.lean)**：在每个盒内，邻居交叠单元的分裂坐标集相差 $D$ 轴、另有 $w$ 轴固定相反字母，则共同标记数恰为 $2^{d-D-w}$。由此得到不要求最大度的充分条件：若边端平均度 $\sum_b\deg(b)^2/(2e)\le 1+2^{t-1}$ 且平均度至多 $5+7/(5+16t)$，则 $m\ge 2^d$。若每个盒的交叠划分都能递归二分，平均度上限可取 $26/5$；若每个盒的分裂集合直径都至多二，可取 $16/3$。[共同支撑](paper/beardedreedling.tex) · [递归二分](paper/fairywren.tex) · [任意阈值](paper/snowfinch.tex) · [二阶矩](paper/knot.tex)

**[任意维的动态切割与分裂深度判据](Ternary/SkatebirdTransport.lean)**：在每个窗口给未标记盒自由选择是否转发，得到 $6\cdot4^d\le3\cdot2^d m+C$。只计能在同一窗口到达分裂出口的共同侧；若不存在这样的路径，平均度上限可放宽到八。另一条不限制共同侧的判据：最大度至多六、七、八时，平均度上限分别为 $225/44$、$3328/653$、$422/83$。这些仍是**充分条件**。[动态通路](paper/reedwarbler.tex) · [精确分布](paper/striatedfinch.tex) · [Lean 数值证明](Ternary/WhipbirdExamples.lean)

**[平均交叠度不超过五的判据](Ternary/FlowerpiercerDegree.lean)**：任意维数均有 $9\cdot2^d\le 2e+4m$，其中 $e$ 按出现次数统计相交盒对。任何反例都需满足 $2e\ge5m+9$。若混合边至多共享 $k$ 个完全相同的双元素侧，充分平均度为 $5+3/(1+4k)$；任意 $d\ge1$ 可取 $k=d-1$。**尚未得到对所有覆盖的无条件证明。** [半价定理](paper/citrine.tex) · [七边证明](paper/flowerpiercer.tex) · [三角形与四环共享两个顶点](Ternary/TitmouseDouble.lean) · [熵插值](Ternary/SeedcrackerDepth.lean)

**[平均度 4.8 的无附加条件判据](Ternary/BerrypeckerDegree.lean)**：$21\cdot2^d\le5e+9m$，其中 $e$ 为实际相交的盒对数，$m$ 为盒子数。五环上至多一条边会对相邻三角形的第三盒子产生歧义。结合定价，若混合边至多共享 $k$ 个相同双元素侧，充分平均度提高到 $24/5+48/(5(3+10k))$。[五环限制](paper/trumpeter.tex) · [求和](paper/berrypecker.tex) · [Lean](Ternary/BerrypeckerInterpolate.lean)

**[交叠度的联合定价](Ternary/FrogmouthCriterion.lean)**：在双元素侧位置集合不同的相交盒对中，若取完全相同双元素侧的坐标至多 $k$ 个，则 $(3+8k)e\le(12+18k)m$ 足够。任意 $d\ge1$ 可取 $k=d-1$，此时平均度门槛为 $9/2+21/(2(8d-5))$；若可取 $k=0$，门槛为八。[熵界](paper/turnstone.tex) · [消元](paper/frogmouth.tex)

**[实际交叠图的新界](Ternary/PinkfootGraph.lean)**：若相交的盒对数为 $e$（按出现次数计），则 $15\cdot2^d\le4e+6m$。因此实际交叠图平均度不超过 $9/2$ 即可推出 $m\ge2^d$，允许任意三角形。[证明](paper/pinkfoot.tex) · [带符号立方体引理](Ternary/HawkowlBound.lean)

**[压力图源分量下界](Ternary/CardinalWidth.lean)**：若 $m\le 2^d$，即使每个未标记窗口只任意保留一个压力方向，每个源强连通分量仍至少有八轴；十维、十一维至少九轴。[附录 NR](paper/cardinal.tex) 证明了这个结论。这里不假定不同分量相互独立。

**[加强到至少八个富轴](Ternary/TailorbirdRich.lean)**：若 $m\le 2^d$，只保留指向无压力星号轴、且能经受三个标记盒和一个额外窗口删除的箭头，仍有至少八个富轴强连通。每个富轴都有单元素侧和三种各不少于四次的双元素侧。在无法用三个盒子补偿的混合轴上，若压力图的强连通分量至多七轴，[则严格有 $m>2^d$](Ternary/TailorbirdStrict.lean)。这个条件与下面的投影图条件不同。

**只假设投影图的强连通分量至多五轴**，不限制跨块箭头，也不要求活跃状态只依赖本块，已证明与维数无关的下界：

$m>\frac{92}{101}\,2^d=\left(\frac{10}{11}+\frac{2}{1111}\right)2^d.$

若其中至多一个分量恰有五轴，还可提高至 $384m>353\cdot2^d$。

若再假设每个块是否活跃只由本块符号决定，将坐标划成任意多个五轴块时有 $16m\ge17\cdot2^d$；每块至多七轴时有 $40m\ge41\cdot2^d$。

更一般地，若每个强连通分量都可删去至多三轴使剩余箭头无环（不要求分量大小至多五），则 $m\ge2^d$。当 $d\ge1024$ 时，反例必须有超过 $(23/20)^d$ 种不同的双元素侧支撑。下面三个显式下界对任意维数成立：

$(3d+44)f(d)\ge57\cdot2^d$、[$2(d+26)f(d)\ge39\cdot2^d$](Ternary/GrebeBound.lean) 和 [$(d+80)f(d)\ge20\cdot2^d$](Ternary/ShrikeBound.lean)。

[逐格横向奇偶下界](Ternary/LobeliaLimitBound.lean) 给出 **$\liminf_{d\to\infty}d f(d)/2^d\ge51/2$**，改进了[逐线方差下界](Ternary/PapyrusBound.lean) $177/7$，不限制重窗口数量。

若重窗口数为 $O(2^dm/d)$，则覆盖的盒数 $m$ 满足[多项式改进的条件下界](Ternary/BrantBound.lean) $m=\Omega(2^d/d^{5/6})$。

更一般地，**只要窗口标记数有任意固定上界**，就存在只依赖这个上界的 $\epsilon>0$，使 [Lean 验证的下界](Ternary/DotterelTail.lean) 达到 $m=\Omega(2^d/d^{1-\epsilon})$。这里的标记数不是原覆盖在点上的重数。

**任意维的原猜想尚未解决。** 已证明 $1\le d\le9$ 时 $f(d)>2^d$。下列结论均不需要 Python、外部证书或未经证明的分类假设。

## 安静匹配推出严格下界（[附录 CRF](paper/ranunculusfinale.tex)）

用[普通覆盖的严格结论](Ternary/RanunculusFinaleFinale.lean)证明[匹配判据](Ternary/RanunculusFinaleEdge.lean)。

## 混合覆盖的充分判据（[附录 CRE](paper/ranunculusclassify.tex)）

用[安全面板的基点总数](Ternary/RanunculusClassifyClassify.lean)证明[混合覆盖判据](Ternary/RanunculusClassifyAggregate.lean)。

## 短面板的两个局部判据（[附录 CRD](paper/ranunculuspath.tex)）

用[短面板障碍](Ternary/RanunculusPathPath.lean)证明[外来费用消失](Ternary/RanunculusPathNoEntry.lean)。

## 严格盈余的第一单位（[附录 CRC](paper/ranunculusbase.tex)）

用[单位预留](Ternary/RanunculusBaseBase.lean)证明[总计中的一个正贡献](Ternary/RanunculusBasePure.lean)。

## 找到一个不固定任何一位为一的面板（[附录 CRB](paper/ranunculuslocate.tex)）

用[和中的正项](Ternary/RanunculusLocateLocate.lean)证明[经过原点的面板](Ternary/RanunculusLocateZero.lean)。

## 布尔原点处的固定读数（[附录 CRA](paper/ranunculusfree.tex)）

用[全零词](Ternary/RanunculusFreeFree.lean)证明[两种可能的标量值](Ternary/RanunculusFreeScalar.lean)。

## 不限制符号的全局平衡（[附录 CQZ](paper/ranunculusconstant.tex)）

用[局部正负差额](Ternary/RanunculusConstantConstant.lean)证明[全局精确平衡](Ternary/RanunculusConstantBalance.lean)。

## 铺砌上的出现项预算（[附录 CQY](paper/ranunculusaggregate.tex)）

用[局部正项数](Ternary/RanunculusAggregateAggregate.lean)证明[精确铺砌计数](Ternary/RanunculusAggregateTiling.lean)。

## 只计入外来的正项（[附录 CQX](paper/ranunculustoll.tex)）

用[基点费用](Ternary/RanunculusTollToll.lean)证明[至少两次切换](Ternary/RanunculusTollSwitch.lean)。

## 短面板亏损的范围（[附录 CQW](paper/ranunculuscost.tex)）

用[单位上界下的严格估计](Ternary/RanunculusCostCost.lean)证明[最多一单位的短缺](Ternary/RanunculusCostShort.lean)。

## 短切片费用不足的必要条件（[附录 CQV](paper/ranunculusflow.tex)）

用[两个保留轴](Ternary/RanunculusFlowFlow.lean)证明[短面板的联合障碍](Ternary/RanunculusFlowTrigger.lean)。

## 精确的有符号切片（[附录 CQU](paper/ranunculuscorner.tex)）

用[零轴方程](Ternary/RanunculusCornerCorner.lean)证明[归约到精确直线](Ternary/RanunculusCornerLine.lean)。

## 有符号正方形的联合障碍（[附录 CQT](paper/ranunculusbound.tex)）

用[正方形正系数下界](Ternary/RanunculusBoundBound.lean)证明[联合障碍](Ternary/RanunculusBoundLine.lean)。

## 不依赖符号的删除论证（[附录 CQS](paper/ranunculusforced.tex)）

用[保留重数的删除](Ternary/RanunculusForcedForced.lean)证明[两正项直线上的最小权重](Ternary/RanunculusForcedCover.lean)。

## 支付第四个正项的两种条件（[附录 CQR](paper/ranunculusprice.tex)）

用[至多两个带标记负项的门槛](Ternary/RanunculusPricePrice.lean)证明[单位上界下的五正项结论](Ternary/RanunculusPriceFive.lean)。

## 等号情形的正矩形（[附录 CQQ](paper/ranunculuspair.tex)）

用[两个单元素计数消失](Ternary/RanunculusPairPair.lean)证明[每条线恰有两个正项](Ternary/RanunculusPairMiss.lean)。

## 低费正方形的锐负项费用（[附录 CQP](paper/ranunculusnarrow.tex)）

用[三个正项的代价](Ternary/RanunculusNarrowNarrow.lean)证明[共同的三个负项障碍](Ternary/RanunculusNarrowNegative.lean)。

## 同一正方形同时使用两个方向（[附录 CQO](paper/ranunculussum.tex)）

用[正单元素侧总上界](Ternary/RanunculusSumSum.lean)证明[交叉需求](Ternary/RanunculusSumJoint.lean)。

## 三条平行线的需求（[附录 CQN](paper/ranunculusrows.tex)）

用[每行两个正项的需求](Ternary/RanunculusRowsRows.lean)证明[每行三个互补需求](Ternary/RanunculusRowsTurns.lean)。

## 有符号矩形表示（[附录 CQM](paper/ranunculusdata.tex)）

用[逐行表示](Ternary/RanunculusDataData.lean)证明[转置后的逐列表示](Ternary/RanunculusDataBoth.lean)。

## 同时计算行与列的费用（[附录 CQL](paper/ranunculusconvert.tex)）

用[共同负项预算](Ternary/RanunculusConvertConvert.lean)证明[逐行费用公式](Ternary/RanunculusConvertSum.lean)。

## 两个方向共用一个负项预算（[附录 CQK](paper/ranunculussingle.tex)）

用[带单元素侧的负项](Ternary/RanunculusSingleSingle.lean)证明[两个方向的共同费用](Ternary/RanunculusSingleJoint.lean)。

## 逐行合计互补费用（[附录 CQJ](paper/ranunculusbill.tex)）

用[有符号费用的实际限制](Ternary/RanunculusBillBill.lean)证明[逐行合计的费用](Ternary/RanunculusBillBillSum.lean)。

## 只限制正系数（[附录 CQI](paper/ranunculusloss.tex)）

用[正系数上界](Ternary/RanunculusLossLoss.lean)证明[六次关联的需求](Ternary/RanunculusLossLight.lean)。

## 直线的另一种费用（[附录 CQH](paper/ranunculuscapacity.tex)）

用[互补关联恒等式](Ternary/RanunculusCapacityCapacity.lean)证明[有符号的三单位费用](Ternary/RanunculusCapacityThree.lean)。

## 直线至少需要两个正项（[附录 CQG](paper/ranunculusspread.tex)）

用[三点实际需求](Ternary/RanunculusSpreadSpread.lean)证明[至少两个正项](Ternary/RanunculusSpreadTwo.lean)。

## 正单元素项的关联费用（[附录 CQF](paper/ranunculussmall.tex)）

用[正单元素项计数](Ternary/RanunculusSmallSmall.lean)证明[实际关联恒等式](Ternary/RanunculusSmallExact.lean)。

## 单轴有符号精确表示（[附录 CQE](paper/ranunculusline.tex)）

用[有限和为正](Ternary/RanunculusLineLine.lean)证明[互补直线方程](Ternary/RanunculusLineDual.lean)。

## 每个非零单元素项额外成功一次（[附录 CQD](paper/ranunculussigns.tex)）

用[互补费用](Ternary/RanunculusSignsSigns.lean)证明[对所有出现项的求和](Ternary/RanunculusSignsSum.lean)。

## 任意量级下的符号乘积（[附录 CQC](paper/ranunculusterms.tex)）

用[符号乘法](Ternary/RanunculusTermsTerms.lean)证明[三字母求和法则](Ternary/RanunculusTermsAdd.lean)。

## 单侧的三个互补读数（[附录 CQB](paper/ranunculusturn.tex)）

用[互补读数](Ternary/RanunculusTurnTurn.lean)证明[两种符号的个数](Ternary/RanunculusTurnTable.lean)。

## 保留短面板上的符号（[附录 CQA](paper/ranunculusslot.tex)）

用[单元素侧指示量](Ternary/RanunculusSlotSlot.lean)证明[实际读数的准确费用](Ternary/RanunculusSlotLetters.lean)。

## 薄参考词保证指数级加性盈余（[附录 CPZ](paper/quincestrict.tex)）

用[薄参考词上的完整下界](Ternary/QuinceStrictExcess.lean)证明[线性分母的严格盈余](Ternary/QuinceStrictStrict.lean)。

## 小覆盖必须有正的相关差额（[附录 CPY](paper/quincefinal.tex)）

用[完整必要不等式](Ternary/QuinceFinalObstacle.lean)证明[潜在反例必须留下的整数差额](Ternary/QuinceFinalLimit.lean)。

## 允许正的总相关量（[附录 CPX](paper/quinceinterval.tex)）

用[有向关联比较](Ternary/QuinceIntervalWindow.lean)证明[允许正相关量的宽限](Ternary/QuinceIntervalBounds.lean)。

## 三个匹配以内的精确换算（[附录 CPW](paper/quinceorder.tex)）

用[完整平方恒等式](Ternary/QuinceOrderIdentity.lean)证明[可用盒族上的符号判据](Ternary/QuinceOrderCenter.lean)。

## 只约束相关量之和的判据（[附录 CPV](paper/quincelimit.tex)）

用[总相关量的符号](Ternary/QuinceLimitSign.lean)证明[带定量盈余的判据](Ternary/QuinceLimitConvert.lean)。

## 整张匹配表的格拉姆比较（[附录 CPU](paper/quincegram.tex)）

用[逐盒不等式求和](Ternary/QuinceGramEstimate.lean)证明[三位以内的精确平方比较](Ternary/QuinceGramIdentity.lean)。

## 允许更大的不平衡混合掩码（[附录 CPT](paper/quincequadratic.tex)）

用[额外允许的混合类](Ternary/QuinceQuadraticMixed.lean)证明[统一的单向估计](Ternary/QuinceQuadraticPoint.lean)。

## 宽度至多三的逐盒平方公式（[附录 CPS](paper/quincetriple.tex)）

用[四种可能的宽度](Ternary/QuinceTripleTable.lean)证明[逐盒带符号平方恒等式](Ternary/QuinceTripleRow.lean)。

## 无支撑假设的定量判据（[附录 CPR](paper/quincevalues.tex)）

用[增强后的预留权重下界](Ternary/QuinceValuesReserve.lean)证明[一般加权比较](Ternary/QuinceValuesWhole.lean)。

## 平方余量不能消失（[附录 CPQ](paper/quincemixed.tex)）

用[所有终端票的求和](Ternary/QuinceMixedSum.lean)证明[强制的两倍维数平方余量](Ternary/QuinceMixedLoss.lean)。

## 终端投票迫使平方余量（[附录 CPP](paper/quincegap.tex)）

用[到中心的距离](Ternary/QuinceGapLarge.lean)证明[每个终端投票盒的价格下界](Ternary/QuinceGapPay.lean)。

## 全选查询只能由少对侧盒子投票（[附录 CPO](paper/quincedefect.tex)）

用[所有双元素侧计数](Ternary/QuinceDefectAll.lean)证明[终端投票盒的限制](Ternary/QuinceDefectOne.lean)。

## 薄参考词的精确盈余（[附录 CPN](paper/quinceeven.tex)）

用[两类费用都为零](Ternary/QuinceEvenThin.lean)证明[实际盈余与上端权重的等式](Ternary/QuinceEvenParity.lean)。

## 不限制宽度的费用比较（[附录 CPM](paper/quinceexchange.tex)）

用[带松弛的单向转移](Ternary/QuinceExchangeTransfer.lean)证明[平衡时的定量盈余](Ternary/QuinceExchangeExcess.lean)。

## 小覆盖所迫使的纯掩码差额（[附录 CPL](paper/quincedebt.tex)）

用[纯掩码差额的严格正性](Ternary/QuinceDebtShort.lean)证明[带维数的差额下界](Ternary/QuinceDebtDeficit.lean)。

## 预留权重的一半为正整数（[附录 CPK](paper/quincesupply.tex)）

用[每个参考词上的正性](Ternary/QuinceSupplyPositive.lean)证明[预留权重一半的下界](Ternary/QuinceSupplyNarrow.lean)。

## 带稳定项的盒数比较（[附录 CPJ](paper/quinceslack.tex)）

用[保留的平方余量](Ternary/QuinceSlackBudget.lean)证明[含混合补偿的完整不等式](Ternary/QuinceSlackDemand.lean)。

## 正额外费用的精确支撑（[附录 CPI](paper/quincewide.tex)）

用[宽度至多一的情形](Ternary/QuinceWideThin.lean)证明[正费用的支撑](Ternary/QuinceWideCases.lean)。

## 把上端权重换成真实盒数（[附录 CPH](paper/quincebalance.tex)）

用[双倍收支恒等式](Ternary/QuinceBalanceTwice.lean)证明[精确盈余和奇偶性公式](Ternary/QuinceBalanceIdentity.lean)。

## 按出现次数汇总两个价格（[附录 CPG](paper/quincecounts.tex)）

用[单次出现的价格](Ternary/QuinceCountsItem.lean)证明[两个列表总数](Ternary/QuinceCountsLedger.lean)。

## 纯掩码费用与混合掩码补偿（[附录 CPF](paper/quinceinclude.tex)）

用[纯掩码的额外费用](Ternary/QuinceIncludeRate.lean)证明[每个混合掩码的一单位补偿](Ternary/QuinceIncludeFlag.lean)。

## 每个掩码的联合价格（[附录 CPE](paper/quincepair.tex)）

用[同一盒子的两个权重](Ternary/QuincePairGross.lean)证明[三种联合价格](Ternary/QuincePairKinds.lean)。

## 上端权重的反向公式（[附录 CPD](paper/quincecopies.tex)）

用[上端乘子](Ternary/QuinceCopiesSide.lean)证明[交换两类匹配的反向公式](Ternary/QuinceCopiesProduct.lean)。

## 下端权重公式（[附录 CPC](paper/quincemissing.tex)）

用[下端乘子](Ternary/QuinceMissingSide.lean)证明[普通迹的显式公式](Ternary/QuinceMissingProduct.lean)。

## 两种匹配合计的宽度（[附录 CPB](paper/quinceweight.tex)）

用[匹配双元素侧个数](Ternary/QuinceWeightMatch.lean)证明[两类匹配总数的上界](Ternary/QuinceWeightSize.lean)。

## 普通顶点上的固定总量（[附录 CPA](paper/quincetrace.tex)）

用[双计数换序](Ternary/QuinceTraceExchange.lean)证明[下端二元迹的总数](Ternary/QuinceTraceExact.lean)。

## 逐盒相乘和逐点计数（[附录 COZ](paper/quincecount.tex)）

用[一个盒子的侧数乘积](Ternary/QuinceCountProduct.lean)证明[普通顶点处的精确重数](Ternary/QuinceCountTally.lean)。

## 普通二元迹的递推（[附录 COY](paper/quinceordinary.tex)）

用[一个顶点的关联值](Ternary/QuinceOrdinaryPart.lean)证明[二元迹大小的递推](Ternary/QuinceOrdinaryUnion.lean)。

## 回到普通二元顶点（[附录 COX](paper/quincevertex.tex)）

用[普通顶点映射](Ternary/QuinceVertexPoint.lean)证明[每种侧允许的普通字母数](Ternary/QuinceVertexWeight.lean)。

## 安全参考词下的指数级加性盈余（[附录 COW](paper/pulsatillareserve.tex)）

用[小覆盖必须支付的冲突费用](Ternary/PulsatillaReserveObstruction.lean)证明[无冲突时的定量盈余](Ternary/PulsatillaReserveSurplus.lean)。

## 有界宽度迫使大量上端盒子（[附录 COV](paper/pulsatillaprice.tex)）

用[上端盒数的完整下界](Ternary/PulsatillaPriceRaw.lean)证明[带宽度参数的简化计数](Ternary/PulsatillaPriceCount.lean)。

## 只对上端盒子的宽度设限（[附录 COU](paper/pulsatillalifted.tex)）

用[仅对上端盒子设限](Ternary/PulsatillaLiftedCap.lean)证明[与无权预留数的比较](Ternary/PulsatillaLiftedCompare.lean)。

## 所有参考词上的统一下界（[附录 COT](paper/pulsatillascore.tex)）

用[二次分母的权重下界](Ternary/PulsatillaScoreGlobal.lean)证明[对每个参考词成立的线性分母下界](Ternary/PulsatillaScoreUniform.lean)。

## 带稳定项的预留权重（[附录 COS](paper/pulsatillacredit.tex)）

用[逐盒等式求和](Ternary/PulsatillaCreditAdd.lean)证明[预留权重与集中度的联合下界](Ternary/PulsatillaCreditMoment.lean)。

## 价格取满的必要条件（[附录 COR](paper/pulsatillagap.tex)）

用[余量取零的充要条件](Ternary/PulsatillaGapSplit.lean)证明[只用宽度的余量下界](Ternary/PulsatillaGapWidth.lean)。

## 保留平方与宽度余量（[附录 COQ](paper/pulsatillaoffset.tex)）

用[配出一个完全平方](Ternary/PulsatillaOffsetCoefficient.lean)证明[带余量的价格恒等式](Ternary/PulsatillaOffsetOffset.lean)。

## 到中心双元素侧数的距离（[附录 COP](paper/pulsatillaupper.tex)）

用[无符号平方恒等式](Ternary/PulsatillaUpperGap.lean)证明[距离取零条件](Ternary/PulsatillaUpperClose.lean)。

## 加权有向关联下界（[附录 COO](paper/pulsatillatally.tex)）

用[双倍费用求和](Ternary/PulsatillaTallyTable.lean)证明[线性加权的有向关联不等式](Ternary/PulsatillaTallyWeighted.lean)。

## 所有子集的总需求（[附录 CON](paper/pulsatillaarea.tex)）

用[交换两个有限和](Ternary/PulsatillaAreaSwap.lean)证明[总费用下界](Ternary/PulsatillaAreaFloor.lean)。

## 有向扩张后的精确价格（[附录 COM](paper/pulsatillatilt.tex)）

用[外层面的一阶矩](Ternary/PulsatillaTiltIdentity.lean)证明[偏移二时的双倍费用](Ternary/PulsatillaTiltExact.lean)。

## 增加一个双元素侧的费用（[附录 COL](paper/pulsatillarisk.tex)）

用[例外位置的局部增量](Ternary/PulsatillaRiskOne.lean)证明[双元素侧数量更新](Ternary/PulsatillaRiskPair.lean)。

## 未扩张面的一阶矩（[附录 COK](paper/pulsatillahits.tex)）

用[单侧增量](Ternary/PulsatillaHitsStep.lean)证明[内层面的一阶矩](Ternary/PulsatillaHitsToll.lean)。

## 内层和外层面的两种费用（[附录 COJ](paper/pulsatillaseat.tex)）

用[内层面的费用递归](Ternary/PulsatillaSeatInside.lean)证明[外层面增加的费用项](Ternary/PulsatillaSeatOuter.lean)。

## 计数器加权前的数乘（[附录 COI](paper/pulsatillabalance.tex)）

用[插入首位](Ternary/PulsatillaBalanceGrow.lean)证明[抽取加权和的常数因子](Ternary/PulsatillaBalanceScale.lean)。

## 上端权重的乘积公式（[附录 COH](paper/pulsatillastrict.tex)）

用[上端权重乘积公式](Ternary/PulsatillaStrictHigh.lean)证明[权重为零的充要条件](Ternary/PulsatillaStrictZero.lean)。

## 从真实侧识别上端盒子（[附录 COG](paper/pulsatillabase.tex)）

用[单侧障碍](Ternary/PulsatillaBaseLocal.lean)证明[与掩码上端条件等价](Ternary/PulsatillaBaseBoundary.lean)。

## 面大小和平均位数（[附录 COF](paper/pulsatillamatch.tex)）

用[匹配单元素位置](Ternary/PulsatillaMatchFuel.lean)证明[线性费用的维数恒等式](Ternary/PulsatillaMatchRoom.lean)。

## 线性费用的递归（[附录 COE](paper/pulsatillacut.tex)）

用[加权和的可加性](Ternary/PulsatillaCutSum.lean)证明[上半面增加一单位偏移](Ternary/PulsatillaCutSplit.lean)。

## 按选中轴数线性定价（[附录 COD](paper/pulsatillaquery.tex)）

用[增加一个查询位](Ternary/PulsatillaQueryWeight.lean)证明[全部子集的权重和](Ternary/PulsatillaQueryAverage.lean)。

## 扩张前的偶数重数（[附录 COC](paper/pulsatilladirection.tex)）

用[内层奇偶性之和](Ternary/PulsatillaDirectionRemainder.lean)证明[扩张前重数必为偶数](Ternary/PulsatillaDirectionDirection.lean)。

## 在每个参考词上导出有向布尔双覆盖（[附录 COB](paper/pulsatillachoose.tex)）

用[实际投票者的筛选](Ternary/PulsatillaChooseCast.lean)证明[每个子集至少有两个见证](Ternary/PulsatillaChooseChoose.lean)。

## 布尔面的有向一层扩张（[附录 COA](paper/pulsatillatoken.tex)）

用[内层面](Ternary/PulsatillaTokenClean.lean)证明[只允许增加一位的外层面](Ternary/PulsatillaTokenRadius.lean)。

## 例外位置的个数（[附录 CNZ](paper/pulsatillafuse.tex)）

用[选中双元素侧的个数](Ternary/PulsatillaFuseEdges.lean)证明[例外位置的精确刻画](Ternary/PulsatillaFuseForm.lean)。

## 实际盒子的可用条件（[附录 CNY](paper/pulsatillalift.tex)）

用[单个侧的判据](Ternary/PulsatillaLiftCell.lean)证明[整体可用条件的分解](Ternary/PulsatillaLiftVector.lean)。

## 每个查询至少收到两票（[附录 CNX](paper/pulsatillamark.tex)）

用[两个方向的代价和](Ternary/PulsatillaMarkSum.lean)证明[去掉方向后至少有两票](Ternary/PulsatillaMarkTwo.lean)。

## 每票对应两单位距离（[附录 CNW](paper/pulsatillamap.tex)）

用[两个方向的公共奇偶位](Ternary/PulsatillaMapParity.lean)证明[两项距离和恰为两倍投票数](Ternary/PulsatillaMapMap.lean)。

## 两层计数器不超过一（[附录 CNV](paper/pulsatillaintro.tex)）

用[内层计数器](Ternary/PulsatillaIntroState.lean)证明[外层计数器的单位容量](Ternary/PulsatillaIntroBound.lean)。

## 一次例外因子的代价（[附录 CNU](paper/pulsatillatwin.tex)）

用[两个方向的相同奇偶性](Ternary/PulsatillaTwinEven.lean)证明[两项代价的转移公式](Ternary/PulsatillaTwinPayment.lean)。

## 只有三种单轴转移（[附录 CNT](paper/pulsatillasmall.tex)）

用[两个互斥标志](Ternary/PulsatillaSmallRule.lean)证明[全部三种转移](Ternary/PulsatillaSmallEntries.lean)。

## 每个方向的二单位需求（[附录 CNS](paper/pulsatillagauge.tex)）

用[列表上的次可加性](Ternary/PulsatillaGaugeSum.lean)证明[各个方向单独的二单位需求](Ternary/PulsatillaGaugeDemand.lean)。

## 模四循环距离（[附录 CNR](paper/pulsatillaodd.tex)）

用[循环距离](Ternary/PulsatillaOddFare.lean)证明[奇数、二倍与四倍乘子的作用](Ternary/PulsatillaOddLaws.lean)。

## 两个方向都余二（[附录 CNQ](paper/pulsatillaexact.tex)）

用[常数表的读数](Ternary/PulsatillaExactConstant.lean)证明[精确双覆盖的模四余数](Ternary/PulsatillaExactTally.lean)。

## 乘积读数和重复盒子（[附录 CNP](paper/pulsatillaproduct.tex)）

用[真实侧读数的乘积](Ternary/PulsatillaProductBox.lean)证明[保留重数的盒表总读数](Ternary/PulsatillaProductList.lean)。

## 查询提出公因子（[附录 CNO](paper/pulsatillascalar.tex)）

用[三项求和的数乘律](Ternary/PulsatillaScalarSide.lean)证明[乘积查询的齐次性](Ternary/PulsatillaScalarCube.lean)。

## 物理网格上的加法（[附录 CNN](paper/pulsatillafold.tex)）

用[单条线的可加性](Ternary/PulsatillaFoldLine.lean)证明[全网格读数的可加性](Ternary/PulsatillaFoldGrid.lean)。

## 双元素侧对方向的响应（[附录 CNM](paper/pulsatillatotal.tex)）

用[未选位置的命中值](Ternary/PulsatillaTotalRead.lean)证明[选中双元素侧的两种读数](Ternary/PulsatillaTotalAcross.lean)。

## 任意参考词上的有向查询（[附录 CNL](paper/pulsatillasignal.tex)）

用[两种循环方向](Ternary/PulsatillaSignalLetter.lean)证明[字母权重和同余于一](Ternary/PulsatillaSignalMass.lean)。

## 同步问题的完整最小值公式（[附录 CNK](paper/primulamain.tex)）

用[零节省区间](Ternary/PrimulaMainBeyond.lean)证明[每个深度的精确最小值](Ternary/PrimulaMainExact.lean)。

## 两个锐常数（[附录 CNJ](paper/primulaequality.tex)）

用[无全通过坐标时取等](Ternary/PrimulaEqualitySecond.lean)证明[一般同步情形取等](Ternary/PrimulaEqualityFirst.lean)。

## 构造中排除全通过测试（[附录 CNI](paper/primulafree.tex)）

用[全通过单点账单](Ternary/PrimulaFreeTest.lean)证明[排除全通过坐标](Ternary/PrimulaFreeFree.lean)。

## 空浅层条件（[附录 CNH](paper/primulabottom.tex)）

用[零维计数](Ternary/PrimulaBottomZero.lean)证明[无限制深度的同步最优值](Ternary/PrimulaBottomBottom.lean)。

## 门槛高于维数（[附录 CNG](paper/primulaforced.tex)）

用[不可能有漏点](Ternary/PrimulaForcedLimit.lean)证明[达到全额费用的构造](Ternary/PrimulaForcedAttain.lean)。

## 每个有效正深度上的最优性（[附录 CNF](paper/primulaoptimum.tex)）

用[指定深度的取等构造](Ternary/PrimulaOptimumExist.lean)证明[在所有同步竞争者中的最优性](Ternary/PrimulaOptimumOptimum.lean)。

## 指数门槛取等（[附录 CNE](paper/primulaconstruct.tex)）

用[两类总大小](Ternary/PrimulaConstructSize.lean)证明[指数门槛取等](Ternary/PrimulaConstructEquality.lean)。

## 分别计算两类费用（[附录 CND](paper/primulacost.tex)）

用[首类加维后的节省](Ternary/PrimulaCostFirst.lean)证明[次类恰为中间大小](Ternary/PrimulaCostSecond.lean)。

## 指定首个漏点的显式构造（[附录 CNC](paper/primulaformula.tex)）

用[两个加维类](Ternary/PrimulaFormulaBuild.lean)证明[首个漏点的精确深度](Ternary/PrimulaFormulaReadout.lean)。

## 首个漏点深度不变（[附录 CNB](paper/primulapad.tex)）

用[保持深度的提升](Ternary/PrimulaPadWitness.lean)证明[加维后恰在门槛的漏点](Ternary/PrimulaPadHole.lean)。

## 保留所有浅层覆盖（[附录 CNA](paper/primulataller.tex)）

用[核心的浅层覆盖](Ternary/PrimulaTallerLow.lean)证明[增加自由字母后的覆盖](Ternary/PrimulaTallerPreserve.lean)。

## 自由轴保持同步（[附录 CMZ](paper/primulaguard.tex)）

用[保持两种侧关系](Ternary/PrimulaGuardKeep.lean)证明[保持精确覆盖](Ternary/PrimulaGuardExact.lean)。

## 给盒列增加自由轴（[附录 CMY](paper/primulaadd.tex)）

用[加维后的盒列](Ternary/PrimulaAddPad.lean)证明[倍增费用](Ternary/PrimulaAddCost.lean)。

## 两种边界修正相消（[附录 CMX](paper/primulacore.tex)）

用[去角后的重数](Ternary/PrimulaCoreProfile.lean)证明[同步双覆盖核心](Ternary/PrimulaCoreCover.lean)。

## 删除全特殊单元（[附录 CMW](paper/primulahole.tex)）

用[去角的墙侧递推](Ternary/PrimulaHolePuncture.lean)证明[恰好少一个盒子](Ternary/PrimulaHoleCost.lean)。

## 首类的完整划分（[附录 CMV](paper/primulastock.tex)）

用[墙侧切分构造](Ternary/PrimulaStockFull.lean)证明[划分的大小和逐点重数](Ternary/PrimulaStockComplete.lean)。

## 两类独立选择切分（[附录 CMU](paper/primularemove.tex)）

用[墙侧切分](Ternary/PrimulaRemoveAgree.lean)证明[另一类的普通切分](Ternary/PrimulaRemoveSeparate.lean)。

## 互补切分（[附录 CMT](paper/primulacut.tex)）

用[互补前缀列](Ternary/PrimulaCutSplit.lean)证明[尾部重数保持](Ternary/PrimulaCutCount.lean)。

## 循环列的两种重数（[附录 CMS](paper/primularing.tex)）

用[非角点取值](Ternary/PrimulaRingOutside.lean)证明[顶点例外重数](Ternary/PrimulaRingTop.lean)。

## 闭合边界项的符号（[附录 CMR](paper/primulacircuit.tex)）

用[扭转的边界项](Ternary/PrimulaCircuitOdd.lean)证明[正常闭合的相反修正](Ternary/PrimulaCircuitEven.lean)。

## 无扭转的循环列（[附录 CMQ](paper/primulapaths.tex)）

用[两种起态闭合](Ternary/PrimulaPathsClose.lean)证明[循环列的大小](Ternary/PrimulaPathsNumber.lean)。

## 复用固定终态的唯一性（[附录 CMP](paper/primulasingle.tex)）

用[两种奇偶列的比较](Ternary/PrimulaSingleCount.lean)证明[固定终态时的唯一性](Ternary/PrimulaSingleSplit.lean)。

## 路径计数与重数（[附录 CMO](paper/primulasolid.tex)）

用[固定路径数](Ternary/PrimulaSolidLengths.lean)证明[两分支重数公式](Ternary/PrimulaSolidStep.lean)。

## 指定转向奇偶的路径（[附录 CMN](paper/primulawords.tex)）

用[奇偶路径递推](Ternary/PrimulaWordsPaths.lean)证明[全部路径属于次类](Ternary/PrimulaWordsClan.lean)。

## 唯一指定角点（[附录 CMM](paper/primulacorners.tex)）

用[角点重数](Ternary/PrimulaCornersCorner.lean)证明[顶层和浅层的取值](Ternary/PrimulaCornersDepth.lean)。

## 两套侧字母（[附录 CML](paper/primulalists.tex)）

用[同步规则](Ternary/PrimulaListsSync.lean)证明[构造中的两套侧字母](Ternary/PrimulaListsBits.lean)。

## 同类盒列的封闭规则（[附录 CMK](paper/primulaside.tex)）

用[连接封闭性](Ternary/PrimulaSideClan.lean)证明[加前缀的封闭性](Ternary/PrimulaSideLift.lean)。

## 从盒子读出两种普通应答（[附录 CMJ](paper/primulacolour.tex)）

用[逐侧关系](Ternary/PrimulaColourRow.lean)证明[实际坐标表的同一关系](Ternary/PrimulaColourRead.lean)。

## 最后一层的刚性（[附录 CMI](paper/primroseedge.tex)）

用[完整选位](Ternary/PrimroseEdgeFull.lean)证明[最大延迟时的逐点刚性](Ternary/PrimroseEdgeEdge.lean)。

## 具有完整平衡下方整面的浅层见证（[附录 CMH](paper/primrosephysical.tex)）

用[平衡的下方整面](Ternary/PrimrosePhysicalFace.lean)证明[深度受控的实际见证](Ternary/PrimrosePhysicalDepth.lean)。

## 最浅漏点之下的平衡（[附录 CMG](paper/primrosepositive.tex)）

用[单位重数解释](Ternary/PrimrosePositiveOnes.lean)证明[见证的严格平衡](Ternary/PrimrosePositiveStrict.lean)。

## 只用浅层覆盖给出的指数界（[附录 CMF](paper/primrosehole.tex)）

用[浅层覆盖等价条件](Ternary/PrimroseHoleCriterion.lean)证明[几何指数估计](Ternary/PrimroseHolePrice.lean)。

## 见证深度保持不变（[附录 CME](paper/primrosedepth.tex)）

用[漏点的深度](Ternary/PrimroseDepthObstruction.lean)证明[给定加倍选位的实现](Ternary/PrimroseDepthWitness.lean)。

## 加倍等价于首类漏点（[附录 CMD](paper/primroseequate.tex)）

用[识别第二类重数](Ternary/PrimroseEquateIdentify.lean)证明[漏点判据](Ternary/PrimroseEquateZero.lean)。

## 逐点互补恒等式（[附录 CMC](paper/primrosepoint.tex)）

用[同一个词的两列读出](Ternary/PrimrosePointLink.lean)证明[逐点账单恒等式](Ternary/PrimrosePointFormula.lean)。

## 逐个加入实际字母（[附录 CMB](paper/primroseskip.tex)）

用[普通字母分支](Ternary/PrimroseSkipOrdinary.lean)证明[单个字母递推](Ternary/PrimroseSkipHead.lean)。

## 首类中两个普通字母等价（[附录 CMA](paper/primrosetrace.tex)）

用[空列恒等式](Ternary/PrimroseTraceEmpty.lean)证明[另一普通字母的筛选](Ternary/PrimroseTraceOther.lean)。

## 每种选位都有点实现（[附录 CLZ](paper/primroseselect.tex)）

用[读出子列关系](Ternary/PrimroseSelectSublist.lean)证明[每种选位的实现](Ternary/PrimroseSelectOnto.lean)。

## 点深度与所选子列（[附录 CLY](paper/primroseindex.tex)）

用[特殊字母数](Ternary/PrimroseIndexHeight.lean)证明[所选测试的长度](Ternary/PrimroseIndexIndex.lean)。

## 实际点的入射测试（[附录 CLX](paper/primroseread.tex)）

用[各轴门测试](Ternary/PrimroseReadGates.lean)证明[通过标签的实际重数](Ternary/PrimroseReadTally.lean)。

## 仅全选允许加倍（[附录 CLW](paper/primroselevel.tex)）

用[最多节省一个盒子](Ternary/PrimroseLevelLast.lean)证明[取等时的全部真子列分布](Ternary/PrimroseLevelShape.lean)。

## 两个强制坐标门槛（[附录 CLV](paper/primroseactual.tex)）

用[七比四门槛以下的全通过](Ternary/PrimroseActualSingle.lean)证明[十五比八门槛以下的公平重合测试](Ternary/PrimroseActualPair.lean)。

## 实际盒列的逆向门槛（[附录 CLU](paper/primrosegap.tex)）

用[实际坐标子列](Ternary/PrimroseGapInverse.lean)证明[严格的逆向门槛](Ternary/PrimroseGapShort.lean)。

## 同步盒的指数补偿（[附录 CLT](paper/primrosecover.tex)）

用[实际盒的指数界](Ternary/PrimroseCoverGeneral.lean)证明[无全通过坐标时的四分之七下界](Ternary/PrimroseCoverNoSingle.lean)。

## 节省量强制短奇偶关系（[附录 CLS](paper/primroseblock.tex)）

用[必有加倍](Ternary/PrimroseBlockCenter.lean)证明[受长度控制的奇偶见证](Ternary/PrimroseBlockWitness.lean)。

## 合并三种切片大小（[附录 CLR](paper/primrosetotal.tex)）

用[两种非中间计数](Ternary/PrimroseTotalOutside.lean)证明[统一切片界](Ternary/PrimroseTotalTotal.lean)。

## 首类可少的比例（[附录 CLQ](paper/primrosepartial.tex)）

用[首类延迟费用](Ternary/PrimrosePartialMiddle.lean)证明[无加倍时的全额费用](Ternary/PrimrosePartialPlain.lean)。

## 消去切片面积（[附录 CLP](paper/primrosecancel.tex)）

用[带费用的面积消元](Ternary/PrimroseCancelTax.lean)证明[零超额消元](Ternary/PrimroseCancelQuiet.lean)。

## 同步切片的中间情形（[附录 CLO](paper/primroseguard.tex)）

用[中层切片的整除与截顶](Ternary/PrimroseGuardSafe.lean)证明[特殊测试总量界](Ternary/PrimroseGuardTransfer.lean)。

## 单奇偶关系取等（[附录 CLN](paper/primrosetight.tex)）

用[单奇偶关系求值](Ternary/PrimroseTightInteger.lean)证明[无权超额](Ternary/PrimroseTightTotal.lean)。

## 没有加倍时无超额（[附录 CLM](paper/primroseceiling.tex)）

用[无加倍整系数上界](Ternary/PrimroseCeilingInteger.lean)证明[等权上界](Ternary/PrimroseCeilingTotal.lean)。

## 整数形式的幂界（[附录 CLL](paper/primrosebound.tex)）

用[整系数不等式](Ternary/PrimroseBoundInteger.lean)证明[总账单的指数界](Ternary/PrimroseBoundTotal.lean)。

## 消去有理分母（[附录 CLK](paper/primroseweight.tex)）

用[分离幂次](Ternary/PrimroseWeightFactor.lean)证明[两侧的同时换算](Ternary/PrimroseWeightBoth.lean)。

## 乘积与整数计数（[附录 CLJ](paper/primrosecube.tex)）

用[跳过系数](Ternary/PrimroseCubeStep.lean)证明[有符号乘积的精确缩放](Ternary/PrimroseCubeConvert.lean)。

## 选位多项式（[附录 CLI](paper/primrosehalf.tex)）

用[选位递推](Ternary/PrimroseHalfSum.lean)证明[等权立方体总量](Ternary/PrimroseHalfHalf.lean)。

## 两个整数权重（[附录 CLH](paper/primrosepowers.tex)）

用[权重归一化](Ternary/PrimrosePowersRatio.lean)证明[各阶分母恒等式](Ternary/PrimrosePowersRaised.lean)。

## 任意有理权的指数界（[附录 CLG](paper/proteamain.tex)）

用[指数上界](Ternary/ProteaMainPower.lean)证明[单枢轴恒等式](Ternary/ProteaMainSharp.lean)。

## 无倍增的乘积上限（[附录 CLF](paper/proteaall.tex)）

用[一般上限不等式](Ternary/ProteaAllCap.lean)证明[无倍增情形](Ternary/ProteaAllZero.lean)。

## 非负权递推（[附录 CLE](paper/proteafinal.tex)）

用[双分支递推](Ternary/ProteaFinalBranch.lean)证明[保留共同上限](Ternary/ProteaFinalBudget.lean)。

## 所有出现倍增的样本（[附录 CLD](paper/proteatriple.tex)）

用[所有分类的估计](Ternary/ProteaTripleBoth.lean)证明[给定延迟](Ternary/ProteaTripleReturn.lean)。

## 两种交叉例外（[附录 CLC](paper/proteacouple.tex)）

用[三记录界](Ternary/ProteaCoupleThreeArms.lean)证明[恢复原序的两类例外](Ternary/ProteaCouplePermutation.lean)。

## 同模型的三项费用（[附录 CLB](paper/proteabound.tex)）

用[同一模型的三条约束](Ternary/ProteaBoundThree.lean)证明[带符号的完整支付](Ternary/ProteaBoundPayment.lean)。

## 双臂例外（[附录 CLA](paper/proteasimple.tex)）

用[首对数据](Ternary/ProteaSimpleCollect.lean)证明[完整双臂界](Ternary/ProteaSimpleSingleEdge.lean)。

## 同时支付三对（[附录 CKZ](paper/proteaband.tex)）

用[单边支付](Ternary/ProteaBandPair.lean)证明[三边同时支付](Ternary/ProteaBandCycle.lean)。

## 带空臂后缀的上界（[附录 CKY](paper/proteablank.tex)）

用[价格非负](Ternary/ProteaBlankTop.lean)证明[公因子收缩](Ternary/ProteaBlankFactor.lean)。

## 三记录展开（[附录 CKX](paper/proteathree.tex)）

用[双记录平移](Ternary/ProteaThreeShift.lean)证明[三角形展开](Ternary/ProteaThreeExpansion.lean)。

## 双记录展开（[附录 CKW](paper/proteapair.tex)）

用[单记录前缀](Ternary/ProteaPairSingle.lean)证明[双记录公式](Ternary/ProteaPairExpansion.lean)。

## 三次翻转抵消（[附录 CKV](paper/proteatriangle.tex)）

用[实际异或臂](Ternary/ProteaTriangleXor.lean)证明[末项对称价格](Ternary/ProteaTriangleTriple.lean)。

## 末端乘子（[附录 CKU](paper/proteapaired.tex)）

用[末尾空臂因子](Ternary/ProteaPairedBase.lean)证明[再添一条记录](Ternary/ProteaPairedOpen.lean)。

## 交叉支付不等式（[附录 CKT](paper/proteacompare.tex)）

用[数值不等式](Ternary/ProteaCompareNumbers.lean)证明[真实交叉对费用](Ternary/ProteaCompareActual.lean)。

## 不取根的平方估计（[附录 CKS](paper/proteasquare.tex)）

用[两个上界](Ternary/ProteaSquareLimit.lean)证明[乘积比较](Ternary/ProteaSquareJoint.lean)。

## 第一个成对上限（[附录 CKR](paper/proteamean.tex)）

用[均值比较](Ternary/ProteaMeanCompare.lean)证明[成对上限](Ternary/ProteaMeanCeiling.lean)。

## 共同的价格基准（[附录 CKQ](paper/proteacross.tex)）

用[对称价格范围](Ternary/ProteaCrossPrice.lean)证明[共同乘积下界](Ternary/ProteaCrossSquare.lean)。

## 所有扇形的上界（[附录 CKP](paper/proteastar.tex)）

用[两类扇形](Ternary/ProteaStarBound.lean)证明[实际乘积界](Ternary/ProteaStarVolume.lean)。

## 消去记录顺序（[附录 CKO](paper/proteaoriented.tex)）

用[共同总和](Ternary/ProteaOrientedMove.lean)证明[转回原序](Ternary/ProteaOrientedTransfer.lean)。

## 中心情形上界（[附录 CKN](paper/proteashift.tex)）

用[中心第一项](Ternary/ProteaShiftFirst.lean)证明[完整中心估计](Ternary/ProteaShiftSecond.lean)。

## 互斥情形上界（[附录 CKM](paper/protealate.tex)）

用[互斥乘积界](Ternary/ProteaLateBound.lean)证明[实际模型的支付条件](Ternary/ProteaLateActual.lean)。

## 中心变换后的单亏损（[附录 CKL](paper/proteaone.tex)）

用[定向费用](Ternary/ProteaOneOriented.lean)证明[未用的幂](Ternary/ProteaOneUnused.lean)。

## 带符号乘积的上界（[附录 CKK](paper/protealimit.tex)）

用[后缀符号](Ternary/ProteaLimitSignControl.lean)证明[单亏损乘积界](Ternary/ProteaLimitBound.lean)。

## 允许一个未付因子（[附录 CKJ](paper/protearise.tex)）

用[未付情形](Ternary/ProteaRiseOther.lean)证明[二择一条件](Ternary/ProteaRiseBoth.lean)。

## 已付因子（[附录 CKI](paper/proteacenter.tex)）

用[全支付的非负性](Ternary/ProteaCenterPositive.lean)证明[已付因子上界](Ternary/ProteaCenterFirst.lean)。

## 定向扇形恒等式（[附录 CKH](paper/proteasplit.tex)）

用[中心乘积公式](Ternary/ProteaSplitProduct.lean)证明[共同长度预算](Ternary/ProteaSplitActive.lean)。

## 中心取补的指数（[附录 CKG](paper/proteafree.tex)）

用[整数指数拆分](Ternary/ProteaFreeIndices.lean)证明[两项重排](Ternary/ProteaFreeIdentity.lean)。

## 移去中心臂（[附录 CKF](paper/proteaformula.tex)）

用[首项平移](Ternary/ProteaFormulaParents.lean)证明[包含余臂的中心](Ternary/ProteaFormulaCenter.lean)。

## 互斥族放回枢轴（[附录 CKE](paper/proteacover.tex)）

用[互斥公式](Ternary/ProteaCoverUnshifted.lean)证明[平移公式](Ternary/ProteaCoverShifted.lean)。

## 包含所有臂的标记公式（[附录 CKD](paper/proteadifference.tex)）

用[带符号乘积](Ternary/ProteaDifferenceSigned.lean)证明[全标记特例](Ternary/ProteaDifferenceTotal.lean)。

## 无需除以参数（[附录 CKC](paper/proteainside.tex)）

用[总长上界](Ternary/ProteaInsideSize.lean)证明[不除以参数的分解](Ternary/ProteaInsidePowers.lean)。

## 从包含所有臂的标记开始（[附录 CKB](paper/proteasum.tex)）

用[删除后仍包含](Ternary/ProteaSumCover.lean)证明[剩余长度](Ternary/ProteaSumLength.lean)。

## 互斥族的外部标记（[附录 CKA](paper/proteaaway.tex)）

用[臂外标记](Ternary/ProteaAwayOutside.lean)证明[空标记公式](Ternary/ProteaAwayUnmarked.lean)。

## 从臂外开始（[附录 CJZ](paper/proteaalone.tex)）

用[保持避开](Ternary/ProteaAloneClear.lean)证明[外部因式分解](Ternary/ProteaAloneFactor.lean)。

## 互斥后缀（[附录 CJY](paper/proteaexpand.tex)）

用[基子列](Ternary/ProteaExpandFree.lean)证明[尾部互斥](Ternary/ProteaExpandTail.lean)。

## 两个衰减因子（[附录 CJX](paper/proteaproduct.tex)）

用[第一乘积收缩](Ternary/ProteaProductEarly.lean)证明[空臂收缩](Ternary/ProteaProductBlank.lean)。

## 互斥臂的两个乘积（[附录 CJW](paper/proteacharges.tex)）

用[两项有限乘积](Ternary/ProteaChargesLists.lean)证明[首因子分离](Ternary/ProteaChargesSingle.lean)。

## 单位区间运算（[附录 CJV](paper/proteapowers.tex)）

用[单位区间乘积](Ternary/ProteaPowersUnit.lean)证明[幂次单调](Ternary/ProteaPowersDecrease.lean)。

## 消去所有空臂（[附录 CJU](paper/poppyblank.tex)）

用[共同空臂因子](Ternary/PoppyBlankAll.lean)证明[纯外部情形](Ternary/PoppyBlankPure.lean)。

## 对称价格和空臂（[附录 CJT](paper/poppytwist.tex)）

用[空列定价](Ternary/PoppyTwistPrice.lean)证明[空臂因子](Ternary/PoppyTwistWidth.lean)。

## 平移后的费用（[附录 CJS](paper/poppyshift.tex)）

用[平移表达式](Ternary/PoppyShiftShift.lean)证明[放回枢轴后的单一递推](Ternary/PoppyShiftRecurrence.lean)。

## 取补和翻转可交换（[附录 CJR](paper/poppysplit.tex)）

用[归属变化](Ternary/PoppySplitToggle.lean)证明[与取补交换](Ternary/PoppySplitOpposite.lean)。

## 基内取补（[附录 CJQ](paper/poppyvalue.tex)）

用[相对取补](Ternary/PoppyValueInside.lean)证明[大小恒等式](Ternary/PoppyValueOutside.lean)。

## 完整加权乘积（[附录 CJP](paper/poppypivot.tex)）

用[精确乘积恒等式](Ternary/PoppyPivotCombine.lean)证明[原始测试顺序](Ternary/PoppyPivotRealized.lean)。

## 放回枢轴（[附录 CJO](paper/poppypoint.tex)）

用[逐行枢轴因子](Ternary/PoppyPointFactor.lean)证明[复原枢轴的总和](Ternary/PoppyPointLinear.lean)。

## 枢轴所需的两个标记（[附录 CJN](paper/poppysolve.tex)）

用[无标记和](Ternary/PoppySolveUnmarked.lean)证明[内位全标记和](Ternary/PoppySolveInner.lean)。

## 精确消去外部（[附录 CJM](paper/poppyaverage.tex)）

用[实际记录归纳](Ternary/PoppyAverageInduction.lean)证明[无外部标记特例](Ternary/PoppyAverageEmpty.lean)。

## 两个子项共享归纳假设（[附录 CJL](paper/poppystep.tex)）

用[两个可用子项](Ternary/PoppyStepTails.lean)证明[恢复质量](Ternary/PoppyStepRestore.lean)。

## 只在内部递推（[附录 CJK](paper/poppynext.tex)）

用[内部递推](Ternary/PoppyNextValue.lean)证明[提取共同外部权](Ternary/PoppyNextCost.lean)。

## 耦合递推（[附录 CJJ](paper/poppybill.tex)）

用[单行变化](Ternary/PoppyBillChange.lean)证明[耦合递推](Ternary/PoppyBillSum.lean)。

## 耦合两个标记表（[附录 CJI](paper/poppymix.tex)）

用[无枢轴求和](Ternary/PoppyMixTable.lean)证明[再插入因子](Ternary/PoppyMixEnter.lean)。

## 插入记录的符号（[附录 CJH](paper/poppycharacter.tex)）

用[负特征](Ternary/PoppyCharacterNegative.lean)证明[双掩码翻转](Ternary/PoppyCharacterMasks.lean)。

## 外腿的指数（[附录 CJG](paper/poppyindex.tex)）

用[精确增量](Ternary/PoppyIndexLength.lean)证明[宽度指数](Ternary/PoppyIndexCharge.lean)。

## 外部标记不变量（[附录 CJF](paper/poppydrop.tex)）

用[模型遗传性](Ternary/PoppyDropTail.lean)证明[翻转后仍避开余腿](Ternary/PoppyDropLegs.lean)。

## 两个自由块（[附录 CJE](paper/poppyfair.tex)）

用[无标记乘积](Ternary/PoppyFairZero.lean)证明[双块矩](Ternary/PoppyFairParts.lean)。

## 自由基的精确矩（[附录 CJD](paper/poppyrule.tex)）

用[空乘积](Ternary/PoppyRuleBase.lean)证明[自由基通式](Ternary/PoppyRuleInduct.lean)。

## 两种归纳步（[附录 CJC](paper/poppyturn.tex)）

用[跳过自由位](Ternary/PoppyTurnSkip.lean)证明[标记该自由位](Ternary/PoppyTurnMark.lean)。

## 等质量合并（[附录 CJB](paper/poppyhalf.tex)）

用[等质量相加](Ternary/PoppyHalfPlus.lean)证明[等质量相减](Ternary/PoppyHalfMinus.lean)。

## 带标记与不带标记（[附录 CJA](paper/poppyfork.tex)）

用[带符号首步](Ternary/PoppyForkRaw.lean)证明[无标记首步](Ternary/PoppyForkOpen.lean)。

## 相同的两半（[附录 CIZ](paper/poppypart.tex)）

用[等分计数](Ternary/PoppyPartEqual.lean)证明[有理质量恒等式](Ternary/PoppyPartAdd.lean)。

## 有理和分部（[附录 CIY](paper/poppysample.tex)）

用[应答划分](Ternary/PoppySampleSplit.lean)证明[分部提取乘子](Ternary/PoppySamplePull.lean)。

## 逐行乘积（[附录 CIX](paper/poppyproduct.tex)）

用[拼接乘法](Ternary/PoppyProductProduct.lean)证明[顺序不变性](Ternary/PoppyProductOrder.lean)。

## 失败奇偶的符号（[附录 CIW](paper/poppysign.tex)）

用[单位符号](Ternary/PoppySignBit.lean)证明[两种特征乘法](Ternary/PoppySignLink.lean)。

## 带共同费用的结构分类（[附录 CIV](paper/petuniageneral.tex)）

用[交叉宽度界](Ternary/PetuniaGeneralCross.lean)证明[带共同定价的分类](Ternary/PetuniaGeneralFull.lean)。

## 扇形至多一处亏损（[附录 CIU](paper/petuniastar.tex)）

用[互斥族上界](Ternary/PetuniaStarLinear.lean)证明[定向扇形上界](Ternary/PetuniaStarOriented.lean)。

## 中心反向后的费用（[附录 CIT](paper/petuniacut.tex)）

用[嵌套费用](Ternary/PetuniaCutCost.lean)证明[中心取补后的检验](Ternary/PetuniaCutCenter.lean)。

## 互斥臂的费用（[附录 CIS](paper/petuniafree.tex)）

用[互斥合计费用](Ternary/PetuniaFreeDisjoint.lean)证明[一对中至多一个未付](Ternary/PetuniaFreeHeavy.lean)。

## 同一模型的每一对（[附录 CIR](paper/petuniamain.tex)）

用[两条关系的定价](Ternary/PetuniaMainTwo.lean)证明[所有位置对的兼容性](Ternary/PetuniaMainJoint.lean)。

## 嵌套的距离（[附录 CIQ](paper/petuniamirror.tex)）

用[逐点包含](Ternary/PetuniaMirrorBits.lean)证明[嵌套距离恒等式](Ternary/PetuniaMirrorNested.lean)。

## 外部长度（[附录 CIP](paper/petuniasides.tex)）

用[互补计数](Ternary/PetuniaSidesCounting.lean)证明[外腿大小精确相加](Ternary/PetuniaSidesDisjoint.lean)。

## 取补关系的见证（[附录 CIO](paper/petuniashared.tex)）

用[第二个正答见证](Ternary/PetuniaSharedWitness.lean)证明[同时成立的关系费用界](Ternary/PetuniaSharedRelations.lean)。

## 两翼各翻一次的响应（[附录 CIN](paper/petuniaflips.tex)）

用[保留同值位](Ternary/PetuniaFlipsTwo.lean)证明[两列同时通过](Ternary/PetuniaFlipsRead.lean)。

## 交集中的见证（[附录 CIM](paper/petuniaedge.tex)）

用[省去共同位](Ternary/PetuniaEdgeMembership.lean)证明[直接见证](Ternary/PetuniaEdgeWitness.lean)。

## 同一个长度门槛（[附录 CIL](paper/petuniabound.tex)）

用[两组选位](Ternary/PetuniaBoundSelections.lean)证明[共同下限](Ternary/PetuniaBoundSupport.lean)。

## 每对的两条奇偶关系（[附录 CIK](paper/petuniacycle.tex)）

用[直接奇偶等式](Ternary/PetuniaCycleDirect.lean)证明[枢轴取补后的等式](Ternary/PetuniaCycleReverse.lean)。

## 两列合并（[附录 CIJ](paper/petuniasign.tex)）

用[对称差奇偶](Ternary/PetuniaSignDifference.lean)证明[输出比较](Ternary/PetuniaSignDecode.lean)。

## 掩码异或与取补（[附录 CII](paper/petuniaangle.tex)）

用[掩码相加](Ternary/PetuniaAngleBinary.lean)证明[补集规则](Ternary/PetuniaAngleEqual.lean)。

## 奇偶关系需要真实见证（[附录 CIH](paper/petuniarecord.tex)）

用[短正支撑的公平性](Ternary/PetuniaRecordShort.lean)证明[有支撑关系的长度界](Ternary/PetuniaRecordLower.lean)。

## 任取一对位置（[附录 CIG](paper/petuniaglobal.tex)）

用[剩余记录置换](Ternary/PetuniaGlobalReorder.lean)证明[逐对结论](Ternary/PetuniaGlobalPairs.lean)。

## 内臂结构分类（[附录 CIF](paper/petuniaalternatives.tex)）

用[组合分类](Ternary/PetuniaAlternativesForms.lean)证明[最短倍增的实际模型](Ternary/PetuniaAlternativesActual.lean)。

## 三个例外列（[附录 CIE](paper/petuniatriple.tex)）

用[三对分别交叉](Ternary/PetuniaTripleArcs.lean)证明[两种例外](Ternary/PetuniaTripleShape.lean)。

## 唯一可行的第三臂（[附录 CID](paper/petunialock.tex)）

用[对称差](Ternary/PetuniaLockPattern.lean)证明[第三臂后全空](Ternary/PetuniaLockRemaining.lean)。

## 跨翼传播（[附录 CIC](paper/petuniaswitch.tex)）

用[两翼间一致](Ternary/PetuniaSwitchAcross.lean)证明[覆盖两翼](Ternary/PetuniaSwitchBoth.lean)。

## 选择中心或交叉（[附录 CIB](paper/petuniacenter.tex)）

用[双向包含检验](Ternary/PetuniaCenterChoice.lean)证明[扇形或交叉](Ternary/PetuniaCenterStar.lean)。

## 包含所有其他臂的中心（[附录 CIA](paper/petuniaapart.tex)）

用[嵌套对](Ternary/PetuniaApartNest.lean)证明[中心臂结构](Ternary/PetuniaApartPieces.lean)。

## 其余位置两两不交（[附录 CHZ](paper/petuniaresidue.tex)）

用[每行至多一](Ternary/PetuniaResidueSingle.lean)证明[余臂互斥](Ternary/PetuniaResidueFree.lean)。

## 余臂的容量（[附录 CHY](paper/petuniapairing.tex)）

用[单侧支撑](Ternary/PetuniaPairingEither.lean)证明[剩余容量](Ternary/PetuniaPairingPressure.lean)。

## 两次不同之后必相同（[附录 CHX](paper/petuniabase.tex)）

用[其余列相同](Ternary/PetuniaBaseBridge.lean)证明[并集外全零](Ternary/PetuniaBaseExternal.lean)。

## 首对的共同区域（[附录 CHW](paper/petuniacontext.tex)）

用[薄表的列重排](Ternary/PetuniaContextPermute.lean)证明[交集预算用尽](Ternary/PetuniaContextJoint.lean)。

## 提取首个相交对（[附录 CHV](paper/petuniapair.tex)）

用[相交判据](Ternary/PetuniaPairRelations.lean)证明[按位置提取首对](Ternary/PetuniaPairExtract.lean)。

## 允许全零关联行（[附录 CHU](paper/petuniathin.tex)）

用[扩展半径](Ternary/PetuniaThinRadius.lean)证明[扩展直径](Ternary/PetuniaThinDiameter.lean)。

## 最短倍增处的联合结构（[附录 CHT](paper/peonyoverall.tex)）

用[二次分离预算](Ternary/PeonyOverallPrice.lean)证明[完整联合符号模型](Ternary/PeonyOverallModel.lean)。

## 一个割的贡献（[附录 CHS](paper/peonydouble.tex)）

用[两档求和](Ternary/PeonyDoubleValues.lean)证明[有序割大小](Ternary/PeonyDoubleCut.lean)。

## 去掉对角项（[附录 CHR](paper/peonythree.tex)）

用[去对角行界](Ternary/PeonyThreeNear.lean)证明[有限求和换序](Ternary/PeonyThreeSwaps.lean)。

## 线性掩码预算（[附录 CHQ](paper/peonytwo.tex)）

用[精确掩码筛选](Ternary/PeonyTwoSize.lean)证明[两项长度总界](Ternary/PeonyTwoLoad.lean)。

## 矩形表的双计数（[附录 CHP](paper/peonyrate.tex)）

用[列表可加性](Ternary/PeonyRateSum.lean)证明[关联求和交换](Ternary/PeonyRateExchange.lean)。

## 按实际位置互斥（[附录 CHO](paper/peonybills.tex)）

用[任意测试的次数界](Ternary/PeonyBillsAll.lean)证明[外腿两两不交](Ternary/PeonyBillsPair.lean)。

## 直径至多二的关联矩阵（[附录 CHN](paper/peonysale.tex)）

用[分离子列](Ternary/PeonySaleSeparate.lean)证明[至多二的直径](Ternary/PeonySaleDistance.lean)。

## 双内翻不改枢轴（[附录 CHM](paper/peonylock.tex)）

用[异或响应](Ternary/PeonyLockDouble.lean)证明[保持正答的枢轴](Ternary/PeonyLockSame.lean)。

## 内外两种度数界（[附录 CHL](paper/peonycode.tex)）

用[外部度数界](Ternary/PeonyCodeOne.lean)证明[内部度数界](Ternary/PeonyCodeTwo.lean)。

## 用一次翻转读取内臂（[附录 CHK](paper/peonyheld.tex)）

用[枢轴响应](Ternary/PeonyHeldPivot.lean)证明[内部关联子列](Ternary/PeonyHeldArm.lean)。

## 用一次翻转读取外腿（[附录 CHJ](paper/peonyright.tex)）

用[完整掩码响应](Ternary/PeonyRightMask.lean)证明[外部关联子列](Ternary/PeonyRightLeg.lean)。

## 两段掩码没有歧义（[附录 CHI](paper/peonygatepost.tex)）

用[互斥基段](Ternary/PeonyGatepostParts.lean)证明[拼接的归属位](Ternary/PeonyGatepostJoin.lean)。

## 指定翻转的代价（[附录 CHH](paper/peonyturn.tex)）

用[一次失败界](Ternary/PeonyTurnAvoid.lean)证明[两个名称的上界](Ternary/PeonyTurnTwo.lean)。

## 掩码中的单双翻（[附录 CHG](paper/peonyflip.tex)）

用[单次奇偶翻转](Ternary/PeonyFlipEven.lean)证明[允许相同位置的双翻](Ternary/PeonyFlipToggle.lean)。

## 为自由位命名（[附录 CHF](paper/peonywings.tex)）

用[自由基不重复](Ternary/PeonyWingsIndependent.lean)证明[归属与单翻测试](Ternary/PeonyWingsFlip.lean)。

## 剩余符号全负（[附录 CHE](paper/peonycap.tex)）

用[零失败赋值](Ternary/PeonyCapTruth.lean)证明[共同负号](Ternary/PeonyCapNegative.lean)。

## 逐行预算（[附录 CHD](paper/peonytop.tex)）

用[正答数上限](Ternary/PeonyTopCeiling.lean)证明[剩余预算](Ternary/PeonyTopBalance.lean)。

## 容量计算（[附录 CHC](paper/peonyrecovery.tex)）

用[共同纤维质量](Ternary/PeonyRecoveryMeasure.lean)证明[容量不等式](Ternary/PeonyRecoveryPay.lean)。

## 保留所有正答（[附录 CHB](paper/peonydata.tex)）

用[通过位置子列](Ternary/PeonyDataAnswers.lean)证明[交集中包含完整基纤维](Ternary/PeonyDataContains.lean)。

## 由蕴含数行（[附录 CHA](paper/peonydecode.tex)）

用[单次合取](Ternary/PeonyDecodeKeep.lean)证明[筛选长度单调性](Ternary/PeonyDecodeLength.lean)。

## 全行由基决定（[附录 CGZ](paper/peonysplit.tex)）

用[子列奇偶一致](Ternary/PeonySplitParity.lean)证明[所有输出一致](Ternary/PeonySplitSame.lean)。

## 联合符号模型（[附录 CGY](paper/peonymaximal.tex)）

用[逐位记录](Ternary/PeonyMaximalLift.lean)证明[同一样本的联合符号模型](Ternary/PeonyMaximalReady.lean)。

## 每个剩余位置的两段掩码（[附录 CGX](paper/peonyextend.tex)）

用[符号解码](Ternary/PeonyExtendList.lean)证明[拆分失败奇偶](Ternary/PeonyExtendCode.lean)。

## 极大基与整除性（[附录 CGW](paper/peonyfeed.tex)）

用[完成自由块](Ternary/PeonyFeedComplete.lean)证明[每个单步扩张的整除性](Ternary/PeonyFeedAdd.lean)。

## 停止扩基（[附录 CGV](paper/peonyrest.tex)）

用[合法的一步](Ternary/PeonyRestHalt.lean)证明[达到不可再扩的自由基](Ternary/PeonyRestExtend.lean)。

## 加入外部测试（[附录 CGU](paper/peonychoose.tex)）

用[抽取单个位置](Ternary/PeonyChoosePick.lean)证明[扩大自由块](Ternary/PeonyChooseTake.lean)。

## 可移动的基边界（[附录 CGT](paper/peonyorigin.tex)）

用[倍增前移](Ternary/PeonyOriginStart.lean)证明[含固定枢轴的公平基](Ternary/PeonyOriginBegin.lean)。

## 在最短倍增处取枢轴（[附录 CGS](paper/peonyroot.tex)）

用[倍增长度下降](Ternary/PeonyRootShortest.lean)证明[枢轴等式](Ternary/PeonyRootPivot.lean)。

## 正端点排除提前归零（[附录 CGR](paper/peonygate.tex)）

用[共同存活行](Ternary/PeonyGateWitness.lean)证明[终点以下全公平](Ternary/PeonyGateSmaller.lean)。

## 仅三档费用（[附录 CGQ](paper/peonysafe.tex)）

用[置换不变性](Ternary/PeonySafePermute.lean)证明[三档费用](Ternary/PeonySafeClasses.lean)。

## 截顶与延迟（[附录 CGP](paper/peonyread.tex)）

用[公平与整除的重排](Ternary/PeonyReadFairness.lean)证明[截顶条件的遗传性](Ternary/PeonyReadStructure.lean)。

## 原序交集（[附录 CGO](paper/peonytransport.tex)）

用[筛选交换](Ternary/PeonyTransportIntersection.lean)证明[长度与费用同时保留](Ternary/PeonyTransportPrice.lean)。

## 置换下的选位（[附录 CGN](paper/peonyorder.tex)）

用[相邻位置交换](Ternary/PeonyOrderSwap.lean)证明[任意选位的传递](Ternary/PeonyOrderPerm.lean)。

## 两个任意外轴上的严格下界（[附录 CGM](paper/orchidactual.tex)）

用[实际盒子的任意重排](Ternary/OrchidActualGeneral.lean)证明[前两轴自由的形式](Ternary/OrchidActualTail.lean)。

## 任意两轴不受同步限制（[附录 CGL](paper/orchidbound.tex)）

用[共同样本的界](Ternary/OrchidBoundFinal.lean)证明[自由轴的任意选取](Ternary/OrchidBoundReorder.lean)。

## 合并全部样本大小（[附录 CGK](paper/orchidcase.tex)）

用[仅剩的三盒情形](Ternary/OrchidCaseThree.lean)证明[消去样本大小](Ternary/OrchidCaseBoard.lean)。

## 保留超过三个单位的余量（[附录 CGJ](paper/orchidratio.tex)）

用[样本量下界](Ternary/OrchidRatioSurplus.lean)证明[重排前的剩余费用](Ternary/OrchidRatioFull.lean)。

## 两类盒的加权下界（[附录 CGI](paper/orchidbill.tex)）

用[六条线联合计费](Ternary/OrchidBillSix.lean)证明[两类盒的加权界](Ternary/OrchidBillSheet.lean)。

## 同一笔预留费用（[附录 CGH](paper/orchidcounts.tex)）

用[非对角需求](Ternary/OrchidCountsRim.lean)证明[六条线共用储备](Ternary/OrchidCountsLosses.lean)。

## 横纵六线同时定价（[附录 CGG](paper/orchidalignment.tex)）

用[横向费用](Ternary/OrchidAlignmentRow.lean)证明[纵向对应界](Ternary/OrchidAlignmentColumn.lean)。

## 返回原始盒表（[附录 CGF](paper/orchidcensus.tex)）

用[对角点放大](Ternary/OrchidCensusDiagonal.lean)证明[六个单位切片](Ternary/OrchidCensusUnit.lean)。

## 对齐后的三盒样本（[附录 CGE](paper/orchidunite.tex)）

用[对角重数表](Ternary/OrchidUnitePattern.lean)证明[三个矩形的统一对齐](Ternary/OrchidUniteAlign.lean)。

## 不同盒的缺失相交（[附录 CGD](paper/orchidsmall.tex)）

用[第三个矩形的强制命中](Ternary/OrchidSmallThird.lean)证明[两个方向均无重复缺失](Ternary/OrchidSmallOrder.lean)。

## 三个矩形覆盖平面（[附录 CGC](paper/orchidthin.tex)）

用[三个独立的命中读数](Ternary/OrchidThinWitness.lean)证明[重排保留全覆盖](Ternary/OrchidThinTurn.lean)。

## 含空点的三盒以上样本（[附录 CGB](paper/orchidlight.tex)）

用[一个空点的费用](Ternary/OrchidLightEmpty.lean)证明[五单位总界](Ternary/OrchidLightHole.lean)。

## 至少四个样本（[附录 CGA](paper/orchidtop.tex)）

用[样本大小](Ternary/OrchidTopSample.lean)证明[至少四盒的情形](Ternary/OrchidTopLarge.lean)。

## 较大样本的两种情形（[附录 CFZ](paper/orchidsites.tex)）

用[九点全为二重](Ternary/OrchidSitesHigh.lean)证明[存在低重数点的另一分支](Ternary/OrchidSitesChoice.lean)。

## 小样本的统一余量（[附录 CFY](paper/orchidshape.tex)）

用[单盒样本重排](Ternary/OrchidShapeSingle.lean)证明[至多两个样本的统一余量](Ternary/OrchidShapeSmall.lean)。

## 空样本和单盒样本（[附录 CFX](paper/orchidempty.tex)）

用[空样本的体积界](Ternary/OrchidEmptyNone.lean)证明[单盒样本的十字界](Ternary/OrchidEmptyArms.lean)。

## 二元样本的下界（[附录 CFW](paper/orchidtwo.tex)）

用[不同缺失位置](Ternary/OrchidTwoDistinct.lean)证明[两个矩形的全部情况](Ternary/OrchidTwoAll.lean)。

## 样本缺失整条线（[附录 CFV](paper/orchidsplit.tex)）

用[线上的三点计数](Ternary/OrchidSplitSum.lean)证明[空整线估计](Ternary/OrchidSplitClear.lean)。

## 六条线共用的损失上界（[附录 CFU](paper/orchidborder.tex)）

用[两个缺失端点](Ternary/OrchidBorderLocal.lean)证明[六线共用的对角费用](Ternary/OrchidBorderGlobal.lean)。

## 非对角点的上界（[附录 CFT](paper/orchidcorners.tex)）

用[不可避免的对角点](Ternary/OrchidCornersLocal.lean)证明[非对角预算](Ternary/OrchidCornersGlobal.lean)。

## 两处交错缺失（[附录 CFS](paper/orchidpairs.tex)）

用[加权矩形](Ternary/OrchidPairsLocal.lean)证明[列表的四单位界](Ternary/OrchidPairsGlobal.lean)。

## 十字的四条臂（[附录 CFR](paper/orchidcount.tex)）

用[十字交叉排斥](Ternary/OrchidCountLocal.lean)证明[每盒两次的上界](Ternary/OrchidCountGlobal.lean)。

## 平面体积（[附录 CFQ](paper/orchidvolume.tex)）

用[两个边长的乘积](Ternary/OrchidVolumeLocal.lean)证明[平面体积上界](Ternary/OrchidVolumeGlobal.lean)。

## 低重数样本点（[附录 CFP](paper/orchidcentre.tex)）

用[指定开头字母](Ternary/OrchidCentreOrder.lean)证明[空点与低重数点的费用](Ternary/OrchidCentreTest.lean)。

## 重新排列两个坐标（[附录 CFO](paper/orchidextent.tex)）

用[保留缺失字母](Ternary/OrchidExtentTurn.lean)证明[整个平面的重编号](Ternary/OrchidExtentMove.lean)。

## 选择缺失字母（[附录 CFN](paper/orchidsupport.tex)）

用[每轴一个缺失字母](Ternary/OrchidSupportOmit.lean)证明[子表继承坐标上限](Ternary/OrchidSupportBound.lean)。

## 保留所需的平面条件（[附录 CFM](paper/orchidframe.tex)）

用[两坐标的上限](Ternary/OrchidFrameTrim.lean)证明[平面计数条件](Ternary/OrchidFrameBoard.lean)。

## 两坐标外部平面（[附录 CFL](paper/orchidentry.tex)）

用[九个精确切片](Ternary/OrchidEntryGrid.lean)证明[同一个外部样本](Ternary/OrchidEntryWord.lean)。

## 与外部测试同时相容的小样本（[附录 CFK](paper/orchidlift.tex)）

用[限制操作交换](Ternary/OrchidLiftPull.lean)证明[所有谓词共用的样本](Ternary/OrchidLiftCommon.lean)。

## 同时折半所有精确切片（[附录 CFJ](paper/orchidscreen.tex)）

用[两个计数的相等性](Ternary/OrchidScreenBalance.lean)证明[较小的普通字母分支](Ternary/OrchidScreenHalf.lean)。

## 三点共同约束（[附录 CFI](paper/orchidmass.tex)）

用[实际共享费用](Ternary/OrchidMassLine.lean)证明[无需补贴的直线条件](Ternary/OrchidMassClean.lean)。

## 第三切片的联合供给（[附录 CFH](paper/orchidmoney.tex)）

用[先逐盒求和](Ternary/OrchidMoneyAdd.lean)证明[第三切片给出的共同预算](Ternary/OrchidMoneyBind.lean)。

## 只收取缺失点费用（[附录 CFG](paper/orchidlines.tex)）

用[逐次出现的费用](Ternary/OrchidLinesBills.lean)证明[带测试的线不等式](Ternary/OrchidLinesStep.lean)。

## 双切片的费用不等式（[附录 CFF](paper/orchidcost.tex)）

用[实际测试余额](Ternary/OrchidCostLower.lean)证明[无需补贴的分支](Ternary/OrchidCostPay.lean)。

## 两个切片的共享门槛（[附录 CFE](paper/orchidtest.tex)）

用[共享测试](Ternary/OrchidTestNeed.lean)证明[对称预算门槛](Ternary/OrchidTestSymmetric.lean)。

## 低费用切片上的全体接受测试（[附录 CFD](paper/orchidwitness.tex)）

用[两位延迟](Ternary/OrchidWitnessHeavy.lean)证明[强制测试与一般上限](Ternary/OrchidWitnessRoof.lean)。

## 第三字母的最小支持数（[附录 CFC](paper/orchidunit.tex)）

用[排除恒假测试](Ternary/OrchidUnitLess.lean)证明[每个测试的一半门槛](Ternary/OrchidUnitMany.lean)。

## 恒假测试与零层（[附录 CFB](paper/orchidsilence.tex)）

用[固定位置的计数](Ternary/OrchidSilenceCount.lean)证明[恒假测试迫出的零层](Ternary/OrchidSilenceLayer.lean)。

## 排除全体接受位后的进一步提升（[附录 CFA](paper/oleariabonus.tex)）

用[依赖触发宽度的定量界](Ternary/OleariaBonusGeneral.lean)证明[没有全体接受位的五比三下界](Ternary/OleariaBonusNoUniversal.lean)。

## 同步标签的锐下界（[附录 CEZ](paper/oleariamain.tex)）

用[实际盒子列表的长度界](Ternary/OleariaMainSize.lean)证明[三对侧的取等例](Ternary/OleariaMainSharp.lean)。

## 同步块的二分之三下界（[附录 CEY](paper/oleariafloor.tex)）

用[中间情形的零层预留](Ternary/OleariaFloorMiddle.lean)证明[总长度至少是二元规模的 1.5 倍](Ternary/OleariaFloorFloor.lean)。

## 没有第二类盒子时的价格（[附录 CEX](paper/oleariacover.tex)）

用[第二类费用全为零](Ternary/OleariaCoverAbsent.lean)证明[第一类须有两倍二元规模](Ternary/OleariaCoverTwice.lean)。

## 第一类必须支付的费用（[附录 CEW](paper/oleariavolume.tex)）

用[消去二元尺度](Ternary/OleariaVolumeCancel.lean)证明[第一类的长度下界](Ternary/OleariaVolumeDelay.lean)。

## 任意重数的加权体积恒等式（[附录 CEV](paper/oleariasum.tex)）

用[矩的固定余量](Ternary/OleariaSumUnit.lean)证明[精确双覆盖的等式](Ternary/OleariaSumArea.lean)。

## 三支的权重是一、一、二（[附录 CEU](paper/oleariacut.tex)）

用[三切片的固定权重](Ternary/OleariaCutThree.lean)证明[两类费用合并](Ternary/OleariaCutCost.lean)。

## 按首列拆开总量（[附录 CET](paper/oleariatrace.tex)）

用[选中特殊测试的分支](Ternary/OleariaTraceBreak.lean)证明[普通两支的相加公式](Ternary/OleariaTraceJoin.lean)。

## 第三字母测试的三层结构（[附录 CES](paper/oleariaclasses.tex)）

用[仅有三种可能费用](Ternary/OleariaClassesLayer.lean)证明[以二元规模为单位的空档](Ternary/OleariaClassesJump.lean)。

## 第一类的两支互补（[附录 CER](paper/oleariasource.tex)）

用[第三位答案相反](Ternary/OleariaSourceAnswers.lean)证明[第一类恰好分成两支](Ternary/OleariaSourceDivide.lean)。

## 加入第一类盒子的合法侧条件（[附录 CEQ](paper/oleariascope.tex)）

用[实际列的合法性](Ternary/OleariaScopeBlock.lean)证明[切片后继承该条件](Ternary/OleariaScopeTail.lean)。

## 没有全体接受的测试（[附录 CEP](paper/oleariarate.tex)）

用[一位测试的严格上界](Ternary/OleariaRateSingleton.lean)证明[至少两位才倍增](Ternary/OleariaRateTwo.lean)。

## 无需额外条件的首次倍增（[附录 CEO](paper/oleariaempty.tex)）

用[最早的触发位置](Ternary/OleariaEmptyInitial.lean)证明[单位均值的总费用估计](Ternary/OleariaEmptyAverage.lean)。

## 直接检查测试列表（[附录 CEN](paper/oleariameasure.tex)）

用[无倍增格的情形](Ternary/OleariaMeasureLight.lean)证明[正交集的直接判据](Ternary/OleariaMeasureRight.lean)。

## 含精确零层预留的矩不等式（[附录 CEM](paper/oleariabalance.tex)）

用[任意尺度的矩估计](Ternary/OleariaBalanceRule.lean)证明[单位尺度版本](Ternary/OleariaBalanceSimple.lean)。

## 消去高层频数时保留零层（[附录 CEL](paper/olearialedger.tex)）

用[按单位缩放预留量](Ternary/OleariaLedgerScale.lean)证明[消去倍增层](Ternary/OleariaLedgerMerge.lean)。

## 所有正交集的总质量（[附录 CEK](paper/olearialocal.tex)）

用[逐格费用上界](Ternary/OleariaLocalPoint.lean)证明[归一化交集费用之和](Ternary/OleariaLocalSum.lean)。

## 保留全部零层费用（[附录 CEJ](paper/oleariazero.tex)）

用[为零交集保留单独费用](Ternary/OleariaZeroReserve.lean)证明[至少一位才倍增](Ternary/OleariaZeroDelay.lean)。

## 三种互不相交的层（[附录 CEI](paper/oleariatop.tex)）

用[逐点互斥](Ternary/OleariaTopDisjoint.lean)证明[三层总格数上界](Ternary/OleariaTopPopulation.lean)。

## 延迟倍增的频率上界（[附录 CEH](paper/olearialayer.tex)）

用[全部倍增格的合计费用](Ternary/OleariaLayerCost.lean)证明[倍增格与单位格的频次比较](Ternary/OleariaLayerRule.lean)。

## 倍增格每处至少收到指定费用（[附录 CEG](paper/oleariashare.tex)）

用[两个条件限制到子表](Ternary/OleariaShareCount.lean)证明[倍增格接收的费用](Ternary/OleariaSharePins.lean)。

## 全局钉位总数不超过单位格数（[附录 CEF](paper/oleariaflux.tex)）

用[保留任意初始未选组的预算](Ternary/OleariaFluxInduction.lean)证明[全部倍增格的钉位上界](Ternary/OleariaFluxBound.lean)。

## 整张选择立方体的递归计费（[附录 CEE](paper/oleariaspend.tex)）

用[空选择的预算](Ternary/OleariaSpendBase.lean)证明[总和的递推拆分](Ternary/OleariaSpendSplit.lean)。

## 相邻两格合计费用不变（[附录 CED](paper/oleariatrack.tex)）

用[两种费用之和](Ternary/OleariaTrackLedger.lean)证明[逐分支的精确等式](Ternary/OleariaTrackStep.lean)。

## 同一条边只需记一次（[附录 CEC](paper/oleariacross.tex)）

用[边的两端费用相同](Ternary/OleariaCrossEdge.lean)证明[剩余费用在分支上传递](Ternary/OleariaCrossRoute.lean)。

## 接收侧按钉位数计费（[附录 CEB](paper/oleariain.tex)）

用[倍增格的钉位数](Ternary/OleariaInReceive.lean)证明[首位的新增费用](Ternary/OleariaInTake.lean)。

## 新增未选位置收取的费用（[附录 CEA](paper/oleariaout.tex)）

用[单位层指示函数](Ternary/OleariaOutCount.lean)证明[新增加的外发费用](Ternary/OleariaOutHold.lean)。

## 常数项的总费用（[附录 CDZ](paper/oleariacube.tex)）

用[同一立方体上相加](Ternary/OleariaCubeAdd.lean)证明[提出常数与计算常值和](Ternary/OleariaCubePay.lean)。

## 对位置子集求和（[附录 CDY](paper/oleariaface.tex)）

用[分成选与不选两支](Ternary/OleariaFaceAll.lean)证明[全部位置子集上的比较](Ternary/OleariaFaceCompare.lean)。

## 未选位置的总预算（[附录 CDX](paper/oleariaremaining.tex)）

用[首位已被强制时尾部为零](Ternary/OleariaRemainingNone.lean)证明[向外的预算至多一](Ternary/OleariaRemainingOne.lean)。

## 同一单位格至多接受一次认领（[附录 CDW](paper/oleariaunique.tex)）

用[两处强制使费用四倍](Ternary/OleariaUniqueConflict.lean)证明[单位格不能重复认领](Ternary/OleariaUniqueExclusive.lean)。

## 保留跳过的位置（[附录 CDV](paper/oleariaskip.tex)）

用[未选位置移至第二组](Ternary/OleariaSkipMove.lean)证明[未选而已被强制的位置数](Ternary/OleariaSkipUnused.lean)。

## 选中或删去一位（[附录 CDU](paper/oleariaextend.tex)）

用[保留首位后的双倍尺度](Ternary/OleariaExtendFilter.lean)证明[删去可选测试](Ternary/OleariaExtendLeave.lean)。

## 两组选择的严格上限（[附录 CDT](paper/olearialimit.tex)）

用[两组同时受限](Ternary/OleariaLimitRoof.lean)证明[空的第二组作初始条件](Ternary/OleariaLimitBase.lean)。

## 两组已选测试（[附录 CDS](paper/oleariashift.tex)）

用[分组筛选](Ternary/OleariaShiftJoin.lean)证明[单个测试穿过整组](Ternary/OleariaShiftReturn.lean)。

## 首次倍增至少需要几位（[附录 CDR](paper/oleariatrigger.tex)）

用[最短倍增子表](Ternary/OleariaTriggerShortest.lean)证明[首次倍增宽度给出钉位下界](Ternary/OleariaTriggerMinimum.lean)。

## 最小倍增要求所有位置被钉住（[附录 CDQ](paper/oleariafull.tex)）

用[分支继承峰值](Ternary/OleariaFullPass.lean)证明[每个位置都被钉住](Ternary/OleariaFullAll.lean)。

## 峰值处不丢尾部行（[附录 CDP](paper/oleariadelete.tex)）

用[筛选尾部未删任何行](Ternary/OleariaDeleteLower.lean)证明[首位置被钉住](Ternary/OleariaDeleteFirst.lean)。

## 最小倍增的尺度（[附录 CDO](paper/oleariaminimal.tex)）

用[选中后的尺度变化](Ternary/OleariaMinimalScale.lean)证明[峰值子表的后缀估计](Ternary/OleariaMinimalTop.lean)。

## 从子表提升钉位数（[附录 CDN](paper/oleariaincrease.tex)）

用[扩展子表时钉位不减少](Ternary/OleariaIncreaseMonotone.lean)证明[完全钉住的子表给出下界](Ternary/OleariaIncreaseWitness.lean)。

## 增加测试不减少已钉住的位置（[附录 CDM](paper/oleariaretain.tex)）

用[删行的单调性](Ternary/OleariaRetainSample.lean)证明[新增测试后保留既有钉位](Ternary/OleariaRetainTail.lean)。

## 被其他位置钉住的测试（[附录 CDL](paper/oleariapins.tex)）

用[强制位使费用倍增](Ternary/OleariaPinsForce.lean)证明[递归数钉住的位置](Ternary/OleariaPinsTotal.lean)。

## 保留行是否全都接受（[附录 CDK](paper/oleariahold.tex)）

用[检验所有保留行](Ternary/OleariaHoldGate.lean)证明[强制位的单调性](Ternary/OleariaHoldMono.lean)。

## 正交集中的强制关系（[附录 CDJ](paper/oleariafilter.tex)）

用[增加联合测试](Ternary/OleariaFilterInside.lean)证明[删行后保留约束](Ternary/OleariaFilterRow.lean)。

## 无需假设仿射标签的结构定理（[附录 CDI](paper/nerinesignal.tex)）

用[实际盒子上的仿射分布](Ternary/NerineSignalAffine.lean)证明[全部子投影等重](Ternary/NerineSignalAll.lean)。

## 同步标签下只剩三种规模（[附录 CDH](paper/nerineexact.tex)）

用[实际盒子分组](Ternary/NerineExactActual.lean)证明[第二类的三个候选大小](Ternary/NerineExactSizes.lean)。

## 逐行编码保持精确重数（[附录 CDG](paper/nerineescort.tex)）

用[逐行匹配](Ternary/NerineEscortMatch.lean)证明[传递实际双覆盖条件](Ternary/NerineEscortLevel.lean)。

## 从布尔读数回到实际侧（[附录 CDF](paper/nerinetransfer.tex)）

用[实际侧的布尔表](Ternary/NerineTransferRead.lean)证明[还原关联数](Ternary/NerineTransferFaithful.lean)。

## 第二类的第三字母读数必为均匀仿射分布（[附录 CDE](paper/nerineconsequence.tex)）

用[所有子投影等重](Ternary/NerineConsequenceThree.lean)证明[仿射支撑及每个重数](Ternary/NerineConsequenceAffine.lean)。

## 任意重数下的离散限制（[附录 CDD](paper/nerineextent.tex)）

用[非零交集的二幂限制](Ternary/NerineExtentProjection.lean)证明[第一类中互补的单元大小](Ternary/NerineExtentLarge.lean)。

## 第二类恰有一个二元立方体大小（[附录 CDC](paper/nerinetrace.tex)）

用[空选择给出的总数](Ternary/NerineTraceCounts.lean)证明[中间规模下所有正交集都整除](Ternary/NerineTraceCentred.lean)。

## 一格补足整个交集费用（[附录 CDB](paper/nerineprice.tex)）

用[固定的取值单元](Ternary/NerinePriceWitness.lean)证明[两项互补的整数值](Ternary/NerinePriceValue.lean)。

## 同步递推携带一个实际单元（[附录 CDA](paper/nerinejoin.tex)）

用[略过时相同单元两次计数](Ternary/NerineJoinSkip.lean)证明[选中第三字母时倍增](Ternary/NerineJoinTake.lean)。

## 第三字母的接受向量（[附录 CCZ](paper/nerinewide.tex)）

用[互补切片费用相加](Ternary/NerineWideSum.lean)证明[按顺序提取第三字母](Ternary/NerineWideSymbol.lean)。

## 两个普通切片一同读出（[附录 CCY](paper/nerinetwo.tex)）

用[第一类两支相同](Ternary/NerineTwoSame.lean)证明[第二类两支互补](Ternary/NerineTwoOpposite.lean)。

## 同步分组与两个普通字母（[附录 CCX](paper/nerinerail.tex)）

用[两类行的区分](Ternary/NerineRailSplit.lean)证明[切片继承相同条件](Ternary/NerineRailStep.lean)。

## 仅用全正读数的整除刻画所有投影等重（[附录 CCW](paper/nerineconverse.tex)）

用[非零商是二的幂](Ternary/NerineConversePower.lean)证明[投影等重的逆命题](Ternary/NerineConverseIntegral.lean)。

## 非空的正读数占一半或全部（[附录 CCV](paper/nerinedimension.tex)）

用[两类均出现时等重](Ternary/NerineDimensionTwo.lean)证明[可能的非零比例](Ternary/NerineDimensionFactor.lean)。

## 所有子投影的非空单元等重（[附录 CCU](paper/nerinecommon.tex)）

用[每个投影等重](Ternary/NerineCommonEqual.lean)证明[固定首位后的继承](Ternary/NerineCommonRestrict.lean)。

## 联合读数均匀分布在仿射子空间上（[附录 CCT](paper/nerinefibre.tex)）

用[原像的共同大小](Ternary/NerineFibreSize.lean)证明[所有行共用一个指数](Ternary/NerineFibreCount.lean)。

## 正交集整除推出三元异或封闭（[附录 CCS](paper/nerinestable.tex)）

用[第四个答案词存在](Ternary/NerineStableFourth.lean)证明[支撑对三元异或封闭](Ternary/NerineStableClosed.lean)。

## 检测子表保持完整原像（[附录 CCR](paper/nerinerealize.tex)）

用[检测位相等](Ternary/NerineRealizeSame.lean)证明[两个原像表完全相同](Ternary/NerineRealizeExact.lean)。

## 观测词的原像（[附录 CCQ](paper/nerinecells.tex)）

用[给定行的答案单元](Ternary/NerineCellsOccurrence.lean)证明[一次筛选表达式](Ternary/NerineCellsFilter.lean)。

## 无需标签即可提取仿射坐标（[附录 CCP](paper/nerinebasis.tex)）

用[冗余测试的处理](Ternary/NerineBasisRedundant.lean)证明[平衡检测子表存在](Ternary/NerineBasisExist.lean)。

## 选择能检测三元关系的坐标（[附录 CCO](paper/nerineextract.tex)）

用[检测子表](Ternary/NerineExtractBasis.lean)证明[加入仍保持平衡的测试](Ternary/NerineExtractAdjoin.lean)。

## 未加入的测试是带符号的奇偶式（[附录 CCN](paper/nerineforced.tex)）

用[带符号的奇偶式](Ternary/NerineForcedDecode.lean)证明[第四行的新位可恢复](Ternary/NerineForcedExtend.lean)。

## 检验第四行（[附录 CCM](paper/nerinecouple.tex)）

用[逐坐标三元异或](Ternary/NerineCoupleTest.lean)证明[奇偶读数保持异或](Ternary/NerineCoupleParity.lean)。

## 最短异常子表给出确定的奇偶关系（[附录 CCL](paper/nerinerelation.tex)）

用[每一分支的端点](Ternary/NerineRelationRead.lean)证明[逐行成立的奇偶关系](Ternary/NerineRelationLaw.lean)。

## 端点递推至两个分支（[附录 CCK](paper/nerinebias.tex)）

用[取反保留真子表平衡](Ternary/NerineBiasFlip.lean)证明[分支继承端点](Ternary/NerineBiasPass.lean)。

## 把偏差编码成奇偶方程（[附录 CCJ](paper/nerineparity.tex)）

用[失败次数为偶的指示函数](Ternary/NerineParityCode.lean)证明[单个测试的情形](Ternary/NerineParityOne.lean)。

## 整除使首次偏差落在端点（[附录 CCI](paper/nerineextreme.tex)）

用[首次失衡的两个端点](Ternary/NerineExtremeRange.lean)证明[取反互换端点](Ternary/NerineExtremeOpposite.lean)。

## 新增坐标必须出现（[附录 CCH](paper/nerinefirst.tex)）

用[异常交集非空](Ternary/NerineFirstNonempty.lean)证明[新增测试必在其中](Ternary/NerineFirstHead.lean)。

## 挑出最短的异常交集（[附录 CCG](paper/nerinefault.tex)）

用[不相等的边缘计数](Ternary/NerineFaultWitness.lean)证明[最短失败见证](Ternary/NerineFaultMinimal.lean)。

## 首次失衡前的真子表（[附录 CCF](paper/nerinesupport.tex)）

用[真子表平衡条件](Ternary/NerineSupportProper.lean)证明[整个后缀的平衡性](Ternary/NerineSupportTail.lean)。

## 由正交集得到所有答案（[附录 CCE](paper/nerineuniform.tex)）

用[联合单元大小](Ternary/NerineUniformMass.lean)证明[任意指定答案都有见证](Ternary/NerineUniformRealized.lean)。

## 同时指定若干测试答案（[附录 CCD](paper/nerinepaths.tex)）

用[等值指示函数](Ternary/NerinePathsFibre.lean)证明[联合答案单元](Ternary/NerinePathsMembers.lean)。

## 先固定任意一位（[附录 CCC](paper/nerinesplit.tex)）

用[布尔等值筛选](Ternary/NerineSplitChoose.lean)证明[两种条件下都平衡](Ternary/NerineSplitBoth.lean)。

## 平衡族的条件分布（[附录 CCB](paper/nerinechild.tex)）

用[第一项边缘计数](Ternary/NerineChildHalf.lean)证明[保留一半后的其余边缘计数](Ternary/NerineChildRemain.lean)。

## 每个正交集都取平均值（[附录 CCA](paper/nerinebalance.tex)）

用[正交集等式](Ternary/NerineBalanceLevel.lean)证明[首位取反后的平衡](Ternary/NerineBalanceSign.lean)。

## 不预设上限的整除判据（[附录 CBZ](paper/nerinesift.tex)）

用[整除条件](Ternary/NerineSiftIntegral.lean)证明[首位取反后的继承性](Ternary/NerineSiftInherit.lean)。

## 归一化正交集计数（[附录 CBY](paper/nerinebudget.tex)）

用[乘上二的幂](Ternary/NerineBudgetNormalize.lean)证明[两个相反答案的恒等式](Ternary/NerineBudgetHalves.lean)。

## 在任意交集中二分（[附录 CBX](paper/nerineregion.tex)）

用[交换筛选次序](Ternary/NerineRegionCommute.lean)证明[相反读数之和](Ternary/NerineRegionDivide.lean)。

## 先从全为真的交集入手（[附录 CBW](paper/nerineevent.tex)）

用[逐项筛选](Ternary/NerineEventRead.lean)证明[交集成员的充要条件](Ternary/NerineEventMembership.lean)。

## 短覆盖的额外标签位障碍（[附录 CBV](paper/nemesialength.tex)）

用[二分之三倍下界](Ternary/NemesiaLengthPrice.lean)证明[短覆盖必须多用一位](Ternary/NemesiaLengthCounterexample.lean)。

## 最少标签位数下的精确长度分类（[附录 CBU](paper/nemesiadimension.tex)）

用[标签位数下界](Ternary/NemesiaDimensionMinimum.lean)证明[取最少位数时的刚性](Ternary/NemesiaDimensionRigidity.lean)。

## 每次盒子出现单独编号（[附录 CBT](paper/nemesiacopies.tex)）

用[覆盖全部标签](Ternary/NemesiaCopiesAll.lean)证明[重复盒子分别获得互异标签](Ternary/NemesiaCopiesInjective.lean)。

## 参数标签不重复（[附录 CBS](paper/nemesiacopy.tex)）

用[加前缀的单射性](Ternary/NemesiaCopyEmbedding.lean)证明[全表标签互异](Ternary/NemesiaCopyDistinct.lean)。

## 二元参数空间的平移置换（[附录 CBR](paper/nemesiacube.tex)）

用[单个首位块的平移](Ternary/NemesiaCubeMaps.lean)证明[全体二元参数的置换](Ternary/NemesiaCubeClosed.lean)。

## 二元标签与平移（[附录 CBQ](paper/nemesiabinary.tex)）

用[二元标签枚举](Ternary/NemesiaBinaryVertices.lean)证明[逐位平移](Ternary/NemesiaBinaryTranslation.lean)。

## 带表示的实际覆盖（[附录 CBP](paper/nemesiarealize.tex)）

用[所需参数个数](Ternary/NemesiaRealizeLabelled.lean)证明[两种实际覆盖长度](Ternary/NemesiaRealizeTransfer.lean)。

## 允许盒子重复和重排（[附录 CBO](paper/nemesiamatch.tex)）

用[重排盒表保持重数](Ternary/NemesiaMatchPermute.lean)证明[实际覆盖的参数模型](Ternary/NemesiaMatchModel.lean)。

## 从实际双覆盖到参数表（[附录 CBN](paper/nemesiapoint.tex)）

用[切片双覆盖](Ternary/NemesiaPointTrace.lean)证明[已用表的精确双重数](Ternary/NemesiaPointExact.lean)。

## 筛选参数等于几何切片（[附录 CBM](paper/nemesiaword.tex)）

用[对应表的合法性](Ternary/NemesiaWordGood.lean)证明[固定字母的筛选恒等式](Ternary/NemesiaWordTrit.lean)。

## 子表与六种合法侧（[附录 CBL](paper/nemesiaencode.tex)）

用[子表中的对应](Ternary/NemesiaEncodeShorten.lean)证明[六种侧的大小检查](Ternary/NemesiaEncodeSide.lean)。

## 对应到实际的盒表（[附录 CBK](paper/nemesialabel.tex)）

用[逐列对应关系](Ternary/NemesiaLabelLink.lean)证明[列数等于盒子维数](Ternary/NemesiaLabelWidth.lean)。

## 最小参数模型的严格下界（[附录 CBJ](paper/nemesiaexit.tex)）

用[两种精确长度](Ternary/NemesiaExitClassify.lean)证明[严格下界](Ternary/NemesiaExitStrict.lean)。

## 参数模型的精确二分（[附录 CBI](paper/nemesiaremainder.tex)）

用[减半的标签预算](Ternary/NemesiaRemainderDecrease.lean)证明[在失效列上进行的归纳](Ternary/NemesiaRemainderInduct.lean)。

## 合并两种情形（[附录 CBH](paper/nemesiaforce.tex)）

用[三个切片价格相加](Ternary/NemesiaForceSum.lean)证明[两个分支同时达到等式](Ternary/NemesiaForceAlternatives.lean)。

## 两种常值读数都出现的列（[附录 CBG](paper/nemesiamatching.tex)）

用[大表中双元素侧数上限](Ternary/NemesiaMatchingSymmetric.lean)证明[已用字母命中总数上限](Ternary/NemesiaMatchingTruncate.lean)。

## 不存在全一读数的失效列（[附录 CBF](paper/nemesiascar.tex)）

用[排除单元素侧](Ternary/NemesiaScarDeficit.lean)证明[全部使用双元素侧](Ternary/NemesiaScarPair.lean)。

## 存在全零读数时的上界（[附录 CBE](paper/nemesiapayment.tex)）

用[各类读数的单调性](Ternary/NemesiaPaymentMonotone.lean)证明[已用标签数的上界](Ternary/NemesiaPaymentCost.lean)。

## 两种禁用读数的平移（[附录 CBD](paper/nemesiacolour.tex)）

用[一个常值读数的代价](Ternary/NemesiaColourQuarter.lean)证明[全零与全一的对称](Ternary/NemesiaColourFlip.lean)。

## 两种常值读数（[附录 CBC](paper/nemesiaface.tex)）

用[两个常值读数](Ternary/NemesiaFaceEndpoints.lean)证明[二者出现的总次数](Ternary/NemesiaFaceCount.lean)。

## 全为双元素侧的列（[附录 CBB](paper/nemesiauniform.tex)）

用[单覆盖价格](Ternary/NemesiaUniformUnit.lean)证明[三个遗漏类相加](Ternary/NemesiaUniformThree.lean)。

## 三类遗漏色（[附录 CBA](paper/nemesiasplit.tex)）

用[双元素列中的两次计数](Ternary/NemesiaSplitDouble.lean)证明[每个遗漏类的精确重数](Ternary/NemesiaSplitOmit.lean)。

## 投影所需的奇偶下界（[附录 CAZ](paper/nemesiaproject.tex)）

用[四个投影的合计计数](Ternary/NemesiaProjectPrices.lean)证明[奇覆盖下界](Ternary/NemesiaProjectBound.lean)。

## 奇覆盖的单元素侧投影（[附录 CAY](paper/nemesiaparity.tex)）

用[单元素侧数量的奇偶性](Ternary/NemesiaParityOdd.lean)证明[投影后逐点为奇数](Ternary/NemesiaParityTail.lean)。

## 用两个和读出双元素侧数（[附录 CAX](paper/nemesiapair.tex)）

用[四类读数的恒等式](Ternary/NemesiaPairHistogram.lean)证明[合法子表的支付公式](Ternary/NemesiaPairWork.lean)。

## 单列的读数计数（[附录 CAW](paper/nemesiaaverage.tex)）

用[三次观测的总数](Ternary/NemesiaAverageSum.lean)证明[按侧大小分成四类](Ternary/NemesiaAverageRead.lean)。

## 可用参数数目的下界（[附录 CAV](paper/nemesiaspan.tex)）

用[参数个数下界](Ternary/NemesiaSpanFloor.lean)证明[参数个数取等时的性质](Ternary/NemesiaSpanExact.lean)。

## 固定一个字母时模型封闭（[附录 CAU](paper/nemesiastage.tex)）

用[模型条件](Ternary/NemesiaStageData.lean)证明[切片闭包与精确减半](Ternary/NemesiaStageSlice.lean)。

## 常值读数占比至少四分之一（[附录 CAT](paper/nemesiahalves.tex)）

用[两个相容仿射条件的共同纤维](Ternary/NemesiaHalvesQuarter.lean)证明[常值三元组的数量界](Ternary/NemesiaHalvesTriad.lean)。

## 非空仿射纤维和相等性（[附录 CAS](paper/nemesiarestrict.tex)）

用[非空纤维大小界](Ternary/NemesiaRestrictEither.lean)证明[相等性测试](Ternary/NemesiaRestrictPreserve.lean)。

## 由一对变值推出平衡（[附录 CAR](paper/nemesiatest.tex)）

用[互补读数计数](Ternary/NemesiaTestSplit.lean)证明[平移推出严格平衡](Ternary/NemesiaTestBalanced.lean)。

## 平移限制到字母纤维（[附录 CAQ](paper/nemesiashift.tex)）

用[筛选计数的传递](Ternary/NemesiaShiftTransport.lean)证明[纤维内的平移不变性](Ternary/NemesiaShiftInvariant.lean)。

## 限制表中的仿射差（[附录 CAP](paper/nemesialayer.tex)）

用[子表上的等式](Ternary/NemesiaLayerLayer.lean)证明[二元和封闭性](Ternary/NemesiaLayerXor.lean)。

## 参数平移的假设（[附录 CAO](paper/nemesiachange.tex)）

用[仿射平移律](Ternary/NemesiaChangeSpace.lean)证明[限制后的等式](Ternary/NemesiaChangeBits.lean)。

## 任意列测试的变化（[附录 CAN](paper/nemesiaproper.tex)）

用[大表中读数的变化](Ternary/NemesiaProperNonconstant.lean)证明[任意选列后仍有两种读数](Ternary/NemesiaProperRotate.lean)。

## 每个字母的测试都非常值（[附录 CAM](paper/nemesiadelete.tex)）

用[切片非空](Ternary/NemesiaDeleteNeeded.lean)证明[每个字母也必须被拒绝](Ternary/NemesiaDeleteMiss.lean)。

## 未用标签必有整列失效（[附录 CAL](paper/nemesiaresidue.tex)）

用[整列失效性质](Ternary/NemesiaResidueSilent.lean)证明[没有空列时用尽参数](Ternary/NemesiaResidueExhaust.lean)。

## 同一重数相减（[附录 CAK](paper/nemesiascope.tex)）

用[重排参数不改变计数](Ternary/NemesiaScopeLists.lean)证明[相同重数的相减](Ternary/NemesiaScopeAppend.lean)。

## 任选处理列的次序（[附录 CAJ](paper/nemesiaexchange.tex)）

用[筛选的交换性](Ternary/NemesiaExchangeFilters.lean)证明[换列不改变覆盖条件](Ternary/NemesiaExchangeOrders.lean)。

## 合法性在子表中的继承（[附录 CAI](paper/nemesiasupport.tex)）

用[子表继承性](Ternary/NemesiaSupportMonotone.lean)证明[限制后的表仍合法](Ternary/NemesiaSupportSection.lean)。

## 固定一串字母后的精确计数（[附录 CAH](paper/nemesiatrace.tex)）

用[逐列计数](Ternary/NemesiaTraceLevel.lean)证明[正重数要求参数表非空](Ternary/NemesiaTracePositive.lean)。

## 每个盒子对应一个仿射标签（[附录 CAG](paper/nemesiacolumn.tex)）

用[一列的三个读数](Ternary/NemesiaColumnProfile.lean)证明[必有一个字母获接受](Ternary/NemesiaColumnLive.lean)。

## 同一覆盖中多个高频偶数重数同时存在（[附录 CAF](paper/magnoliadepth.tex)）

用[单个区间的频数下界](Ternary/MagnoliaDepthStage.lean)证明[多个区间同时成立的结论](Ternary/MagnoliaDepthSimultaneous.lean)。

## 互不相交的重数区间（[附录 CAE](paper/magnoliaindex.tex)）

用[预算增长](Ternary/MagnoliaIndexLadder.lean)证明[各次迭代之间的次序](Ternary/MagnoliaIndexOrder.lean)。

## 每个可达尾部都有高频精确层（[附录 CAD](paper/magnoliatail.tex)）

用[一般门槛的频数界](Ternary/MagnoliaTailCommon.lean)证明[二次幂处较低的预算](Ternary/MagnoliaTailDyadic.lean)。

## 一个高频的共同偶数重数（[附录 CAC](paper/magnoliageneral.tex)）

用[缩小后的范围](Ternary/MagnoliaGeneralCapture.lean)证明[共同偶数层频数下界](Ternary/MagnoliaGeneralSelect.lean)。

## 选择非空的精确层（[附录 CAB](paper/magnoliasmall.tex)）

用[消去正系数](Ternary/MagnoliaSmallCancel.lean)证明[非空极大值的下标](Ternary/MagnoliaSmallWitness.lean)。

## 保留额外质量的尾部估计（[附录 CAA](paper/magnoliamaximum.tex)）

用[抵消长度代价](Ternary/MagnoliaMaximumEliminate.lean)证明[实际峰值处的保留量不等式](Ternary/MagnoliaMaximumPeak.lean)。

## 按权重统计精确层（[附录 BZZ](paper/magnoliabounds.tex)）

用[求和后的不等式](Ternary/MagnoliaBoundsBill.lean)证明[有频数上界时的总支付](Ternary/MagnoliaBoundsBounded.lean)。

## 逐窗口保留未用质量（[附录 BZY](paper/magnoliacompact.tex)）

用[低重数保留项](Ternary/MagnoliaCompactBalance.lean)证明[逐窗口支付不等式](Ternary/MagnoliaCompactWindow.lean)。

## 每个正缺口对应的偶数层（[附录 BZX](paper/magnoliarounding.tex)）

用[偶数的倒序列表](Ternary/MagnoliaRoundingReverse.lean)证明[差额的精确下标](Ternary/MagnoliaRoundingLocate.lean)。

## 三角形费用的求和（[附录 BZW](paper/magnoliainterval.tex)）

用[与窗口计数交换求和](Ternary/MagnoliaIntervalInterchange.lean)证明[统一价格上限](Ternary/MagnoliaIntervalTotal.lean)。

## 倒序统计的三角形支付（[附录 BZV](paper/magnoliadensities.tex)）

用[三角形权重的递推](Ternary/MagnoliaDensitiesTriangle.lean)证明[单项支付界](Ternary/MagnoliaDensitiesAt.lean)。

## 选择只包含偶数的区间（[附录 BZU](paper/magnoliatrunk.tex)）

用[奇数门槛的定位](Ternary/MagnoliaTrunkEdges.lean)证明[可用宽度](Ternary/MagnoliaTrunkWidth.lean)。

## 无须给定先验上限的标记增长（[附录 BZT](paper/magnoliaspread.tex)）

用[有上限时的尾部消失](Ternary/MagnoliaSpreadWhole.lean)证明[短覆盖中超过上限的窗口](Ternary/MagnoliaSpreadMaximum.lean)。

## 任意整数门槛的定量尾部（[附录 BZS](paper/magnoliacover.tex)）

用[整数门槛的尾部估计](Ternary/MagnoliaCoverArbitrary.lean)证明[按总标记量表述的不等式](Ternary/MagnoliaCoverVolume.lean)。

## 任意整数门槛的预算（[附录 BZR](paper/magnoliabudget.tex)）

用[显式预算公式](Ternary/MagnoliaBudgetBudget.lean)证明[取整后的费用比较](Ternary/MagnoliaBudgetRound.lean)。

## 向上取整的损失（[附录 BZQ](paper/magnoliapayment.tex)）

用[二次幂定位](Ternary/MagnoliaPaymentFloor.lean)证明[二倍范围内的严格跨越](Ternary/MagnoliaPaymentRound.lean)。

## 严格门槛的计数比较（[附录 BZP](paper/magnoliaticket.tex)）

用[指示函数逐点比较](Ternary/MagnoliaTicketThreshold.lean)证明[严格尾部界](Ternary/MagnoliaTicketCount.lean)。

## 统一的二次幂尾部下界（[附录 BZO](paper/magnoliasetup.tex)）

用[规则费用的充分条件](Ternary/MagnoliaSetupCost.lean)证明[二次幂门槛估计](Ternary/MagnoliaSetupExact.lean)。

## 固定碰撞费用的吸收（[附录 BZN](paper/magnoliastructure.tex)）

用[固定费用吸收](Ternary/MagnoliaStructureAbsorption.lean)证明[公共因子的消去](Ternary/MagnoliaStructureElimination.lean)。

## 预算函数的单调性（[附录 BZM](paper/magnoliamajorant.tex)）

用[门槛单调性](Ternary/MagnoliaMajorantOrder.lean)证明[关于底数的单调性](Ternary/MagnoliaMajorantBase.lean)。

## 任意深度下的维数预算（[附录 BZL](paper/magnoliatotal.tex)）

用[二元调度的阶数](Ternary/MagnoliaTotalUniform.lean)证明[两项费用的同时上界](Ternary/MagnoliaTotalBoth.lean)。

## 平方后的深度指数（[附录 BZK](paper/magnoliamerge.tex)）

用[二次幂恒等式](Ternary/MagnoliaMergeIdentity.lean)证明[平方后的估计](Ternary/MagnoliaMergePower.lean)。

## 一个平方吸收所有费用（[附录 BZJ](paper/magnoliasquare.tex)）

用[平方控制式](Ternary/MagnoliaSquareAbsorb.lean)证明[费用的归一化上界](Ternary/MagnoliaSquareCompare.lean)。

## 用门槛表示费用（[附录 BZI](paper/magnolialedger.tex)）

用[行指数界](Ternary/MagnoliaLedgerWeight.lean)证明[门槛形式的总估计](Ternary/MagnoliaLedgerEstimate.lean)。

## 统一的充分指数（[附录 BZH](paper/magnoliainvoice.tex)）

用[乘积公式](Ternary/MagnoliaInvoiceMultiply.lean)证明[两个充分不等式](Ternary/MagnoliaInvoiceCollect.lean)。

## 规则费用的指数表示（[附录 BZG](paper/magnoliashare.tex)）

用[两个乘子的统一上界](Ternary/MagnoliaShareBoth.lean)证明[规则费用的指数界](Ternary/MagnoliaShareScale.lean)。

## 两个乘子的统一上界（[附录 BZF](paper/magnoliapairs.tex)）

用[碰撞费用](Ternary/MagnoliaPairsFee.lean)证明[相应的尾部费用估计](Ternary/MagnoliaPairsTail.lean)。

## 碰撞费用的两个主项（[附录 BZE](paper/magnoliafee.tex)）

用[多项式项的比较](Ternary/MagnoliaFeePolynomial.lean)证明[指数项比较](Ternary/MagnoliaFeeExponential.lean)。

## 行数与颜色项（[附录 BZD](paper/magnoliatariff.tex)）

用[行费用估计](Ternary/MagnoliaTariffOrder.lean)证明[颜色项的相容上界](Ternary/MagnoliaTariffPalette.lean)。

## 切换权重的代价（[附录 BZC](paper/magnoliaweights.tex)）

用[切换权重界](Ternary/MagnoliaWeightsHeight.lean)证明[统一底数估计](Ternary/MagnoliaWeightsBase.lean)。

## 统一底数（[附录 BZB](paper/magnoliaheight.tex)）

用[底数的选择](Ternary/MagnoliaHeightBase.lean)证明[乘积法则](Ternary/MagnoliaHeightPower.lean)。

## 显式重数估计的行数开销（[附录 BZA](paper/magnoliasize.tex)）

用[行数与门槛比较](Ternary/MagnoliaSizeBinary.lean)证明[附加项估计](Ternary/MagnoliaSizeRank.lean)。

## 两个重数上限下的幂次增益（[附录 BYZ](paper/lantanatrace.tex)）

用[六标记上限估计](Ternary/LantanaTraceSix.lean)证明[十四标记上限估计](Ternary/LantanaTraceFourteen.lean)。

## 八标记幂次再次改进（[附录 BYY](paper/lantanaeight.tex)）

用[改进后的八标记预算](Ternary/LantanaEightAll.lean)证明[幂次 4356 的插值界](Ternary/LantanaEightTail.lean)。

## 十六标记尾部的定量限制（[附录 BYX](paper/lantanafour.tex)）

用[十六标记无条件费用界](Ternary/LantanaFourAll.lean)证明[中间尺度推论](Ternary/LantanaFourTail.lean)。

## 按指定幂次代入（[附录 BYW](paper/lantanaadjust.tex)）

用[全局界的符号代入](Ternary/LantanaAdjustUniform.lean)证明[中间尺度的代入](Ternary/LantanaAdjustScale.lean)。

## 三行和四行的显式系数（[附录 BYV](paper/lantanaabsolute.tex)）

用[显式三行规则](Ternary/LantanaAbsoluteThree.lean)证明[四行系数证书](Ternary/LantanaAbsoluteFour.lean)。

## 分开处理大系数和切换幂次（[附录 BYU](paper/lantanaroots.tex)）

用[符号化系数证书](Ternary/LantanaRootsCoefficient.lean)证明[切换幂次和权重](Ternary/LantanaRootsOrders.lean)。

## 两组更好的宽度表（[附录 BYT](paper/lantanaorder.tex)）

用[两次抽样后的严格盈余](Ternary/LantanaOrderThree.lean)证明[三次抽样后的严格盈余](Ternary/LantanaOrderFour.lean)。

## 整数核验给定宽度表（[附录 BYS](paper/lantanatrigger.tex)）

用[首步零预算](Ternary/LantanaTriggerFirst.lean)证明[末次抽样宽度核算](Ternary/LantanaTriggerCheck.lean)。

## 宽度和决定精确系数（[附录 BYR](paper/lantanadigits.tex)）

用[标签族账本](Ternary/LantanaDigitsLedger.lean)证明[初始精确费用](Ternary/LantanaDigitsInitial.lean)。

## 按宽度之和计算定表位置（[附录 BYQ](paper/lantanaclose.tex)）

用[分拆定表指数](Ternary/LantanaCloseWidth.lean)证明[精确系数更新](Ternary/LantanaCloseCost.lean)。

## 可控系数的任意深度二色规则（[附录 BYP](paper/lantanasquare.tex)）

用[任意深度常规规则](Ternary/LantanaSquareRule.lean)证明[缩短版本](Ternary/LantanaSquareShort.lean)。

## 放宽规则中的系数（[附录 BYO](paper/lantanaselector.tex)）

用[规则的单调性](Ternary/LantanaSelectorLarger.lean)证明[只含矩阶数的系数](Ternary/LantanaSelectorBounded.lean)。

## 仅依赖矩阶数的系数（[附录 BYN](paper/lantanashapes.tex)）

用[整族系数上界](Ternary/LantanaShapesAll.lean)证明[单标签的系数上界](Ternary/LantanaShapesStart.lean)。

## 单步系数合并（[附录 BYM](paper/lantanatiming.tex)）

用[两个色数幂合并](Ternary/LantanaTimingMerge.lean)证明[单步系数估计](Ternary/LantanaTimingStep.lean)。

## 合并各层定表指数（[附录 BYL](paper/lantanabalance.tex)）

用[和与积的比较](Ternary/LantanaBalanceProduct.lean)证明[平方阶指数界](Ternary/LantanaBalanceSquare.lean)。

## 最小阶数与配对因子（[附录 BYK](paper/lantanavalues.tex)）

用[最小阶数](Ternary/LantanaValuesMinimum.lean)证明[配对因子的初等上界](Ternary/LantanaValuesPair.lean)。

## 按标记门槛控制矩阶数（[附录 BYJ](paper/lantanasignal.tex)）

用[二色阶数的归一化](Ternary/LantanaSignalSignal.lean)证明[缩短后的同一上界](Ternary/LantanaSignalDegree.lean)。

## 用平方迭代取代幂塔（[附录 BYI](paper/lantanawhole.tex)）

用[势函数的平方界](Ternary/LantanaWholePotential.lean)证明[迭代上界](Ternary/LantanaWholeBound.lean)。

## 缩短后的矩阶数（[附录 BYH](paper/lantanachain.tex)）

用[缩短后的指数](Ternary/LantanaChainDegree.lean)证明[各层的短宽度规则](Ternary/LantanaChainBinary.lean)。

## 缩短第一次抽样（[附录 BYG](paper/lantanaease.tex)）

用[零初始免付额门槛](Ternary/LantanaEaseThreshold.lean)证明[缩短首行宽度](Ternary/LantanaEaseShort.lean)。

## 常规宽度表的幂次（[附录 BYF](paper/lantanacoupon.tex)）

用[常规宽度表的矩阶数](Ternary/LantanaCouponPower.lean)证明[相应二色规则](Ternary/LantanaCouponAdmit.lean)。

## 色数不变的递归（[附录 BYE](paper/lantanaratio.tex)）

用[门槛正性与递归](Ternary/LantanaRatioSize.lean)证明[常规宽度表的可用性](Ternary/LantanaRatioSchedule.lean)。

## 剩余宽度表的充分门槛（[附录 BYD](paper/lantanadesign.tex)）

用[终端门槛](Ternary/LantanaDesignGate.lean)证明[前接一行后的门槛](Ternary/LantanaDesignPrepend.lean)。

## 奇数抽样宽度（[附录 BYC](paper/lantanaalgebra.tex)）

用[奇数宽度的配对因子](Ternary/LantanaAlgebraOdd.lean)证明[严格盈余向下传递](Ternary/LantanaAlgebraSurplus.lean)。

## 二色宽度表的无条件费用（[附录 BYB](paper/lantanaladder.tex)）

用[二色规则提取](Ternary/LantanaLadderBinary.lean)证明[无条件宽度表费用](Ternary/LantanaLadderCover.lean)。

## 任意可用宽度表的阵列计数（[附录 BYA](paper/lantanalift.tex)）

用[单指标初始免付额](Ternary/LantanaLiftSeed.lean)证明[宽度表超饱和定理](Ternary/LantanaLiftSupersaturation.lean)。

## 逐层还原所有抽样行（[附录 BXZ](paper/lantanatransition.tex)）

用[单行还原](Ternary/LantanaTransitionRow.lean)证明[任意层标签族界](Ternary/LantanaTransitionIteration.lean)。

## 扩大指标表后的逐词估计（[附录 BXY](paper/lantanapoint.tex)）

用[缩短后的可用条件](Ternary/LantanaPointPrepare.lean)证明[带定表费用的逐词估计](Ternary/LantanaPointLift.lean)。

## 带余量的标签族不变量（[附录 BXX](paper/lantanafinal.tex)）

用[标签族归纳不变量](Ternary/LantanaFinalEstimate.lean)证明[空宽度表的证明](Ternary/LantanaFinalLast.lean)。

## 宽度表的可用判据（[附录 BXW](paper/lantanabound.tex)）

用[可用性递归](Ternary/LantanaBoundWidths.lean)证明[两项系数正性](Ternary/LantanaBoundPowers.lean)。

## 递归末端的平方界（[附录 BXV](paper/lantanafamily.tex)）

用[末行独立抽样](Ternary/LantanaFamilySquare.lean)证明[一行收益下界](Ternary/LantanaFamilyPayment.lean)。

## 末行的严格盈余（[附录 BXU](paper/lantanaseat.tex)）

用[末行所有指标成功](Ternary/LantanaSeatEnd.lean)证明[严格盈余额外支付一单位](Ternary/LantanaSeatForce.lean)。

## 免付额的仿射递归（[附录 BXT](paper/lantanasplit.tex)）

用[仿射预算更新](Ternary/LantanaSplitUpdate.lean)证明[所有尾部阵列共用关系](Ternary/LantanaSplitInstance.lean)。

## 交换指标与首行位置对（[附录 BXS](paper/lantanaexchange.tex)）

用[逐指标签名预算](Ternary/LantanaExchangePositions.lean)证明[指标合计后的配对费用](Ternary/LantanaExchangePairs.lean)。

## 沿首行传递收益（[附录 BXR](paper/lantanawalk.tex)）

用[下一层收益](Ternary/LantanaWalkReceipt.lean)证明[抽样总和恒等式](Ternary/LantanaWalkTotal.lean)。

## 允许固定免付额的尾部收益（[附录 BXQ](paper/lantanafaces.tex)）

用[添加二元行的封闭性](Ternary/LantanaFacesRow.lean)证明[逐补全预算](Ternary/LantanaFacesAllowance.lean)。

## 成功指标计数（[附录 BXP](paper/lantanagrid.tex)）

用[逐指标成功数](Ternary/LantanaGridScore.lean)证明[直积展开](Ternary/LantanaGridProduct.lean)。

## 只扩大指标表而不扩大递归色表（[附录 BXO](paper/lantanarecord.tex)）

用[共同定表](Ternary/LantanaRecordCut.lean)证明[所有后缀沿用原色表](Ternary/LantanaRecordSuffix.lean)。

## 整族标签共用一张首行表（[附录 BXN](paper/lantanapack.tex)）

用[标签向量](Ternary/LantanaPackVector.lean)证明[固定表的逐项投影](Ternary/LantanaPackIndex.lean)。

## 逐行签名预算（[附录 BXM](paper/lantanabudget.tex)）

用[尾部展开长度](Ternary/LantanaBudgetWide.lean)证明[按行数计的首位预算](Ternary/LantanaBudgetHeads.lean)。

## 签名预算的系数由词长降至一（[附录 BXL](paper/lantanarepresentatives.tex)）

用[向量一致时的超额配对](Ternary/LantanaRepresentativesWhole.lean)证明[筛后单位费用界](Ternary/LantanaRepresentativesUnit.lean)。

## 超出额度的每个位置各付一对（[附录 BXK](paper/lantanaprune.tex)）

用[每色保留一个代表](Ternary/LantanaPruneSelect.lean)证明[每次删除的独立费用](Ternary/LantanaPruneSize.lean)。

## 反线性尺度的八标记窗下界（[附录 BXJ](paper/kolkwitziafixed.tex)）

用[归一化六坐标界](Ternary/KolkwitziaFixedAmount.lean)证明[高窗数的强制下界](Ternary/KolkwitziaFixedDemand.lean)。

## 六标记限制下的幂次改进（[附录 BXI](paper/kolkwitziaindex.tex)）

用[八标记尾部的全尺度估计](Ternary/KolkwitziaIndexRelative.lean)证明[每窗至多六标记的推论](Ternary/KolkwitziaIndexSix.lean)。

## 幂次为 4830 的尾部不等式（[附录 BXH](paper/kolkwitziatailwind.tex)）

用[八标记尾部的无条件预算](Ternary/KolkwitziaTailwindAll.lean)证明[变尺度盒数估计](Ternary/KolkwitziaTailwindThin.lean)。

## 六坐标短缺界（[附录 BXG](paper/kolkwitziademand.tex)）

用[六坐标费用常数](Ternary/KolkwitziaDemandTerms.lean)证明[显式短缺不等式](Ternary/KolkwitziaDemandRaw.lean)。

## 中间尺度的盒数估计（[附录 BXF](paper/kolkwitziasupply.tex)）

用[任意前因子时的指数消除](Ternary/KolkwitziaSupplyRemove.lean)证明[实际盒数插值](Ternary/KolkwitziaSupplyIntermediate.lean)。

## 保留中间尺度（[附录 BXE](paper/kolkwitziaarray.tex)）

用[中间尺度费用](Ternary/KolkwitziaArrayScale.lean)证明[无需取整的消元](Ternary/KolkwitziaArrayDivide.lean)。

## 高重数窗口数量的下界（[附录 BXD](paper/kolkwitziaforce.tex)）

用[标记量估计](Ternary/KolkwitziaForceMass.lean)证明[按实际盒数计的高窗下界](Ternary/KolkwitziaForceLength.lean)。

## 反线性长度的归一化（[附录 BXC](paper/kolkwitziaready.tex)）

用[盒数归一化](Ternary/KolkwitziaReadyNormalize.lean)证明[反线性尺度下的阵列费用](Ternary/KolkwitziaReadyBase.lean)。

## 重数上限的直接推论（[附录 BXB](paper/kolkwitziatower.tex)）

用[高重数窗口为零](Ternary/KolkwitziaTowerEmpty.lean)证明[无尾部估计](Ternary/KolkwitziaTowerCap.lean)。

## 相对尾界下的费用（[附录 BXA](paper/kolkwitziarank.tex)）

用[约去标记总量](Ternary/KolkwitziaRankDivide.lean)证明[实际盒数不等式](Ternary/KolkwitziaRankExact.lean)。

## 二色规则的无条件迁移（[附录 BWZ](paper/kolkwitziacube.tex)）

用[正系数预留](Ternary/KolkwitziaCubeReserve.lean)证明[无条件迁移界](Ternary/KolkwitziaCubeUniform.lean)。

## 从票据支撑到短缺幂次（[附录 BWY](paper/kolkwitziagrowth.tex)）

用[有支撑的票据矩](Ternary/KolkwitziaGrowthSupport.lean)证明[短缺幂次不等式](Ternary/KolkwitziaGrowthGap.lean)。

## 在切换目标窗上应用规则（[附录 BWX](paper/kolkwitziaamount.tex)）

用[逐窗应用二色规则](Ternary/KolkwitziaAmountVolume.lean)证明[实际阵列费用](Ternary/KolkwitziaAmountPayment.lean)。

## 三行二色规则（[附录 BWW](paper/kolkwitziaexponent.tex)）

用[二色抽样宽度条件](Ternary/KolkwitziaExponentBinary.lean)证明[改进后的矩阶数](Ternary/KolkwitziaExponentGain.lean)。

## 二色估计的通用接口（[附录 BWV](paper/kolkwitziablend.tex)）

用[二色规则定义](Ternary/KolkwitziaBlendRule.lean)证明[原递归的规则实例](Ternary/KolkwitziaBlendClassic.lean)。

## 二色常数的精确分解（[附录 BWU](paper/kolkwitziavolume.tex)）

用[色数幂次公式](Ternary/KolkwitziaVolumeTable.lean)证明[二色精确系数](Ternary/KolkwitziaVolumeExact.lean)。

## 三行超饱和不等式（[附录 BWT](paper/kolkwitziaproportion.tex)）

用[三行超饱和估计](Ternary/KolkwitziaProportionThree.lean)证明[系数正性](Ternary/KolkwitziaProportionPositive.lean)。

## 固定首行的费用（[附录 BWS](paper/kolkwitziauniform.tex)）

用[两行估计](Ternary/KolkwitziaUniformTwo.lean)证明[冻结首行的代价](Ternary/KolkwitziaUniformPrefix.lean)。

## 保留收益函数的添行引理（[附录 BWR](paper/kolkwitziacash.tex)）

用[通用添行引理](Ternary/KolkwitziaCashLift.lean)证明[末对给出的输入](Ternary/KolkwitziaCashLast.lean)。

## 逐词纤维估计的平均化（[附录 BWQ](paper/kolkwitziadual.tex)）

用[纤维矩估计](Ternary/KolkwitziaDualAverage.lean)证明[消去抽样词总数](Ternary/KolkwitziaDualCancel.lean)。

## 任意收益的配对抽样（[附录 BWP](paper/kolkwitziapaid.tex)）

用[首行展开](Ternary/KolkwitziaPaidFirst.lean)证明[正向抽样精确因子](Ternary/KolkwitziaPaidCount.lean)。

## 末行的逐词估计（[附录 BWO](paper/kolkwitziatail.tex)）

用[末行平方界](Ternary/KolkwitziaTailPoint.lean)证明[无限制二元行表示](Ternary/KolkwitziaTailRow.lean)。

## 共同记录不再放大抽样宽度（[附录 BWN](paper/kolkwitziapair.tex)）

用[严格签名门槛](Ternary/KolkwitziaPairSurplus.lean)证明[共同碰撞的补偿](Ternary/KolkwitziaPairShared.lean)。

## 所有首位共享一次碰撞（[附录 BWM](paper/kolkwitziacharge.tex)）

用[共同表投影](Ternary/KolkwitziaChargeProject.lean)证明[每个首位均有中行对](Ternary/KolkwitziaChargeEach.lean)。

## 四个位置的联合费用（[附录 BWL](paper/kolkwitziabound.tex)）

用[四位置签名预算](Ternary/KolkwitziaBoundPairs.lean)证明[中行对总预算](Ternary/KolkwitziaBoundMiddle.lean)。

## 成功首位的签名上界（[附录 BWK](paper/kolkwitziasum.tex)）

用[筛后签名碰撞](Ternary/KolkwitziaSumShort.lean)证明[含配对项的上界](Ternary/KolkwitziaSumCap.lean)。

## 把筛选后的标签重新组合（[附录 BWJ](paper/kolkwitziaselect.tex)）

用[固定性继承](Ternary/KolkwitziaSelectFixed.lean)证明[筛后向量一致性](Ternary/KolkwitziaSelectBundle.lean)。

## 筛选首行位置（[附录 BWI](paper/kolkwitziasubset.tex)）

用[筛选长度和总和](Ternary/KolkwitziaSubsetFilter.lean)证明[筛后对费用单调性](Ternary/KolkwitziaSubsetForward.lean)。

## 按位置对计费（[附录 BWH](paper/kolkwitziabridge.tex)）

用[正向对求和换序](Ternary/KolkwitziaBridgeExchange.lean)证明[仿射成本界](Ternary/KolkwitziaBridgeCount.lean)。

## 逐首位计数的对照界（[附录 BWG](paper/kolkwitzialayer.tex)）

用[单首位碰撞估计](Ternary/KolkwitziaLayerSingle.lean)证明[全部首位的总费用](Ternary/KolkwitziaLayerHeads.lean)。

## 受限求和的线性（[附录 BWF](paper/kolkwitziarecord.tex)）

用[受限单调性与可加性](Ternary/KolkwitziaRecordRestrict.lean)证明[换序和放宽限制](Ternary/KolkwitziaRecordWhole.lean)。

## 两个标签换取一对中行位置（[附录 BWE](paper/kolkwitziaentry.tex)）

用[同记录重建](Ternary/KolkwitziaEntryMatch.lean)证明[可收费的中行位置对](Ternary/KolkwitziaEntryPay.lean)。

## 共同可行的末行字母（[附录 BWD](paper/kolkwitziawinner.tex)）

用[共同可行字母计数](Ternary/KolkwitziaWinnerSupport.lean)证明[沿末行的标签一致性](Ternary/KolkwitziaWinnerAgreement.lean)。

## 末行的自动一致性（[附录 BWC](paper/kolkwitziacommon.tex)）

用[末行路径刻画](Ternary/KolkwitziaCommonPaths.lean)证明[自动满足的避点一致性](Ternary/KolkwitziaCommonOmission.lean)。

## 限制末行的两个字母（[附录 BWB](paper/kolkwitziaequal.tex)）

用[受限末行对计数](Ternary/KolkwitziaEqualPairs.lean)证明[合格字母中的同表对下界](Ternary/KolkwitziaEqualShared.lean)。

## 同色碰撞计数（[附录 BWA](paper/kolkwitziasquare.tex)）

用[二阶矩不等式](Ternary/KolkwitziaSquareMean.lean)证明[带权同色对下界](Ternary/KolkwitziaSquareColour.lean)。

## 色类的两种加权计数（[附录 BVZ](paper/kolkwitziascore.tex)）

用[带权分桶](Ternary/KolkwitziaScoreBucket.lean)证明[总量与平方和公式](Ternary/KolkwitziaScoreProfile.lean)。

## 色表去重（[附录 BVY](paper/kolkwitziapalette.tex)）

用[无重复色表](Ternary/KolkwitziaPaletteDistill.lean)证明[单点筛选恒等式](Ternary/KolkwitziaPalettePoint.lean)。

## 读取中行标签表（[附录 BVX](paper/kolkwitzialookup.tex)）

用[中行记录](Ternary/KolkwitziaLookupTable.lean)证明[逐项一致性](Ternary/KolkwitziaLookupApply.lean)。

## 三行共享表（[附录 BVW](paper/kolkwitziaarrows.tex)）

用[有向位置表](Ternary/KolkwitziaArrowsList.lean)证明[不同取值的覆盖](Ternary/KolkwitziaArrowsValues.lean)。

## 所有共同标记盒对的加性平衡（[附录 BVV](paper/jasmineglobal.tex)）

用[单一尾部条件下的频数界](Ternary/JasmineGlobalFrequency.lean)证明[有界重数时的指数例外界](Ternary/JasmineGlobalCapped.lean)。

## 把间隙换成维数比例（[附录 BVU](paper/jasminetransfer.tex)）

用[参数同时取整](Ternary/JasmineTransferChoose.lean)证明[按维数归一的严格容差](Ternary/JasmineTransferTranslate.lean)。

## 同时控制舍入误差和反向定价（[附录 BVT](paper/jasminemargin.tex)）

用[整数舍入余量](Ternary/JasmineMarginReserve.lean)证明[两条联合费用约束](Ternary/JasmineMarginMargin.lean)。

## 选择整数偏置以覆盖全部维数（[附录 BVS](paper/jasminerounding.tex)）

用[整除区间](Ternary/JasmineRoundingCeiling.lean)证明[统一偏置尺度](Ternary/JasmineRoundingWidth.lean)。

## 零尾部与非零尾部使用同一尺度（[附录 BVR](paper/jasminedensity.tex)）

用[给定二进阈值](Ternary/JasmineDensityCap.lean)证明[尾部为空时的结论](Ternary/JasmineDensityLight.lean)。

## 只要求一个给定阈值后的稀疏性（[附录 BVQ](paper/jasmineexponent.tex)）

用[单阈值条件的推论](Ternary/JasmineExponentSparse.lean)证明[显式二进尺度](Ternary/JasmineExponentDyadic.lean)。

## 一次性吸收双向预留项（[附录 BVP](paper/jasminesparse.tex)）

用[支付两个方向的误差](Ternary/JasmineSparsePayment.lean)证明[消去正费用](Ternary/JasmineSparseCancel.lean)。

## 大偏离迫使每个尺度都保留重窗质量（[附录 BVO](paper/jasminedense.tex)）

用[双阈值尾部放大定理](Ternary/JasmineDenseJoint.lean)证明[整数根形式](Ternary/JasmineDenseRead.lean)。

## 全部有序盒对的共同例外集（[附录 BVN](paper/jasminejoint.tex)）

用[检测有序盒对的偏离](Ternary/JasmineJointFailure.lean)证明[窗口并集上界](Ternary/JasmineJointUnion.lean)。

## 反向费用只能占据剩余轴（[附录 BVM](paper/jasminebound.tex)）

用[不交的计费轴](Ternary/JasmineBoundLimit.lean)证明[对两个方向通用的反向价格](Ternary/JasmineBoundRows.lean)。

## 异色与支撑变化的两个相反方向（[附录 BVL](paper/jasminelaw.tex)）

用[正间隙方向检验](Ternary/JasmineLawExcess.lean)证明[两个违规方向互不相交](Ternary/JasmineLawPartition.lean)。

## 先相加再取幂的双向估计（[附录 BVK](paper/jasminelower.tex)）

用[叠加两个方向的递推](Ternary/JasmineLowerAdd.lean)证明[一次性尾部比较](Ternary/JasmineLowerMixed.lean)。

## 用两个不同的重数门槛支付两张表（[附录 BVJ](paper/jasminereach.tex)）

用[同一份标记名单的联合收据](Ternary/JasmineReachSplit.lean)证明[双阈值总和](Ternary/JasmineReachSum.lean)。

## 联合计数两张互斥的有向表（[附录 BVI](paper/jasminesurface.tex)）

用[不交的实际出现项](Ternary/JasmineSurfaceDisjoint.lean)证明[第二个更高阈值](Ternary/JasmineSurfaceTwo.lean)。

## 从一个有向间隙推出各尺度重窗质量（[附录 BVH](paper/jasminelift.tex)）

用[有向尾部放大定理](Ternary/JasmineLiftDirected.lean)证明[线性门槛形式](Ternary/JasmineLiftThreshold.lean)。

## 只统计重窗中的实际标记量（[附录 BVG](paper/jasmineraise.tex)）

用[零尾部检验](Ternary/JasmineRaiseWeight.lean)证明[重窗标记量对高度数计数的控制](Ternary/JasmineRaiseDominance.lean)。

## 由无自环得到的严格重数门槛（[附录 BVF](paper/jasminenext.tex)）

用[严格的度数界](Ternary/JasmineNextStrict.lean)证明[总标记数的截断](Ternary/JasmineNextCount.lean)。

## 按窗口计费而不重复索取（[附录 BVE](paper/jasminebudget.tex)）

用[有出邻居的标记](Ternary/JasmineBudgetIncident.lean)证明[含边窗口的总数](Ternary/JasmineBudgetWindows.lean)。

## 可选择阈值的线性推论（[附录 BVD](paper/jasmineproduct.tex)）

用[两个计数的单调性](Ternary/JasmineProductCompare.lean)证明[给定根尺度的线性判据](Ternary/JasmineProductRead.lean)。

## 同一张表上的全部度数阈值（[附录 BVC](paper/jasminegrowth.tex)）

用[逐行尾界](Ternary/JasmineGrowthCollection.lean)证明[仅用维数的尾界](Ternary/JasmineGrowthDimension.lean)。

## 实际度数满足的统一递推（[附录 BVB](paper/jasminetotal.tex)）

用[实际度数的递推](Ternary/JasmineTotalActual.lean)证明[统一预留预算](Ternary/JasmineTotalRegular.lean)。

## 按实际单元素侧数量付费（[附录 BVA](paper/jasminecollect.tex)）

用[单元素侧的实际预算](Ternary/JasmineCollectBudget.lean)证明[逐盒选择方向后的总和](Ternary/JasmineCollectCollect.lean)。

## 有向关系与实际标记度数（[附录 BUZ](paper/jasminequota.tex)）

用[实测度数增量](Ternary/JasmineQuotaRow.lean)证明[按参照盒分行重排](Ternary/JasmineQuotaCollection.lean)。

## 尾部的有限幂律（[附录 BUY](paper/jasminerelease.tex)）

用[截断量的累积增长](Ternary/JasmineReleaseFlow.lean)证明[首尾阈值比较](Ternary/JasmineReleaseTail.lean)。

## 在所有整数阈值上逐级累积（[附录 BUX](paper/jasminepay.tex)）

用[单步幂估计](Ternary/JasminePayPower.lean)证明[逐整数阈值的无损迭代](Ternary/JasminePayInduct.lean)。

## 把固定误差纳入势函数（[附录 BUW](paper/jasminedrift.tex)）

用[线性预留界](Ternary/JasmineDriftPotential.lean)证明[精确势增量](Ternary/JasmineDriftStep.lean)。

## 带线性预留项的单行递推（[附录 BUV](paper/jasminecut.tex)）

用[代数消元](Ternary/JasmineCutCombine.lean)证明[单参照盒的递推约束](Ternary/JasmineCutRatio.lean)。

## 尾部计数就是截断量的一阶差（[附录 BUU](paper/jasmineprice.tex)）

用[截断计数之差](Ternary/JasminePriceCap.lean)证明[联合收支界](Ternary/JasminePriceSum.lean)。

## 有向间隙与超额事件（[附录 BUT](paper/jasminesignal.tex)）

用[配额增量](Ternary/JasmineSignalEdge.lean)证明[双分支局部比较](Ternary/JasmineSignalLocal.lean)。

## 按实际入选项收取附加费（[附录 BUS](paper/jasmineshift.tex)）

用[逐项附加费](Ternary/JasmineShiftAdditive.lean)证明[截断后的费用界](Ternary/JasmineShiftCapped.lean)。

## 截断切换与指数误差（[附录 BUR](paper/jasminescale.tex)）

用[实际截断用量](Ternary/JasmineScaleSummed.lean)证明[局部化的切换不等式](Ternary/JasmineScaleLocalized.lean)。

## 只对例外窗口预付全额费用（[附录 BUQ](paper/jasminetail.tex)）

用[端点个数上界](Ternary/JasmineTailDegree.lean)证明[保留实际用量的漂移界](Ternary/JasmineTailDrift.lean)。

## 任一端点方向上的指数界（[附录 BUP](paper/jasmineescape.tex)）

用[任一方向尾界](Ternary/JasmineEscapeSingle.lean)证明[统一的维数尺度](Ternary/JasmineEscapeWindow.lean)。

## 消去单元素侧权重（[附录 BUO](paper/jasminetilt.tex)）

用[清除单轴权因子](Ternary/JasmineTiltClearing.lean)证明[消去归一化预算](Ternary/JasmineTiltCancel.lean)。

## 大偏差窗口的定向计数（[附录 BUN](paper/jasminechance.tex)）

用[逐点单侧检验](Ternary/JasmineChanceDeviation.lean)证明[整盒上的检验和](Ternary/JasmineChanceSum.lean)。

## 任意盒标记域上的精确指数矩（[附录 BUM](paper/jasminewalk.tex)）

用[端点分数和](Ternary/JasmineWalkMass.lean)证明[无分母指数矩](Ternary/JasmineWalkExact.lean)。

## 一个标记立方体上的两类端点（[附录 BUL](paper/jasminecensus.tex)）

用[互补端点计数](Ternary/JasmineCensusBranches.lean)证明[逐轴偏置分数和](Ternary/JasmineCensusFace.lean)。

## 整数形式的偏置倍率（[附录 BUK](paper/jasminecoin.tex)）

用[双端点付费](Ternary/JasmineCoinPayment.lean)证明[单侧偏离时的收益](Ternary/JasmineCoinExchange.lean)。

## 比较偏置收益与归一化支出（[附录 BUJ](paper/jasminepower.tex)）

用[总归一化界](Ternary/JasminePowerRaise.lean)证明[定向位移带来的指数增益](Ternary/JasminePowerForward.lean)。

## 末尾不完整分段的偏置成本（[附录 BUI](paper/jasmineblock.tex)）

用[单段控制](Ternary/JasmineBlockUnit.lean)证明[含末尾短段的乘积上界](Ternary/JasmineBlockSerial.lean)。

## 端点偏置的倍率与代价（[附录 BUH](paper/jasminebase.tex)）

用[偏置倍增](Ternary/JasmineBaseDouble.lean)证明[平方权重归一化](Ternary/JasmineBaseBudget.lean)。

## 两条切线与重数尾部问题（[附录 BUG](paper/jasmineseed.tex)）

用[幂差下界](Ternary/JasmineSeedGain.lean)证明[幂差的配套上界](Ternary/JasmineSeedCost.lean)。

## 任意盒表在平方根尺度上的双向可比性（[附录 BUF](paper/iberispair.tex)）

用[同时双向比较](Ternary/IberisPairSimultaneous.lean)证明[统一的平方根分辨尺度](Ternary/IberisPairRoot.lean)。

## 加入共同的正分辨尺度（[附录 BUE](paper/iberislimit.tex)）

用[加入同一尺度的代价](Ternary/IberisLimitCompare.lean)证明[同时可比性](Ternary/IberisLimitUniform.lean)。

## 双向比较的分位数表达（[附录 BUD](paper/iberismeasure.tex)）

用[对称例外界](Ternary/IberisMeasureAll.lean)证明[分位数形式](Ternary/IberisMeasureScale.lean)。

## 支撑对称差与异色的比较（[附录 BUC](paper/iberisaxis.tex)）

用[双向位移](Ternary/IberisAxisDistance.lean)证明[无需排序的比较](Ternary/IberisAxisUnordered.lean)。

## 联立费用与秩差估计（[附录 BUB](paper/iberiscompare.tex)）

用[缩放后的二次界](Ternary/IberisCompareQuadratic.lean)证明[统一例外集](Ternary/IberisCompareCombined.lean)。

## 秩差尾界不乘盒对数（[附录 BUA](paper/iberisdistortion.tex)）

用[共同半径条件](Ternary/IberisDistortionRadius.lean)证明[全部盒对的二次尾界](Ternary/IberisDistortionCost.lean)。

## 任一异常覆盖者只收一次（[附录 BTZ](paper/iberiscount.tex)）

用[单见证支付](Ternary/IberisCountPayment.lean)证明[二阶矩上界](Ternary/IberisCountVariance.lean)。

## 全表的读数能量（[附录 BTY](paper/iberisenergy.tex)）

用[交换标记求和](Ternary/IberisEnergySum.lean)证明[总能量恒等式](Ternary/IberisEnergyTotal.lean)。

## 同一窗口中的两个读数（[附录 BTX](paper/iberisdrift.tex)）

用[单个读数偏差](Ternary/IberisDriftImbalance.lean)证明[两个秩之差](Ternary/IberisDriftTwo.lean)。

## 从同一窗口读出星号数（[附录 BTW](paper/iberisstars.tex)）

用[端点指示量](Ternary/IberisStarsReading.lean)证明[共有的星号读数](Ternary/IberisStarsRank.lean)。

## 同时处理全部位移尺度（[附录 BTV](paper/iberisguard.tex)）

用[两个严格比较式](Ternary/IberisGuardPair.lean)证明[统一双向结论](Ternary/IberisGuardTogether.lean)。

## 两种符号合计的尾界（[附录 BTU](paper/iberissigns.tex)）

用[联合事件](Ternary/IberisSignsEither.lean)证明[倒数尾界](Ternary/IberisSignsTail.lean)。

## 只有一个次序起决定作用（[附录 BTT](paper/iberisregular.tex)）

用[正向较严次序](Ternary/IberisRegularForward.lean)证明[反向较严次序](Ternary/IberisRegularBackward.lean)。

## 每个方向只付一次尾部费用（[附录 BTS](paper/iberissimple.tex)）

用[有限系数](Ternary/IberisSimpleFinite.lean)证明[倒数尾界](Ternary/IberisSimpleClean.lean)。

## 两端分别采用实际反向费用（[附录 BTR](paper/iberisjoint.tex)）

用[双端比较](Ternary/IberisJointOrder.lean)证明[合格邻接图](Ternary/IberisJointSelect.lean)。

## 不设反向费用上限的图定理（[附录 BTQ](paper/iberiswhole.tex)）

用[变化损失下的图费用](Ternary/IberisWholeGraph.lean)证明[仅以维数限定的版本](Ternary/IberisWholeUniform.lean)。

## 每行可独立选择方向（[附录 BTP](paper/iberistrust.tex)）

用[归一化锚点费用](Ternary/IberisTrustAnchor.lean)证明[方向可变的图预算](Ternary/IberisTrustBudget.lean)。

## 原伙伴顺序也适用（[附录 BTO](paper/iberisledger.tex)）

用[损失的维数上界](Ternary/IberisLedgerDimension.lean)证明[无序度数不等式](Ternary/IberisLedgerReturn.lean)。

## 保留实际反向费用（[附录 BTN](paper/iberiscarry.tex)）

用[零价起点](Ternary/IberisCarryInitial.lean)证明[贯穿全部价格层的预算](Ternary/IberisCarryThrough.lean)。

## 按反向损失收费（[附录 BTM](paper/iberisinterest.tex)）

用[两方向费用截取](Ternary/IberisInterestSignal.lean)证明[共用的漂移项](Ternary/IberisInterestDrift.lean)。

## 锚点两条精确更新规则（[附录 BTL](paper/iberisbudget.tex)）

用[锚点全表变化](Ternary/IberisBudgetWhole.lean)证明[保留前缀的对应变化](Ternary/IberisBudgetRetained.lean)。

## 所有窗口共用一个伙伴顺序（[附录 BTK](paper/iberissort.tex)）

用[按价的局部更新](Ternary/IberisSortFilter.lean)证明[恢复原度数](Ternary/IberisSortEnd.lean)。

## 汇总相对价格下限（[附录 BTJ](paper/iberisselect.tex)）

用[两项费用](Ternary/IberisSelectCost.lean)证明[汇总门槛](Ternary/IberisSelectFloor.lean)。

## 标记子立方体上的两种度数（[附录 BTI](paper/iberisanchor.tex)）

用[两种度数](Ternary/IberisAnchorDegrees.lean)证明[锚点额度](Ternary/IberisAnchorCeiling.lean)。

## 一次性吸收所有反向费用（[附录 BTH](paper/iberisaccount.tex)）

用[转入上一步的结余](Ternary/IberisAccountIncrement.lean)证明[全价格不等式](Ternary/IberisAccountSweep.lean)。

## 保留已用额度的费用势（[附录 BTG](paper/iberisrolling.tex)）

用[费用势](Ternary/IberisRollingSavings.lean)证明[保留实用额度的上界](Ternary/IberisRollingPay.lean)。

## 将反向损失纳入门槛（[附录 BTF](paper/iberisamount.tex)）

用[逐项费用求和](Ternary/IberisAmountLinear.lean)证明[同步截断不等式](Ternary/IberisAmountCurve.lean)。

## 两个节省量的同步变化（[附录 BTE](paper/iberisquota.tex)）

用[全表节省量](Ternary/IberisQuotaDrop.lean)证明[两种同步更新](Ternary/IberisQuotaQuota.lean)。

## 追加同价层的保留费用（[附录 BTD](paper/iberisprefix.tex)）

用[定价前缀费用](Ternary/IberisPrefixFlat.lean)证明[追加后的精确变化](Ternary/IberisPrefixAppend.lean)。

## 最终层恢复出现次数（[附录 BTC](paper/iberisfinal.tex)）

用[每个出现项的增量](Ternary/IberisFinalCons.lean)证明[末层恢复原长度](Ternary/IberisFinalLength.lean)。

## 先筛选与先排列等价（[附录 BTB](paper/iberisweave.tex)）

用[交换两个筛选](Ternary/IberisWeaveCommute.lean)证明[选择后保序](Ternary/IberisWeaveSublist.lean)。

## 按反向费用统一排序（[附录 BTA](paper/iberisorder.tex)）

用[逐层列出原表](Ternary/IberisOrderSlices.lean)证明[累计资格判据](Ternary/IberisOrderMembership.lean)。

## 临界盒对的平方根分离（[附录 BSZ](paper/hyacinthbalance.tex)）

用[二进制门槛](Ternary/HyacinthBalanceDyadic.lean)证明[对角位移尺度](Ternary/HyacinthBalanceLimit.lean)。

## 显式线性尺度（[附录 BSY](paper/hyacinthlimit.tex)）

用[整数取整费用](Ternary/HyacinthLimitWidth.lean)证明[显式线性尺度](Ternary/HyacinthLimitSquare.lean)。

## 按给定尺度取整（[附录 BSX](paper/hyacinthratio.tex)）

用[精确价格判据](Ternary/HyacinthRatioExact.lean)证明[一个单位的取整余量](Ternary/HyacinthRatioCeiling.lean)。

## 支撑位移的线性代价（[附录 BSW](paper/hyacinthgeometry.tex)）

用[缩放的指数余项](Ternary/HyacinthGeometryNoise.lean)证明[线性位移费用](Ternary/HyacinthGeometrySurface.lean)。

## 保留完整指数尾项（[附录 BSV](paper/hyacinthseparation.tex)）

用[两个事件的并集](Ternary/HyacinthSeparationUnion.lean)证明[保留两个系数的有限界](Ternary/HyacinthSeparationFinite.lean)。

## 近半相交迫使触发边（[附录 BSU](paper/hyacinthlocal.tex)）

用[严格异色下限](Ternary/HyacinthLocalHigh.lean)证明[普通失败窗口中的含边图](Ternary/HyacinthLocalChoice.lean)。

## 单侧检验决定双向触发（[附录 BST](paper/hyacinthsuppress.tex)）

用[对称触发界](Ternary/HyacinthSuppressConflict.lean)证明[仅检验较严的一端](Ternary/HyacinthSuppressOrder.lean)。

## 两个方向同时触发（[附录 BSS](paper/hyacinthunion.tex)）

用[两端触发条件](Ternary/HyacinthUnionDouble.lean)证明[无环对称图及行约束](Ternary/HyacinthUnionLaw.lean)。

## 任意盒表的对称图定理（[附录 BSR](paper/hyacinthsieve.tex)）

用[统一行预算](Ternary/HyacinthSieveConstant.lean)证明[有限系数](Ternary/HyacinthSieveArbitrary.lean)。

## 逐行费用的全局并集界（[附录 BSQ](paper/hyacinthprice.tex)）

用[汇总预算](Ternary/HyacinthPriceCombine.lean)证明[逐行计费的并集界](Ternary/HyacinthPriceSpend.lean)。

## 逐锚点选择方向和价格（[附录 BSP](paper/hyacinthcharter.tex)）

用[单方向围栏](Ternary/HyacinthCharterFence.lean)证明[逐行预算](Ternary/HyacinthCharterBudget.lean)。

## 每行的费用下限（[附录 BSO](paper/hyacinthselective.tex)）

用[截断费用下限](Ternary/HyacinthSelectiveFloor.lean)证明[筛选行不等式](Ternary/HyacinthSelectiveSelected.lean)。

## 将窗口求和改为锚点求和（[附录 BSN](paper/hyacinthsampling.tex)）

用[可交换筛选](Ternary/HyacinthSamplingUnfold.lean)证明[锚点展开](Ternary/HyacinthSamplingSwap.lean)。

## 从截断度数到含边窗口总数（[附录 BSM](paper/hyacinthreceipt.tex)）

用[有限变换](Ternary/HyacinthReceiptTransform.lean)证明[与表长无关的推论](Ternary/HyacinthReceiptUnweighted.lean)。

## 无需选定代表的见证事件（[附录 BSL](paper/hyacinthincident.tex)）

用[含边窗口支付](Ternary/HyacinthIncidentEvent.lean)证明[总量不等式](Ternary/HyacinthIncidentWindows.lean)。

## 标记图的度数统计（[附录 BSK](paper/hyacinthvertex.tex)）

用[窗口度数分布](Ternary/HyacinthVertexObserved.lean)证明[总统计量的线性](Ternary/HyacinthVertexLinear.lean)。

## 图含边的倒数证书（[附录 BSJ](paper/hyacinthpopulation.tex)）

用[固定度数求和](Ternary/HyacinthPopulationPortion.lean)证明[含边图的整单位支付](Ternary/HyacinthPopulationFull.lean)。

## 活跃行必然漏掉锚点（[附录 BSI](paper/hyacinthparticipants.tex)）

用[缺失自身](Ternary/HyacinthParticipantsMissing.lean)证明[等份下界](Ternary/HyacinthParticipantsPay.lean)。

## 删去孤点不改变邻接行（[附录 BSH](paper/hyacinthneighbour.tex)）

用[反向边](Ternary/HyacinthNeighbourReverse.lean)证明[行表不变](Ternary/HyacinthNeighbourDelete.lean)。

## 在出现次数上构图（[附录 BSG](paper/hyacinthrow.tex)）

用[行筛选](Ternary/HyacinthRowGraph.lean)证明[正度判据](Ternary/HyacinthRowDegree.lean)。

## 有限系数的最优性（[附录 BSF](paper/hyacinthledger.tex)）

用[等号递推](Ternary/HyacinthLedgerSaturated.lean)证明[精确极值分布](Ternary/HyacinthLedgerOptimal.lean)。

## 同时填满全部截断（[附录 BSE](paper/hyacinthaverage.tex)）

用[显式整数分布](Ternary/HyacinthAveragePrice.lean)证明[逐层取等](Ternary/HyacinthAverageEquality.lean)。

## 无对数损失的全截断积分（[附录 BSD](paper/hyacinthintegral.tex)）

用[联合归纳](Ternary/HyacinthIntegralEvery.lean)证明[有限倒数界](Ternary/HyacinthIntegralFinal.lean)。

## 任意线性统计量（[附录 BSC](paper/hyacinthprofile.tex)）

用[零点线性](Ternary/HyacinthProfileSum.lean)证明[汇总交换式](Ternary/HyacinthProfileExchange.lean)。

## 截断求和的二次势（[附录 BSB](paper/hyacinthidentity.tex)）

用[二次势](Ternary/HyacinthIdentityBound.lean)证明[单步递推](Ternary/HyacinthIdentityStep.lean)。

## 过界度数的精确交换（[附录 BSA](paper/hyacinthshell.tex)）

用[边界票价](Ternary/HyacinthShellBoundary.lean)证明[逐项恒等式](Ternary/HyacinthShellEach.lean)。

## 同一边界的两种截断（[附录 BRZ](paper/hyacinthatom.tex)）

用[同时截断](Ternary/HyacinthAtomCutoff.lean)证明[唯一过界度数](Ternary/HyacinthAtomJump.lean)。

## 度数的整数计价（[附录 BRY](paper/hyacinthscale.tex)）

用[公分母](Ternary/HyacinthScaleCommon.lean)证明[正的整除票值](Ternary/HyacinthScaleRecover.lean)。

## 临界盒对的双元素侧支撑分离（[附录 BRX](paper/gentiantailwind.tex)）

用[同时分离条件](Ternary/GentianTailwindSimultaneous.lean)证明[显式四次方根尺度](Ternary/GentianTailwindSurface.lean)。

## 去除辅助平方根参数（[附录 BRW](paper/gentianloss.tex)）

用[辅助尺度约束](Ternary/GentianLossWindow.lean)证明[去掉均方根参数的临界带估计](Ternary/GentianLossFree.lean)。

## 临界带窗口总量（[附录 BRV](paper/gentianflex.tex)）

用[整个临界带的估计](Ternary/GentianFlexScale.lean)证明[平方根整数尺度](Ternary/GentianFlexRoot.lean)。

## 接近双元素侧秩一半的临界带（[附录 BRU](paper/gentianthreshold.tex)）

用[有向临界带条件](Ternary/GentianThresholdRim.lean)证明[吸收支撑变化的费用](Ternary/GentianThresholdBridge.lean)。

## 只用双元素侧的同时检测（[附录 BRT](paper/gentiancouple.tex)）

用[仅含双元素侧的亏损判据](Ternary/GentianCoupleLicense.lean)证明[统一例外量](Ternary/GentianCoupleGeneral.lean)。

## 显式整数定价（[附录 BRS](paper/gentiantilt.tex)）

用[二次指数](Ternary/GentianTiltPower.lean)证明[统一费用上限](Ternary/GentianTiltPrice.lean)。

## 配平两类例外费用（[附录 BRR](paper/gentianexcess.tex)）

用[双倍截取尺度](Ternary/GentianExcessFunding.lean)证明[吸收指数例外项](Ternary/GentianExcessBudget.lean)。

## 双元素侧检测的有限代价（[附录 BRQ](paper/gentianrange.tex)）

用[指数例外项](Ternary/GentianRangeFirst.lean)证明[两种费用的联合估计](Ternary/GentianRangeSecond.lean)。

## 合并指数倾斜与有向切换（[附录 BRP](paper/gentiantest.tex)）

用[仅含双元素侧的条件](Ternary/GentianTestTest.lean)证明[指数计费或切换计费的二择一](Ternary/GentianTestAlternative.lean)。

## 同一个价格控制两个方向（[附录 BRO](paper/gentianclash.tex)）

用[两种损失的识别](Ternary/GentianClashConflict.lean)证明[双向信号的共同费用](Ternary/GentianClashParallel.lean)。

## 无覆盖假设的双向损失估计（[附录 BRN](paper/gentiancover.tex)）

用[任意名单的事件界](Ternary/GentianCoverUnrestricted.lean)证明[仅含维数的版本](Ternary/GentianCoverUniform.lean)。

## 窗口事件的汇总（[附录 BRM](paper/gentianvolume.tex)）

用[事件并集次可加性](Ternary/GentianVolumeWindow.lean)证明[逐窗费用的总和](Ternary/GentianVolumeCount.lean)。

## 重窗只付一次（[附录 BRL](paper/gentiansignal.tex)）

用[高低重数两种情形](Ternary/GentianSignalThreshold.lean)证明[不按见证数重复收费](Ternary/GentianSignalUnit.lean)。

## 有向盒对信号（[附录 BRK](paper/gentianmarks.tex)）

用[正损失见证](Ternary/GentianMarksWitness.lean)证明[低重数时的支付](Ternary/GentianMarksPayment.lean)。

## 按参照盒求和（[附录 BRJ](paper/gentianscope.tex)）

用[按参照盒名单求和](Ternary/GentianScopeTogether.lean)证明[全体标记的预算](Ternary/GentianScopeAll.lean)。

## 标记总量的计数（[附录 BRI](paper/gentianselect.tex)）

用[标记名单长度](Ternary/GentianSelectMarks.lean)证明[全部标记的总质量](Ternary/GentianSelectTotal.lean)。

## 可见伙伴的收费（[附录 BRH](paper/gentiancost.tex)）

用[筛选后的反向预算](Ternary/GentianCostBill.lean)证明[多一个标记时的可见性](Ternary/GentianCostOwner.lean)。

## 每个参照盒的合格名单（[附录 BRG](paper/gentianfilter.tex)）

用[预先筛选伙伴](Ternary/GentianFilterEligible.lean)证明[筛选后的严格长度界](Ternary/GentianFilterSwap.lean)。

## 扣除参照盒自己（[附录 BRF](paper/gentianbalance.tex)）

用[对角项为零](Ternary/GentianBalanceDiagonal.lean)证明[为伙伴多留一个名额](Ternary/GentianBalanceStrict.lean)。

## 单个参照盒上的统一上界（[附录 BRE](paper/gentianceiling.tex)）

用[吸收漂移](Ternary/GentianCeilingJoint.lean)证明[单个参照盒的限额不等式](Ternary/GentianCeilingUniform.lean)。

## 消除截断漂移（[附录 BRD](paper/gentiandrift.tex)）

用[积分后的二次界](Ternary/GentianDriftSum.lean)证明[平方根漂移界](Ternary/GentianDriftEstimate.lean)。

## 截断长度的中心化（[附录 BRC](paper/gentiansquare.tex)）

用[截断量的中心化](Ternary/GentianSquareProduct.lean)证明[逐点漂移界](Ternary/GentianSquareLocal.lean)。

## 按单元素侧计方差（[附录 BRB](paper/gentianvariance.tex)）

用[单元素侧个数](Ternary/GentianVarianceNumber.lean)证明[有向度差的精确二阶矩](Ternary/GentianVarianceExact.lean)。

## 二次项相消（[附录 BRA](paper/gentianenergy.tex)）

用[自然数平方差表示](Ternary/GentianEnergySquare.lean)证明[成对切片的二次项相消](Ternary/GentianEnergyPairing.lean)。

## 两个方向的一阶矩（[附录 BQZ](paper/gentiancombine.tex)）

用[方向度数增量](Ternary/GentianCombineIncrement.lean)证明[均值相消](Ternary/GentianCombineCancel.lean)。

## 统一反向预算（[附录 BQY](paper/gentianlift.tex)）

用[双向收支](Ternary/GentianLiftInside.lean)证明[反向损失受限的界](Ternary/GentianLiftBound.lean)。

## 有向切换定理（[附录 BQX](paper/gentianorder.tex)）

用[两个首端的联合不等式](Ternary/GentianOrderCrossing.lean)证明[任意伙伴名单的有向切换](Ternary/GentianOrderGlobal.lean)。

## 两种得分在切片上的积分（[附录 BQW](paper/gentiantail.tex)）

用[出向面求和](Ternary/GentianTailForward.lean)证明[入向面求和](Ternary/GentianTailBackward.lean)。

## 拆分第一坐标的费用（[附录 BQV](paper/gentiansplit.tex)）

用[离开分数的分解](Ternary/GentianSplitCharge.lean)证明[进入分数的同型分解](Ternary/GentianSplitReturn.lean)。

## 整窗的进出分数（[附录 BQU](paper/gentianhead.tex)）

用[有向坐标和](Ternary/GentianHeadSigns.lean)证明[零维起点](Ternary/GentianHeadAccounts.lean)。

## 保序投影下的可加性（[附录 BQT](paper/gentianproject.tex)）

用[映射与前缀的交换](Ternary/GentianProjectPrefix.lean)证明[两种费用的可加性](Ternary/GentianProjectTransfer.lean)。

## 固定切口后的次序（[附录 BQS](paper/gentianshift.tex)）

用[单个切口上的限制](Ternary/GentianShiftRestriction.lean)证明[原顺序下的标记投影](Ternary/GentianShiftOwners.lean)。

## 两个端点上的有向计费（[附录 BQR](paper/gentianbudget.tex)）

用[逐点进出费用](Ternary/GentianBudgetPoint.lean)证明[整条边的不等式](Ternary/GentianBudgetLine.lean)。

## 损失的可能位置（[附录 BQQ](paper/gentianedge.tex)）

用[反端点判别](Ternary/GentianEdgeInactive.lean)证明[整张反端名单损失为零](Ternary/GentianEdgeCancellation.lean)。

## 公共尾部上的有向边（[附录 BQP](paper/gentianmeeting.tex)）

用[筛选前的求和式](Ternary/GentianMeetingSum.lean)证明[两端相同的存活数](Ternary/GentianMeetingCommon.lean)。

## 异色与新增双元素侧（[附录 BQO](paper/gentianchannels.tex)）

用[两种有向损失](Ternary/GentianChannelsAxis.lean)证明[共同存活的逐轴恒等式](Ternary/GentianChannelsView.lean)。

## 存活数相同的名单截断（[附录 BQN](paper/gentiantruncate.tex)）

用[截取后存活数的单调性](Ternary/GentianTruncateResidual.lean)证明[有向限额不等式](Ternary/GentianTruncateLocal.lean)。

## 进入端名单的限额（[附录 BQM](paper/gentianledger.tex)）

用[截取长度](Ternary/GentianLedgerSizing.lean)证明[前缀支付上界](Ternary/GentianLedgerPayment.lean)。

## 单盒标记的总质量（[附录 BQL](paper/gentianweights.tex)）

用[单盒求和的线性性](Ternary/GentianWeightsLinear.lean)证明[常数权重的精确积分](Ternary/GentianWeightsMass.lean)。

## 单个参照盒的定向立方体（[附录 BQK](paper/gentianzone.tex)）

用[二元端点](Ternary/GentianZoneEndpoints.lean)证明[标记面的不交求和](Ternary/GentianZoneSplit.lean)。

## 两个观测空间统一得到指数小的例外（[附录 BQJ](paper/fuchsiacover.tex)）

用[普适标记窗界](Ternary/FuchsiaCoverOverlap.lean)证明[同一尺度的实体点界](Ternary/FuchsiaCoverTernary.lean)。

## 非例外窗上所有实际盒对同时满足约束（[附录 BQI](paper/fuchsiaescape.tex)）

用[两个严格不等式](Ternary/FuchsiaEscapeBoth.lean)证明[非例外窗的充要条件](Ternary/FuchsiaEscapeActive.lean)。

## 两类检测共享一个例外集（[附录 BQH](paper/fuchsiadensity.tex)）

用[先合并两个检出关系](Ternary/FuchsiaDensityMerge.lean)证明[只付一次的例外集](Ternary/FuchsiaDensityJoint.lean)。

## 第二类强制异色：两张侧型表差距大（[附录 BQG](paper/fuchsiaconflict.tex)）

用[侧型偏移量](Ternary/FuchsiaConflictProfiles.lean)证明[无需省略色距离的判据](Ternary/FuchsiaConflictCross.lean)。

## 第一类强制异色：双元素侧距离接近一半（[附录 BQF](paper/fuchsiaradius.tex)）

用[阶数取整](Ternary/FuchsiaRadiusBand.lean)证明[共同标记距离检验](Ternary/FuchsiaRadiusForce.lean)。

## 标记模式下的秩定向（[附录 BQE](paper/fuchsiasymmetry.tex)）

用[秩差带来的收入](Ternary/FuchsiaSymmetrySlope.lean)证明[可交换的见证顺序](Ternary/FuchsiaSymmetryRank.lean)。

## 实际覆盖者的距离缺口（[附录 BQD](paper/fuchsiadistance.tex)）

用[距离阈值的整数形式](Ternary/FuchsiaDistanceWide.lean)证明[两种顺序的共同例外数](Ternary/FuchsiaDistanceOwner.lean)。

## 同一机制适用于任意有序关系（[附录 BQC](paper/fuchsiatransfer.tex)）

用[点事件判据](Ternary/FuchsiaTransferTrit.lean)证明[标记事件判据](Ternary/FuchsiaTransferMark.lean)。

## 三元事件的基数保持（[附录 BQB](paper/fuchsiaphysical.tex)）

用[嵌入后的逆映射](Ternary/FuchsiaPhysicalEmbed.lean)证明[事件基数不变](Ternary/FuchsiaPhysicalCount.lean)。

## 总点数与总标记数不能互换（[附录 BQA](paper/fuchsiaexact.tex)）

用[点观测预算](Ternary/FuchsiaExactVolume.lean)证明[两种全局上界](Ternary/FuchsiaExactCensus.lean)。

## 两种观测的不同总预算（[附录 BPZ](paper/fuchsiaportal.tex)）

用[点观测对角项](Ternary/FuchsiaPortalPoint.lean)证明[标记总量和点观测支撑](Ternary/FuchsiaPortalSum.lean)。

## 允许逐点改选参照（[附录 BPY](paper/fuchsiasample.tex)）

用[每个检出点的一张收据](Ternary/FuchsiaSampleRecord.lean)证明[全局并集估计](Ternary/FuchsiaSampleUniform.lean)。

## 在所有参照位置上合计（[附录 BPX](paper/fuchsiathreshold.tex)）

用[有序收据](Ternary/FuchsiaThresholdBudget.lean)证明[任意参照名单的总和](Ternary/FuchsiaThresholdPool.lean)。

## 不需要为每个点指定唯一见证（[附录 BPW](paper/fuchsiaselect.tex)）

用[任意见证集计费](Ternary/FuchsiaSelectSites.lean)证明[两步粗化](Ternary/FuchsiaSelectLoss.lean)。

## 把盒对费用移到观测点（[附录 BPV](paper/fuchsialocal.tex)）

用[交换求和次序](Ternary/FuchsiaLocalDue.lean)证明[保留任一见证](Ternary/FuchsiaLocalSite.lean)。

## 任意参照盒周围的指数尾界（[附录 BPU](paper/fuchsialedger.tex)）

用[整体预算](Ternary/FuchsiaLedgerCombine.lean)证明[无分母尾界](Ternary/FuchsiaLedgerTail.lean)。

## 有序见证保留重复次数（[附录 BPT](paper/fuchsiacount.tex)）

用[合计收入](Ternary/FuchsiaCountMass.lean)证明[每个入选项的费用](Ternary/FuchsiaCountPick.lean)。

## 盒对交叠的指数级价格（[附录 BPS](paper/fuchsiamultiply.tex)）

用[盒对指数比较](Ternary/FuchsiaMultiplyPrices.lean)证明[达到门槛后消去公因子](Ternary/FuchsiaMultiplyCancel.lean)。

## 局部付款在同一坐标上相乘（[附录 BPR](paper/fuchsiacost.tex)）

用[单轴付款](Ternary/FuchsiaCostProof.lean)证明[资金乘积分解](Ternary/FuchsiaCostRadix.lean)。

## 实际侧面穷尽局部分类（[附录 BPQ](paper/fuchsiatable.tex)）

用[双元素侧的两种配对](Ternary/FuchsiaTableDouble.lean)证明[单元素侧的两种配对](Ternary/FuchsiaTableSparse.lean)。

## 足以偿付的比值表（[附录 BPP](paper/fuchsiablocks.tex)）

用[双元素参照的比值](Ternary/FuchsiaBlocksPair.lean)证明[单元素参照三种收费](Ternary/FuchsiaBlocksSingle.lean)。

## 局部偿付的归一形式（[附录 BPO](paper/fuchsiarecord.tex)）

用[偿付比下界](Ternary/FuchsiaRecordFit.lean)证明[逐轴相乘](Ternary/FuchsiaRecordCarry.lean)。

## 整数收入与支出（[附录 BPN](paper/fuchsiagain.tex)）

用[收入项](Ternary/FuchsiaGainTwo.lean)证明[总支出项](Ternary/FuchsiaGainBills.lean)。

## 按较低秩选择参照盒（[附录 BPM](paper/fuchsiaspread.tex)）

用[按坐标计数](Ternary/FuchsiaSpreadDifference.lean)证明[按双元素侧数定向](Ternary/FuchsiaSpreadDirection.lean)。

## 点观测回到实际交叠（[附录 BPL](paper/fuchsiaoverlap.tex)）

用[消去星号项](Ternary/FuchsiaOverlapPoint.lean)证明[实际点交叠数](Ternary/FuchsiaOverlapSize.lean)。

## 分开记录省略色、侧型和单色冲突（[附录 BPK](paper/fuchsialetters.tex)）

用[两个参照体积](Ternary/FuchsiaLettersSpace.lean)证明[四种互斥坐标差异](Ternary/FuchsiaLettersHead.lean)。

## 共同观测有精确乘积公式（[附录 BPJ](paper/fuchsiaproduct.tex)）

用[三元点的嵌入](Ternary/FuchsiaProductOriginal.lean)证明[共同观测数的乘积公式](Ternary/FuchsiaProductMatch.lean)。

## 点与标记两种观测（[附录 BPI](paper/fuchsiarule.tex)）

用[局部观测位](Ternary/FuchsiaRuleView.lean)证明[交叠恰为一的全局标记](Ternary/FuchsiaRuleMark.lean)。

## 每个参照盒的统一预算（[附录 BPH](paper/fuchsiaadmit.tex)）

用[非负侧面费用](Ternary/FuchsiaAdmitPay.lean)证明[全名单共同预算](Ternary/FuchsiaAdmitSupply.lean)。

## 单位费率的面测试（[附录 BPG](paper/fuchsiarows.tex)）

用[两种非负收费行](Ternary/FuchsiaRowsSchedule.lean)证明[每轴归一化](Ternary/FuchsiaRowsTotal.lean)。

## 严格余量来自分离族折扣（[附录 BPF](paper/fuchsiaprice.tex)）

用[同色异色的两个价格](Ternary/FuchsiaPriceBank.lean)证明[侧面变窄时的代价](Ternary/FuchsiaPriceGap.lean)。

## 大幂的分块控制（[附录 BPE](paper/fuchsiastep.tex)）

用[整块倍增](Ternary/FuchsiaStepGain.lean)证明[单元素异色费用](Ternary/FuchsiaStepCharge.lean)。

## 严格的单盒交叠倾斜（[附录 BPD](paper/fuchsiabasis.tex)）

用[三个二进制尺度](Ternary/FuchsiaBasisSet.lean)证明[短幂上下界](Ternary/FuchsiaBasisFund.lean)。

## 逆线性价格迫使每档重窗达到正比例（[附录 BPC](paper/freesiaenvelope.tex)）

用[长度条件转总质量条件](Ternary/FreesiaEnvelopeMass.lean)证明[任意固定门槛的强制重窗数](Ternary/FreesiaEnvelopeTail.lean)。

## 逆线性尺度的费用消元（[附录 BPB](paper/freesiatailcost.tex)）

用[费用归一化](Ternary/FreesiaTailCostPrice.lean)证明[独立提取重窗项](Ternary/FreesiaTailCostIsolate.lean)。

## 八标记重窗的具体指数（[附录 BPA](paper/freesiagain.tex)）

用[第三档精确指数](Ternary/FreesiaGainValues.lean)证明[至多六标记的下界](Ternary/FreesiaGainSix.lean)。

## 固定重数尾条件下的长度下界（[附录 BOZ](paper/freesiaexact.tex)）

用[约去指数公共因子](Ternary/FreesiaExactScale.lean)证明[标记数有界时的下界](Ternary/FreesiaExactCap.lean)。

## 任意重数门槛的无条件权衡式（[附录 BOY](paper/freesialimit.tex)）

用[两种情形合并](Ternary/FreesiaLimitUniform.lean)证明[消去总质量后的尾部系数](Ternary/FreesiaLimitCut.lean)。

## 短缺量同五倍窗口总数的比较（[附录 BOX](paper/freesiaindex.tex)）

用[重窗充足情形](Ternary/FreesiaIndexLarge.lean)证明[重窗较少时的五倍比较](Ternary/FreesiaIndexSmall.lean)。

## 短缺量较小时的保底估计（[附录 BOW](paper/freesiabound.tex)）

用[调色板费用正性](Ternary/FreesiaBoundPositive.lean)证明[两项外部费用的预留](Ternary/FreesiaBoundReserve.lean)。

## 完整保留短缺量的无条件幂不等式（[附录 BOV](paper/freesiademand.tex)）

用[短缺量幂估计](Ternary/FreesiaDemandResidual.lean)证明[窗口总数与总质量比较](Ternary/FreesiaDemandSize.lean)。

## 两次取矩不再多出二次幂（[附录 BOU](paper/freesiatrim.tex)）

用[标记支撑上的就绪词矩](Ternary/FreesiaTrimCount.lean)证明[只用两指数乘积的估计](Ternary/FreesiaTrimPower.lean)。

## 扣除重窗后直接搬运短缺量（[附录 BOT](paper/freesiaslice.tex)）

用[剩余直径矩](Ternary/FreesiaSliceShortfall.lean)证明[多轴切换到就绪词](Ternary/FreesiaSliceMove.lean)。

## 重窗按个数而不是标记数收费（[附录 BOS](paper/freesiagate.tex)）

用[逐重窗截断收费](Ternary/FreesiaGateClamp.lean)证明[全局请求分解](Ternary/FreesiaGateTotal.lean)。

## 全部位置对同时分离带来的二倍改进（[附录 BOR](paper/freesiaspread.tex)）

用[成对因子的约去](Ternary/FreesiaSpreadCancel.lean)证明[两倍请求数的直径上界](Ternary/FreesiaSpreadDistance.lean)。

## 在同一实际列表累加所有分离盒对（[附录 BOQ](paper/freesiajoint.tex)）

用[活跃方向的遗漏割](Ternary/FreesiaJointAxis.lean)证明[单窗联合直径界](Ternary/FreesiaJointWindow.lean)。

## 非常数标号至少切开全部位置数减一对（[附录 BOP](paper/freesiacut.tex)）

用[非平凡割的大小](Ternary/FreesiaCutEdges.lean)证明[位置对与方向求和交换](Ternary/FreesiaCutSum.lean)。

## 两列阵列的就绪词矩上界（[附录 BOO](paper/freesiasupply.tex)）

用[二元阵列总预算](Ternary/FreesiaSupplyTotal.lean)证明[就绪词的矩估计](Ternary/FreesiaSupplyCompare.lean)。

## 三类收费覆盖所有一致阵列（[附录 BON](paper/freesiainvoice.tex)）

用[重复、非洁净及重窗三分](Ternary/FreesiaInvoiceCharge.lean)证明[固定阵列的总费用](Ternary/FreesiaInvoiceTally.lean)。

## 每个目的窗独立计阵列再求和（[附录 BOM](paper/freesiawitness.tex)）

用[洁净面板实际支撑](Ternary/FreesiaWitnessForce.lean)证明[按窗口求和的阵列不等式](Ternary/FreesiaWitnessVolume.lean)。

## 路径的基准位保证盒子互异（[附录 BOL](paper/freesiapaid.tex)）

用[基准遗漏色判别](Ternary/FreesiaPaidSeparate.lean)证明[实际盒注入同一标记列表](Ternary/FreesiaPaidCommon.lean)。

## 构造单个共同目标窗口（[附录 BOK](paper/freesiachoose.tex)）

用[三色解码](Ternary/FreesiaChooseDecode.lean)证明[所有路径共用的目标赋值](Ternary/FreesiaChooseSelect.lean)。

## 每个词只选一次实际冲突盒（[附录 BOJ](paper/freesiasame.tex)）

用[按词选定实际冲突盒](Ternary/FreesiaSameRecord.lean)证明[避点颜色同步](Ternary/FreesiaSameRead.lean)。

## 用一个比特编码非基准遗漏色（[附录 BOI](paper/freesiabinary.tex)）

用[遗漏色二进制编码](Ternary/FreesiaBinaryColour.lean)证明[二元路径互异性](Ternary/FreesiaBinaryWords.lean)。

## 有限关系的一致二元阵列定量定理（[附录 BOH](paper/freesiacube.tex)）

用[一致二元阵列计数](Ternary/FreesiaCubeCount.lean)证明[前三个精确指数](Ternary/FreesiaCubeSmall.lean)。

## 颜色类型变化的全高度归纳（[附录 BOG](paper/freesiapower.tex)）

用[向量颜色的递推步骤](Ternary/FreesiaPowerRecursion.lean)证明[任意高度的归纳定理](Ternary/FreesiaPowerBase.lean)。

## 两次归一化的精确消元（[附录 BOF](paper/freesiaquotient.tex)）

用[首项词总量约去](Ternary/FreesiaQuotientRow.lean)证明[尾词总量约去](Ternary/FreesiaQuotientTail.lean)。

## 只在真实抽样列表上取矩（[附录 BOE](paper/freesiamix.tex)）

用[抽样支撑上的矩估计](Ternary/FreesiaMixSupport.lean)证明[平均补全费用界](Ternary/FreesiaMixAverage.lean)。

## 允许不同首项词选择不同颜色类（[附录 BOD](paper/freesiatail.tex)）

用[限制损失的乘幂](Ternary/FreesiaTailLift.lean)证明[固定首项词的归纳估计](Ternary/FreesiaTailApply.lean)。

## 颜色数变化时的指数递推（[附录 BOC](paper/freesiarank.tex)）

用[调色板递推](Ternary/FreesiaRankWeight.lean)证明[最后一行免除表损失](Ternary/FreesiaRankDiscount.lean)。

## 先求首项位置对和再消元（[附录 BOB](paper/freesiacount.tex)）

用[首行求和](Ternary/FreesiaCountFactor.lean)证明[消去辅助首项词的恒等式](Ternary/FreesiaCountSum.lean)。

## 每个成功尾阵列有一对可补首项（[附录 BOA](paper/freesiamatched.tex)）

用[匹配首项的位置对](Ternary/FreesiaMatchedPayment.lean)证明[全部尾阵列的收费上界](Ternary/FreesiaMatchedAggregate.lean)。

## 补回一行保持一致性（[附录 BNZ](paper/freesiaattach.tex)）

用[两类避点比较](Ternary/FreesiaAttachOff.lean)证明[补回整行后的联合支撑条件](Ternary/FreesiaAttachRestore.lean)。

## 签名相同的两个首项可以合用（[附录 BNY](paper/freesiatwins.tex)）

用[两个可选首项](Ternary/FreesiaTwinsHead.lean)证明[跨首项避点一致性](Ternary/FreesiaTwinsTail.lean)。

## 尾部签名只随顶点数增长（[附录 BNX](paper/freesiarecord.tex)）

用[避点路径](Ternary/FreesiaRecordDefault.lean)证明[每个尾位置一位的短签名](Ternary/FreesiaRecordSignature.lean)。

## 把各首项的尾部颜色打包（[附录 BNW](paper/freesiavector.tex)）

用[积颜色表](Ternary/FreesiaVectorPack.lean)证明[所有首项的同步一致性](Ternary/FreesiaVectorUnpack.lean)。

## 先固定首项表再选两个首项（[附录 BNV](paper/freesiatable.tex)）

用[有序首项表](Ternary/FreesiaTableEntries.lean)证明[所有尾词共用的子关系](Ternary/FreesiaTableCut.lean)。

## 保留一个最大颜色类（[附录 BNU](paper/freesiamajority.tex)）

用[按色求和](Ternary/FreesiaMajorityBudget.lean)证明[最大颜色类的下界](Ternary/FreesiaMajoritySelect.lean)。

## 只对没有选中顶点的路径比较颜色（[附录 BNT](paper/freesiapaint.tex)）

用[向量标签投影](Ternary/FreesiaPaintPalette.lean)证明[空阵列与避点一致性约定](Ternary/FreesiaPaintAligned.lean)。

## 多个首项共同接受的尾词（[附录 BNS](paper/freesiadraw.tex)）

用[首项选择数](Ternary/FreesiaDrawExtend.lean)证明[共同纤维矩不等式](Ternary/FreesiaDrawMoment.lean)。

## 有放回抽样的双位置系数（[附录 BNR](paper/freesiascale.tex)）

用[单个指定位置计数](Ternary/FreesiaScaleFirst.lean)证明[双位置精确系数](Ternary/FreesiaScaleSecond.lean)。

## 重复签名给出一对位置（[附录 BNQ](paper/freesiapairs.tex)）

用[前向位置对和](Ternary/FreesiaPairsForward.lean)证明[重复签名判据](Ternary/FreesiaPairsPigeonhole.lean)。

## 无条件渐近系数达到二十五点五（[附录 BNP](paper/lobelialimit.tex)）

用[显式有限维不等式](Ternary/LobeliaLimitTransfer.lean)证明[无条件有理极限下界](Ternary/LobeliaLimitBound.lean)。

## 新的清洁方向场估计（[附录 BNO](paper/lobeliacomplete.tex)）

用[带余项积分](Ternary/LobeliaCompleteFull.lean)证明[线性场估计](Ternary/LobeliaCompleteCertificate.lean)。

## 保留平方余项的逐点上界（[附录 BNN](paper/lobeliacylinder.tex)）

用[逐格费用恒等式](Ternary/LobeliaCylinderLane.lean)证明[全方向逐点上界](Ternary/LobeliaCylinderAt.lean)。

## 两个筛选项共用一次直径费用（[附录 BNM](paper/lobeliamoney.tex)）

用[双标记筛选](Ternary/LobeliaMoneyLight.lean)证明[四标记筛选与统一费用](Ternary/LobeliaMoneyFour.lean)。

## 逐格清算后的非负平方余项（[附录 BNL](paper/lobeliarebate.tex)）

用[中心化平方和恒等式](Ternary/LobeliaRebateOne.lean)证明[汇总后的精确余项](Ternary/LobeliaRebatePool.lean)。

## 所有有序方向的合计（[附录 BNK](paper/lobeliavariance.tex)）

用[重复指标修正](Ternary/LobeliaVarianceCases.lean)证明[有序三元组求和](Ternary/LobeliaVarianceIntegral.lean)。

## 重复方向仅按质量付费（[附录 BNJ](paper/lobeliaposition.tex)）

用[由页质量控制的预留](Ternary/LobeliaPositionRate.lean)证明[单个三元组的误差](Ternary/LobeliaPositionMeter.lean)。

## 将三维表还原到实际窗口（[附录 BNI](paper/lobeliaboundaries.tex)）

用[逐格转移](Ternary/LobeliaBoundariesPay.lean)证明[三条不同轴的下界](Ternary/LobeliaBoundariesMap.lean)。

## 无大小限制的三维循环不等式（[附录 BNH](paper/lobeliaaccept.tex)）

用[实际出现次数的分组](Ternary/LobeliaAcceptOne.lean)证明[三方向循环下界](Ternary/LobeliaAcceptAll.lean)。

## 只需重排发生亏损的方向（[附录 BNG](paper/lobeliasortedall.tex)）

用[四十一组短范围分派](Ternary/LobeliaSortedAllBelow.lean)证明[一个亏损方向的恢复](Ternary/LobeliaSortedAllPick.lean)。

## 九项平衡端点与六种例外（[附录 BNF](paper/lobeliaendgame.tex)）

用[三三三端点](Ternary/LobeliaEndgameBalanced.lean)证明[六种例外长度的完整判定](Ternary/LobeliaEndgameNine.lean)。

## 九项中的两种二项首层（[附录 BNE](paper/lobeliatail.tex)）

用[前两层等长](Ternary/LobeliaTailLevel.lean)证明[三层互异](Ternary/LobeliaTailUnequal.lean)。

## 九项中的两种单项首层（[附录 BND](paper/lobeliapoint.tex)）

用[一三五分层](Ternary/LobeliaPointStep.lean)证明[两个四项层](Ternary/LobeliaPointSquare.lean)。

## 从八项到九项（[附录 BNC](paper/lobeliathird.tex)）

用[短范围的末项](Ternary/LobeliaThirdEnd.lean)证明[九项中的最大单层](Ternary/LobeliaThirdExtension.lean)。

## 前两层各有两项（[附录 BNB](paper/lobeliapacked.tex)）

用[前两种短三元组](Ternary/LobeliaPackedThree.lean)证明[末层四项的端点](Ternary/LobeliaPackedCorner.lean)。

## 首层恰有一项的其余短范围（[附录 BNA](paper/lobeliatwins.tex)）

用[混合长度](Ternary/LobeliaTwinsMixed.lean)证明[第三层的两种端点](Ternary/LobeliaTwinsSplit.lean)。

## 按实际编码拆分判定（[附录 BMZ](paper/lobeliamiddle.tex)）

用[编码余数分割](Ternary/LobeliaMiddleFour.lean)证明[两个单项层](Ternary/LobeliaMiddleSingle.lean)。

## 首层为空的短范围（[附录 BMY](paper/lobeliashort.tex)）

用[中间层零至一项](Ternary/LobeliaShortZero.lean)证明[中间层二至三项](Ternary/LobeliaShortPair.lean)。

## 筛选出四十七组长度（[附录 BMX](paper/lobeliatest.tex)）

用[撤销打包重排](Ternary/LobeliaTestRenaming.lean)证明[剩余长度范围](Ternary/LobeliaTestOrder.lean)。

## 三种读法共用一次重排（[附录 BMW](paper/lobeliasorted.tex)）

用[全费用的换标不变性](Ternary/LobeliaSortedRelabel.lean)证明[有序三元组检测](Ternary/LobeliaSortedAudit.lean)。

## 恢复逐格差平方（[附录 BMV](paper/lobeliacost.tex)）

用[每格的两次扩展](Ternary/LobeliaCostSides.lean)证明[一个方向的整层下界](Ternary/LobeliaCostCycle.lean)。

## 共同奇偶图案的约束（[附录 BMU](paper/lobeliaparity.tex)）

用[共同奇偶权重的截断](Ternary/LobeliaParityGate.lean)证明[三页共同下界](Ternary/LobeliaParitySum.lean)。

## 大范围截断与三页之和（[附录 BMT](paper/lobeliafloors.tex)）

用[大页的仿射恒等式](Ternary/LobeliaFloorsAffine.lean)证明[有限角点检查](Ternary/LobeliaFloorsGrid.lean)。

## 逐一核验小双页（[附录 BMS](paper/lobeliacells.tex)）

用[原始双页恢复](Ternary/LobeliaCellsLift.lean)证明[十六组内核穷举](Ternary/LobeliaCellsPass.lean)。

## 共同奇偶图案给出的双页下界（[附录 BMR](paper/lobeliapaired.tex)）

用[配对页的置换不变性](Ternary/LobeliaPairedSlots.lean)证明[移位下界表](Ternary/LobeliaPairedTable.lean)。

## 无截断的自然数计算（[附录 BMQ](paper/lobeliabid.tex)）

用[移位价格](Ternary/LobeliaBidSetup.lean)证明[无截断恒等式和大页公式](Ternary/LobeliaBidBounds.lean)。

## 二十七项横向筛选费用（[附录 BMP](paper/lobeliarates.tex)）

用[轻格价格表](Ternary/LobeliaRatesLight.lean)证明[重格表与截断](Ternary/LobeliaRatesHeavy.lean)。

## 同一位置的横向线奇偶（[附录 BMO](paper/lobeliaprofile.tex)）

用[带偏移的线标记](Ternary/LobeliaProfileOffset.lean)证明[单项预留上界](Ternary/LobeliaProfileTariff.lean)。

## 正向覆盖的三分之二指数下界（[附录 BMN](paper/asphodelcircuitry.tex)）

用[约去共同幂次](Ternary/AsphodelCircuitryUniform.lean)证明[三分之二指数](Ternary/AsphodelCircuitryExponent.lean)。

## 从活跃总量到窗口亏损（[附录 BMM](paper/asphodelpattern.tex)）

用[全体活跃收据](Ternary/AsphodelPatternBudget.lean)证明[亏损的三次估计](Ternary/AsphodelPatternDeficit.lean)。

## 活跃总量的三次上界（[附录 BML](paper/asphodelarray.tex)）

用[吸收对角项](Ternary/AsphodelArrayCancel.lean)证明[三次估计](Ternary/AsphodelArrayCube.lean)。

## 不超过半数标记的支撑（[附录 BMK](paper/asphodelinterlock.tex)）

用[亮窗上的柯西估计](Ternary/AsphodelInterlockActive.lean)证明[活跃度容量](Ternary/AsphodelInterlockCap.lean)。

## 窗口行对上的求和（[附录 BMJ](paper/asphodelmatrix.tex)）

用[有支撑限制的柯西不等式](Ternary/AsphodelMatrixCauchy.lean)证明[联合二次估计](Ternary/AsphodelMatrixJoint.lean)。

## 活跃度的二阶矩（[附录 BMI](paper/asphodelguard.tex)）

用[单行搬运](Ternary/AsphodelGuardRow.lean)证明[全局活跃二阶矩](Ternary/AsphodelGuardSecond.lean)。

## 源窗通过一条备选边计费（[附录 BMH](paper/asphodeldial.tex)）

用[另一字母上的目的窗](Ternary/AsphodelDialMove.lean)证明[含对角项的计费](Ternary/AsphodelDialDiagonal.lean)。

## 带节省项的局部二阶矩（[附录 BMG](paper/asphodellabels.tex)）

用[三指标换序](Ternary/AsphodelLabelsRotate.lean)证明[局部平方和上界](Ternary/AsphodelLabelsLocal.lean)。

## 活跃列节省的费用（[附录 BMF](paper/asphodelforks.tex)）

用[活跃列的到达数为零](Ternary/AsphodelForksEmpty.lean)证明[保留对角修正的估计](Ternary/AsphodelForksPair.lean)。

## 统计两列的共同行（[附录 BME](paper/asphodelbucket.tex)）

用[两个见证位置](Ternary/AsphodelBucketTwo.lean)证明[非对角计数](Ternary/AsphodelBucketCodegree.lean)。

## 行宽与活跃支撑（[附录 BMD](paper/asphodelchannels.tex)）

用[单行宽度](Ternary/AsphodelChannelsWidth.lean)证明[共同支撑上界](Ternary/AsphodelChannelsTotal.lean)。

## 不分色的两列三行排除（[附录 BMC](paper/asphodelpathspair.tex)）

用[分叉排除](Ternary/AsphodelPathsPairFork.lean)证明[两列最多共用两行](Ternary/AsphodelPathsPairExcluded.lean)。

## 同向面板不相容（[附录 BMB](paper/asphodelclashpair.tex)）

用[实际三盒共同相交](Ternary/AsphodelClashPairParallel.lean)证明[两个面板必须反向](Ternary/AsphodelClashPairOpposed.lean)。

## 在同一四轴位置放置条带（[附录 BMA](paper/asphodelcells.tex)）

用[给定字母选择条带](Ternary/AsphodelCellsChoose.lean)证明[共同四轴位置](Ternary/AsphodelCellsLand.lean)。

## 两条带在另一行同步移动（[附录 BLZ](paper/asphodelarch.tex)）

用[三字母抽屉原理](Ternary/AsphodelArchRepeat.lean)证明[两条带省略同色](Ternary/AsphodelArchDouble.lean)。

## 每对列必有一个方向（[附录 BLY](paper/asphodelslant.tex)）

用[固定首列时的面板](Ternary/AsphodelSlantFacing.lean)证明[两个方向必居其一](Ternary/AsphodelSlantEither.lean)。

## 两个列第三盒的横带（[附录 BLX](paper/asphodelcrossing.tex)）

用[第一列的带](Ternary/AsphodelCrossingFirst.lean)证明[第二列的带](Ternary/AsphodelCrossingSecond.lean)。

## 面板上的三条带（[附录 BLW](paper/asphodellink.tex)）

用[条带的支撑条件](Ternary/AsphodelLinkStrip.lean)证明[行第三盒支撑的条带](Ternary/AsphodelLinkCore.lean)。

## 交叉省略方向相反（[附录 BLV](paper/asphodelmate.tex)）

用[至少有一个省略字母不同](Ternary/AsphodelMateOrder.lean)证明[另一个省略字母被强制](Ternary/AsphodelMateForce.lean)。

## 同时改动两个字母的冲突（[附录 BLU](paper/asphodelkey.tex)）

用[实际的两个第三盒](Ternary/AsphodelKeyReach.lean)证明[同点三重标记矛盾](Ternary/AsphodelKeyCollision.lean)。

## 无需另设纯度条件的横向支撑（[附录 BLT](paper/asphodelledge.tex)）

用[两个源窗共用同一第三盒](Ternary/AsphodelLedgeRestore.lean)证明[任意其他活跃行上必为双元素侧](Ternary/AsphodelLedgeCross.lean)。

## 完整的非中心矩形（[附录 BLS](paper/asphodeltrap.tex)）

用[排除回到中心](Ternary/AsphodelTrapBack.lean)证明[四个非中心位置全部得到支撑](Ternary/AsphodelTrapRectangle.lean)。

## 列第三盒与返回障碍（[附录 BLR](paper/asphodelwarp.tex)）

用[源窗内两轴同时活跃](Ternary/AsphodelWarpCorner.lean)证明[两位原覆盖者共同返回](Ternary/AsphodelWarpMates.lean)。

## 目的窗两位覆盖者的共同缺口（[附录 BLQ](paper/asphodelthread.tex)）

用[换字后保留原覆盖者](Ternary/AsphodelThreadJump.lean)证明[两位原覆盖者省略同色](Ternary/AsphodelThreadGap.lean)。

## 从共同活跃点到目的窗（[附录 BLP](paper/asphodelchoice.tex)）

用[反向换字](Ternary/AsphodelChoiceReturn.lean)证明[唯一目的窗](Ternary/AsphodelChoiceChoice.lean)。

## 不带覆盖者颜色的到达关系（[附录 BLO](paper/asphodelremainderpair.tex)）

用[不区分覆盖者的到达关系](Ternary/AsphodelRemainderPairRise.lean)证明[单源判据](Ternary/AsphodelRemainderPairStep.lean)。

## 第三盒在其他活跃轴上的侧（[附录 BLN](paper/asphodelplaces.tex)）

用[横向双元素侧](Ternary/AsphodelPlacesPair.lean)证明[不省略中心字母](Ternary/AsphodelPlacesOmit.lean)。

## 活跃线上的第三个实际盒子（[附录 BLM](paper/asphodelposition.tex)）

用[第三盒的支撑条件](Ternary/AsphodelPositionThird.lean)证明[实际存在性](Ternary/AsphodelPositionExists.lean)。

## 读取两位覆盖者（[附录 BLL](paper/asphodeldirection.tex)）

用[省略字母必异](Ternary/AsphodelDirectionApart.lean)证明[任意顺序读取两位覆盖者](Ternary/AsphodelDirectionPartners.lean)。

## 全部活跃端点与收据（[附录 BLK](paper/asphodelletter.tex)）

用[活跃线上的收据](Ternary/AsphodelLetterPine.lean)证明[从收据反推活跃](Ternary/AsphodelLetterExact.lean)。

## 两条备选线的分裂（[附录 BLJ](paper/asphodelboard.tex)）

用[星号处的暗窗](Ternary/AsphodelBoardTransverse.lean)证明[两个备选字母中恰保留一个](Ternary/AsphodelBoardSplit.lean)。

## 正向覆盖与活跃轴（[附录 BLI](paper/asphodeltrit.tex)）

用[活跃轴的定义](Ternary/AsphodelTritRegular.lean)证明[活跃端点的明暗取值](Ternary/AsphodelTritFaces.lean)。

## 横向奇偶传递（[附录 BLH](paper/asphodelevenness.tex)）

用[四条线的重排](Ternary/AsphodelEvennessReorder.lean)证明[跨轴奇偶传递](Ternary/AsphodelEvennessTransfer.lean)。

## 奇线指标（[附录 BLG](paper/asphodelpulse.tex)）

用[重复代入不变性](Ternary/AsphodelPulseOdd.lean)证明[线和的两种余数](Ternary/AsphodelPulseOptions.lean)。

## 双轴页上的四倍数（[附录 BLF](paper/asphodelweft.tex)）

用[单个盒子的页面贡献](Ternary/AsphodelWeftProduct.lean)证明[整份列表的整除性](Ternary/AsphodelWeftPages.lean)。

## 四字母线上的奇偶性（[附录 BLE](paper/asphodelloom.tex)）

用[每侧的代表字母](Ternary/AsphodelLoomLetter.lean)证明[四字母线总数](Ternary/AsphodelLoomCollapse.lean)。

## 反向的重窗数量门槛（[附录 BLD](paper/asphodelsummed.tex)）

用[四次幂增益](Ternary/AsphodelSummedGain.lean)证明[必要重窗数与整五次幂情形](Ternary/AsphodelSummedNecessary.lean)。

## 以重窗密度换取下界增益（[附录 BLC](paper/asphodelabsorb.tex)）

用[五次幂比较](Ternary/AsphodelAbsorbPower.lean)证明[整数增益判据](Ternary/AsphodelAbsorbExact.lean)。

## 对实际覆盖的四次幂下界（[附录 BLB](paper/asphodelcombine.tex)）

用[移除维数上限](Ternary/AsphodelCombineLarge.lean)证明[四次幂下界](Ternary/AsphodelCombineFourth.lean)。

## 平衡截断下的显式常数（[附录 BLA](paper/asphodelboundary.tex)）

用[初始尾部估计](Ternary/AsphodelBoundaryInitial.lean)证明[全窗估计](Ternary/AsphodelBoundaryWindows.lean)。

## 无需截断假设的尾界（[附录 BKZ](paper/asphodelcollect.tex)）

用[有限逆向归纳](Ternary/AsphodelCollectDescending.lean)证明[任意原始尾部的控制](Ternary/AsphodelCollectAll.lean)。

## 九倍截断的逆推（[附录 BKY](paper/asphodelmoment.tex)）

用[常数收缩关系](Ternary/AsphodelMomentContract.lean)证明[单步逆推](Ternary/AsphodelMomentStep.lean)。

## 直接比较三阶矩和原始尾部（[附录 BKX](paper/asphodelremainder.tex)）

用[逐窗三次支付](Ternary/AsphodelRemainderPoint.lean)证明[两个截断之间的比较](Ternary/AsphodelRemainderTails.lean)。

## 三次式支付尾部（[附录 BKW](paper/asphodelmixed.tex)）

用[非负三次式](Ternary/AsphodelMixedSquare.lean)证明[尾部逐点支付](Ternary/AsphodelMixedThreshold.lean)。

## 选线三阶矩随截断线性增长（[附录 BKV](paper/asphodelsteady.tex)）

用[三个源字母之和](Ternary/AsphodelSteadyAll.lean)证明[三阶矩的线性增长](Ternary/AsphodelSteadyThird.lean)。

## 单字母迹的显式常数（[附录 BKU](paper/asphodelclean.tex)）

用[标量比较](Ternary/AsphodelCleanNumeric.lean)证明[单个源字母的迹](Ternary/AsphodelCleanTrace.lean)。

## 两项同时配平（[附录 BKT](paper/asphodelbill.tex)）

用[普通项的归一化](Ternary/AsphodelBillOrdinary.lean)证明[重窗项的归一化](Ternary/AsphodelBillHeavy.lean)。

## 四次幂条件下的源窗费用（[附录 BKS](paper/asphodelsweep.tex)）

用[尺度条件](Ternary/AsphodelSweepDimension.lean)证明[源窗成对费用](Ternary/AsphodelSweepPairs.lean)。

## 以重窗数控制迹（[附录 BKR](paper/asphodelsource.tex)）

用[总费用](Ternary/AsphodelSourceAccount.lean)证明[未归一化的迹不等式](Ternary/AsphodelSourceTrace.lean)。

## 双路径和反序三轴费用（[附录 BKQ](paper/asphodeldemand.tex)）

用[两种次序与路径费用](Ternary/AsphodelDemandPaths.lean)证明[总账的精确拆分](Ternary/AsphodelDemandSplit.lean)。

## 对三轴缺陷只多付一个因子（[附录 BKP](paper/asphodelcash.tex)）

用[自由列的界](Ternary/AsphodelCashColumn.lean)证明[三轴缺陷总费用](Ternary/AsphodelCashBoth.lean)。

## 对两种损失分别选截断（[附录 BKO](paper/asphodeltrade.tex)）

用[成对费用求和](Ternary/AsphodelTradeSelect.lean)证明[分开的两项上界](Ternary/AsphodelTradeBudget.lean)。

## 同时利用维数和截断（[附录 BKN](paper/asphodelwindow.tex)）

用[两种度数上界](Ternary/AsphodelWindowCeilings.lean)证明[单窗成对费用](Ternary/AsphodelWindowPair.lean)。

## 把列求和移入行求和内（[附录 BKM](paper/asphodelpull.tex)）

用[行列换序](Ternary/AsphodelPullExchange.lean)证明[列对反序](Ternary/AsphodelPullReverse.lean)。

## 按真实标记总量控制迹（[附录 BKL](paper/asphodelpending.tex)）

用[宽度平方与标记总量](Ternary/AsphodelPendingMass.lean)证明[迹的柯西估计](Ternary/AsphodelPendingCauchy.lean)。

## 只在恰有两个标记处计宽度（[附录 BKK](paper/asphodelterms.tex)）

用[非零宽度的支撑](Ternary/AsphodelTermsSupport.lean)证明[无例外的平方估计](Ternary/AsphodelTermsWidth.lean)。

## 两列宽度的平方（[附录 BKJ](paper/asphodelpoints.tex)）

用[每行一次选类](Ternary/AsphodelPointsChoose.lean)证明[有标记位置的费用](Ternary/AsphodelPointsCharge.lean)。

## 先确定保留盒再选方向（[附录 BKI](paper/asphodelzones.tex)）

用[共同方向](Ternary/AsphodelZonesOrient.lean)证明[四标签的存在性](Ternary/AsphodelZonesFour.lean)。

## 只收取同类的费用（[附录 BKH](paper/asphodelerror.tex)）

用[同类乘积恒等式](Ternary/AsphodelErrorCoincidence.lean)证明[四类平方界](Ternary/AsphodelErrorCauchy.lean)。

## 不重复分配行权（[附录 BKG](paper/asphodeldepth.tex)）

用[四项平方界](Ternary/AsphodelDepthFour.lean)证明[四类分配计数](Ternary/AsphodelDepthMass.lean)。

## 同标签行对的费用（[附录 BKF](paper/asphodelcount.tex)）

用[零费用检验](Ternary/AsphodelCountQuiet.lean)证明[同标签冲突](Ternary/AsphodelCountClass.lean)。

## 保留三阶矩只需控制三个迹（[附录 BKE](paper/asphodeldock.tex)）

用[回收量总和](Ternary/AsphodelDockSum.lean)证明[三迹估计](Ternary/AsphodelDockThird.lean)。

## 把每对列的行数单独计数（[附录 BKD](paper/asphodeltotal.tex)）

用[迹展开](Ternary/AsphodelTotalExpand.lean)证明[固定指标费用](Ternary/AsphodelTotalAxis.lean)。

## 按实际度数计入三种失败（[附录 BKC](paper/asphodelflow.tex)）

用[剩余因子](Ternary/AsphodelFlowLost.lean)证明[来源三次矩上界](Ternary/AsphodelFlowCubic.lean)。

## 每个失败项带第三个收据（[附录 BKB](paper/asphodelouter.tex)）

用[共同回收](Ternary/AsphodelOuterSource.lean)证明[三种失败费用](Ternary/AsphodelOuterCharge.lean)。

## 两列共用同一个实际去向（[附录 BKA](paper/asphodelaxis.tex)）

用[共同去向](Ternary/AsphodelAxisCommon.lean)证明[双列表项](Ternary/AsphodelAxisLink.lean)。

## 至少一半三元组颜色一致（[附录 BJZ](paper/asphodelpair.tex)）

用[多数计数](Ternary/AsphodelPairMajority.lean)证明[按缺口重建射线](Ternary/AsphodelPairRays.lean)。

## 先数列对，再数行（[附录 BJY](paper/asphodeltrace3.tex)）

用[两个分组](Ternary/AsphodelTrace3Bins.lean)证明[同组列对总数](Ternary/AsphodelTrace3Count.lean)。

## 四次幂端点和逆向集中条件（[附录 BJX](paper/asphodelcover.tex)）

用[精确四次幂端点](Ternary/AsphodelCoverSharpScale.lean)证明[必要的重窗集中](Ternary/AsphodelCoverForced.lean)。

## 重窗越稀疏，允许的增益越大（[附录 BJW](paper/asphodelsample.tex)）

用[增益参数](Ternary/AsphodelSampleSample.lean)证明[全维数权衡](Ternary/AsphodelSampleTradeoff.lean)。

## 改用增益参数（[附录 BJV](paper/asphodelradius.tex)）

用[四次幂比较](Ternary/AsphodelRadiusPower.lean)证明[五次幂比较](Ternary/AsphodelRadiusRare.lean)。

## 重窗五次条件下的全局盒数下界（[附录 BJU](paper/asphodelindex.tex)）

用[全部窗口质量](Ternary/AsphodelIndexGlobal.lean)证明[相对盒数下界](Ternary/AsphodelIndexRelative.lean)。

## 由尺度十一恢复整体下界（[附录 BJT](paper/asphodelside.tex)）

用[初始尺度十一](Ternary/AsphodelSideEleven.lean)证明[超过维数时的情形](Ternary/AsphodelSideAbove.lean)。

## 计入阈值以下的收据（[附录 BJS](paper/asphodelbudget.tex)）

用[低次数点](Ternary/AsphodelBudgetSmall.lean)证明[全部请求](Ternary/AsphodelBudgetAll.lean)。

## 不再截断的度数尾和（[附录 BJR](paper/asphodelprice.tex)）

用[有限反向归纳](Ternary/AsphodelPriceInduction.lean)证明[全部尾和上界](Ternary/AsphodelPriceTail.lean)。

## 尺度缩小五倍的归纳步骤（[附录 BJQ](paper/asphodellocal.tex)）

用[数值收缩](Ternary/AsphodelLocalScalar.lean)证明[尾和下降](Ternary/AsphodelLocalDescent.lean)。

## 超过维数的尾部为空（[附录 BJP](paper/asphodelline.tex)）

用[维数截断](Ternary/AsphodelLineFar.lean)证明[终止半径](Ternary/AsphodelLineStop.lean)。

## 任意两个截断之间的比较（[附录 BJO](paper/asphodelreach.tex)）

用[逐点估计](Ternary/AsphodelReachSite.lean)证明[两个截断的比较](Ternary/AsphodelReachTails.lean)。

## 尾部转移的标量不等式（[附录 BJN](paper/asphodelvolume.tex)）

用[二五配方](Ternary/AsphodelVolumeSquare.lean)证明[门槛不等式](Ternary/AsphodelVolumeScalar.lean)。

## 同时支付各轴上的损失（[附录 BJM](paper/asphodellayer.tex)）

用[原始度数覆盖](Ternary/AsphodelLayerPoint.lean)证明[总丢失量](Ternary/AsphodelLayerGlobal.lean)。

## 每个高次收据最多使用三次（[附录 BJL](paper/asphodelbundle.tex)）

用[丢失收据的逐点覆盖](Ternary/AsphodelBundleLost.lean)证明[复用界](Ternary/AsphodelBundleCharge.lean)。

## 被拒绝的整线上必有高次收据（[附录 BJK](paper/asphodelentry.tex)）

用[高次子节点](Ternary/AsphodelEntryChild.lean)证明[拒绝整线的见证](Ternary/AsphodelEntryToken.lean)。

## 重新计数原始度数的尾部（[附录 BJJ](paper/asphodelgrade.tex)）

用[原始度数尾和](Ternary/AsphodelGradeTall.lean)证明[三个同胞节点](Ternary/AsphodelGradeSiblings.lean)。

## 截断半径增长四次而能量只增长三次（[附录 BJI](paper/asphodelorder.tex)）

用[数值包络](Ternary/AsphodelOrderRate.lean)证明[全尺度能量估计](Ternary/AsphodelOrderEnergy.lean)。

## 三项合计的系数为四百四十四（[附录 BJH](paper/asphodelflag.tex)）

用[行费用尺度](Ternary/AsphodelFlagRows.lean)证明[三项合计](Ternary/AsphodelFlagSum.lean)。

## 父节点额外费用的尺度（[附录 BJG](paper/asphodeltickets.tex)）

用[正半径](Ternary/AsphodelTicketsParent.lean)证明[异常费用统一上界](Ternary/AsphodelTicketsReduce.lean)。

## 行费用和双路径费用的尺度（[附录 BJF](paper/asphodelchoose.tex)）

用[行费用](Ternary/AsphodelChooseRow.lean)证明[双路径费用](Ternary/AsphodelChoosePath.lean)。

## 普通费用的共同单位（[附录 BJE](paper/asphodelgate.tex)）

用[两个基础估计](Ternary/AsphodelGateBase.lean)证明[常规费用统一上界](Ternary/AsphodelGatePayment.lean)。

## 参数足以吸收高次项（[附录 BJD](paper/asphodelcap.tex)）

用[吸收条件](Ternary/AsphodelCapFit.lean)证明[容差上限](Ternary/AsphodelCapCap.lean)。

## 半径四次、容差二次、斜率三次（[附录 BJC](paper/asphodelreceipt.tex)）

用[各尺度参数](Ternary/AsphodelReceiptScale.lean)证明[双边估计](Ternary/AsphodelReceiptRanges.lean)。

## 两处参数取整（[附录 BJB](paper/asphodellose.tex)）

用[整数取整](Ternary/AsphodelLoseInteger.lean)证明[两个门槛](Ternary/AsphodelLoseLevels.lean)。

## 两个障碍共用一个参数（[附录 BJA](paper/asphodellimit.tex)）

用[基本区间](Ternary/AsphodelLimitRoom.lean)证明[辅助幂次关系](Ternary/AsphodelLimitPowers.lean)。

## 保留整线的显式二阶矩估计（[附录 BIZ](paper/asphodelshelf.tex)）

用[异常费用包络](Ternary/AsphodelShelfFees.lean)证明[显式二阶矩不等式](Ternary/AsphodelShelfEnergy.lean)。

## 吸收保留次数带来的三次误差（[附录 BIY](paper/asphodelserial.tex)）

用[标量吸收](Ternary/AsphodelSerialAbsorb.lean)证明[选线二阶矩上界](Ternary/AsphodelSerialSelected.lean)。

## 来源与到达的联合费用（[附录 BIX](paper/asphodeltriangle.tex)）

用[来源平方和](Ternary/AsphodelTriangleSquare.lean)证明[传输不等式](Ternary/AsphodelTriangleDemand.lean)。

## 一对保留收据的费用（[附录 BIW](paper/asphodelcolors.tex)）

用[回收量搬运](Ternary/AsphodelColorsTransfer.lean)证明[有序行对费用](Ternary/AsphodelColorsPair.lean)。

## 从来源读回到达表项（[附录 BIV](paper/asphodelbridge.tex)）

用[恢复原来源](Ternary/AsphodelBridgeRead.lean)证明[回收费用](Ternary/AsphodelBridgePay.lean)。

## 三个源字母共用一个二阶矩（[附录 BIU](paper/asphodelpin.tex)）

用[字母和](Ternary/AsphodelPinArrivals.lean)证明[统一费用上界](Ternary/AsphodelPinExceptions.lean)。

## 保留收据数的二阶矩（[附录 BIT](paper/asphodelfans.tex)）

用[费用换序](Ternary/AsphodelFansMass.lean)证明[单字母到达量](Ternary/AsphodelFansLetter.lean)。

## 只截去三次项中的一个因子（[附录 BIS](paper/asphodelshade.tex)）

用[按支撑计费](Ternary/AsphodelShadePoint.lean)证明[只使用一次上限](Ternary/AsphodelShadeLower.lean)。

## 只有二重窗口需要支付（[附录 BIR](paper/asphodelfork.tex)）

用[无色表项总量](Ternary/AsphodelForkSum.lean)证明[支撑集限制](Ternary/AsphodelForkOnly.lean)。

## 去掉具体颜色后仍有支配（[附录 BIQ](paper/asphodelreverse.tex)）

用[每条射线的桥](Ternary/AsphodelReverseBridge.lean)证明[两色支配](Ternary/AsphodelReverseSplit.lean)。

## 同时估计两个覆盖者（[附录 BIP](paper/asphodelcouple.tex)）

用[一个颜色的总量](Ternary/AsphodelCoupleSingle.lean)证明[两色上界](Ternary/AsphodelCoupleDouble.lean)。

## 单个覆盖者颜色内的列估计（[附录 BIO](paper/asphodelcost.tex)）

用[三次计数](Ternary/AsphodelCostBound.lean)证明[标量变换](Ternary/AsphodelCostTangent.lean)。

## 失败行对仍带着第三行的权重（[附录 BIN](paper/asphodelhome.tex)）

用[带色表项](Ternary/AsphodelHomeIndicator.lean)证明[失败行对费用](Ternary/AsphodelHomeCube.lean)。

## 保留实际度数而非统一上限（[附录 BIM](paper/asphodelpaths.tex)）

用[精确保留乘积](Ternary/AsphodelPathsValue.lean)证明[公共三元组计数](Ternary/AsphodelPathsCount.lean)。

## 每组三行至多共享六倍容差个列（[附录 BIL](paper/asphodelmarks.tex)）

用[固定一列](Ternary/AsphodelMarksAnchor.lean)证明[公共列数估计](Ternary/AsphodelMarksWidth.lean)。

## 按共同的实际覆盖者分组（[附录 BIK](paper/asphodelopen.tex)）

用[共同盒分组](Ternary/AsphodelOpenColor.lean)证明[两个公共列的比较](Ternary/AsphodelOpenTest.lean)。

## 只接收沿两条保留线传来的表项（[附录 BIJ](paper/asphodeltrigger.tex)）

用[零费用检验](Ternary/AsphodelTriggerSafe.lean)证明[表项的保留支撑](Ternary/AsphodelTriggerChosen.lean)。

## 全局异常费用不等式（[附录 BII](paper/asphodelspill.tex)）

用[费用分解](Ternary/AsphodelSpillBreak.lean)证明[总异常费用估计](Ternary/AsphodelSpillGlobal.lean)。

## 加回常规的双轴和三轴费用（[附录 BIH](paper/asphodelorigin.tex)）

用[重复双轴检验](Ternary/AsphodelOriginRepeat.lean)证明[常规费用和](Ternary/AsphodelOriginOrdinary.lean)。

## 先求和再截断（[附录 BIG](paper/asphodellock.tex)）

用[标量门槛](Ternary/AsphodelLockThreshold.lean)证明[总超限次数](Ternary/AsphodelLockLarge.lean)。

## 汇总第二列的费用（[附录 BIF](paper/asphodelalignment.tex)）

用[列费用](Ternary/AsphodelAlignmentColumn.lean)证明[列费用总和](Ternary/AsphodelAlignmentSum.lean)。

## 两次加权后只剩两个自由坐标（[附录 BIE](paper/asphodelbalance.tex)）

用[单向路径和](Ternary/AsphodelBalanceSingle.lean)证明[双向路径总和](Ternary/AsphodelBalanceDouble.lean)。

## 按路径的次序求和（[附录 BID](paper/asphodeltransport.tex)）

用[两次搬运](Ternary/AsphodelTransportTwice.lean)证明[自由坐标换序](Ternary/AsphodelTransportRotate.lean)。

## 两次保留不必发生在同一窗口（[附录 BIC](paper/asphodelread.tex)）

用[源位置路径](Ternary/AsphodelReadPath.lean)证明[局部费用支配](Ternary/AsphodelReadStrike.lean)。

## 只对保留列计费（[附录 BIB](paper/asphodelfixed.tex)）

用[单个带权面](Ternary/AsphodelFixedSingle.lean)证明[指定字母支配](Ternary/AsphodelFixedLift.lean)。

## 令保留列在最外层求和（[附录 BIA](paper/asphodelprofile.tex)）

用[换序](Ternary/AsphodelProfileSwap.lean)证明[最外层的列坐标](Ternary/AsphodelProfileOutside.lean)。

## 带线指标的一次重采样（[附录 BHZ](paper/asphodelsameatom.tex)）

用[线指标搬运](Ternary/AsphodelSameAtomShift.lean)证明[重采样上界](Ternary/AsphodelSameAtomBudget.lean)。

## 任一字母处均可读取选择结果（[附录 BHY](paper/asphodelsignal.tex)）

用[保留的收据](Ternary/AsphodelSignalSource.lean)证明[三个子节点恒等式](Ternary/AsphodelSignalChildren.lean)。

## 把线指标延伸到星号位置（[附录 BHX](paper/asphodeltap.tex)）

用[整线不变性](Ternary/AsphodelTapExtend.lean)证明[父节点额外额度](Ternary/AsphodelTapTotal.lean)。

## 按三子节点的最大度数筛线（[附录 BHW](paper/asphodellow.tex)）

用[整线筛选](Ternary/AsphodelLowSelect.lean)证明[逐点截断上界](Ternary/AsphodelLowCeiling.lean)。

## 六张双轴表也无法分辨（[附录 BHV](paper/asphodelcolumn.tex)）

用[三个覆盖者列表](Ternary/AsphodelColumnCentre.lean)证明[六个双轴平面](Ternary/AsphodelColumnSource.lean)。

## 两种重窗位置都有局部实例（[附录 BHU](paper/asphodeloffset.tex)）

用[第一张局部表](Ternary/AsphodelOffsetFirst.lean)证明[另一张局部表](Ternary/AsphodelOffsetSecond.lean)。

## 三行的源切片不等式（[附录 BHT](paper/asphodelclash.tex)）

用[定向抽屉原理](Ternary/AsphodelClashThree.lean)证明[局部化不等式](Ternary/AsphodelClashLocalized.lean)。

## 两种同向情形共用一份费用（[附录 BHS](paper/asphodellift.tex)）

用[同序费用](Ternary/AsphodelLiftBound.lean)证明[反序不变性](Ternary/AsphodelLiftSwap.lean)。

## 定向时保留真正的源（[附录 BHR](paper/asphodelmove.tex)）

用[保持源的定向](Ternary/AsphodelMoveRetain.lean)证明[双切片费用](Ternary/AsphodelMoveCharge.lean)。

## 不必预先统一缺口（[附录 BHQ](paper/asphodelneighbors.tex)）

用[剩余字母](Ternary/AsphodelNeighborsAperture.lean)证明[两源切片冲突](Ternary/AsphodelNeighborsConflict.lean)。

## 重窗定位到两条三点线（[附录 BHP](paper/asphodelstep.tex)）

用[非对角重窗](Ternary/AsphodelStepPosition.lean)证明[源切片包含关系](Ternary/AsphodelStepContainment.lean)。

## 由旧费用进入矩形（[附录 BHO](paper/asphodelswing.tex)）

用[外侧检验](Ternary/AsphodelSwingExterior.lean)证明[偶数门槛](Ternary/AsphodelSwingChart.lean)。

## 四种相遇方式逐一排除（[附录 BHN](paper/asphodelangle.tex)）

用[四种选择](Ternary/AsphodelAngleChoice.lean)证明[矩形排除](Ternary/AsphodelAngleExclusion.lean)。

## 两个对角上都有原覆盖者（[附录 BHM](paper/asphodelreveal.tex)）

用[三盒矛盾](Ternary/AsphodelRevealClash.lean)证明[两条对角见证](Ternary/AsphodelRevealDiagonals.lean)。

## 回到原始平面（[附录 BHL](paper/asphodelmiddle.tex)）

用[保留的角点](Ternary/AsphodelMiddleCentre.lean)证明[伙伴盒到角点的搬运](Ternary/AsphodelMiddleSide.lean)。

## 相对两角的排斥（[附录 BHK](paper/asphodelthird.tex)）

用[两行换位](Ternary/AsphodelThirdReverse.lean)证明[浅角排斥](Ternary/AsphodelThirdConflict.lean)。

## 两个供给者不能重叠两次（[附录 BHJ](paper/asphodeldonor.tex)）

用[第三字母冲突](Ternary/AsphodelDonorContradiction.lean)证明[共同的两个位置](Ternary/AsphodelDonorTwins.lean)。

## 每个字母处都有双元素侧（[附录 BHI](paper/asphodeltrace.tex)）

用[四个标记的供给](Ternary/AsphodelTraceSupply.lean)证明[直线返回](Ternary/AsphodelTraceReturn.lean)。

## 两个相对的去向（[附录 BHH](paper/asphodelcircuit.tex)）

用[双元素侧搬运](Ternary/AsphodelCircuitMove.lean)证明[对角二选一](Ternary/AsphodelCircuitEither.lean)。

## 两行的实际盒子不交（[附录 BHG](paper/asphodelpassage.tex)）

用[行内坐标](Ternary/AsphodelPassageRow.lean)证明[两份供给不交](Ternary/AsphodelPassageDistinct.lean)。

## 四个标记分给两个去向（[附录 BHF](paper/asphodelowners.tex)）

用[不重复搬运](Ternary/AsphodelOwnersPour.lean)证明[强制双元素侧](Ternary/AsphodelOwnersSplit.lean)。

## 四个槽位可以分别读写（[附录 BHE](paper/asphodelsquare.tex)）

用[坐标独立替换](Ternary/AsphodelSquareDefinitions.lean)证明[从原切片读取](Ternary/AsphodelSquareMoves.lean)。

## 支撑伸到同一行两处（[附录 BHD](paper/asphodelsplit.tex)）

用[两条缺口](Ternary/AsphodelSplitGaps.lean)证明[同一盒标记两处](Ternary/AsphodelSplitRows.lean)。

## 源点另一盒的省略色（[附录 BHC](paper/asphodelother.tex)）

用[射线两端](Ternary/AsphodelOtherEnds.lean)证明[源点的另一盒](Ternary/AsphodelOtherResidual.lean)。

## 移动一条线时谁留下（[附录 BHB](paper/asphodelboth.tex)）

用[剩下的颜色](Ternary/AsphodelBothLetters.lean)证明[另一盒的去留](Ternary/AsphodelBothExchange.lean)。

## 不依赖覆盖者的排列（[附录 BHA](paper/asphodelfuse.tex)）

用[两种位置顺序](Ternary/AsphodelFuseOrder.lean)证明[第三盒排除](Ternary/AsphodelFuseThird.lean)。

## 每张收据区分两个实际标记（[附录 BGZ](paper/asphodelwitness.tex)）

用[两个位置](Ternary/AsphodelWitnessSlots.lean)证明[省略色不同](Ternary/AsphodelWitnessTags.lean)。

## 无顺序的双覆盖者分离（[附录 BGY](paper/sorrelhashless.tex)）

用[联合预算选择](Ternary/SorrelHashlessSelect.lean)得到[无顺序的双覆盖者定理](Ternary/SorrelHashlessSymmetric.lean)。

## 每个方向都满足分离（[附录 BGX](paper/sorrelslicebook.tex)）

先证[所有点的盒子都小](Ternary/SorrelSliceBookClear.lean)，再得[任意朝向都分离](Ternary/SorrelSliceBookAll.lean)。

## 合格的点不能重复（[附录 BGW](paper/sorrelwitnesses.tex)）

[逐项通过](Ternary/SorrelWitnessesEscape.lean)强制[排除重复](Ternary/SorrelWitnessesDistinct.lean)。

## 只保留小的参照盒子（[附录 BGV](paper/sorrelhamming.tex)）

[筛过的历史](Ternary/SorrelHammingSmall.lean)满足[条件均值预算](Ternary/SorrelHammingBudget.lean)。

## 两侧预算的配合（[附录 BGU](paper/sorrelcodebook.tex)）

把[下尾测试复制一份](Ternary/SorrelCodebookPrice.lean)，得到[单次总预算至多一半](Ternary/SorrelCodebookMean.lean)。

## 上尾预算减半（[附录 BGT](paper/sorrelcluster.tex)）

把[整数系数改为四](Ternary/SorrelClusterScale.lean)，给[过大盒子留四分之一](Ternary/SorrelClusterQuarter.lean)。

## 条件均值的选择原理（[附录 BGS](paper/sorrelchoose.tex)）

从[奇数长度样本](Ternary/SorrelChooseSample.lean)中保留[严格过半的点](Ternary/SorrelChooseRetention.lean)。

## 保留全部其他点的见证（[附录 BGR](paper/sorrelspecimen.tex)）

由[前缀不变量](Ternary/SorrelSpecimenWitness.lean)得出[包含全部其他幸存点的见证](Ternary/SorrelSpecimenOthers.lean)。

## 不复算费用的同步删除（[附录 BGQ](paper/sorrelprescribe.tex)）

用[一次筛选](Ternary/SorrelPrescribeKeep.lean)保证[损失上界和互异性](Ternary/SorrelPrescribeDelete.lean)。

## 每个位置都对照其他所有位置（[附录 BGP](paper/sorrelfacehit.tex)）

用[首项条件费用](Ternary/SorrelFaceHitBill.lean)控制[所有位置总费用](Ternary/SorrelFaceHitTotal.lean)。

## 交换一个点与整张列表（[附录 BGO](paper/sorreltwin.tex)）

[交换平均](Ternary/SorrelTwinFubini.lean)后仍可[取到指定长度的样本](Ternary/SorrelTwinChoice.lean)。

## 有放回的有序样本（[附录 BGN](paper/sorrelseed.tex)）

定义[定长平均](Ternary/SorrelSeedDraw.lean)并验证[线性](Ternary/SorrelSeedLinear.lean)。

## 小覆盖必须带有指数多个非空标记（[附录 BGM](paper/sorrelcutoff.tex)）

把[非空标记数下界](Ternary/SorrelCutoffMany.lean)代入[暗窗额外测试界](Ternary/SorrelCutoffAvoid.lean)。

## 按非空标记压缩（[附录 BGL](paper/sorrelmeasure.tex)）

将[正整数标记扫描](Ternary/SorrelMeasureCollect.lean)压成[单向覆盖列表](Ternary/SorrelMeasureCompress.lean)。

## 单向覆盖数下界（[附录 BGK](paper/sorrelhidden.tex)）

从[对角测试](Ternary/SorrelHiddenBlocks.lean)推出[指定半径下的覆盖数下界](Ternary/SorrelHiddenRadius.lean)。

## 直接读取单元素侧坐标（[附录 BGJ](paper/sorreltwinblock.tex)）

[零标记与最低位](Ternary/SorrelTwinBlockZero.lean)给出[对角掩码恒等式](Ternary/SorrelTwinBlockMatch.lean)。

## 阈值下的有序族（[附录 BGI](paper/sorrelbridgeset.tex)）

用[取整参数](Ternary/SorrelBridgeSetNumbers.lean)得到[两位覆盖者均逃逸的长序列](Ternary/SorrelBridgeSetEscape.lean)。

## 指数长度的双覆盖者序列（[附录 BGH](paper/sorrellargehit.tex)）

从[单步增长](Ternary/SorrelLargeHitStep.lean)迭代到[完整序列](Ternary/SorrelLargeHitMany.lean)。

## 按时间排序的证书（[附录 BGG](paper/sorreltotals.tex)）

由[逐步联合条件](Ternary/SorrelTotalsTrail.lean)得到[点互异](Ternary/SorrelTotalsSimple.lean)。

## 历史保留双重出现（[附录 BGF](paper/sorrelpatchword.tex)）

[连接各点的列表](Ternary/SorrelPatchWordPast.lean)，保持[重数与来源](Ternary/SorrelPatchWordLabels.lean)。

## 按出现次数保留两位覆盖者（[附录 BGE](paper/sorrelsmallbody.tex)）

先[按命中筛选](Ternary/SorrelSmallBodyOwn.lean)，再[计算精确重数](Ternary/SorrelSmallBodyTwo.lean)。

## 逐对逃逸（[附录 BGD](paper/sorrelallface.tex)）

[有序平方测试](Ternary/SorrelAllFaceAvoid.lean)保证[每个新覆盖者都不是旧盒子](Ternary/SorrelAllFaceFresh.lean)。

## 保留对角线的有序对（[附录 BGC](paper/sorrelshiftloss.tex)）

列出[全部有序对](Ternary/SorrelShiftLossPairs.lean)，并计算[预算](Ternary/SorrelShiftLossCapacity.lean)。

## 两只实际盒子的共同方向（[附录 BGB](paper/sorreldemandset.tex)）

在[共同掩码](Ternary/SorrelDemandSetMask.lean)上用严格阈值得到[大小下界](Ternary/SorrelDemandSetWide.lean)。

## 两个更低的有理阈值（[附录 BGA](paper/sorrelpacked.tex)）

用[整数幂比较](Ternary/SorrelPackedGeneral.lean)证明[两个有理阈值](Ternary/SorrelPackedFractions.lean)。

## 统一预算（[附录 BFZ](paper/sorrelmix.tex)）

将[每项上界](Ternary/SorrelMixThreshold.lean)相加，得到[共同选择](Ternary/SorrelMixJoint.lean)。

## 同一个点的联合选择（[附录 BFY](paper/sorrelsafe.tex)）

在[同一份预算](Ternary/SorrelSafeMidpoint.lean)下找到[两位覆盖者均合格的点](Ternary/SorrelSafeOwners.lean)。

## 两个逐点的排除条件（[附录 BFX](paper/sorrelbroad.tex)）

[加权测试](Ternary/SorrelBroadUpper.lean)排除过大总数，[方向测试](Ternary/SorrelBroadLower.lean)排除局部不足。

## 排除单元素侧过多的盒子（[附录 BFW](paper/sorrelrare.tex)）

由[矩估计](Ternary/SorrelRareUpper.lean)给出[初步阈值](Ternary/SorrelRareCutoff.lean)。

## 两个尾部共用同一测度（[附录 BFV](paper/sorrelmany.tex)）

把[低计数平均](Ternary/SorrelManyPaid.lean)和[反向精确矩](Ternary/SorrelManyEnergy.lean)都换成点上的平均。

## 全空间的低计数（[附录 BFU](paper/sorrelcounted.tex)）

[直接计数](Ternary/SorrelCountedBad.lean)等于[面上的计数](Ternary/SorrelCountedLift.lean)，保留重复出现的盒子。

## 随机化固定的三元符号（[附录 BFT](paper/sorrelscreen.tex)）

用[重标记](Ternary/SorrelScreenRelabel.lean)和[两次平均](Ternary/SorrelScreenFubini.lean)从一个面回到整个立方体。

## 多张完整切片的联合回避（[附录 BFS](paper/sorreljoint.tex)）

将[整张切片的费用](Ternary/SorrelJointCharge.lean)相加，得到[同一个底词保护多张切片](Ternary/SorrelJointMany.lean)，不要求相互独立。

## 任意指定保留方向（[附录 BFR](paper/sorrelfamily.tex)）

对[整张切片](Ternary/SorrelFamilySection.lean)同时排除，并可[只计算固定方向的单元素侧](Ternary/SorrelFamilyInside.lean)。

## 截面维数的整数检验（[附录 BFQ](paper/sorrelpowers.tex)）

用[四十一次幂比较](Ternary/SorrelPowersRatio.lean)将阈值化为[两个线性整数条件](Ternary/SorrelPowersPay.lean)。

## 整张切片排除单元素侧过少的盒子（[附录 BFP](paper/sorrelrangeend.tex)）

只要存在一个[不合格的相交盒](Ternary/SorrelRangeEndForce.lean)就必须支付一单位，故能[对全部补全同时排除](Ternary/SorrelRangeEndCube.lean)。

## 投影指数矩（[附录 BFO](paper/sorrellower.tex)）

消去[已固定部分的体积](Ternary/SorrelLowerCancel.lean)，控制[与整张互补切片有关的费用](Ternary/SorrelLowerProject.lean)。

## 整切片的加权访问数（[附录 BFN](paper/sorrelmajority.tex)）

对[每个实际盒子计算费用](Ternary/SorrelMajorityLocal.lean)，得到[经过投影的访问矩](Ternary/SorrelMajorityMean.lean)。

## 同一覆盖的两套局部费率（[附录 BFM](paper/sorrelbranch.tex)）

让[选定轴与其余轴取不同权](Ternary/SorrelBranchDesign.lean)，从而[其余每轴只支付一点五倍](Ternary/SorrelBranchRate.lean)。

## 投影体积（[附录 BFL](paper/sorrelforce.tex)）

将[选定方向的侧大小之积](Ternary/SorrelForceExtent.lean)归一化，得到[通过测试的概率](Ternary/SorrelForceAveraging.lean)。

## 测试整张互补切片（[附录 BFK](paper/sorrelrank.tex)）

[固定选定方向](Ternary/SorrelRankDirections.lean)，让其余方向同时变化。相交盒必须[通过全部选定方向](Ternary/SorrelRankHit.lean)。

## 指数多个切面的共同保证（[附录 BFJ](paper/sorrelextend.tex)）

将[每个测试的费用](Ternary/SorrelExtendCheap.lean)控制在预算之内，得到[指数多个测试的联合结论](Ternary/SorrelExtendFamily.lean)。

## 共享底词的联合回避（[附录 BFI](paper/sorrelsparse.tex)）

只要[各切面的费用](Ternary/SorrelSparseToll.lean)之和小于折扣，就能找到[同一个底词使全部要求成立](Ternary/SorrelSparseSimultaneous.lean)。

## 从平均到全部覆盖者（[附录 BFH](paper/sorrelcore.tex)）

选出[低于一的实际点](Ternary/SorrelCorePick.lean)，排除[任意一个不满足条件的覆盖者](Ternary/SorrelCoreSafe.lean)。

## 稀疏覆盖者的平均数（[附录 BFG](paper/sorrelextreme.tex)）

将[逐点的实际覆盖者](Ternary/SorrelExtremeLow.lean)与[每个切面的尾界](Ternary/SorrelExtremeAverage.lean)联系起来。

## 同一底词填充不同切面（[附录 BFF](paper/sorrelvisual.tex)）

由[填充映射](Ternary/SorrelVisualPatch.lean)将[平均命中率](Ternary/SorrelVisualMeasure.lean)化为切面内的体积。

## 环境立方体的均匀平均（[附录 BFE](paper/sorrelprofile.tex)）

证明[有序且归一化的平均](Ternary/SorrelProfilePositive.lean)与[列表求和交换](Ternary/SorrelProfileLinear.lean)。

## 整系数面上尾界（[附录 BFD](paper/sorrelslice.tex)）

将[有理式化为整数比较](Ternary/SorrelSliceIntegral.lean)，推出[低侧数相交体积小于面内点数](Ternary/SorrelSliceLight.lean)。

## 低单元素侧相交体积（[附录 BFC](paper/sorrelvolume.tex)）

将[低单元素侧盒的面内体积](Ternary/SorrelVolumeCount.lean)累加，得到[指数尾界](Ternary/SorrelVolumePrice.lean)。

## 稀疏端截断（[附录 BFB](paper/sorrelfloor.tex)）

由[半倾斜矩](Ternary/SorrelFloorMoment.lean)控制[低单元素侧指标](Ternary/SorrelFloorTruncate.lean)。

## 每段衰减一半（[附录 BFA](paper/sorrelopener.tex)）

由[整段成本](Ternary/SorrelOpenerHalving.lean)控制[全部完整段](Ternary/SorrelOpenerPower.lean)。

## 显式修正项（[附录 BEZ](paper/sorreldimension.tex)）

求出[一次项的精确系数](Ternary/SorrelDimensionExactly.lean)，得到[不带整体折扣的面上估计](Ternary/SorrelDimensionCorrection.lean)。

## 常数项和一次项（[附录 BEY](paper/sorreluniversal.tex)）

使用[首两项递推](Ternary/SorrelUniversalRecurrence.lean)求出[恰零个自由测试的贡献](Ternary/SorrelUniversalConstant.lean)。

## 每个切面上的单元素侧矩（[附录 BEX](paper/sorrelgeneral.tex)）

汇总[实际盒子相交体积](Ternary/SorrelGeneralIdentify.lean)，给出[全区间矩不等式](Ternary/SorrelGeneralMoment.lean)。

## 实际相交体积与单元素侧（[附录 BEW](paper/sorrelunion.tex)）

计算[切面内的相交体积](Ternary/SorrelUnionVolume.lean)，核对[每个盒子的单项式](Ternary/SorrelUnionEvaluate.lean)。

## 一个指定切片上的倾斜参数（[附录 BEV](paper/sorrelaccumulate.tex)）

设定[非负费用](Ternary/SorrelAccumulatePlan.lean)，使[乘积尺度](Ternary/SorrelAccumulatePrice.lean)只依赖自由轴数。

## 恰一自由轴的修正（[附录 BEU](paper/sorrelcontrol.tex)）

单列[恰一轴项](Ternary/SorrelControlException.lean)，在其消失时[完全去掉整体损失](Ternary/SorrelControlExact.lean)。

## 异质费用的乘积不等式（[附录 BET](paper/sorrelconstant.tex)）

把[同一覆盖中所有出现项](Ternary/SorrelConstantSum.lean)一次性放入[各轴可任意取权的乘积界](Ternary/SorrelConstantTensor.lean)。

## 单盒在全部切面上的权重（[附录 BES](paper/sorreltotal.tex)）

确认[两类侧的费用](Ternary/SorrelTotalWeights.lean)，得到[盒子接受权之积](Ternary/SorrelTotalLoad.lean)。

## 自由轴生成函数（[附录 BER](paper/sorrelscale.tex)）

将[单轴因子](Ternary/SorrelScaleRate.lean)相乘得到[带权生成函数](Ternary/SorrelScaleExpand.lean)。

## 交换切面与盒求和（[附录 BEQ](paper/sorrelgate.tex)）

用[线性性](Ternary/SorrelGateLinear.lean)在[任意有限列表上换序](Ternary/SorrelGateExchange.lean)。

## 全部切面的非负权（[附录 BEP](paper/sorrelband.tex)）

对[逐轴的四项和](Ternary/SorrelBandLocal.lean)迭代得到[切面积分](Ternary/SorrelBandIntegrate.lean)。

## 切片共同上界（[附录 BEO](paper/sorrelupper.tex)）

对每个切面使用[两种上界](Ternary/SorrelUpperFace.lean)，并写成[原始列表上的指标和](Ternary/SorrelUpperSum.lean)。

## 按出现编号筛选（[附录 BEN](paper/sorrelcount.tex)）

[保留重复项的编号](Ternary/SorrelCountLabels.lean)，再利用[同一点不能命中三次](Ternary/SorrelCountSeparation.lean)。

## 实际切面的测试（[附录 BEM](paper/sorrelerror.tex)）

定义[固定轴和自由轴](Ternary/SorrelErrorFaces.lean)，用[共同参数化](Ternary/SorrelErrorTest.lean)检验每个盒子。

## 仅一轴例外（[附录 BEL](paper/sorreltail.tex)）

将[两轴以上的统一折扣](Ternary/SorrelTailExponential.lean)与[零轴、一轴的精确费用](Ternary/SorrelTailPrice.lean)合并。

## 末段截断（[附录 BEK](paper/sorrelbalance.tex)）

从[八段时的严格余量](Ternary/SorrelBalanceFirst.lean)覆盖[不完整的末段](Ternary/SorrelBalanceRemainder.lean)。

## 保留前置常数二（[附录 BEJ](paper/sorrelstep.tex)）

由[有理底数](Ternary/SorrelStepLeak.lean)得到[前八段统一折扣](Ternary/SorrelStepBudget.lean)。

## 传播两轴节省（[附录 BEI](paper/sorrelradius.tex)）

每次[限制后删除一轴](Ternary/SorrelRadiusInduction.lean)，将[原界的九分之八](Ternary/SorrelRadiusRatio.lean)传播到所有更大长度。

## 两轴取整（[附录 BEH](paper/sorrelsharp.tex)）

从[删除一个字母的计数](Ternary/SorrelSharpRestriction.lean)和[两轴整数界](Ternary/SorrelSharpRounding.lean)出发。

## 实际双覆盖中的拉回子族（[附录 BEG](paper/sorrelenvelope.tex)）

同一映射下被[真实盒子支配](Ternary/SorrelEnvelopePhysical.lean)的二元乘积族满足[相同的长度界](Ternary/SorrelEnvelopeThin.lean)。

## 分离族的全长度指数上界（[附录 BEF](paper/sorrelsignals.tex)）

对[短长度](Ternary/SorrelSignalsShort.lean)直接计数，结合分段定理得到[全长度显式上界](Ternary/SorrelSignalsExponential.lean)。

## 整段维数内的严格排除（[附录 BEE](paper/sorrelproductsum.tex)）

在[同一族的行和估计](Ternary/SorrelProductSumMass.lean)中消去共同尺度，得到[分段严格界](Ternary/SorrelProductSumStrict.lean)。

## 严格三次间隔（[附录 BED](paper/sorrelrangesum.tex)）

由[系数严格不等式](Ternary/SorrelRangeSumCubic.lean)排除[达到门槛](Ternary/SorrelRangeSumImpossible.lean)的情形。

## 消去共同放大因子（[附录 BEC](paper/sorrelinsert.tex)）

从[三次下限](Ternary/SorrelInsertSubtract.lean)和系数上限中[约去正因子](Ternary/SorrelInsertIsolate.lean)。

## 扣除对角项的余量（[附录 BEB](paper/sorrelwindow.tex)）

利用[平方放大余量](Ternary/SorrelWindowReserve.lean)达到[扣除对角后的门槛](Ternary/SorrelWindowStart.lean)。

## 倾斜后的行均值（[附录 BEA](paper/sorrelblock.tex)）

将[行均值](Ternary/SorrelBlockRate.lean)与[放大因子](Ternary/SorrelBlockMean.lean)通过平方不等式连接。

## 空集系数的统一上限（[附录 BDZ](paper/sorrellayout.tex)）

代入[基本盒计数](Ternary/SorrelLayoutCrude.lean)获得[与族大小无关的上限](Ternary/SorrelLayoutCeiling.lean)。

## 保留实际族大小的联合估计（[附录 BDY](paper/sorrelroot.tex)）

合并[两个对角项](Ternary/SorrelRootDiagonal.lean)与[整段误差](Ternary/SorrelRootTogether.lean)，此步仍保留实际词数。

## 消去误差中的分母（[附录 BDX](paper/sorrelclip.tex)）

[约去完整幂次](Ternary/SorrelClipCancel.lean)后，得到[统一尺度的带误差](Ternary/SorrelClipCharge.lean)。

## 吸收中间带放大（[附录 BDW](paper/sorrelshifted.tex)）

用[有理步长的放大储备](Ternary/SorrelShiftedReserve.lean)支付[帕斯卡筛子的误差](Ternary/SorrelShiftedPascal.lean)。

## 相同归一化尺度（[附录 BDV](paper/sorrelgap.tex)）

证明[左项](Ternary/SorrelGapFirst.lean)与[右项](Ternary/SorrelGapSecond.lean)各自都不超过共同上界。

## 对角项的实际盒对界（[附录 BDU](paper/sorrelleverage.tex)）

将[倒数端点](Ternary/SorrelLeverageInverse.lean)和[正向端点](Ternary/SorrelLeverageForward.lean)上的距离和估计用于同一族。

## 两项费用等比衰减（[附录 BDT](paper/sorrelstone.tex)）

通过分块吸收[负阶矩](Ternary/SorrelStoneSmall.lean)和[正阶矩](Ternary/SorrelStoneLarge.lean)的放大系数。

## 二阶误差（[附录 BDS](paper/sorrelsmooth.tex)）

分别控制[倒数端点](Ternary/SorrelSmoothLeft.lean)和[正向端点](Ternary/SorrelSmoothRight.lean)，避免为一次项付费。

## 两个对角半径（[附录 BDR](paper/sorrelpolynomial.tex)）

通过[两次配方](Ternary/SorrelPolynomialIdentity.lean)证明[两个半径都在可用范围](Ternary/SorrelPolynomialRegime.lean)。

## 整个区间同时满足条件（[附录 BDQ](paper/sorrelshift.tex)）

先证明[端点蕴含可行性](Ternary/SorrelShiftAdmissible.lean)，再覆盖[整段整数阶矩](Ternary/SorrelShiftInterval.lean)，无需枚举维数。

## 利用斜率低于四分之一的余量（[附录 BDP](paper/sorrelfilter.tex)）

计算[两个割线斜率](Ternary/SorrelFilterSlopes.lean)，吸收[三次幂代价](Ternary/SorrelFilterPrice.lean)。

## 等比取值区间（[附录 BDO](paper/sorrelflat.tex)）

确定[放大步长](Ternary/SorrelFlatStep.lean)及[整段取值的两个端点](Ternary/SorrelFlatInterval.lean)。

## 基本步长（[附录 BDN](paper/sorrelcost.tex)）

证明[整段放大至少两倍](Ternary/SorrelCostRoot.lean)，同时控制[短距离内的放大](Ternary/SorrelCostShort.lean)。

## 分段幂次比较（[附录 BDM](paper/sorrelbounds.tex)）

从[两个初等不等式](Ternary/SorrelBoundsBernoulli.lean)推出[等长分段估计](Ternary/SorrelBoundsBlock.lean)。

## 分离族的双取值判据（[附录 BDL](paper/sorreldecay.tex)）

对[实际数组应用筛子](Ternary/SorrelDecayTrap.lean)，得到[两点取值控制盒对质量](Ternary/SorrelDecayBudget.lean)的必要条件。

## 一段取值的可行条件（[附录 BDK](paper/sorrelmetrics.tex)）

在每个[可行取值](Ternary/SorrelMetricsEvaluation.lean)上按同一标准估计，得到[整段矩的误差](Ternary/SorrelMetricsInterval.lean)。

## 吸收距离权重（[附录 BDJ](paper/sorrelsupply.tex)）

通过[标量条件](Ternary/SorrelSupplyAbsorb.lean)把按矩变化的代价变成[共同上界](Ternary/SorrelSupplyPrice.lean)。

## 带符号矩控制空集项（[附录 BDI](paper/sorrelcombined.tex)）

利用[两数组之差](Ternary/SorrelCombinedDifference.lean)，得到[两个取值加中间带误差](Ternary/SorrelCombinedTrap.lean)的比较定理。

## 两次取值的费用（[附录 BDH](paper/sorrelreduction.tex)）

把[两项幂次上界](Ternary/SorrelReductionMoments.lean)汇总成[对角费用](Ternary/SorrelReductionBill.lean)。

## 合并两个尾界（[附录 BDG](paper/sorrelvalue.tex)）

将[正负幂的尾部](Ternary/SorrelValueTails.lean)合并成[非负上界](Ternary/SorrelValueBoth.lean)。

## 生成函数取值（[附录 BDF](paper/sorreldemand.tex)）

由[整数幂次交换](Ternary/SorrelDemandPowers.lean)把正负两个方向的矩写成[生成函数取值](Ternary/SorrelDemandEvaluation.lean)。

## 保留空集系数（[附录 BDE](paper/sorrelorigin.tex)）

选择[按基数等比排列的点](Ternary/SorrelOriginWeight.lean)，证明[空集项至少保留一半](Ternary/SorrelOriginRetain.lean)。

## 只需中间一段的矩（[附录 BDD](paper/sorreltransfer.tex)）

在[三角区域](Ternary/SorrelTransferBand.lean)内归纳，给出[有符号筛选误差](Ternary/SorrelTransferLift.lean)。

## 拒绝矩的递推（[附录 BDC](paper/sorrelprice.tex)）

将[边界矩](Ternary/SorrelPriceRejected.lean)按[三项递推](Ternary/SorrelPriceStep.lean)向内传递。

## 外侧尾界（[附录 BDB](paper/sorrelseparate.tex)）

使用[三次多项式不等式](Ternary/SorrelSeparatePeak.lean)，得到[外侧尾界](Ternary/SorrelSeparateRight.lean)。

## 内侧尾界（[附录 BDA](paper/sorrelsigned.tex)）

分段估计[抛物线](Ternary/SorrelSignedPeak.lean)，得到[内侧尾界](Ternary/SorrelSignedLeft.lean)。

## 原点与中点（[附录 BCZ](paper/sorrelsample.tex)）

给出[原点附近的保留率](Ternary/SorrelSampleOrigin.lean)及[中点以外的系数界](Ternary/SorrelSampleEnvelope.lean)。

## 单位区间损失（[附录 BCY](paper/sorrelrestriction.tex)）

利用[凸组合](Ternary/SorrelRestrictionCeiling.lean)，证明[拒绝权重](Ternary/SorrelRestrictionRemainder.lean)不超过 $2^{r+t}z^t$。

## 帕斯卡筛子（[附录 BCX](paper/sorrelrange.tex)）

将[筛选函数](Ternary/SorrelRangePascal.lean)写成非负系数多项式乘以偶次幂，得到[超出单位区间仍非负](Ternary/SorrelRangePositive.lean)。

## 有理数幂次（[附录 BCW](paper/sorrelcolumn.tex)）

从[幂次比较](Ternary/SorrelColumnMonotone.lean)得到后续所需的[倒数比较](Ternary/SorrelColumnInverse.lean)。

## 多项式差的改进估计（[附录 BCV](paper/sorrelidentity.tex)）

使用[联合二色展开](Ternary/SorrelIdentityControl.lean)，将[两个距离权重的系数代价降到 $b^{2n}$](Ternary/SorrelIdentityTransfer.lean)。这是为正系数筛选准备的估计。

## 两列系数的总和相等（[附录 BCU](paper/sorrelfactor.tex)）

[每个三元组至少有一个零因子](Ternary/SorrelFactorZero.lean)，所以[两列系数总和严格相等](Ternary/SorrelFactorMass.lean)。

## 多项式差的三元组表示（[附录 BCT](paper/sorrelsquare.tex)）

[交换子集和与三元组和](Ternary/SorrelSquareTransport.lean)，得到[任意有理参数下的恒等式](Ternary/SorrelSquareGap.lean)，不要求三色分离。

## 删去行对角项再展开（[附录 BCS](paper/sorrelgram.tex)）

[先令行对角项为零](Ternary/SorrelGramMain.lean)，再得到[逐子集成立的三元组恒等式](Ternary/SorrelGramOff.lean)。

## 对角多项式的距离参数（[附录 BCR](paper/sorreldiagonal.tex)）

[取两个端点相同](Ternary/SorrelDiagonalKernel.lean)，[参数至少为一半时使用长距离界](Ternary/SorrelDiagonalEstimate.lean)。

## 空集系数的下界（[附录 BCQ](paper/sorreloutput.tex)）

[两个系数列均非负](Ternary/SorrelOutputPolynomials.lean)，[用非对角距离核给出空集系数下界](Ternary/SorrelOutputFloor.lean)。

## 两个带标记行相乘（[附录 BCP](paper/sorrelgenerator.tex)）

[只在选中的位置乘循环符号](Ternary/SorrelGeneratorScores.lean)，[按首位展开就得到目标核](Ternary/SorrelGeneratorExpansion.lean)。

## 按子集记录系数（[附录 BCO](paper/sorrelcorner.tex)）

用[布尔词表示子集](Ternary/SorrelCornerMasks.lean)，[在零点评价只取空集系数](Ternary/SorrelCornerLinear.lean)。

## 只付一次二色耦合的代价（[附录 BCN](paper/sorrelframe.tex)）

[令初始自由块为空](Ternary/SorrelFrameTransfer.lean)，得到[仍支持任意有界分离权重的转移估计](Ternary/SorrelFrameTests.lean)。

## 按未处理轴归纳（[附录 BCM](paper/sorrelthin.tex)）

[单步费用精确合并](Ternary/SorrelThinCombination.lean)，无论把轴移入自由块还是删去该轴并筛选，[都保留归纳条件](Ternary/SorrelThinInduction.lean)。

## 两类核混合的乘积（[附录 BCL](paper/sorrelrim.tex)）

[空块对应两个端点](Ternary/SorrelRimHybrid.lean)，[在任一块头部加一轴](Ternary/SorrelRimRecurrences.lean)就乘上对应的局部核。

## 一个自由通道与三个排色通道（[附录 BCK](paper/sorrelanchor.tex)）

按[自由项和三个排色项](Ternary/SorrelAnchorDecompose.lean)拆开，[一次计费而非分别放大两条距离](Ternary/SorrelAnchorPrice.lean)。

## 先在限制后估计再返回原列表（[附录 BCJ](paper/sorrelcube.tex)）

[先对过滤后的盒族估价](Ternary/SorrelCubeRestricted.lean)，[带上三个筛选条件返回原列表](Ternary/SorrelCubeActive.lean)。

## 三项系数绝对值之和（[附录 BCI](paper/sorrelfiber.tex)）

[系数总价恰为 $b^2-r$](Ternary/SorrelFiberFees.lean)，等色条件和第二个符号都能[放进同一盒对权重](Ternary/SorrelFiberTests.lean)。

## 只在剩下的两种颜色上展开（[附录 BCH](paper/sorrelcontrast.tex)）

[剩余两色赋相反符号](Ternary/SorrelContrastBinary.lean)，[三项分离展开](Ternary/SorrelContrastFlat.lean)同时处理两条距离权重。

## 先分离单轴符号项（[附录 BCG](paper/sorrellift.tex)）

用[循环符号表](Ternary/SorrelLiftLocal.lean)计算局部核，减去自由轴项后，[余项按缺失颜色数收费](Ternary/SorrelLiftSplit.lean)。

## 未排色轴的符号费用（[附录 BCF](paper/sorrelwitness.tex)）

[不受限轴的乘积](Ternary/SorrelWitnessFree.lean)正好是先前的带权符号，[每轴预算乘以 2.226](Ternary/SorrelWitnessGrowth.lean)。

## 吸收额外的正负号（[附录 BCE](paper/sorreltests.tex)）

[允许任意单索引与盒对权重](Ternary/SorrelTestsLinear.lean)，因此可[吸收更多有界的乘积因子](Ternary/SorrelTestsFilter.lean)。

## 同时限制三个索引（[附录 BCD](paper/sorreltruncate.tex)）

[三个索引用相同条件筛选](Ternary/SorrelTruncateRestrict.lean)，删掉已排色的一轴后[仍有三色分离](Ternary/SorrelTruncateSeparate.lean)。

## 分开测试函数与三元组费用（[附录 BCC](paper/sorreltravel.tex)）

[只对互异索引求和](Ternary/SorrelTravelForm.lean)，[两个顺序等价](Ternary/SorrelTravelExpansion.lean)。

## 同一切片中的双向奇偶配额（[附录 BCB](paper/sorrelline.tex)）

[两类各占至少 5/16](Ternary/SorrelLineThreshold.lean)。若所有盒对都达不到这个条件，[同一面上的活跃全双元素侧盒数严格小于 $4(187/125)^n$](Ternary/SorrelLineCover.lean)。

## 恢复两个符号类的整数个数（[附录 BCA](paper/sorrelmask.tex)）

[按分离轴数的奇偶性筛选](Ternary/SorrelMaskClasses.lean)，[把两个整数计数写成带符号和](Ternary/SorrelMaskIdentity.lean)。

## 固定权重后再选盒对（[附录 BBZ](paper/sorrelsigns.tex)）

[每个半距离权重都为正](Ternary/SorrelSignsStrict.lean)，因此存在[偏差不超过阈值的盒对](Ternary/SorrelSignsWitness.lean)。不同权重不保证同一对。

## 绝对偏差换成相对比例（[附录 BBY](paper/sorrelsieve.tex)）

在盒数条件下[三个因子同时有下界](Ternary/SorrelSieveThreshold.lean)，于是[总偏差至多占可用总量的 3/8](Ternary/SorrelSieveBalance.lean)。

## 从长距离换回半距离（[附录 BBX](paper/sorrelabsolute.tex)）

[底数取 1.496](Ternary/SorrelAbsoluteRates.lean)，[距离最多为维数](Ternary/SorrelAbsoluteBridge.lean)，因而可以把稍长半径处的下界换算回原权重。

## 同时控制所有盒对的绝对偏差（[附录 BBW](paper/sorrelcancel.tex)）

[根据内层和选择每对的符号](Ternary/SorrelCancelOrientation.lean)，得到[全部有序对的加权绝对偏差界](Ternary/SorrelCancelCost.lean)。

## 从实际覆盖拉回盒族（[附录 BBV](paper/sorreltriple.tex)）

[实际盒子在同一点最多付款两次](Ternary/SorrelTripleOwners.lean)。若所有双元素侧测试共用[同一映射](Ternary/SorrelTriplePull.lean)并且测试命中蕴含原盒命中，便具有三色分离。

## 互异三元组的抵消（[附录 BBU](paper/sorrelscatter.tex)）

[删去重合项](Ternary/SorrelScatterSplit.lean)，得到[显式有理数抵消估计](Ternary/SorrelScatterCancellation.lean)。方法出自 [Girardi 等](https://arxiv.org/abs/2612.20309)，这里的底数略作放大，允许两个重复词。

## 端点修正的总费用（[附录 BBT](paper/sorrelweight.tex)）

[每对至多两倍距离权重](Ternary/SorrelWeightRefund.lean)，[用盒数界吸收修正项](Ternary/SorrelWeightRate.lean)。

## 按索引删除两个端点（[附录 BBS](paper/sorrelholder.tex)）

[分别删去两个端点](Ternary/SorrelHolderDelete.lean)；[重合三元组的符号恒为正](Ternary/SorrelHolderErase.lean)。

## 允许重合的符号估计（[附录 BBR](paper/sorreldenominator.tex)）

[比较四次幂](Ternary/SorrelDenominatorPowers.lean)后得到[常数为五的估计](Ternary/SorrelDenominatorInclusive.lean)。

## 符号和的外层插值（[附录 BBQ](paper/sorrelprojection.tex)）

以[非负和控制带符号的量](Ternary/SorrelProjectionDomination.lean)，[同时代入两种四阶矩](Ternary/SorrelProjectionHolder.lean)。

## 严格小于9/4的插值底数（[附录 BBP](paper/sorrelaxis.tex)）

[精确选择三个有理数](Ternary/SorrelAxisConstants.lean)，[用三次幂放大权重、四次幂控制总量](Ternary/SorrelAxisPrice.lean)。

## 盒对权重可以独立选择（[附录 BBO](paper/sorreltilt.tex)）

[固定一对后的内层求和](Ternary/SorrelTiltFull.lean)只差一个距离符号，[外层权重可任意有界](Ternary/SorrelTiltOuter.lean)。

## 以维数表示的四阶矩（[附录 BBN](paper/sorreluniform.tex)）

[绝对值不改变四次幂](Ternary/SorrelUniformMagnitude.lean)，[用盒数上界代入](Ternary/SorrelUniformNorm.lean)。

## 无需三色分离的下界（[附录 BBM](paper/sorreldistance.tex)）

[能量下界允许任意重复词](Ternary/SorrelDistanceLower.lean)，只按索引删去对角项，[可同时使用长距离上界](Ternary/SorrelDistanceExtremes.lean)。

## 中心化后的平方和（[附录 BBL](paper/sorrelmatch.tex)）

[先减去均值](Ternary/SorrelMatchGap.lean)，[所有有序对相加得到加权平方和](Ternary/SorrelMatchVariance.lean)。

## 内积逐轴相乘（[附录 BBK](paper/sorrelstretch.tex)）

把[带权内积](Ternary/SorrelStretchLift.lean)逐轴拆开，[均值等式对每一个词成立](Ternary/SorrelStretchMean.lean)。

## 下界的单轴平均向量（[附录 BBJ](paper/sorrelrestrict.tex)）

在[非负权重](Ternary/SorrelRestrictMass.lean)下相同字母额外得到一项，[均匀平均](Ternary/SorrelRestrictMeans.lean)后得到 $(1+2q)/3$。

## 半距离核与盒数（[附录 BBI](paper/sorrelcap.tex)）

[半径一给出总数界](Ternary/SorrelCapLength.lean)；对所有索引中心求和后扣除对角项，得[半距离费用不超过盒数](Ternary/SorrelCapEnergy.lean)。

## 逐中心的长距离上界（[附录 BBH](paper/sorrelradial.tex)）

[每个排色模式至多两个索引通过](Ternary/SorrelRadialColumn.lean)，故[每个中心词都有上界](Ternary/SorrelRadialEstimate.lean)，包括盒族之外的词。

## 以任意词为中心的排色费用（[附录 BBG](paper/sorrelpanel.tex)）

[给中心色不同费用](Ternary/SorrelPanelWeights.lean)，仍然[每种设置至多有两个付款者](Ternary/SorrelPanelPanel.lean)。

## 两个非零付款者（[附录 BBF](paper/sorrelfourthbound.tex)）

[取走一个非零项](Ternary/SorrelFourthBoundSingle.lean)，余下至多一个，从而[不需假设其余项为正](Ternary/SorrelFourthBoundDouble.lean)。

## 短距离核的总体积（[附录 BBE](paper/sorrelshape.tex)）

[两种费用分别求和](Ternary/SorrelShapeCosts.lean)，在 $0\le q\le1/2$ 得到[有序对总量上界](Ternary/SorrelShapePairs.lean)。

## 每个设置只支持一对（[附录 BBD](paper/sorrelcensus.tex)）

从[无序对唯一性](Ternary/SorrelCensusUnique.lean)推出[总费用至多两份](Ternary/SorrelCensusBill.lean)，未使用的设置也包括在内。

## 短距离的四种设置（[附录 BBC](paper/sorrelchamber.tex)）

[星号要求相等，其余设置排除一色](Ternary/SorrelChamberPrices.lean)。两个盒对同时通过时，[第一对与第二对的一端不能形成三色](Ternary/SorrelChamberLock.lean)。

## 多个乘积的共同支撑（[附录 BBB](paper/sorrelcollision.tex)）

[非负乘积保序](Ternary/SorrelCollisionProducts.lean)；同一设置下三个乘积都非零时，[逐轴有共同支撑](Ternary/SorrelCollisionMeeting.lean)。

## 两种四阶矩（[附录 BBA](paper/sorrelfourth.tex)）

先估计[全部设置上的四阶矩](Ternary/SorrelFourthMoment.lean)，再估计[实际盒对采样的四阶矩](Ternary/SorrelFourthSamples.lean)。

## 非对角项的总费用（[附录 BAZ](paper/sorrelcollapse.tex)）

[数清有序对](Ternary/SorrelCollapseSizes.lean)，再[求和得到二阶能量上界](Ternary/SorrelCollapseControl.lean)。

## 同一行至多两个非零项（[附录 BAY](paper/sorrelecho.tex)）

[先交换设置求和与盒对求和](Ternary/SorrelEchoGram.lean)，[只留下原盒对及其反向](Ternary/SorrelEchoCharge.lean)。

## 带权行和的平方（[附录 BAX](paper/sorrelwalsh.tex)）

[对角项与设置无关](Ternary/SorrelWalshPieces.lean)，余下的[可按有序盒对展开](Ternary/SorrelWalshDecompose.lean)。

## 盒对行的精确内积（[附录 BAW](paper/sorrelphase.tex)）

[相乘得到盒对行](Ternary/SorrelPhaseCharacters.lean)，[任一轴标记不同即正交](Ternary/SorrelPhaseDot.lean)。

## 四列正负号表（[附录 BAV](paper/sorrelgradient.tex)）

[四列正交](Ternary/SorrelGradientOrthogonal.lean)把[三元组的分离奇偶性](Ternary/SorrelGradientSigns.lean)写成一个行值乘距离符号。

## 在实际盒对标记处求和（[附录 BAU](paper/sorreldoubleton.tex)）

[枚举所有目标词](Ternary/SorrelDoubletonAlphabet.lean)，[每个目标至多被采样两次](Ternary/SorrelDoubletonIntegral.lean)，无需假定盒子互异。

## 一对遗漏词的四符号标记（[附录 BAT](paper/sorrelpairs.tex)）

[相等记星、不同记缺色](Ternary/SorrelPairsColumn.lean)，得到的词[唯一确定无序索引对](Ternary/SorrelPairsSidon.lean)。

## 不同索引的三色分离（[附录 BAS](paper/sorreltags.tex)）

[三色分离](Ternary/SorrelTagsCondition.lean)等价于[任意点最多被两个双元素侧盒子击中](Ternary/SorrelTagsPhysical.lean)。只含两个索引时允许遗漏词重复。

## 一对索引的两个次序（[附录 BAR](paper/sorrelrows.tex)）

[有序对标记](Ternary/SorrelRowsUnordered.lean)把每个系数只取一次，[正反次序合计至多两份](Ternary/SorrelRowsCharge.lean)。

## 距离核的乘法（[附录 BAQ](paper/sorrelseries.tex)）

[逐轴算相关量](Ternary/SorrelSeriesTest.lean)；[距离核](Ternary/SorrelSeriesRadial.lean)在相等位置取一，其余位置取参数值。

## 各轴设置的乘积展开（[附录 BAP](paper/sorrelproduct.tex)）

把[逐轴乘积](Ternary/SorrelProductFactors.lean)按首字母拆开，[枚举全部设置](Ternary/SorrelProductSettings.lean)，空词也贡献一次。

## 有理四阶插值（[附录 BAO](paper/sorrelaverage.tex)）

两次使用[有限柯西不等式](Ternary/SorrelAverageCauchy.lean)，得到[无分数次幂的四阶估计](Ternary/SorrelAverageQuartic.lean)。

## 按索引删除对角项（[附录 BAN](paper/sorrelexchange.tex)）

[交换两层求和](Ternary/SorrelExchangePosition.lean)，再[只删同一索引](Ternary/SorrelExchangeEdges.lean)，不同索引可以携带相同的词。

## 带重数的求和（[附录 BAM](paper/sorrelsum.tex)）

[列表求和](Ternary/SorrelSumLinear.lean)保留重复项；索引无重复时可[单独取出指定系数](Ternary/SorrelSumPrice.lean)。

## 符号区间与偶次幂（[附录 BAL](paper/sorrelscalar.tex)）

用[两侧符号区间](Ternary/SorrelScalarSigned.lean)处理乘积；[四次幂比较](Ternary/SorrelScalarFourth.lean)不需要取实数根。

## 有理数上的幂估计（[附录 BAK](paper/sorrelorder.tex)）

从[非负乘积](Ternary/SorrelOrderBounds.lean)推出[幂比较和指数合并](Ternary/SorrelOrderPowers.lean)，用于后面的有限维常数。

## 相对超额的指数从三次降为二次（[附录 BAJ](paper/nardamplify.tex)）

[显式计算插值后的指数](Ternary/NardAmplifyBound.lean)，[得到任意维度的实际盒子列表](Ternary/NardAmplifyCovers.lean)。这是上界，不是对原猜想的下界证明。

## 每个尺度只拼接五次（[附录 BAI](paper/nardresult.tex)）

[从高度零开始逐档推进](Ternary/NardResultSchedule.lean)，[对任意目标高度得到满足两个预算的混合覆盖](Ternary/NardResultMixed.lean)。

## 逐档相加得到二次指数（[附录 BAH](paper/nardratio.tex)）

[每档只推进五次](Ternary/NardRatioRoof.lean)，将每档实际的对数开销[精确求和](Ternary/NardRatioPrice.lean)。

## 覆盖相邻档之间的全部高度（[附录 BAG](paper/nardwindow.tex)）

[只补实际还缺的高度](Ternary/NardWindowExtend.lean)，[同一档可以重复使用](Ternary/NardWindowCopies.lean)。

## 固定斜率的拼接检验（[附录 BAF](paper/nardflag.tex)）

满足 $5h\le H+5$ 时，[分枝数与维数都在预算内](Ternary/NardFlagAxes.lean)，可[把已有增益乘以 $2^h$](Ternary/NardFlagStep.lean)。

## 按尺度限制信号数（[附录 BAE](paper/nardsteps.tex)）

[每一档有独立的预算](Ternary/NardStepsScale.lean)，[控制这一档的所有信号字母表](Ternary/NardStepsSignal.lean)。

## 多项式维数的指数分枝（[附录 BAD](paper/nardcache.tex)）

[超过半数的键提供完整分枝](Ternary/NardCacheMajority.lean)。以 $s$ 为满足 $h\le 2^s$ 的最小非负整数时，[实际轴数对分枝数为多项式，信号数对树高也为多项式](Ternary/NardCacheGate.lean)。

## 同一可靠度参数适用于所有高度（[附录 BAC](paper/nardsquare.tex)）

[先作一个短段，再接整段](Ternary/NardSquareShift.lean)，[对所有树高同时控制三项开销](Ternary/NardSquareReach.lean)。

## 拼接已完成的整段（[附录 BAB](paper/nardaccount.tex)）

[以单一空键为起点](Ternary/NardAccountInitial.lean)，[在已有结构之前加入一段](Ternary/NardAccountJoint.lean)。

## 固定段长下的统一控制（[附录 BAA](paper/nardsaved.tex)）

[用指数预算覆盖整段](Ternary/NardSavedBill.lean)，并[同时跟踪失败数和动作信号](Ternary/NardSavedDrift.lean)。

## 恢复真实可用率（[附录 AZZ](paper/nardoracle.tex)）

[将两种损失相加](Ternary/NardOracleExact.lean)，[整段的粗筛失败只另收一单位](Ternary/NardOracleBudget.lean)。

## 段尾提高粗筛可靠性（[附录 AZY](paper/nardscore.tex)）

[段内重复二分](Ternary/NardScoreSteps.lean)，只在[段尾集中提高粗筛成功率](Ternary/NardScoreRepeat.lean)。

## 一个分枝层的固定代价（[附录 AZX](paper/nardrow.tex)）

[先给本段预留时间区间](Ternary/NardRowStart.lean)，每层[只作一次二分和八次独立尝试](Ternary/NardRowGrowth.lean)。

## 多次重试的精确代价（[附录 AZW](paper/nardchain.tex)）

[重复合并两组等宽的副本](Ternary/NardChainCopies.lean)，从而[实现实际的八次选择](Ternary/NardChainMajority.lean)。

## 把维数、信号与失败率同时记账（[附录 AZV](paper/nardbias.tex)）

[把各上界写进同一组参数](Ternary/NardBiasBudget.lean)，[核对两类乘积的实际轴数](Ternary/NardBiasBranch.lean)。

## 八次尝试恢复半数门槛（[附录 AZU](paper/nardturn.tex)）

[失败率逐次平方](Ternary/NardTurnProbability.lean)，利用[八次尝试后失败率低于一半](Ternary/NardTurnEight.lean)避免每一层都按总树高增加候选数。

## 不作除法的条件失败预算（[附录 AZT](paper/nardtop.tex)）

[用整数不等式记录损失](Ternary/NardTopQuota.lean)，[重试不增加损失，二分至多翻倍](Ternary/NardTopPreserve.lean)。

## 粗筛通过后的成功率不变（[附录 AZS](paper/nardchoose.tex)）

[逐行计数](Ternary/NardChooseRows.lean)，真实成功数和粗筛成功数[同乘相同因子](Ternary/NardChooseShared.lean)。粗筛通过而真实失败时不会重新选择。

## 两次尝试的因子（[附录 AZR](paper/nardband.tex)）

[失败必须两个副本都失败](Ternary/NardBandMiss.lean)。[成功数的因式分解](Ternary/NardBandFactor.lean)正好和下一步的真实成功数匹配。

## 精确的粗筛人数（[附录 AZQ](paper/nardpair.tex)）

[真实成功数不超过粗筛成功数](Ternary/NardPairBounds.lean)，[二分后粗筛通过数取平方](Ternary/NardPairSquare.lean)。

## 在本段上方增加一层二分（[附录 AZP](paper/nardcopy.tex)）

[首位为零且两侧粗筛通过才接受](Ternary/NardCopyFlag.lean)，[分枝数翻倍而每个时间界只增一](Ternary/NardCopyLevel.lean)。

## 两次尝试只使浅区间翻倍（[附录 AZO](paper/nardrange.tex)）

[跟踪延迟副本的终点](Ternary/NardRangeWest.lean)，证明[深移动共用同一个区间](Ternary/NardRangeMerge.lean)。

## 选第一个粗筛成功的副本（[附录 AZN](paper/nardguess.tex)）

[左右不同的来源不可能撞码](Ternary/NardGuessDisjoint.lean)。[选择器只检查粗筛](Ternary/NardGuessDecode.lean)，不要求重建下层是否成功。

## 只延迟本段的浅移动（[附录 AZM](paper/nardshift.tex)）

[两类移动的增量区间不交](Ternary/NardShiftTiming.lean)，所以[去掉延迟后仍可解码](Ternary/NardShiftRecover.lean)。

## 粗筛与真实可用性（[附录 AZL](paper/nardcoarse.tex)）

[粗筛通过不保证真实可用](Ternary/NardCoarseLayer.lean)。[把原有信号增量平移](Ternary/NardCoarseStart.lean)，为本段新增的移动留出区间。

## 单元素侧种类数增强暗窗回避定理（[附录 AZK](paper/hemlockmaps.tex)）

若少 $k$ 盒，暗窗循环的两倍维数[至少为 $(k+1)2^n+2P+E$](Ternary/HemlockMapsCharge.lean)。若少一盒，任意[追加少于 $2^n+P+E/2$ 个测试](Ternary/HemlockMapsRobust.lean)仍能找到非零暗窗边界。

## 每种非空单元素侧集合至少增加一维（[附录 AZJ](paper/hemlockteller.tex)）

[只计实际出现的不同非零编码](Ternary/HemlockTellerCount.lean)，[逐层累计增量](Ternary/HemlockTellerBound.lean)，不重复使用同一层的维数。

## 同一新掩码上的观测可同时计费（[附录 AZI](paper/hemlockdense.tex)）

[连接三角见证](Ternary/HemlockDenseCore.lean)，得到[相邻两层维数差的下界](Ternary/HemlockDenseIncrement.lean)。

## 亮窗循环的掩码过滤（[附录 AZH](paper/hemlockdawn.tex)）

[只允许掩码不超过给定值](Ternary/HemlockDawnTop.lean)。[最低一层](Ternary/HemlockDawnLayer.lean)已经容纳整个线偶空间。

## 每个实际盒子的最高掩码（[附录 AZG](paper/hemlocknight.tex)）

[逐轴分解读数](Ternary/HemlockNightTable.lean)，证明[所标记窗口的最大掩码恰等于单元素侧编码](Ternary/HemlockNightBound.lean)。

## 单元素侧的轴集合与星号掩码（[附录 AZF](paper/hemlockwidth.tex)）

[按二进制编码](Ternary/HemlockWidthProfile.lean)，为每个盒子[取一个掩码恰好相同的窗口](Ternary/HemlockWidthMask.lean)。

## 星号层的独立信息可以相加（[附录 AZE](paper/hemlocksignal.tex)）

[线偶见证在所有有星窗口上消失](Ternary/HemlockSignalStar.lean)，故可将这些窗口的独立观测数[加到物理层的维数之上](Ternary/HemlockSignalBonus.lean)。

## 保留物理层的全部独立信息（[附录 AZD](paper/hemlockfare.tex)）

[把点观测变成无星窗口观测](Ternary/HemlockFareGrid.lean)，得到[亮窗循环至少有 $2^n$ 维](Ternary/HemlockFarePrice.lean)。

## 实际点表诱导亮窗循环（[附录 AZC](paper/hemlockconnect.tex)）

[任意点表的窗口读数都是循环](Ternary/HemlockConnectRead.lean)。[读数仅在亮窗上非零等价于可见](Ternary/HemlockConnectBright.lean)，包括实际盒和线偶表。

## 同一个算子上的亮暗循环（[附录 AZB](paper/hemlocksigned.tex)）

[归纳证明自伴](Ternary/HemlockSignedAdjoint.lean)，从而[可以直接比较同一算子的两个支撑子空间](Ternary/HemlockSignedThreshold.lean)。

## 全一矩阵的逐轴求和（[附录 AZA](paper/hemlockorth.tex)）

[所有方向选全一矩阵](Ternary/HemlockOrthUniform.lean)，写出[首轴项与尾轴项](Ternary/HemlockOrthHeads.lean)。

## 窗口内积的四行分解（[附录 AYZ](paper/hemlockabsorb.tex)）

[按首字母拆开枚举](Ternary/HemlockAbsorbSum.lean)，再[逐行计算内积](Ternary/HemlockAbsorbSplit.lean)。

## 所有门选择共享的维数差（[附录 AYY](paper/hemlockregion.tex)）

[代入实际标记总数](Ternary/HemlockRegionCompare.lean)，得到[少一盒的充要等式](Ternary/HemlockRegionTie.lean)：暗窗循环维数比亮窗转置循环维数多 $E/2$，差值不依赖各轴算子。

## 暗窗支撑空间的精确维数（[附录 AYX](paper/hemlockvisual.tex)）

在任意包含全部亮窗的 $Y$ 外，[循环全是边界](Ternary/HemlockVisualDual.lean)。[维数修正](Ternary/HemlockVisualBalance.lean)由支撑在 $Y$ 上的转置循环给出。

## 边界空间的维数（[附录 AYW](paper/hemlockbridge.tex)）

[同步限制给出秩与零度的关系](Ternary/HemlockBridgeRestriction.lean)，[边界维数](Ternary/HemlockBridgeImage.lean)为 $(4^n-2^n)/2$。

## 限制输入和限制输出同步（[附录 AYV](paper/hemlockspan.tex)）

[线性映射的两种限制](Ternary/HemlockSpanLinear.lean)有[相同的维数损失](Ternary/HemlockSpanJoint.lean)。

## 观测中的精确冗余修正（[附录 AYU](paper/hemlockbeam.tex)）

[局部维数恒等式](Ternary/HemlockBeamCount.lean)与[决定集情形](Ternary/HemlockBeamFull.lean)。

## 冗余空间在相反的一侧跃迁（[附录 AYT](paper/hemlockseal.tex)）

[新读数不增加关系](Ternary/HemlockSealOld.lean)，[冗余读数增加一维关系](Ternary/HemlockSealNew.lean)。

## 新读数的两种情况（[附录 AYS](paper/hemlockclock.tex)）

[提供一维新信息](Ternary/HemlockClockTest.lean)，或[由已有读数组合而成](Ternary/HemlockClockExisting.lean)。

## 冗余线性问题可在原测试集内表示（[附录 AYR](paper/hemlockleaf.tex)）

[消去一个坐标](Ternary/HemlockLeafCheck.lean)并[递归表示整个线性问题](Ternary/HemlockLeafSpan.lean)。

## 指定支撑上的线性关系（[附录 AYQ](paper/hemlockwing.tex)）

[关系空间](Ternary/HemlockWingCode.lean)与[相离支撑的配对为零](Ternary/HemlockWingSupport.lean)。

## 窗口表上的配对（[附录 AYP](paper/hemlockflow.tex)）

[二元内积](Ternary/HemlockFlowPair.lean)与[单点取值](Ternary/HemlockFlowSites.lean)。

## 非零检验恰好损失一维（[附录 AYO](paper/hemlocklight.tex)）

[上界](Ternary/HemlockLightCut.lean)与[逐个消元得到的严格损失](Ternary/HemlockLightStrict.lean)。

## 全空间与单个线性检验（[附录 AYN](paper/hemlockdegree.tex)）

[所有表的维数](Ternary/HemlockDegreeArena.lean)、[闭链维数及限制空间](Ternary/HemlockDegreeChannels.lean)。

## 任意窗口子空间的维数（[附录 AYM](paper/hemlockcount.tex)）

[取一组观测基](Ternary/HemlockCountBasis.lean)，用[独立表和决定表的比较](Ternary/HemlockCountCompare.lean)刻画维数。

## 任意选算子、任意追加测试都要留下边界（[附录 AYL](paper/hemlocklower.tex)）

若盒数至多为 $2^n-k$，则[不可见边界维数至少为 $(2^n(k+1)+E)/2-|B|$](Ternary/HemlockLowerForce.lean)。只需[一个算子和一组小测试排除所有非零边界](Ternary/HemlockLowerTest.lean)，即可证明该覆盖的原下界。

## 同一组支点见证暗窗边界的维数（[附录 AYK](paper/hemlockloose.tex)）

[扣除明窗与额外测试的费用](Ternary/HemlockLooseReserve.lean)，[剩下的空间恰为指定支撑的深层边界](Ternary/HemlockLooseLift.lean)。

## 把重窗盈余计入秩（[附录 AYJ](paper/hemlocktheta.tex)）

[重窗盈余](Ternary/HemlockThetaCost.lean)精确减少[可用于观测闭链的窗口数](Ternary/HemlockThetaBudget.lean)。

## 暗窗闭链是两层以下的边界（[附录 AYI](paper/hemlockproject.tex)）

[无星窗口恰有两个标记](Ternary/HemlockProjectPoint.lean)，因此[原链可在零星和单星两层同时消失](Ternary/HemlockProjectMarks.lean)。

## 加上任意观测条件后的维数（[附录 AYH](paper/hemlockfixed.tex)）

[闭链维数的精确公式](Ternary/HemlockFixedOptimal.lean)与[额外观测使独立读数损失至多同样多项](Ternary/HemlockFixedTrim.lean)。

## 独立性与唯一性（[附录 AYG](paper/hemlockpress.tex)）

[用插值得到独立见证](Ternary/HemlockPressFree.lean)，[用两个尾部通道得到唯一性](Ternary/HemlockPressUnique.lean)。

## 任意指定支点上的值（[附录 AYF](paper/hemlockcolors.tex)）

[读数个数](Ternary/HemlockColorsCount.lean)为 $(4^n+2^n)/2$，并可[逐层插值](Ternary/HemlockColorsExtend.lean)。

## 所有算子共用一组读数（[附录 AYE](paper/hemlockstart.tex)）

[不同首字母保证不交](Ternary/HemlockStartDistinct.lean)，得到[无重复的读数位置表](Ternary/HemlockStartPivots.lean)。

## 正深度闭链一定有原链（[附录 AYD](paper/hemlocklifted.tex)）

由[低维原链合成](Ternary/HemlockLiftedBuild.lean)，证明[原链还能再多避开一层](Ternary/HemlockLiftedPrimitive.lean)。

## 按星号数过滤（[附录 AYC](paper/hemlockturn.tex)）

[深度的定义与降维](Ternary/HemlockTurnDepth.lean)，以及[重新组装时增加一层深度](Ternary/HemlockTurnRaise.lean)。

## 闭链的递归分解（[附录 AYB](paper/hemlockpeak.tex)）

[零输出的判定](Ternary/HemlockPeakEmpty.lean)把[闭链分成一张任意表和两条低维闭链](Ternary/HemlockPeakClosed.lean)。

## 微分在新坐标中的表达式（[附录 AYA](paper/hemlockring.tex)）

[第一项](Ternary/HemlockRingFirst.lean)出现一个额外的自由通道，[另外两项](Ternary/HemlockRingAction.lean)仅受尾部微分影响。

## 首字母的四个通道（[附录 AXZ](paper/hemlocksplit.tex)）

[四个通道可独立指定](Ternary/HemlockSplitForm.lean)，也[唯一决定原函数](Ternary/HemlockSplitRecover.lean)。

## 任意维平方为零（[附录 AXY](paper/hemlockedge.tex)）

[头部与尾部的交换律](Ternary/HemlockEdgeSwap.lean)推出[每个边界都是闭链](Ternary/HemlockEdgeSquare.lean)。

## 四字母窗口空间上的微分（[附录 AXX](paper/hemlocktrack.tex)）

[逐轴相加](Ternary/HemlockTrackWindow.lean)得到[线性算子](Ternary/HemlockTrackAdd.lean)，核中的函数称为闭链。

## 每个方向可用的 32 种局部算子（[附录 AXW](paper/hemlockgraph.tex)）

[五位参数](Ternary/HemlockGraphGate.lean)确定一个秩一矩阵；[平方为零](Ternary/HemlockGraphLinear.lean)。

## 所有掩码均有平衡三色线的充要条件（[附录 AXV](paper/hemlockbound.tex)）

[固定掩码等价于核维数至少二](Ternary/HemlockBoundThreshold.lean)；[所有掩码同时成立等价于某个子区域的实际秩差至少二](Ternary/HemlockBoundCuts.lean)。

## 一条三色线恢复两个独立读数（[附录 AXU](paper/hemlockbudget.tex)）

[红、绿两点](Ternary/HemlockBudgetRead.lean)直接[给出秩至少二的证明](Ternary/HemlockBudgetRank.lean)。

## 实际盒子中的三色奇偶同步（[附录 AXT](paper/hemlockpayment.tex)）

[红、绿两个指示函数的表达式](Ternary/HemlockPaymentParity.lean)给出[每个掩码下同时平衡的三色见证](Ternary/HemlockPaymentWitness.lean)。

## 交集的奇线就是三色线（[附录 AXS](paper/hemlockcode.tex)）

[二位标号](Ternary/HemlockCodeColors.lean)给出三个非零颜色；[交集的奇偶性精确检测三色线](Ternary/HemlockCodeDetect.lean)。

## 两个不可见函数必须相互作用（[附录 AXR](paper/hemlockshadow.tex)）

[取两个三角形见证](Ternary/HemlockShadowTwo.lean)，证明[支撑交集不再线偶](Ternary/HemlockShadowBroken.lean)。

## 一个公共掩码同时达到两个最优值（[附录 AXQ](paper/hemlockforce.tex)）

[最小不可见维数等于最大局部秩差](Ternary/HemlockForceOptimal.lean)；对每个掩码，[不可见维数加盒数至少为 $2^n+1$](Ternary/HemlockForceCost.lean)。

## 从原始接触数改用实际观测秩（[附录 AXP](paper/hemlockknot.tex)）

用[所有二元函数](Ternary/HemlockKnotAll.lean)得到[实际秩不超过截断后的接触数减一](Ternary/HemlockKnotCap.lean)。

## 精确双覆盖的局部节省（[附录 AXO](paper/hemlocktrial.tex)）

[比较缩短后的空间](Ternary/HemlockTrialEqual.lean)，证明[局部最多损失接触数减一维](Ternary/HemlockTrialAllowance.lean)，空区域截断为零。

## 忽略不相交的盒子，再少验一个（[附录 AXN](paper/hemlockoracle.tex)）

[过滤实际出现项](Ternary/HemlockOracleFilter.lean)后，[偶重性保证任意一项冗余](Ternary/HemlockOracleSave.lean)。

## 所有实际盒子的逐项奇偶检验（[附录 AXM](paper/hemlockscale.tex)）

[用生成元检验整个空间](Ternary/HemlockScaleList.lean)，[添加一个盒子增加一个方程](Ternary/HemlockScaleAppend.lean)。

## 实际盒子的观测空间（[附录 AXL](paper/hemlockkern.tex)）

[逐项生成](Ternary/HemlockKernCode.lean)与[区域上的观测秩](Ternary/HemlockKernSpace.lean)。

## 两种极值共享同一个最优解（[附录 AXK](paper/hemlockalign.tex)）

[掩码核维数与读数个数的恒等式](Ternary/HemlockAlignBalance.lean)，以及[最大共同独立集和最小核的同步取等](Ternary/HemlockAlignMinmax.lean)。

## 任意掩码都不能越过局部障碍（[附录 AXJ](paper/hemlockweighted.tex)）

[任意测试的必要界](Ternary/HemlockWeightedBound.lean)和[核维数门槛的充要条件](Ternary/HemlockWeightedCriterion.lean)。

## 消去一个测试方向（[附录 AXI](paper/hemlocklinear.tex)）

[单个方程的维数费用](Ternary/HemlockLinearLoss.lean)与[移除一个检测方向](Ternary/HemlockLinearPivot.lean)。

## 掩码检验的核（[附录 AXH](paper/hemlockpair.tex)）

[配对的核空间](Ternary/HemlockPairKernel.lean)可[达到给定的剩余维数门槛](Ternary/HemlockPairNullity.lean)。

## 带掩码的乘积（[附录 AXG](paper/hemlockread.tex)）

[二元配对](Ternary/HemlockReadProduct.lean)可以通过[三角形消元](Ternary/HemlockReadTest.lean)还原逐点条件。

## 两个空间的共同匹配公式（[附录 AXF](paper/hemlockbounds.tex)）

[共同独立的判据](Ternary/HemlockBoundsSharp.lean)以及[点集与割同时取等](Ternary/HemlockBoundsOptimum.lean)。

## 同一列点两侧都独立（[附录 AXE](paper/hemlockprune.tex)）

[按原顺序删减](Ternary/HemlockPruneThin.lean)，保留[两侧共同独立性](Ternary/HemlockPruneCommon.lean)。

## 独立读数的精确收益（[附录 AXD](paper/hemlockmeasure.tex)）

[把两组读数拼成三角形](Ternary/HemlockMeasurePatch.lean)，从而[精确计算维数下降](Ternary/HemlockMeasureSize.lean)。

## 支撑损失的充要判据（[附录 AXC](paper/hemlockmatch.tex)）

[逐点擦除费用](Ternary/HemlockMatchCost.lean)给出[所有局部不等式的逆向证明](Ternary/HemlockMatchEquivalence.lean)。

## 提取独立测试点（[附录 AXB](paper/hemlockstep.tex)）

[收缩保留全部不等式](Ternary/HemlockStepContract.lean)，随后[递归选出测试点](Ternary/HemlockStepExtract.lean)。

## 一个点处理全部取等集（[附录 AXA](paper/hemlockcross.tex)）

[严格增秩](Ternary/HemlockCrossPay.lean)允许[一次选点同时处理所有限制](Ternary/HemlockCrossSelect.lean)。

## 取等区域的交集（[附录 AWZ](paper/hemlocktight.tex)）

[两个取等式同时解开](Ternary/HemlockTightUncross.lean)，可见[极小正秩取等集与其他取等集的交秩限制](Ternary/HemlockTightLeast.lean)。

## 收缩和恢复（[附录 AWY](paper/hemlocklift.tex)）

先跟踪[秩的变化](Ternary/HemlockLiftShift.lean)，再把[收缩掉的点放在末位](Ternary/HemlockLiftReturn.lean)。

## 一个坐标的费用（[附录 AWX](paper/hemlockresidue.tex)）

[新增一维的条件](Ternary/HemlockResidueCost.lean)和[两种缩短的等价性](Ternary/HemlockResidueCut.lean)。

## 区域内的观测基（[附录 AWW](paper/hemlockpoint.tex)）

[拼接外部读数](Ternary/HemlockPointFree.lean)给出[内部观测基的精确大小](Ternary/HemlockPointRead.lean)。

## 两个二元函数空间（[附录 AWV](paper/hemlockrate.tex)）

从[支撑维数的差](Ternary/HemlockRateBalance.lean)得到[观测秩的次模性](Ternary/HemlockRateSubmodular.lean)。

## 任意维数的显式近反比上界（[附录 AWU](paper/citrineleaf.tex)）

[三次指数的明确常数](Ternary/CitrineLeafExponent.lean)和[每一维中的实际精确双覆盖](Ternary/CitrineLeafCovers.lean)。

## 消去最后的目标尺度（[附录 AWT](paper/citrineweight.tex)）

[按维数定位](Ternary/CitrineWeightLocate.lean)，[得到整段维数上的定量界](Ternary/CitrineWeightPrice.lean)。

## 在物理维数中倍增目标（[附录 AWS](paper/citrinelift.tex)）

[每一步的维数费用](Ternary/CitrineLiftCapital.lean)不超过[归纳留给前一级的维数](Ternary/CitrineLiftAdvance.lean)。

## 所有尺度使用同一个预算（[附录 AWR](paper/citrinefull.tex)）

[整段指数同时可达](Ternary/CitrineFullRoof.lean)，[逐个给出满足两条不等式的混合构造](Ternary/CitrineFullCost.lean)。

## 逐步放大分枝数（[附录 AWQ](paper/citrinestart.tex)）

[一个尺度重复多层](Ternary/CitrineStartBatch.lean)，[再升到下一个二进制尺度](Ternary/CitrineStartInduction.lean)。

## 填满中间的全部增益指数（[附录 AWP](paper/citrineread.tex)）

[分枝数也在预算内](Ternary/CitrineReadAdmissible.lean)，[末层允许任意截断](Ternary/CitrineReadInterval.lean)。

## 按尺度控制分枝门的大小（[附录 AWO](paper/citrinecarry.tex)）

[定义每层因子](Ternary/CitrineCarryScale.lean)，[用已有产出支付新维数](Ternary/CitrineCarryPrice.lean)。

## 按指定指数增加产出（[附录 AWN](paper/citrinewalk.tex)）

[把预算用于实际分割](Ternary/CitrineWalkExtend.lean)，[达到选择的二进制倍率](Ternary/CitrineWalkBinary.lean)。

## 维数、信号、高度共用一个预算（[附录 AWM](paper/citrinemixed.tex)）

[高度代价](Ternary/CitrineMixedHeight.lean)与[维数和信号代价](Ternary/CitrineMixedBudget.lean)只需一个统一因子。

## 给维数与颜色数分配共同预算（[附录 AWL](paper/citrinebranch.tex)）

[单位初始情形与单调性](Ternary/CitrineBranchRate.lean)，[同一混合构造满足两条费用约束](Ternary/CitrineBranchYield.lean)。

## 只需要两个余数（[附录 AWK](paper/citrineenter.tex)）

[共同终点可以还原两个起点读数](Ternary/CitrineEnterDigits.lean)，[同色支撑互不相交](Ternary/CitrineEnterColors.lean)。

## 任意分枝数的组合定理（[附录 AWJ](paper/citrinejoint.tex)）

[一次合成所有读数上界](Ternary/CitrineJointFold.lean)和[同一族的维数及平均产出](Ternary/CitrineJointMean.lean)。

## 从已有分枝门启动（[附录 AWI](paper/citrineprefix.tex)）

[初始高度和地址](Ternary/CitrinePrefixSeed.lean)直接提供[不依赖总键数的还原法则](Ternary/CitrinePrefixStart.lean)。

## 接入一个子包后保持不变量（[附录 AWH](paper/citrinepack.tex)）

[合并所有还原分支](Ternary/CitrinePackRead.lean)，[剩余槽位继续满足条件](Ternary/CitrinePackAdd.lean)。

## 两个子区都移动（[附录 AWG](paper/citrinesplit.tex)）

[先确定父起点和子高度](Ternary/CitrineSplitDigits.lean)，[再用子区还原性质](Ternary/CitrineSplitMoving.lean)。

## 一动一静不能伪装（[附录 AWF](paper/citrinefill.tex)）

[一动一静落入互斥区间](Ternary/CitrineFillSeparate.lean)，[同时静止可以消去](Ternary/CitrineFillFixed.lean)。

## 实际乘积上的三种读数（[附录 AWE](paper/citrinecenter.tex)）

[区分子区静止与移动](Ternary/CitrineCenterTwo.lean)，[合并实际移动的轨迹](Ternary/CitrineCenterAll.lean)。

## 新移动进入单独的地址区间（[附录 AWD](paper/citrineexpand.tex)）

[新地址区间](Ternary/CitrineExpandRegion.lean)与[同信号的旧地址](Ternary/CitrineExpandPast.lean)不交。

## 待处理槽位的地址（[附录 AWC](paper/citrineadmit.tex)）

[子移动只能静止](Ternary/CitrineAdmitLocal.lean)，所以[根部地址小于分枝数](Ternary/CitrineAdmitPending.lean)。

## 对未用槽位保留局部性质（[附录 AWB](paper/citrineguide.tex)）

[队列不变量](Ternary/CitrineGuideGuide.lean)一直保持到[最后一个槽位](Ternary/CitrineGuideFull.lean)。

## 合上最后一个区间（[附录 AWA](paper/citrinetrace.tex)）

[信号与高度的联合上限](Ternary/CitrineTraceBounds.lean)以及[完成后的严格地址界](Ternary/CitrineTraceGap.lean)。

## 单个子包的轨迹（[附录 AVZ](paper/citrineroom.tex)）

[信号拆成局部数字与子信号](Ternary/CitrineRoomTrack.lean)，[高度随之确定](Ternary/CitrineRoomLevel.lean)。

## 不增加额外读数（[附录 AVY](paper/citrineboost.tex)）

[扩展后的有效性](Ternary/CitrineBoostRule.lean)与[单位分割的初始法则](Ternary/CitrineBoostUnit.lean)。

## 给父层地址留空（[附录 AVX](paper/citrinetall.tex)）

[高度加上若干倍信号](Ternary/CitrineTallPad.lean)，[相同信号增量仍决定相同高度增量](Ternary/CitrineTallSync.lean)。

## 允许每层使用不同的进制（[附录 AVW](paper/citrinerange.tex)）

[三种增量只需读取两项](Ternary/CitrineRangeRule.lean)，[第三个增量控制地址范围](Ternary/CitrineRangeBounds.lean)。

## 指数分枝与多项式信号数（[附录 AVV](paper/myrrhbloom.tex)）

[两条还原渠道合成同一个门](Ternary/MyrrhBloomGate.lean)，[给出任意正高度的存在定理](Ternary/MyrrhBloomHalf.lean)。

## 补入原地不动的情况（[附录 AVU](paper/myrrhsize.tex)）

[零信号唯一识别不动](Ternary/MyrrhSizeShort.lean)，[两个还原判据仍然有效](Ternary/MyrrhSizeRecovery.lean)。

## 平均输出与非平凡移动（[附录 AVT](paper/myrrhfraction.tex)）

[平均槽位数的显式下界](Ternary/MyrrhFractionMean.lean)和[附加格增量](Ternary/MyrrhFractionMoves.lean)在同一族上成立。

## 超过半数的键可分枝（[附录 AVS](paper/myrrhtotals.tex)）

[代入候选数](Ternary/MyrrhTotalsMajority.lean)后，[活跃键输出全部槽位，其他键原样停下](Ternary/MyrrhTotalsOutputs.lean)。

## 按统一候选数反复倍增（[附录 AVR](paper/myrrhmix.tex)）

[维数和失败概率的分子](Ternary/MyrrhMixParameters.lean)与[两路还原性质一起归纳](Ternary/MyrrhMixHeight.lean)。

## 控制不活跃比例（[附录 AVQ](paper/myrrhread.tex)）

[两个子区的损失至多加倍](Ternary/MyrrhReadSquare.lean)，[再加所有位为一的概率](Ternary/MyrrhReadLoss.lean)。

## 精确的几何因子（[附录 AVP](paper/myrrhprefix.tex)）

[无除法的计数恒等式](Ternary/MyrrhPrefixIdentity.lean)与[完整候选栈的存在性](Ternary/MyrrhPrefixExistence.lean)同时成立。

## 候选数的精确递推（[附录 AVO](paper/myrrhtraceback.tex)）

[两方向的重复次数](Ternary/MyrrhTracebackSize.lean)给出[实际键数与活跃键数的等式](Ternary/MyrrhTracebackRecurrence.lean)。

## 统计启用的键（[附录 AVN](paper/myrrhshelf.tex)）

[活跃总数](Ternary/MyrrhShelfCount.lean)的平方等于[两个子键同时活跃的有序对数](Ternary/MyrrhShelfPair.lean)。

## 候选包按位排队（[附录 AVM](paper/myrrhchain.tex)）

[用顶位控制](Ternary/MyrrhChainBit.lean)，[首个零位决定选择结果](Ternary/MyrrhChainStep.lean)。

## 维持前缀不变量（[附录 AVL](paper/myrrhcrowned.tex)）

[合并还原结果](Ternary/MyrrhCrownedRecovery.lean)，[小信号区间向前扩大一格](Ternary/MyrrhCrownedPrepend.lean)。

## 从信号缺口识别新增候选（[附录 AVK](paper/myrrhstack.tex)）

[先前各层留下空档](Ternary/MyrrhStackVacant.lean)，[另一侧即使没有地址也不能混同](Ternary/MyrrhStackMixed.lean)。

## 首位控制的选择（[附录 AVJ](paper/myrrhcake.tex)）

[被选中但没有启用时不再重选](Ternary/MyrrhCakeRows.lean)，[同一侧的移动可以联合还原](Ternary/MyrrhCakeEqual.lean)。

## 加入不参与移动的因子（[附录 AVI](paper/myrrhwidth.tex)）

[读数相加](Ternary/MyrrhWidthJoint.lean)时，[投影保留槽位编号和各增量](Ternary/MyrrhWidthRanges.lean)。

## 有条件的倍增定理（[附录 AVH](paper/myrrhguess.tex)）

[用增量分开根部和子区](Ternary/MyrrhGuessSpan.lean)，[在同一个门控包上同时证明两种还原规则](Ternary/MyrrhGuessLaw.lean)。

## 单个候选的启用条件（[附录 AVG](paper/myrrhcode.tex)）

[合并移动的全部配对](Ternary/MyrrhCodeMerge.lean)，[要求位为零且两个子包都活跃](Ternary/MyrrhCodeGate.lean)。

## 排除异侧冲突（[附录 AVF](paper/myrrhtrace.tex)）

[任一线索都排除异侧](Ternary/MyrrhTraceSplit.lean)，[同侧交给子包还原起点](Ternary/MyrrhTraceMirror.lean)。

## 信号分层与地址分段（[附录 AVE](paper/myrrhflow.tex)）

[算出两侧增量](Ternary/MyrrhFlowChild.lean)，[给出新包的统一上界](Ternary/MyrrhFlowBand.lean)。

## 用两条不同渠道还原起点（[附录 AVD](paper/myrrhsignal.tex)）

[规定信号与两类线索](Ternary/MyrrhSignalLaw.lean)，[根部翻位的增量为一、编号、零](Ternary/MyrrhSignalDial.lean)。

## 移动一侧决定槽位区间（[附录 AVC](paper/myrrharms.tex)）

[投影到子包](Ternary/MyrrhArmsPair.lean)，[排除错误的半区](Ternary/MyrrhArmsChoice.lean)。

## 按计数器分开两个子包（[附录 AVB](paper/myrrhcrown.tex)）

[两份拷贝的附加格互不相交](Ternary/MyrrhCrownLabel.lean)，[新包只有三种移动](Ternary/MyrrhCrownTree.lean)。

## 按编号还原分支（[附录 AVA](paper/myrrhmates.tex)）

[区分补格和旧格](Ternary/MyrrhMatesRead.lean)后，[从叶序号恢复子区及其下标](Ternary/MyrrhMatesRange.lean)。

## 两排输出共用根格（[附录 AUZ](paper/myrrhseal.tex)）

[两个子区都保有根格](Ternary/MyrrhSealAnchors.lean)，[输出数加倍](Ternary/MyrrhSealCombine.lean)。

## 旋转后合并两笔交换（[附录 AUY](paper/myrrhtilt.tex)）

[相加两支交换](Ternary/MyrrhTiltCount.lean)，用[同一个补格](Ternary/MyrrhTiltUnion.lean)支付根格变化。

## 保留所有可重铺区域（[附录 AUX](paper/myrrhatlas.tex)）

[新区域恰多一个格子](Ternary/MyrrhAtlasLocal.lean)，[所有输出叶](Ternary/MyrrhAtlasChart.lean)仍能单独提取。

## 只补一个格子（[附录 AUW](paper/myrrhbase.tex)）

[重分根格上方的线](Ternary/MyrrhBaseExchange.lean)，就能让[整个区域的首轴统一](Ternary/MyrrhBaseTurn.lean)。

## 首轴标签随格子变化（[附录 AUV](paper/myrrhcolor.tex)）

[逐格指定标签](Ternary/MyrrhColorHead.lean)仍给出最小分割，并有[旋转双元素侧等式](Ternary/MyrrhColorRotation.lean)。

## 保持分枝编号的嵌入（[附录 AUU](paper/myrrhplace.tex)）

把[锚定行嵌入乘积](Ternary/MyrrhPlacePush.lean)后，可沿[原编号反查来源](Ternary/MyrrhPlaceReflect.lean)。

## 从一叶起步（[附录 AUT](paper/myrrhseed.tex)）

[每个格子都能作为起点](Ternary/MyrrhSeedPacket.lean)，锚定行[可传给原拼接定理](Ternary/MyrrhSeedRoutes.lean)。

## 原始精确双覆盖反例中的同一障碍（[附录 AUS](paper/twinstarlower.tex)）

若盒数小于 $2^n$，[同一个临界区必须满足全部条件](Ternary/TwinstarLowerLocate.lean)，包括每个点都可作根、暗窗击中集的秩约束，以及任何非零线性问题下可回避支撑的全部擦除预算。其存在与[不能选出全域代表基等价](Ternary/TwinstarLowerCriterion.lean)，不等价于原猜想为假。

## 暗窗击中集的局部秩（[附录 AUR](paper/twinstarblocker.tex)）

若一个区域能击中临界区里的每个暗窗，则其[局部秩的两倍严格大于支撑维数与失联盒数之和](Ternary/TwinstarBlockerRank.lean)。否则仍有[完整避开的暗窗](Ternary/TwinstarBlockerEscape.lean)。

## 同一临界区内暗窗严格过半（[附录 AUQ](paper/twinstarmajority.tex)）

此处的分母是完全包含在临界区内的窗口数。[暗窗数的两倍至少再多出一个整盒预算和边界损失](Ternary/TwinstarMajorityDark.lean)。擦除其他区域后仍有[联合秩与丢盒数的估计](Ternary/TwinstarMajorityErase.lean)。

## 从每个指定点同时切开真实接触（[附录 AUP](paper/twinstarassign.tex)）

预先指定临界区内任一点，可让它落在一个[所有接触盒都有点避开的支撑](Ternary/TwinstarAssignPreserve.lean)内。只要某两个点可区分，就能[用可回避支撑区分它们](Ternary/TwinstarAssignSeparate.lean)。

## 一个读数能预测的整块区域（[附录 AUO](paper/twinstarrankone.tex)）

若一组读数能预测某区域，则[其相对秩受读数数量限制](Ternary/TwinstarRankOnePredict.lean)。仅需一个读数时，整个区域单独删去不会丢盒子，[和可回避支撑一起删去也至多丢一个](Ternary/TwinstarRankOneShield.lean)。

## 先选可回避支撑，再任意扩大擦除区（[附录 AUN](paper/twinstarcriterion.tex)）

[连续两次擦除等同于擦除并集](Ternary/TwinstarCriterionAbsorb.lean)。先选支撑再任意指定其他读数，彻底丢失的盒数[仍不超过后指定部分的相对秩](Ternary/TwinstarCriterionZeroCost.lean)。

## 回避特定支撑的充要判据（[附录 AUM](paper/twinstarboundary.tex)）

在临界区，[费用条件足以恢复全部代表点](Ternary/TwinstarBoundarySuffice.lean)，因而能[不用枚举代表点直接刻画所有可回避支撑](Ternary/TwinstarBoundaryEquivalent.lean)。

## 检验给定支撑能否回避（[附录 AUL](paper/twinstarzone.tex)）

给原空间补回一个读数。若可回避，则[每个子区域扣掉该支撑后的费用加一都够用](Ternary/TwinstarZoneErase.lean)。这组条件同时[足以支付投影问题](Ternary/TwinstarZoneFinance.lean)。

## 非空线偶支撑恰有一维（[附录 AUK](paper/twinstarface.tex)）

[支撑内任一点都足以决定](Ternary/TwinstarFacePoint.lean)这个空间，故[维数恰为一](Ternary/TwinstarFaceDimension.lean)。

## 精确指定读完后的剩余空间（[附录 AUJ](paper/twinstarmerge.tex)）

存在[完全避开隐藏区域的独立代表点列](Ternary/TwinstarMergeIndependent.lean)，读完后[恰好只剩下支撑在隐藏区域内的函数](Ternary/TwinstarMergeEquivalent.lean)，当且仅当所有剩余费用够用。

## 剩余维数与费用（[附录 AUI](paper/twinstarpairing.tex)）

[剩余读数维数正好是并集与隐藏区域的维数之差](Ternary/TwinstarPairingAdd.lean)，因此得到[允许指定完整剩余空间的费用条件](Ternary/TwinstarPairingCut.lean)。

## 合并投影与隐藏部分的基（[附录 AUH](paper/twinstarsplit.tex)）

[独立性见证可以提升](Ternary/TwinstarSplitIndependent.lean)。两组读数都为零时，先恢复投影再恢复隐藏部分，[没有剩余自由度](Ternary/TwinstarSplitTotal.lean)。

## 擦去整块区域的读数（[附录 AUG](paper/twinstarimage.tex)）

把所有函数在指定区域内的值置零。[投影](Ternary/TwinstarImageDelete.lean)再做支撑限制，恰等于[在并集上限制支撑再投影](Ternary/TwinstarImageRestrict.lean)。

## 任意线性方向上的同时回避（[附录 AUF](paper/twinstarkernel.tex)）

[用尽每个接触盒选核空间的基](Ternary/TwinstarKernelSuppliers.lean)。可回避支撑指这些代表点都在支撑外，加上支撑内任一点就成基。证明[任何非零线性提问都有一个这样的支撑给出答案一](Ternary/TwinstarKernelSeparate.lean)，而非仅能事先指定单点。

## 恰好补齐一个缺口（[附录 AUE](paper/twinstarcutoff.tex)）

任何有效的线性读数都使[维数恰好下降一](Ternary/TwinstarCutoffComplete.lean)，使临界区的[所有核空间费用同时够用](Ternary/TwinstarCutoffPay.lean)。

## 保持答案不变逐点消元（[附录 AUD](paper/twinstartrim.tex)）

[消去核上独立点列的所有读数](Ternary/TwinstarTrimAdjust.lean)，同时保持答案为一，因此[维数严格下降](Ternary/TwinstarTrimStrict.lean)。

## 任意线性问题（[附录 AUC](paper/twinstaroracle.tex)）

加入[线性问题的零值核](Ternary/TwinstarOracleCheck.lean)。答案为一时，[至少有一个点的读数为一](Ternary/TwinstarOraclePoint.lean)。

## 任意二元子空间的代表选取判据（[附录 AUB](paper/twinstarlattice.tex)）

逐次[选共同接触点或跳过首项](Ternary/TwinstarLatticeSupply.lean)，证明[任意线性限制下的充要判据](Ternary/TwinstarLatticeTest.lean)，不要求能把限制写成若干个删点。

## 一个读数同时补齐所有短缺（[附录 AUA](paper/twinstardual.tex)）

[短缺区取交仍然短缺](Ternary/TwinstarDualIntersect.lean)，因此能在首项中选到[所有短缺区的共同点](Ternary/TwinstarDualLeast.lean)。

## 移去首项后的短缺（[附录 ATZ](paper/twinstarextend.tex)）

[接触费用次模](Ternary/TwinstarExtendPrice.lean)。若去掉一个盒子会造成短缺，则[每个短缺区都必然接触这个盒子且只差一](Ternary/TwinstarExtendFee.lean)。

## 不同区域的独立读数合并（[附录 ATY](paper/twinstarregion.tex)）

先测[第二区域外的部分](Ternary/TwinstarRegionMeasure.lean)，其余自由度限制在交集上，从而得到[超模不等式](Ternary/TwinstarRegionUnion.lean)。

## 子空间的维数比较（[附录 ATX](paper/twinstarfield.tex)）

[独立和决定性给出相反方向的界](Ternary/TwinstarFieldBounds.lean)，特别是[加入线性条件不能增加支撑维数](Ternary/TwinstarFieldRestriction.lean)。

## 加入任意线性限制（[附录 ATW](paper/twinstarcode.tex)）

对任意二元线性函数空间，[只保留区域外为零的函数](Ternary/TwinstarCodeSpace.lean)，用[独立读数定义维数](Ternary/TwinstarCodeDimension.lean)。

## 失效的充要证书（[附录 ATV](paper/twinstarspread.tex)）

[以子区域外的点作根](Ternary/TwinstarSpreadPass.lean)，就能支付这个子区域。因此逐点可作根给出[临界性和失效的充要条件](Ternary/TwinstarSpreadTest.lean)。

## 每个临界点都可作根（[附录 ATU](paper/twinstargraph.tex)）

先指定任意根。其余点能[逐一分配给所有接触盒](Ternary/TwinstarGraphSuppliers.lean)，与根一起[成为原支撑空间的独立观测基](Ternary/TwinstarGraphRooted.lean)，包括盒子有重复的情形。

## 补回指定的读数（[附录 ATT](paper/twinstarpath.tex)）

删点后的空间恰为[该点读数的核](Ternary/TwinstarPathReduction.lean)。维数确实下降时，向新基中[补回这个点](Ternary/TwinstarPathExtend.lean)即可得到原空间的基。

## 恰好差一个且不能仅有单点接触（[附录 ATS](paper/twinstaredge.tex)）

临界区上[支撑维数恰比接触数大一](Ternary/TwinstarEdgeUnit.lean)。删去任意一点后两者相等，并且[接触盒列表完全不变](Ternary/TwinstarEdgeContacts.lean)。

## 按观测秩限制整批消失的盒子（[附录 ATR](paper/twinstarrobust.tex)）

保留[接触临界区的出现项](Ternary/TwinstarRobustKeep.lean)。删去任何非空部分时，彻底断开接触的盒数[严格小于失去的支撑维数](Ternary/TwinstarRobustGap.lean)。

## 最小失效区域（[附录 ATQ](paper/twinstarmissing.tex)）

只要不能选出一组代表基，就能按照[严格包含关系](Ternary/TwinstarMissingRemove.lean)缩到[每个真子集都通过的临界区](Ternary/TwinstarMissingMinimal.lean)。

## 允许边界补偿暗窗（[附录 ATP](paper/twinstargate.tex)）

无需完全没有暗窗。只要所有正维子区域上[外部份额能支付暗窗与删除费用](Ternary/TwinstarGatePaid.lean)就有同一结论。若失败，[能在同一个子区域定位两种短缺](Ternary/TwinstarGateShort.lean)。

## 抗单删失败的精确形状（[附录 ATO](paper/twinstarcut.tex)）

若单删能破坏两组基，就有[正维的封闭子区域](Ternary/TwinstarCutFailure.lean)。区域的包含窗口数取最小值，接触列表也逐窗取等，[这两个条件反过来同样足够](Ternary/TwinstarCutEquivalence.lean)。

## 连通覆盖的抗单删定理（[附录 ATN](paper/twinstartwins.tex)）

在[任意非平凡点集有跨界盒](Ternary/TwinstarTwinsBoundary.lean)的偶重族中，对所有不等于全空间的无暗窗区域，[任删一个出现项仍保留两组基](Ternary/TwinstarTwinsRobust.lean)。

## 精确抗删除阈值（[附录 ATM](paper/twinstarlift.tex)）

若要求[任删至多 $d$ 个盒子后仍有两组代表基](Ternary/TwinstarLiftSlack.lean)，所有正维子区域的接触数就需比双倍维数多 $d$。[反向也能构造破坏性删除](Ternary/TwinstarLiftWorst.lean)。

## 无暗窗区域的两组基（[附录 ATL](paper/twinstardirect.tex)）

在偶重族上，[每个无暗窗区域都有两组代表基](Ternary/TwinstarDirectSafe.lean)，特别适用于[任意扰动后的两种无缺陷区域](Ternary/TwinstarDirectVisible.lean)。

## 两组互不占用盒子的基（[附录 ATK](paper/twinstarpart.tex)）

[两组代表基共用同一个原始盒族而不重复使用出现项](Ternary/TwinstarPartTwins.lean)的[充要条件](Ternary/TwinstarPartTest.lean)是每个子区域的接触盒数至少为其支撑维数的两倍。

## 两层分别恢复（[附录 ATJ](paper/twinstarlabel.tex)）

要检验第一层的读数时，[把待测函数延拓到第一层与第三层](Ternary/TwinstarLabelExtension.lean)，另一层置零。这证明[每一组投影读数都独立足够](Ternary/TwinstarLabelRestriction.lean)。

## 按代表所在层分盒（[附录 ATI](paper/twinstartest.tex)）

[投影后点可重合](Ternary/TwinstarTestIndex.lean)，但[提供这些点的出现项互不重用](Ternary/TwinstarTestPartition.lean)，即使两个盒完全相同。

## 把双份检验转成单份（[附录 ATH](paper/twinstarpair.tex)）

[接触列表逐项对应](Ternary/TwinstarPairKept.lean)。下层每个子集的接触数至少为维数的两倍时，[在圆柱上选出一组代表基](Ternary/TwinstarPairBill.lean)。

## 盒的双层提升（[附录 ATG](paper/twinstarraise.tex)）

给每个盒[增加侧 $\{0,1\}$](Ternary/TwinstarRaiseBox.lean)，[接触判据与下层并集完全对应](Ternary/TwinstarRaiseContact.lean)。

## 圆柱与双层投影（[附录 ATF](paper/twinstarlayer.tex)）

[取前两层的并](Ternary/TwinstarLayerCylinder.lean)，第三层无需为空，[支撑维数仍不超过该并集维数的两倍](Ternary/TwinstarLayerDimensions.lean)。

## 局部取等的逐窗充要条件（[附录 ATE](paper/skylitport.tex)）

正需求 $q$ 下，局部接触数取等时，[接触列表在内部窗口恰有 $q$ 个标记，其余窗口无标记](Ternary/SkylitPortExact.lean)。加上包含窗口数最小，[反过来也足够](Ternary/SkylitPortConverse.lean)。

## 接触列表的全部标记（[附录 ATD](paper/skylitprice.tex)）

删去不接触区域的出现项，[内部窗口的标记数不变](Ternary/SkylitPriceKeep.lean)。[全部保留标记的总数](Ternary/SkylitPriceTotal.lean)则是接触数的 $2^n$ 倍。

## 把等号定位到单个窗口（[附录 ATC](paper/skylitcount.tex)）

[区域内的每个标记必须来自碰到该区域的盒子](Ternary/SkylitCountAt.lean)。上下界逐窗成立时，[总和相等推出逐窗相等](Ternary/SkylitCountTight.lean)。

## 完全避开半秩区域的暗窗（[附录 ATB](paper/skylitrate.tex)）

对任意偶重列表和观测秩为 $r$ 的区域，[完全避开它的暗窗数](Ternary/SkylitRateExterior.lean)至少为 $2^{n-1}(2\cdot2^n-m-2r)$。在假设反例中，[每个半秩以下区域外都还有整片暗窗](Ternary/SkylitRateEscape.lean)。

## 严格接触与取等（[附录 ATA](paper/skylitmeasure.tex)）

先[保留边界费用](Ternary/SkylitMeasureSharp.lean)再取整。存在跨界盒时至少多一个接触；正需求下[取等还迫使包含窗口数达到最小值](Ternary/SkylitMeasureStrict.lean)。

## 边界费用与跨界盒（[附录 ASZ](paper/skylitbound.tex)）

[只在碰到区域的盒子上累加外部份额](Ternary/SkylitBoundReserve.lean)，得到精确边界损失。[损失为正当且仅当存在跨界盒](Ternary/SkylitBoundCut.lean)。

## 区域内的暗窗缺口（[附录 ASY](paper/skylitscale.tex)）

[完全包含的暗窗](Ternary/SkylitScaleDark.lean)每个补两份费用，就能保留[原有的体积分数估计](Ternary/SkylitScaleResidual.lean)。

## 局部加权估计（[附录 ASX](paper/skylitside.tex)）

[按实际出现次数求和](Ternary/SkylitSideExchange.lean)。区域内全部窗口至少有 $q$ 个标记时，[支撑维数的 $q$ 倍](Ternary/SkylitSideDemand.lean)不超过所有盒子在区域内的体积分数之和。

## 按唯一交点收费（[附录 ASW](paper/skylitbudget.tex)）

单元素侧的[星号分支至多再算一次](Ternary/SkylitBudgetBranches.lean)。每盒在区域内的标记数[不超过其落在区域内的点权](Ternary/SkylitBudgetAnchor.lean)。

## 只算区域内的标记（[附录 ASV](paper/skylitslots.tex)）

对[完整落在区域内的窗口](Ternary/SkylitSlotsRows.lean)，固定字母时[按侧拆分标记数](Ternary/SkylitSlotsFixed.lean)，星号时盒取异或投影、区域取交集。

## 截断导致的严格损失（[附录 ASU](paper/skylitanchor.tex)）

[每盒总权为 $2^n$](Ternary/SkylitAnchorUnit.lean)。只要有一个点在区域外，[该盒在区域内的费用严格减小](Ternary/SkylitAnchorLoss.lean)。

## 盒内均匀权重（[附录 AST](paper/skylitmass.tex)）

每个盒的点权为[二的单元素侧数次幂](Ternary/SkylitMassWeight.lean)。[截到一个区域后的总权重](Ternary/SkylitMassSplit.lean)可按侧的类型逐轴计算。

## 按点拆分体积（[附录 ASS](paper/skylitpoint.tex)）

用[实际三元点数](Ternary/SkylitPointCount.lean)度量每个区域，[区域内外的体积相加](Ternary/SkylitPointPositive.lean)恰好等于原体积。

## 无暗窗区域（[附录 ASR](paper/skylitdark.tex)）

任何[可见区域都不含完整暗窗](Ternary/SkylitDarkOne.lean)。后一性质对子集封闭，在偶重族内[每个包含窗口至少有两个标记](Ternary/SkylitDarkCharge.lean)。

## 回到原始窗口表（[附录 ASQ](paper/skylitinside.tex)）

[递归计数与原始窗口列表一致](Ternary/SkylitInsideLists.lean)，可在同一张表上[相加、比较和缩放](Ternary/SkylitInsideLinear.lean)。

## 逐点解释包含关系（[附录 ASP](paper/skylitsum.tex)）

从[窗口内的实际点](Ternary/SkylitSumCube.lean)出发，验证[递归判断与逐点包含等价](Ternary/SkylitSumTest.lean)。

## 完全包含的窗口数（[附录 ASO](paper/skylitregion.tex)）

记 $M(X)$ 为[完全落在区域内的窗口数](Ternary/SkylitRegionVolume.lean)，则 $M(X)\ge 2^n k(X)$。等价地，[与任意区域相交的窗口数](Ternary/SkylitRegionLower.lean)至多为 $2^n$ 乘该区域的观测秩。

## 三切片的公共部分（[附录 ASN](paper/skylitcore.tex)）

用[三个切片的交集](Ternary/SkylitCoreCommon.lean)代替异或投影，对补集的秩界取对偶，得到[两个联合维数界](Ternary/SkylitCoreDimension.lean)。

## 两种缺陷的统一补偿门槛（[附录 ASM](paper/terndelete.tex)）

对同一个实际双覆盖，[同时允许切换盒子、加入任意线偶函数、使用任意修复盒和保留低秩例外](Ternary/TernDeleteCost.lean)。若修复盒数加例外秩不超过 $2^{n-1}$，[原下界就成立](Ternary/TernDeleteThreshold.lean)。没有证明这样的选择总存在。

## 修复盒与观测联合付费（[附录 ASL](paper/ternunion.tex)）

[补入修复盒后仍保留绝对值修正](Ternary/TernUnionAllowance.lean)。[补偿总价](Ternary/TernUnionRanks.lean)只按修复盒个数和例外区域的秩计算。

## 任意修复盒（[附录 ASK](paper/ternedge.tex)）

[把修复列表加两遍](Ternary/TernEdgeMask.lean)，保留原本的偶重性。此时也[允许异或该列表的奇覆盖区](Ternary/TernEdgeAllow.lean)。

## 扰动之后的观测秩（[附录 ASJ](paper/ternsign.tex)）

任意着色的缺陷与[任意线偶函数之差](Ternary/TernSignPerturb.lean)若只在 $Y$ 内非零，则[必须满足](Ternary/TernSignObstruction.lean) $m+2r(Y)\ge2T+|a-2|$。

## 普通缺陷和符号缺陷（[附录 ASI](paper/terneven.tex)）

[普通缺陷指同色，符号缺陷指反号](Ternary/TernEvenDisagree.lean)。二者都[按实际出现次数计算](Ternary/TernEvenOwners.lean)，不合并重复盒。

## 两位实际覆盖者的符号（[附录 ASH](paper/ternodd.tex)）

[负号只能来自命中该点的盒子](Ternary/TernOddNegative.lean)。双覆盖的[符号半和恰好记录两位覆盖者是否同号](Ternary/TernOddSum.lean)。

## 免费的线偶修正（[附录 ASG](paper/terntrace.tex)）

[固定坐标后仍保持线偶性](Ternary/TernTraceLines.lean)，有星号的窗口全部读零。精确双覆盖中[任意线偶函数都可免费加入探针](Ternary/TernTracePhysical.lean)。

## 同一覆盖上的两种切换（[附录 ASF](paper/ternlabel.tex)）

利用[可见区域的线性](Ternary/TernLabelAdd.lean)，可[任意选择一部分出现项](Ternary/TernLabelSwitch.lean)，同时处理普通着色和带符号着色。

## 例外集定价（[附录 ASE](paper/terncross.tex)）

[空探针也满足修正界](Ternary/TernCrossSmall.lean)。可见探针在 $Y$ 外恒为一时，[只按 $Y$ 的观测秩付费](Ternary/TernCrossRepair.lean)。

## 可见区域的支撑维数（[附录 ASD](paper/terndrift.tex)）

设 $a$ 为全双元素侧盒数。对任意非空可见区域 $X$，[两类窗口的联合预算](Ternary/TernDriftBound.lean)给出[严格修正](Ternary/TernDriftCombine.lean) $2k(X)+|a-2|\le m$。

## 全双元素侧盒的两笔账（[附录 ASC](paper/terntest.tex)）

[全双元素侧盒](Ternary/TernTestPair.lean)在奇星窗口上不产生标记。于是[两个预算](Ternary/TernTestBooks.lean)分别多出和少去相同的修正项。

## 按星号奇偶分别计价（[附录 ASB](paper/ternwire.tex)）

先[分开两类窗口](Ternary/TernWireRows.lean)，再[按实际出现次数累加费用](Ternary/TernWireBudget.lean)。

## 每次读一要有两个标记（[附录 ASA](paper/ternmeasure.tex)）

[逐窗标记总数为偶数](Ternary/TernMeasureCount.lean)。任何可见区域在这个窗口读出一时，[标记至少有两个](Ternary/TernMeasurePay.lean)。

## 偶重族的半和（[附录 ARZ](paper/ternshift.tex)）

[总符号和模四为二的点](Ternary/TernShiftSum.lean)组成一个区域。它在[无盒标记的窗口](Ternary/TernShiftRegion.lean)中总有偶数个点。

## 未标记盒的消去（[附录 ARY](paper/ternflux.tex)）

[按轴分解窗口和](Ternary/TernFluxFactor.lean)，未标记时[必被四整除](Ternary/TernFluxSilence.lean)，不只是偶数。

## 逐盒定向（[附录 ARX](paper/ternwave.tex)）

[每个双元素侧两端取异号](Ternary/TernWaveSides.lean)，[相乘后模二](Ternary/TernWaveBox.lean)还原该盒的指示函数。不再要求一条坐标上缺少某一种侧。

## 半模数的二进制层（[附录 ARW](paper/ternphase.tex)）

[两个半模数相消](Ternary/TernPhaseBit.lean)，所以[先逐点取位再读窗口](Ternary/TernPhaseWindow.lean)和先求和再取位一致。

## 窗口上的整数和（[附录 ARV](paper/ternvolt.tex)）

用[原有窗口](Ternary/TernVoltIntegral.lean)同时计算整数权与二进制支撑；[求和与倍乘](Ternary/TernVoltLinear.lean)均可交换次序。

## 偶网格满线压力的更强障碍（[附录 ARU](paper/sereinlink.tex)）

[每个标签类都有足够多的实际满线](Ternary/SereinLinkClasses.lean)，取最小类得到[所有宽度上 $6F\ge0.3145668\,uM$ 的构造](Ternary/SereinLinkPressure.lean)。这是定价方法的限制，不是精确双覆盖的反例。

## 统一数值常数（[附录 ART](paper/sereintrap.tex)）

[前十一项做精确整数比较](Ternary/SereinTrapUniform.lean)，利用折扣乘积的单调性[推广到任意维数](Ternary/SereinTrapFraction.lean)。

## 扣除尾项后乘积单调（[附录 ARS](paper/sereingood.tex)）

[每个后续因子](Ternary/SereinGoodStep.lean)都足以[保持扣除尾项后的下界](Ternary/SereinGoodTail.lean)。

## 一张表同时保证所有标签类（[附录 ARR](paper/sereincombo.tex)）

从[联合行架得到实际标签表](Ternary/SereinComboScore.lean)。[每一类都保留这些满线](Ternary/SereinComboBook.lean)，取最小类即可另控总质量。

## 通过检验就有唯一补全（[附录 ARQ](paper/sereindelta.tex)）

[带权共同核公式给出每个标签的精确出现次数](Ternary/SereinDeltaBalanced.lean)，通过检验时[每个标签都恰好出现一次](Ternary/SereinDeltaThin.lean)。

## 计数函数的真实周期（[附录 ARP](paper/sereinsmall.tex)）

某列加上允许标签之差时[两项互换](Ternary/SereinSmallSwap.lean)，继续添加列不破坏周期。因此[每个非零投影都有能检出的周期](Ternary/SereinSmallPeriod.lean)。

## 投影正好检验两种允许标签之差（[附录 ARO](paper/sereindrop.tex)）

[求行组合与删除一列可交换](Ternary/SereinDropDelete.lean)，每个读数就是[该坐标允许的两种遗漏标签之差与行系数的内积](Ternary/SereinDropDifference.lean)。

## 行架转成实际标签表（[附录 ARN](paper/sereintable.tex)）

[以行系数分别与每列两种标签做内积](Ternary/SereinTableLabel.lean)。新行的两位分别加在两串标签之前，[每一步都能还原成同一张表](Ternary/SereinTableRealize.lean)。

## 代入全部实际方向（[附录 ARM](paper/sereinchoice.tex)）

对[每条三元线取相应投影](Ternary/SereinChoiceTest.lean)。逐项核对假设后，[得到同时控制所有方向的行架](Ternary/SereinChoiceFrame.lean)。

## 删去自由坐标（[附录 ARL](paper/sereinremove.tex)）

[自由坐标补零再删去](Ternary/SereinRemovePad.lean)不改变原字，二者[关于交替型互为伴随](Ternary/SereinRemoveAdjoint.lean)。

## 核的精确大小（[附录 ARK](paper/sereinspread.tex)）

[提升一个检测向量](Ternary/SereinSpreadEqual.lean)，借助保权翻转[求出满射的核大小](Ternary/SereinSpreadFibres.lean)。

## 每列的三种读法（[附录 ARJ](paper/sereinpair.tex)）

按底点字母[读右位、左位或二者的异或](Ternary/SereinPairStripe.lean)。在读到一的位置可[构造核中的检测向量](Ternary/SereinPairPartner.lean)。

## 联合通过率的乘积界（[附录 ARI](paper/sereinorth.tex)）

[空行架通过全部检验](Ternary/SereinOrthStart.lean)，逐行加入后得到[比独立列更大的统一乘积保证](Ternary/SereinOrthProduct.lean)。

## 同一张表上的联合选择（[附录 ARH](paper/sereinclean.tex)）

对[所有方向、所有底点合起来评分](Ternary/SereinCleanTests.lean)，[选择一行使总分达到平均值](Ternary/SereinCleanNext.lean)。

## 受限平均（[附录 ARG](paper/sereincounted.tex)）

[只在允许的扩展中取最大值](Ternary/SereinCountedPick.lean)，[每一项检验的存活总数都有统一下界](Ternary/SereinCountedLine.lean)。

## 按剩余行数统一定价（[附录 ARF](paper/sereinbalance.tex)）

[归一化价格](Ternary/SereinBalanceScale.lean)只取决于还差多少行，[各个良好检验对应的成功行数都相同](Ternary/SereinBalanceCounts.lean)。

## 加入一行（[附录 ARE](paper/sereinaverage.tex)）

[新行不在原行空间中](Ternary/SereinAverageAdjoin.lean)，与旧行正交，因此[保持各向同性以及未发生冲突的投影](Ternary/SereinAveragePreserve.lean)。

## 两类可用行的数量（[附录 ARD](paper/sereincount.tex)）

分别精确计算[可加入的行数](Ternary/SereinCountRows.lean)和[其中保持指定投影独立的行数](Ternary/SereinCountRetain.lean)。

## 从带重求和到不同的冲突行（[附录 ARC](paper/sereindual.tex)）

通过[单点质量](Ternary/SereinDualPoint.lean)和投影单射性，[消除冲突行计数中的重复](Ternary/SereinDualImage.lean)。

## 投影冲突的精确费用（[附录 ARB](paper/sereintail.tex)）

若投影仍保持行架独立，就可[在核中找到所需的翻转向量](Ternary/SereinTailProbe.lean)。[正交补中投影冲突总数恰为核大小](Ternary/SereinTailCollisions.lean)。

## 各向同性行架（[附录 ARA](paper/sereinentry.tex)）

[各向同性行架的行空间包含在其正交补内](Ternary/SereinEntryFrame.lean)，[正交补的大小为 $4^d/2^k$](Ternary/SereinEntryPrice.lean)。

## 共同核的质量（[附录 AQZ](paper/sereinslice.tex)）

[逐行计算线性检验的零值数](Ternary/SereinSliceRows.lean)。若每个非零输入均平分总权，则[共同核恰好保留总权的 $2^{-k}$](Ternary/SereinSliceKernel.lean)。

## 带权翻转（[附录 AQY](paper/sereinangle.tex)）

[保权翻转平分质量](Ternary/SereinAngleFlip.lean)，行列求和的[相同常数项可以消去](Ternary/SereinAngleDouble.lean)，全程只用自然数。

## 交替双线性型（[附录 AQX](paper/sereinform.tex)）

对两串二元字[交叉做内积再相加](Ternary/SereinFormBinary.lean)，得到非退化交替型。[行空间上平移不改变总和](Ternary/SereinFormTranslations.lean)。

## 二元行检验（[附录 AQW](paper/sereinword.tex)）

把[二元内积](Ternary/SereinWordInner.lean)作用于标签；[任一非零行可被单个坐标检出](Ternary/SereinWordDetect.lean)。

## 双覆盖的代表点判据（[附录 AQV](paper/ibisgoal.tex)）

[奇覆盖区正维取等时全双元素侧盒恰有一个](Ternary/IbisGoalUnique.lean)。对精确双覆盖，能从不同盒子选出全域观测基，当且仅当[每个子列表的双重区支撑维数不超过其盒数](Ternary/IbisGoalDouble.lean)。

## 唯一可能失去单次删除余量的情形（[附录 AQU](paper/ibisgain.tex)）

[全双元素侧盒组的余量](Ternary/IbisGainMargin.lean)不要求从组内删除。其个数不等于一时，[任删一个仍能选基](Ternary/IbisGainUnit.lean)。

## 抗删除能力的充要判据（[附录 AQT](paper/ibisbalance.tex)）

对任意列表，[从接触数不足的区域中选取删除目标](Ternary/IbisBalanceRemoval.lean)，得到[最坏删除下的精确门槛](Ternary/IbisBalanceWorst.lean)。

## 整组节约可抵消任意位置的删除（[附录 AQS](paper/ibislevel.tex)）

[每个正维支撑区域都有同样的预留量](Ternary/IbisLevelSlack.lean)。因此[删除不必落在带来节约的盒组中](Ternary/IbisLevelDelete.lean)，仍能从余下列表选出观测基。

## 每个正维支撑区域都碰到的盒子（[附录 AQR](paper/ibistotal.tex)）

全双元素侧盒的指示函数是非零线偶函数，因而[碰到每个正维支撑区域](Ternary/IbisTotalUniversal.lean)。这样的盒子有两个就[能节约至少一维](Ternary/IbisTotalPrice.lean)。

## 剩余代表点需要补的维数（[附录 AQQ](paper/ibismixture.tex)）

[整组费用向下取整](Ternary/IbisMixtureBudget.lean)。被删组中只要有两个盒子相交，[至多还缺删去盒数减一维](Ternary/IbisMixtureSupplement.lean)。

## 整组定价（[附录 AQP](paper/ibiscontract.tex)）

[排列不影响奇覆盖区](Ternary/IbisContractAppend.lean)。从可用列表中拿掉一批盒子后，[按整批盒子的奇覆盖权重付费](Ternary/IbisContractCharge.lean)，保留盒间抵消。

## 奇覆盖区上总能从不同盒子选出独立代表（[附录 AQO](paper/ibissupport.tex)）

任意子区域上的支撑函数都能用[区域内互异的点](Ternary/IbisSupportInside.lean)确定，每个点来自不同盒子。[全域奇覆盖可选出 $2^n$ 个这样的独立点](Ternary/IbisSupportTransversal.lean)。

## 只保留碰到测试区域的盒子（[附录 AQN](paper/ibissum.tex)）

[按实际命中过滤](Ternary/IbisSumMeeting.lean)，不会改变[测试区域内的覆盖次数](Ternary/IbisSumRestriction.lean)，所以奇覆盖区的每个子集都通过判据。

## 不同盒子的代表点能否构成基（[附录 AQM](paper/ibispoint.tex)）

把[每个割取补集](Ternary/IbisPointDual.lean)。支撑在 $X$ 上的线偶函数空间有这样的[观测基](Ternary/IbisPointBasis.lean)，当且仅当对每个 $H\subseteq X$，碰到 $H$ 的盒数都不小于支撑在 $H$ 上的维数。

## 删除冗余观测（[附录 AQL](paper/ibissharp.tex)）

[外部点连同代表点满秩](Ternary/IbisSharpDetermine.lean)等价于能确定全部支撑函数。逆序[去掉冗余位置](Ternary/IbisSharpThin.lean)，保留来自不同盒子的独立读数。

## 代表点的最大秩等于最小割价（[附录 AQK](paper/ibisequal.tex)）

每次选择[至多增加一维](Ternary/IbisEqualUpper.lean)。反向用最小价格作为目标，[同时得到最优选点和最优割](Ternary/IbisEqualMinimax.lean)。

## 逐盒选择或跳过（[附录 AQJ](paper/ibiscases.tex)）

可以跳过首盒时就跳过；否则[固定一个实际点](Ternary/IbisCasesOne.lean)，在余下列表上[维持原来的目标秩](Ternary/IbisCasesChoices.lean)。

## 同时避开全部不足的割（[附录 AQI](paper/ibiscriterion.tex)）

去掉首盒后价格不足的区域[对并集封闭](Ternary/IbisCriterionGate.lean)。因此[有一个首盒中的点同时在所有这些区域之外](Ternary/IbisCriterionAvoid.lean)。

## 割的价格（[附录 AQH](paper/ibismasks.tex)）

[每个没有完全落在区域内的盒子记一](Ternary/IbisMasksPrice.lean)。[加上区域秩仍然次模](Ternary/IbisMasksUncross.lean)。

## 交叉区域的秩不等式（[附录 AQG](paper/ibistilt.tex)）

把[两个区域的交集](Ternary/IbisTiltCuts.lean)作为共同初始区域，得到[秩的次模不等式](Ternary/IbisTiltSubmodular.lean)。

## 取等时连星号窗口也不重复（[附录 AQF](paper/ibispartition.tex)）

若维数等于盒数，每个窗口[至多被一个盒子标记](Ternary/IbisPartitionMarks.lean)，特别地[盒子两两不交](Ternary/IbisPartitionPoint.lean)。

## 交叠扣费恒等式（[附录 AQE](paper/ibiscylinder.tex)）

两个点集同时奇命中的每个窗口[恰好抵消两次](Ternary/IbisCylinderEntry.lean)。[总权重取等](Ternary/IbisCylinderSeparation.lean)时首盒与尾列表的奇覆盖区没有共同标记。

## 支撑维数不超过出现次数（[附录 AQD](paper/ibisprojection.tex)）

对任意盒族，奇覆盖区支撑的线偶空间[维数不超过盒数](Ternary/IbisProjectionBound.lean)。非空列表若取等，则[必有全双元素侧盒](Ternary/IbisProjectionEquality.lean)。

## 任意重叠盒族的奇覆盖区（[附录 AQC](paper/ibiswhole.tex)）

无需假设不交。[逐点取覆盖次数的奇偶](Ternary/IbisWholeParity.lean)，再[逐盒累计两个上界](Ternary/IbisWholeCost.lean)。

## 单盒的精确成本（[附录 AQB](paper/ibisexterior.tex)）

[总权重恒为 $2^n$](Ternary/IbisExteriorTotal.lean)。若存在单元素侧，[两类窗口平分总权重](Ternary/IbisExteriorEqual.lean)；否则全在偶星窗口上。

## 单元素侧和双元素侧的权重递推（[附录 AQA](paper/ibisspan.tex)）

[星号投影](Ternary/IbisSpanShape.lean)使单元素侧交换奇偶后再相加，双元素侧则[两项分别加倍](Ternary/IbisSpanWeights.lean)。

## 实际盒子的布尔指示函数（[附录 APZ](paper/ibisbound.tex)）

[盒子命中测试](Ternary/IbisBoundBoxes.lean)按[首坐标分片](Ternary/IbisBoundBranch.lean)，每片或为尾盒或为空。

## 非空支撑的严格窗口不等式（[附录 APY](paper/ibisstrict.tex)）

[对补集应用秩估计](Ternary/IbisStrictLower.lean)。若 $k$ 是支撑空间维数，则偶星且奇命中的窗口数至少为 $2^{n-1}(k+1)$。[多出的一单位是严格的](Ternary/IbisStrictIntegral.lean)，不能由总窗口权重单独得到。

## 用补集的秩计算支撑空间维数（[附录 APX](paper/ibisfour.tex)）

先选补集的一组基，[在它之前加入观测](Ternary/IbisFourCodimension.lean)。加入项的见证恰为在补集上消失的线偶函数，故[新增项数正是支撑维数](Ternary/IbisFourExtrema.lean)。

## 任意点集的两类窗口权重都受秩约束（[附录 APW](paper/ibisproper.tex)）

[合并偶星归纳的全部情况](Ternary/IbisProperStep.lean)。奇星权重的两倍以及总权重[都不超过 $2^n$ 乘观测秩](Ternary/IbisProperEstimates.lean)，偶星双倍权重只在全空间例外。

## 偶星归纳：满片只可能有一片（[附录 APV](paper/ibislayers.tex)）

[低于满秩时不可能有两个满片](Ternary/IbisLayersOne.lean)。一片取满已让并集满秩，[奇星上限相对并集预算的节省刚好抵消额外费用](Ternary/IbisLayersEven.lean)。

## 奇星归纳：补偿满投影的额外费用（[附录 APU](paper/ibisjoint.tex)）

[通常直接相加](Ternary/IbisJointOrdinary.lean)。若奇偶投影为全空间，[用满秩片的奇星节省，或三片都亏秩时的严格余量](Ternary/IbisJointOdd.lean)。

## 把秩的余量换成整数权重（[附录 APT](paper/ibislimit.tex)）

[偶星与奇星分别定价](Ternary/IbisLimitPrices.lean)，将四项秩约束[乘以同一个切片尺度](Ternary/IbisLimitScale.lean)，避免取整损失。

## 少一个点就能降低偶星上限（[附录 APS](paper/ibisminimum.tex)）

[同时归纳总权重与偶星权重的最小值](Ternary/IbisMinimumNonempty.lean)。取补后得到[真子集的偶星权重上限](Ternary/IbisMinimumProper.lean)。

## 非空集合的切片二择一（[附录 APR](paper/ibisnonzero.tex)）

[一个实际点给出非空切片](Ternary/IbisNonzeroLive.lean)。要么[两个切片都非空](Ternary/IbisNonzeroBranches.lean)，要么唯一非空切片等于奇偶投影。

## 补集总和与奇星上限（[附录 APQ](paper/ibiscomplement.tex)）

[每个窗口只给一侧贡献](Ternary/IbisComplementPartition.lean)。奇星项总量[比满秩对应的价格少一个单位](Ternary/IbisComplementCeiling.lean)。

## 两类权重各自次可加（[附录 APP](paper/ibisparity.tex)）

[异或为一时恰有一项为一](Ternary/IbisParityOdd.lean)，可在任意一类窗口[直接求和](Ternary/IbisParitySum.lean)。

## 窗口统计不带重复（[附录 APO](paper/ibiscount.tex)）

[层间首字母不同，层内尾部不同](Ternary/IbisCountUnique.lean)。对实际列表求和[正好得到递推权重](Ternary/IbisCountWeights.lean)。

## 实际窗口列表与费用（[附录 APN](paper/ibiswindow.tex)）

[在每个尾部之前依次添加四种符号](Ternary/IbisWindowEnumerate.lean)，并证明[费用按分支严格相加](Ternary/IbisWindowCharge.lean)。

## 逐个窗口读取奇偶位（[附录 APM](paper/ibissettle.tex)）

[固定字母取一片，星号取三片之和](Ternary/IbisSettleWindows.lean)，这与把[星号先投影到尾部](Ternary/IbisSettleRead.lean)得到同一个值。

## 把命中奇数点的窗口分为两类（[附录 APL](paper/ibiswide.tex)）

固定首字母取对应片，星号取奇偶投影并[交换两类窗口](Ternary/IbisWideWeights.lean)。由此也[算出空集和全空间的权重](Ternary/IbisWideStep.lean)。

## 取补集与奇偶投影相容（[附录 APK](paper/ibisslice.tex)）

[逐片取补](Ternary/IbisSliceBoolean.lean)后再异或等于[先异或再取补](Ternary/IbisSliceTrace.lean)，因为共三片。

## 奇偶投影为全空间时多出的一单位（[附录 APJ](paper/ibisrange.tex)）

若三片都亏秩，则[任意两片的并集必须满秩](Ternary/IbisRangeComplete.lean)。最大单片秩至少比满秩小一，[由此获得所需的严格余量](Ternary/IbisRangeStrict.lean)。

## 同时计入切片与奇偶投影（[附录 API](paper/ibisthree.tex)）

[奇偶投影包含在实际投影内](Ternary/IbisThreeLayers.lean)。选两次不同的单片下界再合并，[三片与投影的秩之和不超过两倍总秩](Ternary/IbisThreeCombined.lean)。

## 一片的秩加上另两片并集的秩（[附录 APH](paper/ibislift.tex)）

在另两片并集的一组基上[逐点选一个实际出现的层](Ternary/IbisLiftAssign.lean)，再接上第一片的基，得到[整个区域秩的下界](Ternary/IbisLiftPrice.lean)。

## 每个观测都能独立选择首字母（[附录 APG](paper/ibishead.tex)）

前一列表的见证在目标层为零，所以[另外两层可逐点任选](Ternary/IbisHeadVary.lean)。再[接上目标层内的独立列表](Ternary/IbisHeadFree.lean)仍然独立。

## 把线偶函数送到三个切片中的两个（[附录 APF](paper/ibiscarry.tex)）

[删首坐标与尾部更新相容](Ternary/IbisCarrySplit.lean)，所以一片取零、另外两片复制原函数[仍满足线偶性](Ternary/IbisCarryField.lean)。

## 合并时只需支付一次公共部分（[附录 APE](paper/ibisunion.tex)）

两次扩张[共用同一个表尾](Ternary/IbisUnionGlue.lean)，把新增项一起列出即可[推出三集合的秩不等式](Ternary/IbisUnionRank.lean)。

## 固定原有基再扩张（[附录 APD](paper/ibisaugment.tex)）

[保留已有观测作表尾](Ternary/IbisAugmentGreedy.lean)，然后从新增点逆向选取独立项，得到[并集的一组基](Ternary/IbisAugmentBasis.lean)。

## 两个亏秩点集不可能覆盖全空间（[附录 APC](paper/ibisorder.tex)）

若[两点集之并为全空间](Ternary/IbisOrderCover.lean)且同时亏秩，两个非零见证的支撑就会不交，[这与线偶支撑的相交性矛盾](Ternary/IbisOrderIntersection.lean)。

## 亏秩必有非零见证（[附录 APB](paper/ibisprice.tex)）

[任意独立观测给下界，任意确定列表给上界](Ternary/IbisPriceBounds.lean)，全空间秩为 $2^n$。[秩小于它时有非零线偶函数在该集合上全零](Ternary/IbisPriceWhole.lean)。

## 任意点集的二元观测秩（[附录 APA](paper/ibisregion.tex)）

[不要求点集来自某种补全](Ternary/IbisRegionReadings.lean)。通过在点集内筛选独立观测并证明长度唯一，[定义秩](Ternary/IbisRegionBasis.lean)。

## 两个真实补全的共同缺口（[附录 AOZ](paper/tracemarginal.tex)）

[两份剩余支撑的观测秩共同限制其同时漏掉的点数](Ternary/TraceMarginalIntersection.lean)。如果合起来已覆盖全空间，则[至少一份的观测秩必须为满秩](Ternary/TraceMarginalTogether.lean)。

## 两族共同接触类型数的二次下界（[附录 AOY](paper/traceexchange.tex)）

[第一族每个封闭盒都要付第二族的树大小](Ternary/TraceExchangePrice.lean)。逐点扣回未用容量，并且[交换两族后的不等式同时成立](Ternary/TraceExchangeSymmetry.lean)，不要求两族相同或独立。

## 两份不同盒族在同一坐标上的联合接触（[附录 AOX](paper/tracetwin.tex)）

[每个实际出现的两对所有者组合只留一个代表](Ternary/TraceTwinJoint.lean)，每个第一族封闭盒内[仍保留第二族所需的接触](Ternary/TraceTwinRows.lean)。

## 保留每列未用的容量（[附录 AOW](paper/traceoracle.tex)）

[选中的不同编号在一点至多命中两次](Ternary/TraceOracleCap.lean)。不把上界直接取满，而是[逐列保留未命中的差](Ternary/TraceOracleRefund.lean)。

## 按行与按列计数（[附录 AOV](paper/traceplane.tex)）

[每个选中出现筛出命中点](Ternary/TracePlaneRows.lean)，同一个总数也可[逐点加上所有者数](Ternary/TracePlaneCount.lean)，两端均保留重数。

## 相同接触面只计一次（[附录 AOU](paper/tracejoin.tex)）

只要[每个同时碰到测试盒的盒对都有一个代表点](Ternary/TraceJoinRead.lean)，就能读出相应的全部值。[不同盒对数量](Ternary/TraceJoinFace.lean)至少为修正后的封闭盒数。

## 任意测试盒内都能选满一棵树（[附录 AOT](paper/traceresidual.tex)）

[外部之上的森林至多有封闭盒数减修正项条边](Ternary/TraceResidualBase.lean)。[任意全双元素侧测试盒中都可以选满](Ternary/TraceResidualTree.lean)，且边来自互不重复的实际双重点。

## 整批读数增秩恰为分量减少数（[附录 AOS](paper/tracedrop.tex)）

在每对盒子的交点用路径判据，[所有连通关系都保留](Ternary/TraceDropClasses.lean)。比较前后两个最优列表，[新增项数正好等于消失的分量数](Ternary/TraceDropCount.lean)。

## 只从给定候选点中选取森林（[附录 AOR](paper/tracegrowth.tex)）

[森林条件等价于相对独立](Ternary/TraceGrowthRelation.lean)，所以[只保留给定点的一部分](Ternary/TraceGrowthSelection.lean)仍能确定全部新增读数。

## 每个全双元素侧测试盒都迫使连通（[附录 AOQ](paper/tracejoint.tex)）

外部与新增观测[联合完备当且仅当图连通](Ternary/TraceJointConnection.lean)。只要新增集合包含一个非空线偶支撑，例如[任意全双元素侧盒](Ternary/TraceJointGrid.lean)，就必然连通。

## 一次求出任意附加观测的精确秩（[附录 AOP](paper/traceadded.tex)）

[补入非根分量数个交点](Ternary/TraceAddedDimension.lean)后恰有 $2^n$ 项。所以外部连同任意 $Y$ 的[最小读数为 $2^n+1-c(Y)$](Ternary/TraceAddedExtrema.lean)，其中 $c(Y)$ 包括孤立分量。

## 用真实交点补成星形树（[附录 AOO](paper/tracechart.tex)）

[根分别连接每个非根分量即可确定全场](Ternary/TraceChartFinish.lean)。标记一个分量得到在其他交点为零的见证，故[这些新增点相互独立](Ternary/TraceChartIndependent.lean)。

## 每个非根分量恰选一个代表（[附录 AON](paper/traceclass.tex)）

[逐个跳过已有代表的编号](Ternary/TraceClassSelect.lean)，保证不重不漏。[分量常值标签只需与根逐个比较](Ternary/TraceClassChart.lean)。

## 相对观测基的存在与长度（[附录 AOM](paper/tracerooted.tex)）

[从外部与已有数据中反向筛选](Ternary/TraceRootedPrune.lean)。[用局部零值蕴含比较长度](Ternary/TraceRootedSize.lean)，无需先给出完整的全空间观测。

## 整组新增读数的独立性判据（[附录 AOL](paper/traceforest.tex)）

[选取能确定外部及已有观测的内部样本](Ternary/TraceForestReadings.lean)。在它前面加入若干读数，[整表独立当且仅当样本独立且新读数构成相对森林](Ternary/TraceForestIndependence.lean)。

## 按逆序逐项合并分量（[附录 AOK](paper/tracereach.tex)）

[一个新点必须且只须连通此前断开的两端](Ternary/TraceReachFresh.lean)。[逆向每步都增秩的列表](Ternary/TraceReachJoin.lean)就是相对森林，不能有重复。

## 某个双重点是否已经可以预测（[附录 AOJ](paper/tracemarker.tex)）

若两端断开，[只标记一个非根分量](Ternary/TraceMarkerBit.lean)即给出相同数据、不同答案。[可预测当且仅当两端连通](Ternary/TraceMarkerCriterion.lean)。

## 相对零空间与单分量见证（[附录 AOI](paper/tracepathway.tex)）

[同时在外部和新增读数上为零](Ternary/TracePathwaySpace.lean)的线偶函数正是分量常值标签产生的函数。[标记一个非根分量](Ternary/TracePathwayMark.lean)就给出一个允许的标签。

## 增加任意观测后的图（[附录 AOH](paper/tracegraph.tex)）

把[未封闭的顶点相互连通](Ternary/TraceGraphEdges.lean)，给每个新增双重点的两个所有者连边。[标签在每个连通分量上恒定](Ternary/TraceGraphLabels.lean)，恰好等价于这些读数全为零。

## 原始盒数缺口等于剩余观测的超支（[附录 AOG](paper/tracerank.tex)）

设 $R$ 为剩余列表，$u$ 为碰到其并集的全双元素侧盒数。[预算为 $|R|+u+\delta$](Ternary/TraceRankBudget.lean)。[任意原始双覆盖](Ternary/TraceRankOriginal.lean)若少 $j$ 个盒，剩余并集中就有超过预算恰好 $j$ 项的独立完备观测。

## 只由剩余支撑决定的观测数（[附录 AOF](paper/tracevolume.tex)）

[不借助补全定义剩余支撑上的最少读数](Ternary/TraceVolumeRegion.lean)，然后在实际覆盖中[由封闭盒数给出精确公式](Ternary/TraceVolumeExact.lean)。

## 分出所有全双元素侧盒（[附录 AOE](paper/tracestar.tex)）

[只重排列，不去重](Ternary/TraceStarSplit.lean)，剩余列表中再无全双元素侧盒。按位置[给每个出现单独编号](Ternary/TraceStarEnumerate.lean)。

## 任意实际补全的支撑恰为外部（[附录 AOD](paper/tracebind.tex)）

[总重数二保证无三重交](Ternary/TraceBindIndex.lean)。剩余盒族有正贡献的点[恰好不在双重区](Ternary/TraceBindRest.lean)。

## 同形盒子仍按出现次数计数（[附录 AOC](paper/traceslot.tex)）

[筛出所有命中的编号](Ternary/TraceSlotOwners.lean)就得到重数；重数至多二时，[两个不同编号已穷尽命中者](Ternary/TraceSlotTwo.lean)。

## 从函数坐标回到原始盒子（[附录 AOB](paper/tracepoint.tex)）

[首字母和尾部递归转换](Ternary/TracePointWords.lean)，并证明逐坐标避开漏字与[原始命中值为一](Ternary/TracePointHit.lean)等价。

## 取等时封闭盒的并集逐点相同（[附录 AOA](paper/traceresult.tex)）

若新增一点有非零线偶见证，就会[严格增加一个独立观测](Ternary/TraceResultStrict.lean)。因此数值取等强制[全部封闭盒的并集一致](Ternary/TraceResultHull.lean)。

## 双重区扩大时，修正后的封闭盒数不减（[附录 ANZ](paper/traceboard.tex)）

[两个盒族不必共用编号](Ternary/TraceBoardNested.lean)。只比较双重区的包含，就能[比较封闭盒数减修正项](Ternary/TraceBoardTariff.lean)。

## 双重区外部的精确观测秩（[附录 ANY](paper/tracespace.tex)）

[最少读数加封闭盒数等于 $2^n+\delta$](Ternary/TraceSpaceRank.lean)。即便允许在双重区内部测量也不会更少；[同一组外部点同时达到最小完备数和最大独立数](Ternary/TraceSpaceMinimum.lean)。

## 外部读数的双侧界（[附录 ANX](paper/tracelink.tex)）

[任意内外选点，只要能恢复外部](Ternary/TraceLinkNeed.lean)，长度至少为修正后的差。[外部独立点数](Ternary/TraceLinkSupply.lean)不超过同一个差。

## 只在非空且全封闭时修正一（[附录 ANW](paper/tracecount.tex)）

[从封闭列表删根](Ternary/TraceCountCardCount.lean)，只有非空且全封闭时才少一个。[空族的外部是全空间](Ternary/TraceCountBoundary.lean)，不减一。

## 补入交点仍保持独立（[附录 ANV](paper/tracecases.tex)）

[封闭盒指标](Ternary/TraceCasesSeparation.lean)在其他根交点和外部均为零。新观测放在表头，[不必改变原有三角见证](Ternary/TraceCasesFree.lean)。

## 把任意外部观测补成完备列表（[附录 ANU](paper/traceweights.tex)）

外部读数归零时，[每个剩余未知系数](Ternary/TraceWeightsLabels.lean)对应一个实际交点。补上这些点就能[恢复整个空间的读数](Ternary/TraceWeightsTotal.lean)。

## 把根系数读成实际交点上的值（[附录 ANT](paper/tracebasis.tex)）

[列出除根以外的封闭盒](Ternary/TraceBasisKeys.lean)。在各盒与根的交面上取一点，[该点不可能再命中其他盒](Ternary/TraceBasisSites.lean)。

## 全空间规模与外部读数（[附录 ANS](paper/tracespan.tex)）

[独立观测至多有 $2^n$ 项，完备观测至少有这么多项](Ternary/TraceSpanBounds.lean)。双重区外[总可筛出独立且足以确定外部的点](Ternary/TraceSpanOutside.lean)。

## 由二元子网格恢复全场（[附录 ANR](paper/tracecode.tex)）

选一个值为二的坐标，改成零和一。[两次替换都严格减少二的个数](Ternary/TraceCodeLower.lean)，所以[零值由网格传到全空间](Ternary/TraceCodeRecover.lean)。

## 用全双元素侧盒隔离每个二元读数（[附录 ANQ](paper/traceedge.tex)）

在各轴漏掉[与目标相反的字母](Ternary/TraceEdgeIsolate.lean)，使一个盒子在二元网格[只命中自己的目标点](Ternary/TraceEdgeFree.lean)。

## 刻画二元网格并列举全空间（[附录 ANP](paper/tracering.tex)）

[坐标全不取二](Ternary/TraceRingBinary.lean)当且仅当属于二元网格。再补上[第三个首字母层](Ternary/TraceRingFull.lean)即可列举全空间。

## 两层起始网格（[附录 ANO](paper/traceshell.tex)）

[逐层添上首字母零和一](Ternary/TraceShellGrow.lean)产生 $2^n$ 个观测点。[层间首字母不同，层内尾部不同](Ternary/TraceShellDistinct.lean)。

## 反向筛出无冗余观测（[附录 ANN](paper/tracelone.tex)）

[从末尾向前](Ternary/TraceLonePrune.lean)，只有不能从已有零值推出的观测才保留。[替换以后仍可确定](Ternary/TraceLoneOrder.lean)原来的全部读数。

## 每次归零只损失一项（[附录 ANM](paper/tracefield.tex)）

从头检查见证，[至多删除一项](Ternary/TraceFieldLoss.lean)即可保留独立性。因此[自由列表不长于任何确定列表](Ternary/TraceFieldComparison.lean)。

## 观测列表的三角证书（[附录 ANL](paper/tracelist.tex)）

把[逐项可区分](Ternary/TraceListSignals.lean)与唯一确定分开。在列表外加一个零值约束时，若该点有局部见证，就能[修正原列表的全部见证](Ternary/TraceListRestrict.lean)。

## 双重区线偶空间的显式基（[附录 ANK](paper/traceeven.tex)）

若有单重盒就[从中取根](Ternary/TraceEvenAnchor.lean)，否则任取一个根。除根以外完全位于双重区的盒指标[恰好构成一组基](Ternary/TraceEvenBasis.lean)，系数直接在各盒与根的交点读取。

## 全部不唯一性只来自整体取反（[附录 ANJ](paper/tracecut.tex)）

若有单重点，则[权值唯一](Ternary/TraceCutUnique.lean)。没有单重点时，[整体取反是唯一可能的另一组权值](Ternary/TraceCutTwins.lean)。

## 双重区的线偶空间恰由内部盒生成（[附录 ANI](paper/tracelabel.tex)）

[有单重点的盒子必须取零权](Ternary/TraceLabelAllowed.lean)。因此[全部支撑在双重区的线偶函数](Ternary/TraceLabelSpan.lean)恰是完全位于双重区的盒指标的异或。

## 一次选择适用于所有点（[附录 ANH](paper/tracetriangle.tex)）

若两种候选都在某处失败，[两个非空线偶错误集应相交](Ternary/TraceTriangleDichotomy.lean)。这与不交矛盾，故[存在统一有效的标号](Ternary/TraceTriangleRepresent.lean)。

## 两种标号的错误位置不相交（[附录 ANG](paper/tracebreak.tex)）

[把全部顶点的位同时取反](Ternary/TraceBreakOpposite.lean)，双重区上的值不变。单重区上两种候选恰有一个正确，故[错误集互不相交](Ternary/TraceBreakErrors.lean)。

## 重复盒也按出现编号求值（[附录 ANF](paper/tracechord.tex)）

[两个不同编号可以任意排序](Ternary/TraceChordTwo.lean)，即使盒子相同也分别计算。[双重点的值是两位异或](Ternary/TraceChordCases.lean)。

## 盒指标的二进制组合（[附录 ANE](paper/tracedefect.tex)）

[每个出现只列一次](Ternary/TraceDefectSum.lean)，空点的权值为零，[单重点只读唯一的标号](Ternary/TraceDefectOne.lean)。

## 生成元的线方程（[附录 AND](paper/tracesplit.tex)）

[全双元素侧盒子](Ternary/TraceSplitCells.lean)在每条线命中零点或两点。两个线偶函数[异或后仍然线偶](Ternary/TraceSplitParity.lean)。

## 固定一个根读取边值（[附录 ANC](paper/traceface.tex)）

与根的边值作为顶点的[二进制标号](Ternary/TraceFaceRoot.lean)。在双重区取两位异或；[单重区的函数值为零](Ternary/TraceFaceSingle.lean)。

## 全部三角形满足同一个方程（[附录 ANB](paper/tracegate.tex)）

用[非零边轮换](Ternary/TraceGateRotate.lean)和严格下降证明[任意三个出现的盒对值异或为零](Ternary/TraceGateTriangle.lean)，不再要求三个交叠位于同一条线。

## 消去三条内部边（[附录 ANA](paper/tracemove.tex)）

[三个三角方程相加](Ternary/TraceMoveJoin.lean)，每条内部边恰好出现两次，得出[带非零边的三角形判据](Ternary/TraceMoveActive.lean)。

## 沿同一条线读出三个交叠值（[附录 AMZ](paper/tracetest.tex)）

[额外出现](Ternary/TraceTestPatch.lean)可以就是第三个原盒。因为这一条线对应三条边，[三条边的异或为零](Ternary/TraceTestRim.lean)。

## 从非零边找到第三盒（[附录 AMY](paper/traceside.tex)）

另外两点中恰好一点非零，[它还需一个盒子](Ternary/TraceSideEntry.lean)。这盒子必须避开原点，[同时经过其余两点](Ternary/TraceSideThird.lean)。

## 三角形的下降量（[附录 AMX](paper/traceseal.tex)）

[统计三个遗漏字用齐三个字母的位置](Ternary/TraceSealMeasure.lean)。在选中的交点旁补入新盒后，[两个新三角的统计量都严格减少](Ternary/TraceSealShrink.lean)。

## 共有面的值只依赖盒对（[附录 AMW](paper/tracepath.tex)）

[在交集中一次改变一位](Ternary/TracePathFaces.lean)，函数值不变。因此可以给每对不同出现[标一个与取点无关的值](Ternary/TracePathLinks.lean)。

## 共有两点时第三点为空（[附录 AMV](paper/tracepair.tex)）

[第三点若有盒子就会引入三重交点](Ternary/TracePairEmpty.lean)，所以函数在第三点为零，[另外两点值相等](Ternary/TracePairSwitch.lean)。

## 上限为二的两个推论（[附录 AMU](paper/traceband.tex)）

[按出现编号排除三重交点](Ternary/TraceBandThin.lean)。每个三元组都在某列用齐三种遗漏；从相邻位置进入的第三盒[必须遗漏原点的字母](Ternary/TraceBandThird.lean)。

## 尽量兼容第三盒的交点（[附录 AMT](paper/tracecross.tex)）

[每个坐标优先选未被遗漏的字母](Ternary/TraceCrossChoice.lean)，构造[前两盒的交点](Ternary/TraceCrossPoint.lean)。只有三种遗漏全异时才不得不撞上第三盒的遗漏。

## 任意两个非空线偶集相交（[附录 AMS](paper/tracemeet.tex)）

取最近的一对点；若某一位不同，[两条对应线上的两对字母相交](Ternary/TraceMeetLetters.lean)，可严格减小距离，得到[全局交点](Ternary/TraceMeetIntersection.lean)。

## 修改一位就能严格下降（[附录 AMR](paper/traceturn.tex)）

用[有限坐标集合的严格包含](Ternary/TraceTurnCounting.lean)验证[两点同步改到同一字母后的距离下降](Ternary/TraceTurnDistance.lean)。

## 双重区中的线偶函数（[附录 AMQ](paper/traceline.tex)）

[用坐标函数表示点和遗漏字](Ternary/TraceLinePoints.lean)，取每条线上的异或都为零的[布尔函数](Ternary/TraceLineParity.lean)。以下结果允许没有覆盖或只覆盖一次的点。

## 相对超额的指数可以任意接近一（[附录 AMP](paper/deltabook.tex)）

[每一对整数 $0\le p<q$](Ternary/DeltaBookPowers.lean) 都能取固定常数 $C_{p,q}$，使每个 $n$ 都有[实际双覆盖](Ternary/DeltaBookCovers.lean)，盒数 $2^n+e$ 满足 $n^p e^q\le C_{p,q}(2^n)^q$。这不是对所有覆盖的下界，也没有给出端点指数一。

## 按目标指数选固定深度（[附录 AMO](paper/deltapatch.tex)）

给定 $0\le p<q$，[取 $h=2^{p+5}$](Ternary/DeltaPatchHeight.lean)，利用 $p(p+8)\le h$ [比较增长与费用的整数幂](Ternary/DeltaPatchGap.lean)。深度与最终维数无关。

## 全部保留，信号只需对数大小（[附录 AMN](paper/deltascore.tex)）

[完整保留 $2^h$ 个输出](Ternary/DeltaScoreRoom.lean)，每个区有 $h+1$ 个键，信号只需 $h+1$ 个值。将整个块[代入通用幂判据](Ternary/DeltaScoreRate.lean)，不再需要筛掉昂贵输出。

## 从零维长出整树（[附录 AMM](paper/deltagraft.tex)）

[上一排的结果全部进入下一排](Ternary/DeltaGraftUniform.lean)。从单个键出发，[深度 $h$ 的整树](Ternary/DeltaGraftInduct.lean)有 $2^h$ 个输出，维数恰好为 $2^h-1$。

## 一整排同时换层（[附录 AML](paper/deltafield.tex)）

保持[前后两个深度](Ternary/DeltaFieldState.lean)的区长与信号条件，反复执行 $(u+1,v)\mapsto(u,v+2)$。[整排完成](Ternary/DeltaFieldStep.lean)时输出总数仍为维数加一。

## 插入一对子盒（[附录 AMK](paper/deltachild.tex)）

[完成列表增加两项](Ternary/DeltaChildTwins.lean)，待处理列表减少一项。[整次替换](Ternary/DeltaChildTrade.lean)同时使用两个子盒，而解码时每个区独立重铺。

## 补集掩码的精确费用（[附录 AMJ](paper/deltalist.tex)）

在新片中[取出指定盒子](Ternary/DeltaListReserve.lean)后，余下的 $2^d-1$ 格作掩码。配合新增的一个普通盒，[点覆盖数和总价同时正确](Ternary/DeltaListCost.lean)。

## 沿分枝递推（[附录 AMI](paper/deltamaps.tex)）

新加入的键严格大于原区上所有标号，故[两个子区都保持单射](Ternary/DeltaMapsNew.lean)。[其他列表逐项保留](Ternary/DeltaMapsLists.lean)。

## 信号无需区分整个新片（[附录 AMH](paper/deltabeam.tex)）

[深度 $h$ 的区内信号](Ternary/DeltaBeamRegular.lean)取遍 $0$ 到 $h$。[第二片统一标 $h+1$](Ternary/DeltaBeamSignal.lean)，既不新增零点，也不干扰旧区。

## 每次只增加一个格子（[附录 AMG](paper/deltaentry.tex)）

[其他支撑区直接抬升](Ternary/DeltaEntryCarry.lean)，当前盒子的[两个子盒共用同一新区](Ternary/DeltaEntryPair.lean)，大小从 $r$ 变为 $r+1$。子盒各自可以通过重铺取出，不要求同时取出。

## 保留指定键（[附录 AMF](paper/deltaunits.tex)）

[主片沿用旧分割，另一片重新选分割](Ternary/DeltaUnitsFloor.lean)。随后[指定键仍可换入任意给定盒子](Ternary/DeltaUnitsPivot.lean)，并不要求两次选用相同的分割。

## 同一个键集上的两行（[附录 AME](paper/deltashift.tex)）

[两行用相同的编号范围](Ternary/DeltaShiftRows.lean)，但可以各自选择盒子。首坐标取互补侧，便是[一次覆盖的分割](Ternary/DeltaShiftAnchor.lean)。

## 两片可以不同（[附录 AMD](paper/deltaroots.tex)）

在[三个双元素侧](Ternary/DeltaRootsFaces.lean)上核对恒等式，再把任意旧列表[放到指定切片](Ternary/DeltaRootsCopies.lean)。

## 相对误差指数提高到 $87/170$（[附录 AMC](paper/reefladder.tex)）

仍取原来的 512 层五叉块，按实际维数增长率[精确比较整数幂](Ternary/ReefLadderExact.lean)，得到[实际双覆盖](Ternary/ReefLadderUpper.lean)：$n^{87}e^{170}\le C(2^n)^{170}$。常数很大，不能据此声称小维数也改善。

## 严格优于任意固定的平方根常数（[附录 AMB](paper/reefbound.tex)）

[整数幂比较](Ternary/ReefBoundPower.lean)给出：任意正整数 $L$，充分大维数都可实现[满足 $Lne^2<4^n$ 的双覆盖](Ternary/ReefBoundTail.lean)。

## 打破平方根倒数的相对误差指数（[附录 AMA](paper/reefproof.tex)）

由[单根判据](Ternary/ReefProofCriterion.lean)得到[无条件上界](Ternary/ReefProofBetter.lean)：存在固定常数 $C$，每个维数都能实现 $2^n+e$ 个盒子，且 $n^{51}e^{100}\le C(2^n)^{100}$。

## 消去层数，得到任意有理指数的条件式（[附录 ALZ](paper/reefcompact.tex)）

当 $W^p\le A^q$ 时，[选取适当层数](Ternary/ReefCompactSelect.lean)，仅用整数乘方就能[消去层数](Ternary/ReefCompactEliminate.lean)，覆盖全部维数。

## 不需要维数整除条件（[附录 ALY](paper/reefmatrix.tex)）

先从给定维数减掉[本次真实消耗的维数](Ternary/ReefMatrixLadder.lean)，归纳后再加回来。用[连续的几何区间](Ternary/ReefMatrixLocate.lean)处理全部维数。

## 维数增长的完整预算（[附录 ALX](paper/reeftest.tex)）

令 $W=2kF$，把[整批新增维数](Ternary/ReefTestBudget.lean)控制在新预算的一半以内。剩下的维数[足够从上一层起步](Ternary/ReefTestScale.lean)。

## 同一个混合覆盖反复使用即可升一级（[附录 ALW](paper/reefnotice.tex)）

[叠加 $4AL$ 份](Ternary/ReefNoticeRepeat.lean)使目标分母从 $A^h$ 提升至 $A^{h+1}$。任意维数都有[零层初值](Ternary/ReefNoticeImprove.lean)。

## 逐次拼接直至达标（[附录 ALV](paper/reefwindow.tex)）

在[两个条件之一](Ternary/ReefWindowAccount.lean)下维持归纳。每一步都给出[实际双覆盖](Ternary/ReefWindowMove.lean)，不是只更新数值上界。

## 目标以下保持，目标以上至少下降一个单位（[附录 ALU](paper/reefsignal.tex)）

[普通盒附加费用](Ternary/ReefSignalStable.lean)和掩码减少量共同决定下一步。[高于目标时的统一下降](Ternary/ReefSignalDrop.lean)避免逐次估计几何级数。

## 每个高度都有实际混合覆盖（[附录 ALT](paper/reefpieces.tex)）

把[颜色数上界分解](Ternary/ReefPiecesPrice.lean)为 $A^h N(2F)^h$。得到[同一个混合覆盖](Ternary/ReefPiecesCovers.lean)，同时满足 $A^h b\le 2r$ 和 $2^d\le 2N(2F)^h r$。

## 只选一个颜色类，同时满足两个费用条件（[附录 ALS](paper/reefnumber.tex)）

把空颜色也纳入平均。[同一个颜色类](Ternary/ReefNumberNet.lean)同时保证 $Gb\le2r$ 和 $2^d\le2Lr$，[无须分别优化](Ternary/ReefNumberYield.lean)。

## 把整个颜色类实现为混合覆盖（[附录 ALR](paper/reefquota.tex)）

给每个选中根增加一次普通出现。[同色预留区不交](Ternary/ReefQuotaSafe.lean)，未用格作掩码，得到[普通盒数 $b+r$、掩码数 $2^d-r$](Ternary/ReefQuotaClass.lean)。

## 把行族转成实际装填数据（[附录 ALQ](paper/reeflabels.tex)）

每行至少一个活盒。把[输出数减一](Ternary/ReefLabelsPlan.lean)作为延续增益，加入额外根后正好得到[所需计数](Ternary/ReefLabelsValid.lean)。

## 不交着色、平均输出和维数在同一个构造上成立（[附录 ALP](paper/reefpair.tex)）

[同色不同根的预留区互不相交](Ternary/ReefPairColor.lean)。颜色数、维数和平均活盒数同时受控，[不是三个分别存在的构造](Ternary/ReefPairTree.lean)。

## 三个余数合成一个颜色（[附录 ALO](paper/reeflocal.tex)）

用[两次混合进制编码](Ternary/ReefLocalShade.lean)把颜色数控制在 $N(kF)^h$ 以内。相同颜色且到达同一个键就[必为同一来源](Ternary/ReefLocalLimit.lean)。

## 所有层都能压缩为有限读数（[附录 ALN](paper/reefmove.tex)）

对树高归纳得到[任意高度的证书](Ternary/ReefMoveCert.lean)。增量严格小于模数，所以共同目的地下[只需读余数](Ternary/ReefMoveResidue.lean)。

## 对所有位置重复联合解码（[附录 ALM](paper/reefexpand.tex)）

[三种到达情况](Ternary/ReefExpandRead.lean)覆盖全部可能。将增量、解码与对齐同时纳入归纳，[按位置顺序推进](Ternary/ReefExpandPass.lean)。

## 两个子键都移动时分两步恢复（[附录 ALL](paper/reefpack.tex)）

先由同一数字和区域对齐[确定父键](Ternary/ReefPackParent.lean)，再由子高度同步性消去分支项，[确定子键](Ternary/ReefPackChild.lean)。

## 只有一个子键移动时无法相撞（[附录 ALK](paper/reefpulse.tex)）

都不移动时[消去子坐标](Ternary/ReefPulseStill.lean)即可。若一方移动，第一增量会锁定相同的子高度增量，导致[两个编号区间不相交](Ternary/ReefPulseMixed.lean)。

## 消去公共加数（[附录 ALJ](paper/reefslots.tex)）

终端编号只按模数相等，但仍[可以消去固定分量](Ternary/ReefSlotsCancel.lean)。两次到达的起点读数相同时，[对应的两个增量相等](Ternary/ReefSlotsCommon.lean)。

## 新增区间不占用旧区间（[附录 ALI](paper/braidflow.tex)）

子移动非平凡时，编号增量落在[左闭右开区间](Ternary/BraidFlowBand.lean)。不移动子键时旧记录仍满足[放宽的上界](Ternary/BraidFlowMove.lean)。

## 新增第 $j$ 个子块（[附录 ALH](paper/braidsupply.tex)）

给出[四个量的更新公式](Ternary/BraidSupplyJoin.lean)。只有经过首个待续位置时，才会产生[新的编号区间](Ternary/BraidSupplyIncrements.lean)。

## 初始化及尚未使用的支撑区（[附录 ALG](paper/braidplan.tex)）

[初始辅助编号](Ternary/BraidPlanInitial.lean)只占固定大小的字母表。经过任意多次接入，尚未使用的支撑区只允许[形如 $(t,t,0)$ 的变化](Ternary/BraidPlanPending.lean)。

## 最后一个位置处理完时封闭归纳（[附录 ALF](paper/braidloop.tex)）

本层数字同时小于两个基数，故[指数上界升一层](Ternary/BraidLoopCeiling.lean)。一旦恢复来源，即可[得到下一层证书](Ternary/BraidLoopReady.lean)。

## 处理到一半时仍同步（[附录 ALE](paper/braidcount.tex)）

[相同第一增量](Ternary/BraidCountSync.lean)决定相同高度增量。若第一增量不足一个基数，则分支增量为零；非平凡子移动则给出[严格区间](Ternary/BraidCountShort.lean)。

## 用一个子移动记录整层变化（[附录 ALD](paper/braidsplit.tex)）

第一增量[取余确定本层数字](Ternary/BraidSplitRadix.lean)。[记录](Ternary/BraidSplitTrace.lean)只保留一个子移动和已处理位置数，允许子移动为空。

## 树高与增量界（[附录 ALC](paper/braidcover.tex)）

[两个指数界](Ternary/BraidCoverBounds.lean)分别控制第一增量和辅助高度。再加同步性和共同目的键下的唯一性，就得到[逐层证书](Ternary/BraidCoverCertificate.lean)。

## 四个量只需传三个余数（[附录 ALB](paper/braiddeep.tex)）

记录[第一信号、辅助高度、分支编号和终端编号](Ternary/BraidDeepMeter.lean)。若第一增量决定高度增量，则同目的键下[高度能由第一信号恢复](Ternary/BraidDeepRead.lean)。

## 实际平均活盒数按层指数增长（[附录 ALA](paper/braidhold.tex)）

给出任意层数的[真实盒子交换族](Ternary/BraidHoldTree.lean)，平均输出至少为 $A^h$，所需[维数不超过 $d_0(k^h-1)$](Ternary/BraidHoldDimension.lean)。平均输出还不能直接算成可同时实现的覆盖增益。

## 任意多个独立子板依次接入（[附录 AKZ](paper/braidply.tex)）

从[完整行族](Ternary/BraidPlyFamily.lean)开始，每接入一个子板，维数相加，等待数减一至零，[平均计值下界保持](Ternary/BraidPlyExpand.lean)。

## 从平均位置数到实际平均活盒数（[附录 AKY](paper/braidlocal.tex)）

初始平均计值[至少为 $GA$](Ternary/BraidLocalStart.lean)。处理完所有位置后，[计值就是实际输出数](Ternary/BraidLocalFinish.lean)。

## 给待续位置预记平均增益（[附录 AKX](paper/braidkeys.tex)）

把[每个位置计作子行平均增益下界](Ternary/BraidKeysValue.lean)。逐行展开独立的子板后，[平均计值不减](Ternary/BraidKeysAverage.lean)，无须每行都达到均值。

## 在独立的新坐标上取平均（[附录 AKW](paper/braidbranch.tex)）

先证明[有限和的单调性](Ternary/BraidBranchSum.lean)，再把逐行估计相加，得到[乘积板上的总量估计](Ternary/BraidBranchGrid.lean)。

## 联合解码在逐次替换后保留（[附录 AKV](paper/braidsites.tex)）

剩余区域固定子键，所以[小增量保持不变](Ternary/BraidSitesSignals.lean)。两个相同编号的区域有公共目的地时子键相同，故[仍可解码](Ternary/BraidSitesAlign.lean)。

## 替换得到的每个新行都有效（[附录 AKU](paper/braidtree.tex)）

有位置时[子行的全部输出变为终止盒](Ternary/BraidTreeStop.lean)。无位置时旧终止盒数已为正。结合逐点填充与无重复性，得到[完整有效性](Ternary/BraidTreeValid.lean)。

## 剩余待续位置的编号（[附录 AKT](paper/braidfield.tex)）

[删除首项](Ternary/BraidFieldTail.lean)后，新编号加一就是[原位置](Ternary/BraidFieldLocate.lean)。支撑区的子键固定，因而仍含在新预留区内。

## 按子坐标是否移动精确分类（[附录 AKS](paper/braidroll.tex)）

两部分[内部无重复且互不相交](Ternary/BraidRollDisjoint.lean)。每次移动要么固定子坐标，要么[经过第一个支撑区](Ternary/BraidRollClassify.lean)并实际移动子坐标。

## 核对实际乘积顺序（[附录 AKR](paper/braidbox.tex)）

[剩余位置和两组终止盒](Ternary/BraidBoxLists.lean)按次序连接。两种情况下都满足[交换等式](Ternary/BraidBoxPay.lean)。

## 新根预留区的两种形式（[附录 AKQ](paper/braidline.tex)）

没有待续盒时[固定子格](Ternary/BraidLineQuiet.lean)。有待续盒时，只需添加[首个支撑区与子额外输入的积](Ternary/BraidLineBranch.lean)。

## 把另一次交换施加在一个待续盒上（[附录 AKP](paper/braidroom.tex)）

证明[逐点等式和费用等式](Ternary/BraidRoomIdentity.lean)，列出[新输入、输出、掩码](Ternary/BraidRoomOpen.lean)的实际盒子。不必使用整个父板。

## 整数幂分离与多根条件同时成立（[附录 AKO](paper/grovemacro.tex)）

[编号信号](Ternary/GroveMacroCode.lean)的范围固定。证明[存在同一块板](Ternary/GroveMacroParameters.lean)，满足半数覆盖、同编号联合解码、平均位置数至少 $A$，且 $(8kF)^{51}\le A^{100}$。不同编号区域间的冲突仍需处理。

## 从一个固定根推广到很多可用根（[附录 AKN](paper/grovebulk.tex)）

把逐列匹配、实际盒子、信号和平均位置数[合并验证](Ternary/GroveBulkPortal.lean)。只需[一个给定根上的构造](Ternary/GroveBulkBuild.lean)。

## 平均待续位置数有保证（[附录 AKM](paper/groveready.tex)）

[只计算根列](Ternary/GroveReadyCount.lean)就足以证明：匹配密度达到一半，且 $k=2A$ 时，[平均位置数至少为 $A$](Ternary/GroveReadyMean.lean)。

## 不同根的同编号支撑区可以联合解码（[附录 AKL](paper/grovestage.tex)）

每次移动都产生[小于字母表大小的增量](Ternary/GroveStageShort.lean)。在[相同编号的支撑区](Ternary/GroveStageAligned.lean)内，公共目的键加上相同的起始信号就能确定根。

## 按根列分配每个位置的状态（[附录 AKK](paper/groveclass.tex)）

根列成员取[对应切片](Ternary/GroveClassCases.lean)，其余不用。证明[位置数恰好为指定值](Ternary/GroveClassChoose.lean)。

## 把活跃和空闲两种根统一起来（[附录 AKJ](paper/grovepath.tex)）

[空闲根](Ternary/GrovePathEntry.lean)返回自身；[活跃根](Ternary/GrovePathRealize.lean)保留 $k$ 个待续位置和全部终止盒。

## 整条线是允许使用的区域（[附录 AKI](paper/grovejoin.tex)）

把根格[移到第一位](Ternary/GroveJoinTail.lean)，剩下的格子作输入。各支撑区都落在[这条线](Ternary/GroveJoinLine.lean)上。

## 把实际的重铺证书搬到大板上（[附录 AKH](paper/grovesum.tex)）

切片保留[区域的无重复性](Ternary/GroveSumSeat.lean)，也把重铺等式和[交换等式](Ternary/GroveSumTrade.lean)整体搬过去。

## 至少一半的键可同时作根（[附录 AKG](paper/groverule.tex)）

对任意有限板和信号构造[密度至少一半的匹配](Ternary/GroveRuleHalf.lean)。给定公共区域、目的键和根信号，可[确定唯一来源](Ternary/GroveRuleDecode.lean)。

## 每一步有统一的密度增量（[附录 AKF](paper/groveextend.tex)）

若字母表大小为 $b$，密度低于一半时，能在更大的板上[至少提高](Ternary/GroveExtendDensity.lean) $1/(b2^b)$。[所需步数有限](Ternary/GroveExtendNext.lean)。

## 把预留的空位变成新线（[附录 AKE](paper/grovepoint.tex)）

把[各层的标签](Ternary/GrovePointVertical.lean)当成第一个坐标。每个空余尾键补[一条横线](Ternary/GrovePointHorizontal.lean)，在每一列都不冲突。

## 逐层保存的两条密度估计（[附录 AKD](paper/groveinsert.tex)）

一条[控制剩余空位](Ternary/GroveInsertBounds.lean)，另一条控制总行数。对不同标签[逐一扩展](Ternary/GroveInsertInduct.lean)，无需假设原匹配的各列独立。

## 各层的空位取积（[附录 AKC](paper/groveforest.tex)）

在对角列，旧层避开第一因子的预留键，新层避开第二因子的预留键。[预留集相乘](Ternary/GroveForestVacant.lean)就能[继续扩展](Ternary/GroveForestMerge.lean)。

## 用独立的新块增加一层（[附录 AKB](paper/groveecho.tex)）

[新层](Ternary/GroveEchoLayer.lean)固定旧尾键，在新增坐标上使用匹配。新旧标签互异，所以[合并后仍逐列单射](Ternary/GroveEchoColumn.lean)。

## 把已有层搬到新板上（[附录 AKA](paper/grovelive.tex)）

给[每个旧行](Ternary/GroveLivePrior.lean)配上全部新增键，改变括号次序[不产生重复](Ternary/GroveLiveSeparate.lean)。

## 把各列的空位放在同一张表上（[附录 AJZ](paper/groveread.tex)）

[带标签的切片表](Ternary/GroveReadTagged.lean)只在标签对应的列禁用预留键。[初态](Ternary/GroveReadEmpty.lean)使用零维的唯一格。

## 指定信号增量的逐列匹配（[附录 AJY](paper/grovelabels.tex)）

每个切片都保持[同一套差值](Ternary/GroveLabelsShift.lean)。要求每个固定字母的像分别[无重复](Ternary/GroveLabelsMatch.lean)，不要求不同字母的像不交。

## 保留未命中的格子（[附录 AJX](paper/grovespine.tex)）

一列像无重复就能[恢复来源](Ternary/GroveSpineImage.lean)。在完整分割上，把命中的格子移到前面即可得到[无重复补集](Ternary/GroveSpineRest.lean)。

## 固定左右两侧的格子（[附录 AJW](paper/groveroot.tex)）

分别验证[左边固定](Ternary/GroveRootLeft.lean)和[右边固定](Ternary/GroveRootRight.lean)时的盒子乘积与键映射。

## 保持真实盒子的切片（[附录 AJV](paper/groveseed.tex)）

[物理切片](Ternary/GroveSeedSlice.lean)同时映射格子和盒子，逐点的重数等式可[复合](Ternary/GroveSeedCompose.lean)。

## 一个严格的整数幂分离（[附录 AJU](paper/forksolution.tex)）

取 $h=512$，得到[明确参数](Ternary/ForkSolutionParameters.lean) $k=2A$ 和 $F$，满足 $(8kF)^{51}\le A^{100}$。[构造](Ternary/ForkSolutionBlock.lean)在一个指定根上成立，尚须处理多根同时使用的问题。

## 保留全部活盒，只截短信号（[附录 AJT](paper/forkproof.tex)）

把[信号截断](Ternary/ForkProofClip.lean)到 $4R$，保留唯一零点和选中区域上的全部数值。[未入选的活盒](Ternary/ForkProofRoom.lean)仍参加闭合式。

## 按出现次数选出足量轻盒（[附录 AJS](paper/forkunit.tex)）

由[重盒数上界](Ternary/ForkUnitLight.lean)选出指定长度的[轻盒前缀](Ternary/ForkUnitQuota.lean)，其余盒子保留，重数不变。

## 五叉替换的总权重严格低于活盒数的平方（[附录 AJR](paper/forkparts.tex)）

利用[同一个标号](Ternary/ForkPartsResidues.lean)，在所有层同时得到 $5^h$ 个活盒、总权重 $23^h$ 和[逐区域单射的信号](Ternary/ForkPartsIteration.lean)。这不是原猜想的下界。

## 五个支撑区的实际重铺证书（[附录 AJQ](paper/forkkernel.tex)）

给出[逐点重铺等式](Ternary/ForkKernelSplit.lean)的所有余盒，得到[五个区域](Ternary/ForkKernelZones.lean)的大小依次为 $3,6,4,5,5$。

## 三维八格板与五个子盒（[附录 AJP](paper/forkblend.tex)）

固定[八格分割](Ternary/ForkBlendEight.lean)，第零格作根。五个活盒与三个单点掩码形成[闭合式](Ternary/ForkBlendFive.lean)，全部 27 个点逐一验证。

## 从一层推广到任意层（[附录 AJO](paper/forkadd.tex)）

对[等待表长度归纳](Ternary/ForkAddClose.lean)，再对层数归纳。得到活盒数和总权重分别为[初始值的幂](Ternary/ForkAddMultiply.lean)，不需要不同区域互斥。

## 板的维数随替换变化（[附录 AJN](paper/forkstocks.tex)）

把根、信号、等待表、完成表和闭合式[一起记录](Ternary/ForkStocksStage.lean)，证明每一步在新板上[维持全部不变量](Ternary/ForkStocksStep.lean)。

## 替换时守恒的两个量（[附录 AJM](paper/forkbudget.tex)）

[盒子表的顺序](Ternary/ForkBudgetGraft.lean)与实际填充一致。每替换一项，待处理数减一，[预期最终长度与总权重](Ternary/ForkBudgetInvariant.lean)都不变。

## 一次嫁接所需的实际掩码（[附录 AJL](paper/forkmoves.tex)）

把父活盒和子根格分别补成分割。[三组新掩码](Ternary/ForkMovesReplace.lean)使[每个点的总重数](Ternary/ForkMovesArithmetic.lean)仍为二，且总费用准确。

## 每次只扩展一个活盒（[附录 AJK](paper/forkroutes.tex)）

剩余队列和已经完成的部分[配上根格](Ternary/ForkRoutesFlat.lean)。[新的一行](Ternary/ForkRoutesExpand.lean)只需追加到完成表末尾。

## 在给定区域内恢复两个键（[附录 AJJ](paper/forkregion.tex)）

[先取余、再相消](Ternary/ForkRegionDecode.lean)，即可恢复父子两个键。其余活盒只配上根格，原有性质[全部保留](Ternary/ForkRegionFixed.lean)。

## 共用的整数信号（[附录 AJI](paper/forkletters.tex)）

各活盒使用同一个[信号函数](Ternary/ForkLettersPitch.lean)，只要求它在各自支撑区内单射。对子板信号乘父区域大小后相加，[数值上界](Ternary/ForkLettersAppend.lean)在替换下保持。

## 支撑区总权重（[附录 AJH](paper/forktrail.tex)）

把各区域大小相加为[总权重](Ternary/ForkTrailWeights.lean)。活盒数和总权重在有序积下[分别相乘](Ternary/ForkTrailTensor.lean)。

## 补上未使用的部分（[附录 AJG](paper/forkoffer.tex)）

单个活盒能[补成一整块板](Ternary/ForkOfferFull.lean)。给定根和其他格子，便可把[闭合式](Ternary/ForkOfferClosed.lean)改写成等价交换。

## 保留实际输出的等价交换（[附录 AJF](paper/forkchart.tex)）

把[增益条件](Ternary/ForkChartTrade.lean)写成带有活盒表和掩码表的等式；整套等式能[乘上一个固定盒](Ternary/ForkChartExtend.lean)。

## 活盒及其支撑区（[附录 AJE](paper/forkseat.tex)）

每个活盒记录自己能等数重铺取出的[格子区域](Ternary/ForkSeatZone.lean)。[成对取积](Ternary/ForkSeatPair.lean)保持这个性质，不要求同一板上不同活盒的区域互斥。

## 等数重铺后取出一个指定盒（[附录 AJD](paper/forkcut.tex)）

不要求指定盒[原先就在表中](Ternary/ForkCutExtract.lean)。两次等数重铺可以[在直积中同时实现](Ternary/ForkCutProduct.lean)。

## 恰好有指数个格子的分割（[附录 AJC](paper/forkboard.tex)）

把有 $2^t$ 个盒子的分割称为板。由[积上重数相乘](Ternary/ForkBoardTally.lean)，两块板的积[仍是板](Ternary/ForkBoardTiles.lean)，不要求板内各轴独立。

## 五叉替换的有序积（[附录 AJB](paper/forkcells.tex)）

用[有序积](Ternary/ForkCellsProduct.lean)保存盒子的出现次数；两个无重复表的积[仍无重复](Ternary/ForkCellsSeparate.lean)。

## 少一个盒子也必须有一次八单位或两次六单位的超支结构（[附录 AJA](paper/maskpress.tex)）

若盒数不足，则每个参考串上，要么有盒子负担至少八，要么有[两次不同的出现](Ternary/MaskPressLoad.lean)负担各至少六。因此[允许恰好一个盒子付六](Ternary/MaskPressNecessary.lean)，其余不超过四，仍足以证明原下界。

## 实际盒对费用一定是偶数（[附录 AIZ](paper/maskpath.tex)）

对给定参考串，用[侧集合直接计算](Ternary/MaskPathWeight.lean)每个激活盒的负担。共同匹配集包含激活轴，所以非零项[必为偶数](Ternary/MaskPathEven.lean)。

## 只看各坐标即可判定两个盒子是否相遇（[附录 AIY](paper/maskcharge.tex)）

在一轴是互补双元素侧和单元素侧，其他轴均有共同的非参考字母，且跨边盒足够宽。[这些侧条件必要](Ternary/MaskChargeTouch.lean)，也[足以构造真实的共同支撑边](Ternary/MaskChargeMeet.lean)。

## 按实际伙伴求和，而不枚举顶点（[附录 AIX](paper/maskquiet.tex)）

[每个相遇盒对](Ternary/MaskQuietMass.lean)的贡献是二的幂，指数为共同匹配轴数，包含发生激活的那一轴。对所有出现次数[精确求和](Ternary/MaskQuietFormula.lean)即为该盒的负担。

## 共同支撑恰好是一个完整的面（[附录 AIW](paper/masklayout.tex)）

既能跨边又能激活的顶点集合非空时，任意改变[两个匹配集交集内的位](Ternary/MaskLayoutCommon.lean)都保留条件，且不能改动其他位，因此[没有缺失的顶点](Ternary/MaskLayoutFace.lean)。

## 跨边与激活分别在各自面内保持（[附录 AIV](paper/maskbridge.tex)）

对[跨边的宽盒](Ternary/MaskBridgeCarry.lean)，翻转任意匹配位仍会跨边。对[在第三点激活的盒子](Ternary/MaskBridgeSwitch.lean)，同样的操作在它自己的匹配集内保持激活。

## 亏损必有第三个匹配或两宽盒共用边（[附录 AIU](paper/maskbalance.tex)）

若 $m<2^d$，每个参考串上必有单匹配单元素侧盒子超支。[复用上限](Ternary/MaskBalanceCap.lean)迫使它至少还有一个匹配双元素侧；若恰好一个，就有[一条激活边同时被两个宽低盒跨越](Ternary/MaskBalanceObstruction.lean)。

## 支付同一盒子的边具有固定外部（[附录 AIT](paper/maskecho.tex)）

先把全部费用缩到[唯一的一条轴](Ternary/MaskEchoFocus.lean)，再固定匹配集以外每个坐标的替代字母，得到[同一二进制面](Ternary/MaskEchoExterior.lean)。

## 每次出现有四单位预算（[附录 AIS](paper/maskvalue.tex)）

将[每盒未用预算与超支](Ternary/MaskValueUnit.lean)分别求和，记空匹配集预留和未用预算之和为 $G$、超支为 $R$。[任意参考串](Ternary/MaskValueAccount.lean)均有 $4\cdot2^d+G\le4m+R$，因此只需有一串使 $R\le G$。

## 支付费用的盒子恰有一个匹配单元素侧（[附录 AIR](paper/maskcriterion.tex)）

被收费的盒子在[一条轴上只能取参考字母](Ternary/MaskCriterionSingle.lean)，其余轴同时避开参考字母。故[匹配单元素侧必须唯一](Ternary/MaskCriterionPositive.lean)，而且它确定了支付方向。

## 无条件的实际边费用不等式（[附录 AIQ](paper/maskedge.tex)）

记低盒数为 $n$，空匹配集盒数为 $n_0$。把[逐盒上界](Ternary/MaskEdgeCredit.lean)求和，得到[任意参考串的全局估计](Ternary/MaskEdgeGlobal.lean) $4\cdot2^d+2n_0\le4n+\sum_c\Delta_c$。

## 固定外部位后的面大小（[附录 AIP](paper/masklift.tex)）

用[逐坐标乘积](Ternary/MaskLiftCell.lean)数出固定外部后的全部二进制点，再得[有界函数的求和上界](Ternary/MaskLiftThin.lean)。没有匹配坐标时最多命中一个点。

## 任意宽度的低盒至多两个顶点免于全部费用（[附录 AIO](paper/maskfree.tex)）

伙伴经过共同顶点后，至多再经过原盒的一个二进制顶点。利用[共同顶点恰好双覆盖](Ternary/MaskFreeWitness.lean)，每个宽低盒的[免收费顶点至多两个](Ternary/MaskFreeWide.lean)，与匹配轴数无关。

## 所有未收费顶点共用一个顶点（[附录 AIN](paper/maskrule.tex)）

把宽盒匹配轴全部改成参考字母，得到[唯一的顶点](Ternary/MaskRuleTip.lean)。若该盒在一个二进制点没有被收费，伙伴要在所有匹配轴上延伸，所以[同时命中这个顶点](Ternary/MaskRuleForce.lean)。

## 同一顶点各方向使用同一伙伴（[附录 AIM](paper/maskgrid.tex)）

[删除选定的一次出现](Ternary/MaskGridDetach.lean)以后，恰好剩下一个命中。这[同一个伙伴](Ternary/MaskGridCompanion.lean)必须同时解释所有延伸，哪怕它与原盒作为集合相同。

## 全部方向的费用交换（[附录 AIL](paper/maskprobe.tex)）

每个方向[成对比较](Ternary/MaskProbePaired.lean)，再对全部二进制顶点求和。每笔端点费用恰好被计两次，得到[全局交换恒等式](Ternary/MaskProbeExchange.lean)。

## 宽跨边与延伸次数（[附录 AIK](paper/maskquery.tex)）

[跨边的宽盒数](Ternary/MaskQueryCross.lean)只要不为零，两个端点各自延伸到第三点的次数就只能为零或一，进而得到[两端费用恒等式](Ternary/MaskQueryCharge.lean)。

## 实际三点直线上的剖面（[附录 AIJ](paper/maskflow.tex)）

在已经命中一个端点时，标签匹配等价于[同时命中另一端](Ternary/MaskFlowMatching.lean)。只在[第三点出现](Ternary/MaskFlowApex.lean)的盒子在该轴必用参考字母单元素侧。

## 一条边的两个端点与第三点（[附录 AII](paper/maskshare.tex)）

[逐侧判断命中](Ternary/MaskShareContact.lean)后，把一个二进制位[翻转](Ternary/MaskShareFlip.lean)，两个端点交换，换成参考字母所得的第三点则不动。

## 从暴露类别改为逐条实际边计费（[附录 AIH](paper/maskweight.tex)）

固定参考串。逐列避开参考字母得到一个二进制立方体。按[实际出现次数](Ternary/MaskWeightGather.lean)计数，每个顶点恰好有两个命中，故[所有盒子在其中的迹大小之和](Ternary/MaskWeightIntegrate.lean)为 $2\cdot 2^d$。

## 单现标签情形取消标签串数量限制（[附录 AIG](paper/masksplit.tex)）

只看满列，只要参考串使不同盒子的匹配位置集合[相同或不交](Ternary/MaskSplitBlocks.lean)，就有指数盈余。特别地，[每列有一种标签只属于一个不同的投影串](Ternary/MaskSplitSparse.lean)就足够；不限制投影串总数和盒子的重复次数。

## 三坐标判据下的指数盈余（[附录 AIF](paper/maskstrict.tex)）

将[全满列严格性与切片保持性](Ternary/MaskStrictStable.lean)结合，得到[非满列数为 r 时至少多出 2^r 个盒子](Ternary/MaskStrictBonus.lean)。

## 参考串随切片一同缩短（[附录 AIE](paper/maskchoice.tex)）

切片后的满列来自原满列，并且[不同列不会合并](Ternary/MaskChoiceInjection.lean)，所以[三坐标判据保持](Ternary/MaskChoiceHereditary.lean)。

## 满列上的三坐标判据（[附录 AID](paper/masklink.tex)）

若 b 在两个满列都省去参考字母，而 c 在其中一列恰取该字母，则要求任一盒子在第三列省去参考字母时另一盒子的标签也匹配。由[实际取值限制](Ternary/MaskLinkAvoid.lean)可证[该条件排除冲突](Ternary/MaskLinkLinked.lean)。

## 同一外部取值下的有序冲突（[附录 AIC](paper/masklist.tex)）

[冲突见证](Ternary/MaskListClash.lean)必须来自两个实际盒子，而且外部取值要兼容。任一个参考串无冲突，就有[严格下界](Ternary/MaskListStrict.lean)。

## 对每个参考串成立的全局不等式（[附录 AIB](paper/maskword.tex)）

令 H 为高盒子数、D 为可见且无保护的宽掩码起点费用总和。对每个参考串都有[2·2^d + H ≤ 2m + D](Ternary/MaskWordAccount.lean)。若只差一个盒子，则[每个参考串都必须满足 D ≥ H + 2](Ternary/MaskWordDebt.lean)。

## 全体盒子和高盒子的两张账（[附录 AIA](paper/maskshift.tex)）

高盒子每次命中都[贡献预留](Ternary/MaskShiftReserve.lean)，故[两次求和](Ternary/MaskShiftSum.lean)分别得到盒子总数和高盒子数乘以布尔体积。

## 三重求和中的一次计数（[附录 AHZ](paper/maskproof.tex)）

对[掩码、外参和内参求和](Ternary/MaskProofTotal.lean)，单个盒子只有一个所属掩码，所以[单项总额](Ternary/MaskProofPiece.lean)不会多出一个体积因子。

## 哪些盒子贡献预留量（[附录 AHY](paper/maskcorner.tex)）

[高盒子](Ternary/MaskCornerHigh.lean)的所有匹配位都是单元素侧，命中时一律计入预留。覆盖参考点的[至少两个盒子](Ternary/MaskCornerReserve.lean)必为高盒子。

## 对角换元给出每个盒子的总价（[附录 AHX](paper/maskbill.tex)）

对内外变量异或换元，完整读数成为[外部变量的平移](Ternary/MaskBillRead.lean)。每个内参下恰有一次命中，故[总数为布尔体积](Ternary/MaskBillFull.lean)。

## 所有起点价格的总和（[附录 AHW](paper/masktally.tex)）

每个实际盒子[恰好分到一个掩码](Ternary/MaskTallySingle.lean)，所以每个外部选择的[起点价格之和都是二](Ternary/MaskTallyPoint.lean)。

## 仅在有实际见证的帧收取额外费用（[附录 AHV](paper/maskblock.tex)）

对宽且未受保护的帧计入[起点价格](Ternary/MaskBlockLoss.lean)；有正费用就必有[命中同一采样点的实际盒子](Ternary/MaskBlockWitness.lean)。

## 至多一个匹配位无须保护（[附录 AHU](paper/maskpower.tex)）

将[互补读数配对](Ternary/MaskPowerThin.lean)后，即使存在新单元素侧，[薄掩码的费用也能直接支付](Ternary/MaskPowerPair.lean)。

## 整个上端面都可预留（[附录 AHT](paper/maskforce.tex)）

先确定[价格实际依赖的位置](Ternary/MaskForceRead.lean)。每个下降位必在掩码内，因此[预留整个全命中面](Ternary/MaskForceWatch.lean)仍满足要求。

## 同一实际覆盖的两单位预算（[附录 AHS](paper/maskline.tex)）

对每个内部选择都使用精确二重覆盖，得到[本组价格与外部竞争总量的恒等式](Ternary/MaskLineBudget.lean)，由此验证[有保护条件时的价格规则](Ternary/MaskLineGuard.lean)。

## 按匹配掩码分组（[附录 AHR](paper/masksource.tex)）

掩码是标签与参考串相同的位置集合。只有在共同外部取值下可出现的其他组盒子才需要[检查单元素侧](Ternary/MaskSourceGuard.lean)，本组的[命中则与内部替代字母无关](Ternary/MaskSourceOwner.lean)。

## 每个外部盒子的倍率（[附录 AHQ](paper/maskslope.tex)）

在标记位开启参考字母，否则试另两种字母。[逐侧检查](Ternary/MaskSlopeFrame.lean)表明，只有恰为参考字母的单元素侧能从零变正；其余情形给出[固定倍率](Ternary/MaskSlopeScore.lean)。

## 独立选择替代字母（[附录 AHP](paper/maskspot.tex)）

逐坐标验证[改变一个因子的效果](Ternary/MaskSpotProduct.lean)，并把[所有实点命中的布尔求和](Ternary/MaskSpotIntegrate.lean)写成乘积。

## 把竞争者的饱和传回本组（[附录 AHO](paper/maskchart.tex)）

用[精确二单位预算](Ternary/MaskChartBudget.lean)将价格下降转化为竞争者恰好翻倍，进而得到[本组的两条局部规则](Ternary/MaskChartGate.lean)。

## 饱和等式可向上保持（[附录 AHN](paper/maskaim.tex)）

各单项上的零值不可恢复，且各方向的[倍率固定为零、一或二](Ternary/MaskAimMild.lean)。亏量非负，所以[求和后仍保持翻倍等式](Ternary/MaskAimSteady.lean)。

## 带预留量的布尔价格不等式（[附录 AHM](paper/maskcost.tex)）

用首位的两个面[归纳证明价格不等式](Ternary/MaskCostCoupon.lean)；当起点无费用或始终不低于起点时可[直接求和](Ternary/MaskCostDirect.lean)。

## 首步下降时由半个立方体付款（[附录 AHL](paper/maskface.tex)）

[预留量](Ternary/MaskFaceWatch.lean)只在允许的面取值。若首步下降，则[整个零面价格至少为一](Ternary/MaskFaceCrossing.lean)，且该面没有预留量。

## 不依赖标签串数的布尔局部规则（[附录 AHK](paper/maskgate.tex)）

允许总数为 0、1、2，要求[从二不能下降，从一降到零时同侧上方保持正值](Ternary/MaskGateRule.lean)。这两条规则都[传给固定首位的面](Ternary/MaskGateCut.lean)。

## 满列上的六个标签串保证指数盈余（[附录 AHJ](paper/pricesplit.tex)）

若去掉 r 个非满列后至多有六种标签串，则[盒数至少为 2^d + 2^r](Ternary/PriceSplitSurplus.lean)。低于门槛时[任意指定六串都漏掉某个实际盒子](Ternary/PriceSplitEscape.lean)。不限满列类型；一般猜想尚未解决。

## 从槽位表回到实际盒族（[附录 AHI](paper/pricemass.tex)）

按标签串和单双元素侧向量记录每个盒子，得到[全满列情形严格下界](Ternary/PriceMassStrict.lean)。切片只会减少可用标签，故[六串条件保持](Ternary/PriceMassStable.lean)。

## 六槽位任意列型的费用矛盾（[附录 AHH](paper/priceeven.tex)）

[平均盈利槽数不超过 3/2](Ternary/PriceEvenPay.lean)，再把端点六单位预算和四价式合并，得到[小费用假设下的矛盾](Ternary/PriceEvenCost.lean)。不能把反证中的 9/8 当成无条件因子。

## 损失与接收能力联合定价（[附录 AHG](paper/priceedge.tex)）

[每次正降幅恰为一](Ternary/PriceEdgeComparison.lean)。结合端点预算，逐顶点得到[盈利槽数加两倍孤立指示量不超过三](Ternary/PriceEdgeBound.lean)。

## 孤立端计数（[附录 AHF](paper/priceproof.tex)）

按槽位记录[盈利与孤立指示量](Ternary/PriceProofToken.lean)，先按顶点再按槽位求和。每条盈利边有孤立端，所以[总关联数不超过孤立端数的两倍](Ternary/PriceProofCharge.lean)。

## 每条盈利边至少有一个孤立端（[附录 AHE](paper/priceshift.tex)）

每个盈利槽位的[实际降幅恰为一](Ternary/PriceShiftUnit.lean)。若翻转前后都能找到同伴，哪怕同伴不同，中心字母也不能改变，故[一端只能有原槽位盈利](Ternary/PriceShiftAlone.lean)。

## 两个布尔触发可以共同实现（[附录 AHD](paper/pricebound.tex)）

在平衡列逐列避开两个槽位的标签，便能[同时恢复两个实际下降](Ternary/PriceBoundLift.lean)，使[第三个字母出现至少三次](Ternary/PriceBoundCrowded.lean)。没有把三槽位共同实现当成假设。

## 交叉的中心字母不能变化（[附录 AHC](paper/pricebalance.tex)）

两个备选字母若各有[三个不同槽位](Ternary/PriceBalanceUnique.lean)，加上触发者就需要七个槽位。因此固定触发方向后[中心字母唯一](Ternary/PriceBalanceExclusive.lean)，与另一触发槽位的身份无关。

## 剩余对角点迫使第三个同标签槽位（[附录 AHB](paper/priceoffset.tex)）

用[跨点读数不变](Ternary/PriceOffsetVacant.lean)排除 11 点上任一坐标标签不为 1 的槽位，得到投影分别为 12、10、11 的[三个不同槽位](Ternary/PriceOffsetRich.lean)。

## 双稀有角的两个强制槽位（[附录 AHA](paper/priceaffine.tex)）

起点已由[两个不同槽位用尽](Ternary/PriceAffineCount.lean)，不能再有 11 同时支撑该点与对角。由此[对角只能是 10 和 01](Ternary/PriceAffineCorner.lean)。

## 交叉下降产生四条刚性线（[附录 AGZ](paper/pricemap.tex)）

在[二坐标平面](Ternary/PriceMapPlane.lean)上把初始点记为 00，唯一标签记为 2。[实际读数的稳定性](Ternary/PriceMapActual.lean)迫使两个槽位标签为 21 和 12，并再产生两条刚性线。

## 整条线的支撑与稳定性（[附录 AGY](paper/priceend.tex)）

[下降槽位的实际贡献](Ternary/PriceEndOwner.lean)恰为一，沿线每点的[活跃支撑](Ternary/PriceEndClean.lean)正好来自另外两种标签。

## 下降触发整条线刚性（[附录 AGX](paper/priceterm.tex)）

由[三点的精确二重覆盖](Ternary/PriceTermLine.lean)可知，只要唯一标签所在槽位有下降，就[三组未命中各为一、命中全为零](Ternary/PriceTermRigid.lean)。

## 按当前列标签分组（[附录 AGW](paper/priceorigin.tex)）

分成[三组求和](Ternary/PriceOriginGroups.lean)，从总数恰为一的组中[提取实际槽位](Ternary/PriceOriginMember.lean)。

## 翻转后同一触发位仍然有效（[附录 AGV](paper/priceblock.tex)）

[翻转标记位](Ternary/PriceBlockTranslation.lean)改变相应实点字母，但原槽位的[读数、利润和下降见证](Ternary/PriceBlockTrigger.lean)不变。

## 从端点降幅找单步下降（[附录 AGU](paper/pricesample.tex)）

沿[逐位翻转路径](Ternary/PriceSampleMonotone.lean)，只要低端费用较大，就能找到[单个下降位](Ternary/PriceSampleWitness.lean)。

## 四价恒等式（[附录 AGT](paper/pricetemplate.tex)）

对[单槽位的两个对角读数](Ternary/PriceTemplateOpposite.lean)求和，再将两个端点合并，得到[总费用四倍](Ternary/PriceTemplateBill.lean)。

## 逐槽位的标记仿射性（[附录 AGS](paper/priceform.tex)）

[固定与修改位的关系](Ternary/PriceFormEdits.lean)将单现连边的排除转化为[标记面上的仿射性](Ternary/PriceFormSparse.lean)。

## 按公共布尔输入反射（[附录 AGR](paper/pricelayout.tex)）

利用[平衡列掩码](Ternary/PriceLayoutComplement.lean)对总表翻转求和，[两张端点表的费用之和](Ternary/PriceLayoutBill.lean)恰为总费用两倍。

## 先按实点固定非平衡列（[附录 AGQ](paper/priceshape.tex)）

在每个非平衡列[选一个单现标签](Ternary/PriceShapeSelect.lean)，再证明任意固定下的[端点预算](Ternary/PriceShapePhysical.lean)。

## 仿射总表的端点公式（[附录 AGP](paper/pricefix.tex)）

用[三个互补指示向量](Ternary/PriceFixPartition.lean)证明[零端点的两倍加一端点恒为六](Ternary/PriceFixFormula.lean)，无需逐项仿射。

## 统一读数的偏置分布（[附录 AGO](paper/pricegrid.tex)）

按每个零位的两种选择数[求三元总和](Ternary/PriceGridWorld.lean)，得到任意模板下的[同一偏置公式](Ternary/PriceGridBias.lean)。

## 两类活跃结构同时排除，无需限制其他列（[附录 AGN](paper/priceorder.tex)）

在所有列都用齐三色的六槽位系统中，若 $m≤2^d$，则[单现标签之间不可能有活跃连边](Ternary/PriceOrderNoLink.lean)，且[任意两根平衡轴上的共同输入总差分为零](Ternary/PriceOrderSilent.lean)。两类结论可同时使用；单现标签与平衡轴之间的混合差分还未排除。

## 从平衡方块读出第二种标准投影（[附录 AGM](paper/pricelattice.tex)）

[固定参考单格和对角双格](Ternary/PriceLatticePick.lean)，另三个角由方块占用条件给出，排出[方块型的六个三元标签](Ternary/PriceLatticeLocate.lean)。

## 从连边读出第一种标准投影（[附录 AGL](paper/pricecorners.tex)）

[取出双格之外的另外三个补方格](Ternary/PriceCornersPick.lean)，在第三轴上区分两种剩余颜色，就得到[连边型的六个三元标签](Ternary/PriceCornersLocate.lean)。

## 符号不是任意指定的（[附录 AGK](paper/priceweights.tex)）

[沿用真实表中的三阶差分符号](Ternary/PriceWeightsSigns.lean)。连边型是第一个和最后两个位置与其余位置反号，方块型全部同号。[排好序后的前四个槽位同色](Ternary/PriceWeightsOrder.lean)。

## 四份证书覆盖任意正尺度（[附录 AGJ](paper/balancefinal.tex)）

[每种投影的两个符号方向](Ternary/BalanceFinalOrient.lean)都被精确整数不等式排除。由此[原系统中的相应锁定三元组也不可能存在](Ternary/BalanceFinalReject.lean)。

## 实际投影如何搬到标准顺序（[附录 AGI](paper/balancecommon.tex)）

三根轴可分别[重命名字母](Ternary/BalanceCommonRelabel.lean)，但各自必须一致用于六个槽位。这样[既保留所有读数，也保留总预算](Ternary/BalanceCommonTransport.lean)。

## 方块型反向：整数费用证书（[附录 AGH](paper/balancepacking.tex)）

[前三个槽位](Ternary/BalancePackingPrice.lean)与[后三个槽位](Ternary/BalancePackingExclude.lean)逐项验证，公共下界 276 高于预算 270。

## 方块型正向：整数费用证书（[附录 AGG](paper/balanceinterval.tex)）

[前三个槽位](Ternary/BalanceIntervalPrice.lean)与[后三个槽位](Ternary/BalanceIntervalExclude.lean)逐项验证，公共下界 96 高于预算 90。

## 连边型反向：整数费用证书（[附录 AGF](paper/balancetrace.tex)）

[前三个槽位](Ternary/BalanceTracePrice.lean)与[后三个槽位](Ternary/BalanceTraceExclude.lean)逐项验证，公共下界 98 高于预算 90。

## 连边型正向：整数费用证书（[附录 AGE](paper/balancetilt.tex)）

[前三个槽位](Ternary/BalanceTiltPrice.lean)与[后三个槽位](Ternary/BalanceTiltExclude.lean)逐项验证，公共下界 244 高于预算 234。

## 两个标准投影及其四种方向（[附录 AGD](paper/balanceboth.tex)）

[连边型和方块型各有正反两个符号方向](Ternary/BalanceBothTypes.lean)。[同步排列六个槽位不改变任何总费用](Ternary/BalanceBothRemap.lean)。

## 无需信任优化器的整数证书（[附录 AGC](paper/balancespread.tex)）

给[实际点非负权重](Ternary/BalanceSpreadWeights.lean)，再用六个槽位的交错和分别扣费。[若加权下界高于总预算就得到矛盾](Ternary/BalanceSpreadTest.lean)。

## 得到与原维数无关的费用系统（[附录 AGB](paper/balanceextend.tex)）

[二十七个下界、六个符号条件和一个总预算](Ternary/BalanceExtendCompact.lean)同时压在[四十八个非负数](Ternary/BalanceExtendReduce.lean)上。后续证书不按维数枚举。

## 二十七个测试共用四十八个数（[附录 AGA](paper/balancematch.tex)）

[按原顺序读取三个物理字母](Ternary/BalanceMatchRead.lean)，在每个三元点对同一组六张表[使用平衡下界](Ternary/BalanceMatchPrice.lean)。

## 每张表压缩为八个非负数（[附录 AFZ](paper/balancerigid.tex)）

按三根轴的比特[汇总为八项](Ternary/BalanceRigidGrid.lean)，不删去原来被覆盖的输入位。锁定的整数差分使[有向交错和至少为 $2^d$](Ternary/BalanceRigidSigned.lean)。

## 找到八项费用不超过九倍的切片（[附录 AFY](paper/balanceequality.tex)）

如果每个切片都超过九份，取整与额外五份合起来就会超支，因此[存在一张廉价切片](Ternary/BalanceEqualitySmall.lean)，其[三元组以外的列可全部改为平衡](Ternary/BalanceEqualityReduced.lean)。

## 在置一面多保留五份（[附录 AFX](paper/balancepairs.tex)）

[清零费用与置一费用之和等于 $16m$](Ternary/BalancePairsReflection.lean)。每个槽位先留一份，再[保留同一实际点上的三维覆盖](Ternary/BalancePairsCredit.lean)，使置一费用至少为 $6·2^d+5$。

## 两种仿射性用在不同位置（[附录 AFW](paper/balanceend.tex)）

在三元组以外每根不平衡轴上[选一个稀有标签](Ternary/BalanceEndPick.lean)。已有的外部连边排除定理给出[每个槽位在命中位上的仿射性](Ternary/BalanceEndRegular.lean)。

## 严格大于九就至少为十（[附录 AFV](paper/balancegate.tex)）

冻结没有碰到锁定的三根轴，[八项和与交错和同奇偶](Ternary/BalanceGatePreserve.lean)。再用[仿射表对顶点和恒定](Ternary/BalanceGateRound.lean)，平均值只能是整数。

## 对八个顶点求和后总表仿射（[附录 AFU](paper/balanceslice.tex)）

[外部剩余的二阶差分全部抵消](Ternary/BalanceSliceOuter.lean)，与三轴求和交换后，[六张费用表之和在整个布尔立方体上仿射](Ternary/BalanceSliceLinear.lean)。

## 保留原标签的冻结（[附录 AFT](paper/balancedefect.tex)）

[冻结与外部坐标修改可以交换](Ternary/BalanceDefectFixed.lean)，因此[不改变剩余坐标上的消去关系](Ternary/BalanceDefectQuiet.lean)。

## 锁定三元组外的平衡列对（[附录 AFS](paper/balancelight.tex)）

另一个方块若活跃，[只能沿原来的第三轴变化](Ternary/BalanceLightPin.lean)。这仍使四个单格各至少付两份，双格至少再付两份，[合计十份超过八份预算](Ternary/BalanceLightSilent.lean)。

## 活跃平衡方块必然引出锁定三元组（[附录 AFR](paper/balancedual.tex)）

若单格差分恒非零，[四个单格已经花光预算，双格还需额外付费](Ternary/BalanceDualCost.lean)。所以[必有一根变化轴](Ternary/BalanceDualCapture.lean)。

## 平衡方块锁定六个同号的三阶差分（[附录 AFQ](paper/balancezero.tex)）

[双格和四个单格都传递同一个差分](Ternary/BalanceZeroCommon.lean)。任取一轴都有两个不同标签，故[六个差分实际上是同一个非零整数](Ternary/BalanceZeroLocked.lean)。

## 四个单格的变化迫使双格分色（[附录 AFP](paper/balanceshared.tex)）

[四个相同的函数](Ternary/BalanceSharedCorner.lean)在变化轴上必读同一标签。[双格只好各用剩下的一种颜色](Ternary/BalanceSharedSplit.lean)，且两者的三阶差分均跟随单格。

## 局部无相互作用的判据（[附录 AFO](paper/balancepolar.tex)）

[缺失排列用两两传递](Ternary/BalancePolarMissing.lean)；有方块时，[只要对角双格的差分和为零，公共输入上的总差分就为零](Ternary/BalancePolarQuiet.lean)。

## 只要求指定的两列平衡（[附录 AFN](paper/balanceexterior.tex)）

[其余列暂换成平衡标签](Ternary/BalanceExteriorLocal.lean)而不改双列投影。若没有缺失排列，就必有[四个单格和一个双格](Ternary/BalanceExteriorPair.lean)。

## 两类满列必须同时出现（[附录 AFM](paper/balancesums.tex)）

若 $m<2^d+2^r$，[某满列必须恰有一个稀有色](Ternary/BalanceSumsUnique.lean)，即重数 $(3,2,1)$；[另一满列必须平衡](Ternary/BalanceSumsNecessary.lean)。这是必要条件，不是反例构造。

## 混合列的指数盈余（[附录 AFL](paper/balancetriple.tex)）

[两个切片继承满列上的六槽位结构](Ternary/BalanceTripleCore.lean)，所以当每个满列的重数为 $(2,2,2)$ 或 $(4,1,1)$ 时，[非满列有 $r$ 个就至少多 $2^r$ 个盒子](Ternary/BalanceTripleSurplus.lean)。

## 两稀有色与平衡列可以任意混用（[附录 AFK](paper/balancemixed.tex)）

非平衡列[选择两个稀有色](Ternary/BalanceMixedChoice.lean)。它们若产生非零二阶差分，就会迫使该列只有一个单现槽位。这不可能，所以[标记仿射性自动成立](Ternary/BalanceMixedAffine.lean)。

## 单点换色强制出现奇费用（[附录 AFJ](paper/balancerare.tex)）

先在全避色点找到唯一收费为二的方向。[只改这一处就使总费用为奇数](Ternary/BalanceRareOdd.lean)，与总和为二矛盾。因此[预留量严格为正](Ternary/BalanceRarePositive.lean)。

## 第三色对应的方向费用必为偶数（[附录 AFI](paper/balancehalf.tex)）

[逐槽位分拆第三色费用](Ternary/BalanceHalfOff.lean)，它等于两种选色费用之和，所以[恰是其中任一份的两倍](Ternary/BalanceHalfEven.lean)。其他坐标可以任意选。

## 同一条线的两种选色费用相等（[附录 AFH](paper/balancetotal.tex)）

[逐槽位比较换色前后的表值和方向费](Ternary/BalanceTotalSwap.lean)，结合精确覆盖得到[该方向在两个选色点的费用相等](Ternary/BalanceTotalEqual.lean)，不要求其余方向逐个不变。

## 预留量为零时的精确分解（[附录 AFG](paper/balancelift.tex)）

[每个槽位的表值等于其方向费用之和](Ternary/BalanceLiftDecompose.lean)，故[每个三元点的方向总费用恰为二](Ternary/BalanceLiftBalance.lean)。

## 置一面边缘给出非负系数（[附录 AFF](paper/balanceedges.tex)）

[其余标记全部置一](Ternary/BalanceEdgesUpper.lean)，仅把当前位从一降到零。[该表增量和方向费用的增量完全相同](Ternary/BalanceEdgesDifference.lean)。

## 方向费用的自然数求和（[附录 AFE](paper/balanceparity.tex)）

[交换六个槽位与方向的求和](Ternary/BalanceParitySum.lean)，并从总和为一的非负整数序列中[提取一个单位项](Ternary/BalanceParitySingle.lean)。

## 引入标记位置的置一预留量（[附录 AFD](paper/balancesupport.tex)）

把两种颜色在各槽位中的命中位置[合为标记集](Ternary/BalanceSupportMark.lean)。当每张表在自己的标记集上仿射时，[得到 $3m≥3·2^d+R$](Ternary/BalanceSupportReserve.lean)。

## 两次清零与一次置一（[附录 AFC](paper/balancecost.tex)）

[两个互不相交的清零掩码](Ternary/BalanceCostMasks.lean)在仿射切片上有[精确的三项成本恒等式](Ternary/BalanceCostTriple.lean)，无需限制外部变量。

## 同一实际点给六槽位一起定价（[附录 AFB](paper/balancecharge.tex)）

[先用共同的三元点固定各槽位](Ternary/BalanceChargeAggregate.lean)，再独立计算期望。[两个避色样本的成本之和至少为 $3·2^d$](Ternary/BalanceChargeLower.lean)。

## 避开一个字母的采样（[附录 AFA](paper/balancefloor.tex)）

用[布尔翻转计数](Ternary/BalanceFloorTwist.lean)得到[单槽位采样公式](Ternary/BalanceFloorSample.lean)：命中被避开标签的位清零，其他位仍公平。

## 冻结任意非平衡列（[附录 AEZ](paper/balanceweight.tex)）

[把一组选定的列固定在实际点的读数上](Ternary/BalanceWeightFreeze.lean)，槽位表忽略这些输入，就能将对应标签换成平衡列。[每个固定点仍有$3/2$ 倍下界](Ternary/BalanceWeightLower.lean)。

## 只看满列仍有 3/2 下界（[附录 AEY](paper/balancesplit.tex)）

[删除非满列时两切片都继承平衡条件](Ternary/BalanceSplitDescent.lean)。因此不论删除了多少列，[仍有 $2m≥3·2^d$](Ternary/BalanceSplitCore.lean)。

## 六槽位平衡阵列的最优常数是 3/2（[附录 AEX](paper/balancelock.tex)）

仿射和非仿射两种情形都达到[至少一份半](Ternary/BalanceLockThreeHalves.lean)。[一维三个双元素侧](Ternary/BalanceLockSharpness.lean)取等；允许指定槽位为空。

## 同时避开两串，排除五份取等（[附录 AEW](paper/balanceshape.tex)）

若总数取等，则[每个公共输入都必须取等](Ternary/BalanceShapeEquality.lean)。找一个逐列避开两串的三元点，使仅有的两个可变项同时读零，[这与实际切片至少六份矛盾](Ternary/BalanceShapeStrict.lean)。

## 同一布尔输入先保底五份（[附录 AEV](paper/balanceeven.tex)）

[四角各一份，对面两项合付一份](Ternary/BalanceEvenFive.lean)。如果恰好五份，则[四角各自都只能付一份](Ternary/BalanceEvenEquality.lean)。

## 实际二维切片至少需要六份（[附录 AEU](paper/balancecube.tex)）

[两位代入](Ternary/BalanceCubeSquare.lean)保留双覆盖，再用[二维下界证书](Ternary/BalanceCubePrice.lean)。这里固定的是同一个三元点，不能直接代换成同一布尔输入。

## 二次整数表的均值是四分之一的倍数（[附录 AET](paper/balancestep.tex)）

[逐维归纳](Ternary/BalanceStepQuarters.lean)证明归一化总费用的分母整除四。因此只要严格超过五个四分之一，[便至少达到三个二分之一](Ternary/BalanceStepJump.lean)。

## 平行切片的对角和之差不变（[附录 AES](paper/balancecore.tex)）

[固定第一位](Ternary/BalanceCoreFace.lean)以后，两张切片的一阶差分只差常数。因此[两张切片的对角和之差](Ternary/BalanceCoreOpposites.lean)处处相同。

## 仿射总表的费用只能以半份增加（[附录 AER](paper/tagjoint.tex)）

[还原后的标记串不变](Ternary/TagJointTags.lean)，故原严格下界适用。再用[对角和恒定](Ternary/TagJointHalf.lean)，便能从严格超过一份直接提升到至少一份半。

## 总表的二阶差分是三的倍数且不变（[附录 AEQ](paper/tagangle.tex)）

缺失排列给出零。方块给出[一正四负的合计](Ternary/TagAngleScale.lean)。故[整个总表是二次的](Ternary/TagAngleQuadratic.lean)，不要求每张表都是二次的。

## 四角共读一个整数（[附录 AEP](paper/tagobstruction.tex)）

每列至多两个槽位使用同一字母，所以四角中总能找到两个不同的读法。[逐列不变](Ternary/TagObstructionConstancy.lean)给出[适用于所有公共输入的等式](Ternary/TagObstructionPattern.lean)。

## 四个单格的对面恰有两个槽位（[附录 AEO](paper/tagflat.tex)）

方块的两行两列各已用满，[剩下两项只能落在对面](Ternary/TagFlatSquare.lean)。[每个角](Ternary/TagFlatEquations.lean)都与这同一对槽位比较。

## 同一输入上的总表（[附录 AEN](paper/tagmass.tex)）

把六张表按同一个布尔输入相加得到[总表](Ternary/TagMassDifference.lean)。若该轴对避开一个排列，[总表的混合差分恒为零](Ternary/TagMassMissing.lean)。

## 在三元点上逐对抵消（[附录 AEM](paper/tagtally.tex)）

[四点作差](Ternary/TagTallyContrast.lean)时组外槽位消去，组内的两个可能位置[都给正号](Ternary/TagTallyObserved.lean)，两项合计必须为零。

## 一个缺失排列给出三组配对（[附录 AEL](paper/tagassign.tex)）

每个槽位的两个字母避开排列，故自动归入[第三个字母对应的组](Ternary/TagAssignCross.lean)，[三组恰好分完六项](Ternary/TagAssignPartition.lean)。

## 删掉一个空格的行列只剩两个槽位（[附录 AEK](paper/tagpairs.tex)）

每行每列各两项，故[投影没有满行满列](Ternary/TagPairsThin.lean)。空格所在行列互不重合，[删去以后恰余两项](Ternary/TagPairsRemaining.lean)。

## 三个实际点恢复同一布尔输入（[附录 AEJ](paper/tagsplit.tex)）

同一个点未必能同时读出两张表的同一个输入。用[三个点](Ternary/TagSplitCorners.lean)的等式相加减，即可[转移两项定和关系](Ternary/TagSplitTransfer.lean)。

## 六串若有反例，必须同时出现两种列（[附录 AEI](paper/tagreduction.tex)）

[平衡列必不可少](Ternary/TagReductionBalanced.lean)，而全是平衡列又已有严格下界。于是[必须有两个不同满列](Ternary/TagReductionMixed.lean)：一列二、二、二，另一列三、二、一或四、一、一。

## 截短后每列都不平衡的六串定理（[附录 AEH](paper/tagpacking.tex)）

[切片后仍然满的列原来就满](Ternary/TagPackingDescent.lean)，所以独占字母的位置仍然有效。指定 $r$ 个非满列时[额外得到至少 $2^r$ 盒](Ternary/TagPackingBonus.lean)。

## 十七份费用与十六份预算矛盾（[附录 AEG](paper/tagcut.tex)）

[局部十一份加六份保底](Ternary/TagCutSeventeen.lean)排除了每列都有稀有字母的六串覆盖。这给出[严格下界](Ternary/TagCutStrict.lean)，不能把反证中的 17/16 宣称为无条件倍率。

## 每个镜像都保留保底费用（[附录 AEF](paper/tagpolarity.tex)）

在[镜像等式](Ternary/TagPolarityFloor.lean)中保留反射项的最小值。再对[同一批三元采样点求和](Ternary/TagPolarityAggregate.lean)，局部费用和六项保底可相加。

## 消去三轴后恢复镜像所需的条件（[附录 AEE](paper/tagaffine.tex)）

八点和[不再依赖内部三轴](Ternary/TagAffineInternal.lean)。外部两轴若还有作用便与上一结论冲突，所以[所选比特间的二阶差分全部为零](Ternary/TagAffineFlat.lean)。

## 同一个外部点的六个八点和合计至少十一（[附录 AED](paper/tagformula.tex)）

[固定三轴以外的坐标](Ternary/TagFormulaSlice.lean)仍得到三维双覆盖。因此在[同一个实际三元点](Ternary/TagFormulaPrice.lean)上，六项合计至少十一。

## 把六张表还原为实际盒子（[附录 AEC](paper/tagcounting.tex)）

[按重数生成盒子](Ternary/TagCountingEmit.lean)，覆盖次数和总费用都不变。这样三维表就能直接使用[至少十一盒的既有证书](Ternary/TagCountingRealize.lean)。

## 每个作用对都碰到首对的某个端点（[附录 AEB](paper/taggeometry.tex)）

[两个值都非零，或其中一个为零](Ternary/TagGeometryTwoValues.lean)。两种情况下四个单槽位都已花完整个预算，另两个槽位还有保底，故[外部作用对不可能存在](Ternary/TagGeometryExclude.lean)。

## 第二对只能沿同一列变化（[附录 AEA](paper/tagfamily.tex)）

若第二对端点在首组三轴之外，[能改变差分的列只能是原先的第三列](Ternary/TagFamilyCentre.lean)。在第二对的四个单槽位中，[二阶差分只看一个比特](Ternary/TagFamilyPin.lean)。

## 不相交的两组三轴至少付三倍的一半（[附录 ADZ](paper/tagcritical.tex)）

[不同位上的求和与差分可交换](Ternary/TagCriticalCommutation.lean)。第二组三阶差分放大八倍，六张表合计[至少需要 3·2ᵈ/2 盒](Ternary/TagCriticalDisjoint.lean)。

## 先留一单位再估计交替和（[附录 ADY](paper/taginduction.tex)）

[每个八点和](Ternary/TagInductionCube.lean)都有一单位保底。减去保底不改变非空差分，因而大差分[还要额外付费](Ternary/TagInductionPayment.lean)。

## 每个非零作用对都带出第三轴（[附录 ADX](paper/tagmap.tex)）

若不随其他轴变化，[每个单槽位至少付四分之一](Ternary/TagMapCost.lean)，重复格还要付正数。所以小预算下必有[锁定的三轴组](Ternary/TagMapCapture.lean)。

## 四个单槽位之外至少再付一盒（[附录 ADW](paper/tagheavy.tex)）

[四项统一定价](Ternary/TagHeavyAccount.lean)时不丢弃重复格。该格必须有一张表的差分非零，因而[至少再付一盒](Ternary/TagHeavyExtra.lean)。

## 六张表的三阶差分分别是非零常数（[附录 ADV](paper/tagrank.tex)）

每列都能找到另一个字母来读同一个量，因而[逐坐标不变](Ternary/TagRankRigid.lean)。逐表实现任一布尔输入后，得到[六张表同时锁定](Ternary/TagRankLocked.lean)。

## 沿第三轴把重复格拆开（[附录 ADU](paper/tagchoice.tex)）

分别比较共同字母和另两个字母，[每次消去一个槽位](Ternary/TagChoiceDerivative.lean)。结果是[六个三阶差分只差固定符号](Ternary/TagChoiceSigns.lean)。

## 能改变差分的列只能是四、一、一（[附录 ADT](paper/tagrelation.tex)）

[四个单槽位](Ternary/TagRelationMoving.lean)必须共用同一字母，重复格中的两个槽位分别占据另两个字母。这样的列[不可能是作用对的端点](Ternary/TagRelationShape.lean)。

## 两端都只有一个位置独占字母（[附录 ADS](paper/tagsymmetry.tex)）

[三个单格和一个双格](Ternary/TagSymmetryEquations.lean)分别给出等式；两端其余字母都至少出现两次，所以[各只有一个独占位置](Ternary/TagSymmetryEnds.lean)。

## 只有一个格子重复（[附录 ADR](paper/taggap.tex)）

[每格取一个代表](Ternary/TagGapSpare.lean)后仅剩一个槽位，必与某个代表落在[同一格](Ternary/TagGapCollision.lean)。这是槽位数，不是盒数。

## 对角的四格必须都有标记串（[附录 ADQ](paper/tagexterior.tex)）

在两个轴各取两个字母，对[四点求交替和](Ternary/TagExteriorConserve.lean)。唯一字母对应的项非零，迫使[其余四格都被占用](Ternary/TagExteriorOpposite.lean)。

## 小预算迫使两个唯一字母发生作用（[附录 ADP](paper/tagblock.tex)）

[逐盒记录](Ternary/TagBlockLedger.lean)不改变总数。每列都能选稀有字母时，若无[非零二阶差分](Ternary/TagBlockLink.lean)，镜像估计已给出严格下界。

## 把六种标记串写成六张表（[附录 ADO](paper/tagprojection.tex)）

[六张非负整数表](Ternary/TagProjectionTables.lean)记录每种单、双元素侧组合的重数；[有符号求和](Ternary/TagProjectionSums.lean)可直接保留两项或三项。

## 只需检查两端都刚性的方块（[附录 ADN](paper/tagfibre.tex)）

[交换行列方向](Ternary/TagFibreSwap.lean)后可在任一端使用冲突定理。每个投影都薄时，只要[两端都只能排除一个字母的方块](Ternary/TagFibreRigid.lean)均可分离，双覆盖便严格超过门槛。

## 共同权重的冲突反而迫使抵消（[附录 ADM](paper/tagdensity.tex)）

两个方块共用一轴却排除不同字母时，分别[能读出另一方的第三轴](Ternary/TagDensityWitness.lean)。在各投影都薄、盒数低于 5/4 门槛时，[两对混合项都必然抵消](Ternary/TagDensityCost.lean)。

## 读出一列就能保证所有外列均可分离（[附录 ADL](paper/tagprofile.tex)）

若四格中对某列的三种字母都能各找一格固定该字母，则[任意外列都能分离](Ternary/TagProfileReading.lean)。因此该投影[要么整体抵消，要么强制盒数至少为门槛的 5/4](Ternary/TagProfileCriterion.lean)。

## 不能分离时四格必有共同字母（[附录 ADK](paper/tagwords.tex)）

只要各投影都没有满行满列，就能[沿一行或一列传递字母](Ternary/TagWordsCorner.lean)。如果某外轴无法分离，则[方块的四格在该轴必有同一个字母出现](Ternary/TagWordsCommon.lean)，而非各自任取一个。

## 同一实际覆盖中三种旧检验同时失效（[附录 ADJ](paper/taglinks.tex)）

上述平衡实例的[六个串与四个位置均实际出现两种侧](Ternary/TagLinksCells.lean)。它能应用六串定理，却[过不了路径、共同选权和逐盒矩阵检验](Ternary/TagLinksSeparation.lean)。

## 四维的实际六串实例（[附录 ADI](paper/tagexample.tex)）

[六个标记串与 36 个掩码](Ternary/TagExampleRows.lean)组成一个平衡实例，在 81 个点的覆盖重数都[经 Lean 内核算出恰为二](Ternary/TagExampleExact.lean)，不声称这个实例最优。

## 路径检验和实际侧矩阵也可能失效（[附录 ADH](paper/tagtrial.tex)）

三个投影包含相同的同步五格就能[排除路径检验](Ternary/TagTrialTriangle.lean)。在五格中均能见到两种第二侧时，[逐盒矩阵的列和也会矛盾](Ternary/TagTrialSides.lean)。

## 五个格子迫使两个权重恰为一半（[附录 ADG](paper/tagcomparison.tex)）

只要投影包含同步五格，分量平衡就强迫[两个指定字母都占一半权重](Ternary/TagComparisonBalance.lean)。两个投影若在同一轴指定不同字母，[无法共同选权](Ternary/TagComparisonConflict.lean)。

## 至多五种截短串也有指数盈余（[附录 ADF](paper/tagpattern.tex)）

[五种串的限制只需要在满列上成立](Ternary/TagPatternFive.lean)，可允许其他列任意变化。若原盒数不超过门槛，则任选五个候选串，都有[某个盒子能在满列上逐一与它们区分](Ternary/TagPatternSurplus.lean)。

## 六种截短串的稀有字母（[附录 ADE](paper/tagsix.tex)）

若六个候选串只在满列上平衡，仍有[同样的指数盈余](Ternary/TagSixProjected.lean)。达到或低于门槛时，任何六槽描述都必须有[某个满列的某字母只占一个槽](Ternary/TagSixRare.lean)。

## 三个不同的截短串必须在满列相遇（[附录 ADD](paper/tagcrowd.tex)）

[满列上逐字母至多两种截短串](Ternary/TagCrowdExcess.lean)时得到指数盈余。反过来，小覆盖迫使[三个实际盒子在一满列取相同标记](Ternary/TagCrowdThree.lean)，且任意两个都能在某满列区分。

## 严格下界带来的指数盈余（[附录 ADC](paper/taglift.tex)）

对在非满列切片下封闭的性质，只要能在全满列情形严格超过门槛，则[每指定一个非满列](Ternary/TagLiftBonus.lean)就能使保证的[加性盈余翻一倍](Ternary/TagLiftInduction.lean)。

## 只在满列上比较标记串（[附录 ADB](paper/tagcore.tex)）

[忽略所有不满列](Ternary/TagCoreCompare.lean)以后，每个满列中的每个字母至多对应两种截短串的条件，在[任意切片中仍然成立](Ternary/TagCoreHereditary.lean)。

## 没有重复费用的双切片（[附录 ADA](paper/tagremoval.tex)）

在缺少某个标记的轴上，按另外两个字母切片，[两片盒数之和恰为原盒数](Ternary/TagRemovalSum.lean)。因此[最低维的小覆盖只能有满列](Ternary/TagRemovalDescent.lean)。

## 删轴后满列有原像（[附录 ACZ](paper/suncrest.tex)）

[删除任意一轴](Ternary/SuncrestSurvivors.lean)之后，切片里出现的[每个满列原先也一定是满列](Ternary/SuncrestColumns.lean)，反向不一定成立。

## 六个候选串的平衡情形（[附录 ACY](paper/bronzejay.tex)）

每列三种字母若各占至少两个[候选位置](Ternary/BronzejaySlots.lean)，则实际双覆盖[严格超过门槛](Ternary/BronzejayBalanced.lean)。不要求六种串在实际盒族中的出现次数平衡。

## 必须有三个不同的串在一列相同（[附录 ACX](paper/acornjay.tex)）

[一般重数的二选一下界](Ternary/AcornjayCriterion.lean)推出，小双覆盖一定能[找到三个实际盒子](Ternary/AcornjayTriple.lean)，标记串两两不同却在同一列取同一字母。

## 方块中只看三格（[附录 ACW](paper/shalejay.tex)）

方块中的每格都[固定一整串字母](Ternary/ShalejayRead.lean)。任取三格，在每个外轴都能[找到两格固定不同的字母](Ternary/ShalejaySeparate.lean)，不要求见证格与外轴无关。

## 每个字母至多两种标记串（[附录 ACV](paper/rushjay.tex)）

不限制盒子的重复次数。[每个字母至多对应两种不同标记串](Ternary/RushjayCap.lean)就能保证：一行占据两格时，[每格都只有一种串](Ternary/RushjayUnique.lean)。

## 薄投影中的同步与分离（[附录 ACU](paper/birchjay.tex)）

没有满行满列保证[方块外只能有一个对角格](Ternary/BirchjaySparse.lean)。小双覆盖必须出现[不抵消、且不能分离的同步方块](Ternary/BirchjayObstruction.lean)。

## 无满行满列时的二选一（[附录 ACT](paper/clayjay.tex)）

[三阶投影](Ternary/ClayjayHall.lean)若无满行满列，要么缺失格包含完美匹配，要么出现[完整的二乘二方块](Ternary/ClayjaySquare.lean)。

## 同一轴对必须同时突破三道限制（[附录 ACS](paper/cedarjay.tex)）

[逐对混用矩阵和五格判据](Ternary/CedarjayJoint.lean)就能保证双覆盖严格超过门槛；小覆盖必须有[同一对坐标同时避开两种判据和整体抵消](Ternary/CedarjayWitness.lean)。一般投影仍可能不满足这些条件。

## 单个投影给出 5/4 门槛（[附录 ACR](paper/flowjay.tex)）

[五个位置](Ternary/FlowjayMask.lean)彼此不重叠。所以只要不满足整体抵消，[盒数就至少为 $5\cdot2^d/4$](Ternary/FlowjayThreshold.lean)。没有把不同投影的费用相加。

## 零系数与五格重负担的二择一（[附录 ACQ](paper/wavejay.tex)）

[禁止格没有盒子](Ternary/WavejaySupport.lean)。若中心整数为零就整体抵消；否则[五个允许格各至少有四分之一门槛的盒数](Ternary/WavejayDichotomy.lean)。

## 每格可用不同的二元测试（[附录 ACP](paper/reefjay.tex)）

对每格单独给未使用的字母权重零，其余两个权重一。[外部总质量](Ternary/ReefjayMass.lean)为 $2^{d-2}$，[每个盒子贡献正一或负一](Ternary/ReefjayCost.lean)，总和绝对值不超过该格盒数。

## 一个整数确定五格的全部系数（[附录 ACO](paper/nightfinch.tex)）

逐轴抽出[外部总质量](Ternary/NightfinchVolume.lean)，就只剩中心系数在全零点的值。于是[任意带符号测试都有精确公式](Ternary/NightfinchNormalize.lean)，即使各格选择不同的权重也能相互比较。

## 从单点测试推广到任意整数权重（[附录 ACN](paper/glassjay.tex)）

[对外轴逐项展开](Ternary/GlassjayLinear.lean)，再利用三个单点值相等，把它们[替换成总质量乘同一项](Ternary/GlassjayReplace.lean)。总质量为零时无须做除法。

## 每个外轴单独找两个见证（[附录 ACM](paper/wrenjay.tex)）

两个允许格只要在该外轴上[各自固定一种标记](Ternary/WrenjayOutside.lean)，且标记不同，就能迫使中心系数[沿三元线恒定](Ternary/WrenjayForce.lean)。换轴可以更换见证。

## 同一项迫使四个对角位置响应（[附录 ACL](paper/darkjay.tex)）

[带符号四格](Ternary/DarkjayCorners.lean)中的两个负位置因为同步条件被排除。于是[每个对角格的系数都是中心系数的相反数](Ternary/DarkjayContrast.lean)，对同一组任意有符号外部权重成立。

## 把抵消条件拆成九个格子的系数（[附录 ACK](paper/swiftjay.tex)）

先按两个标记[划分全部盒子](Ternary/SwiftjayCells.lean)，再在每格独立选权。所有格的带符号系数恒为零，就能[恢复整张表的抵消](Ternary/SwiftjayCoefficients.lean)。

## 分组后再插值（[附录 ACJ](paper/scarletjay.tex)）

任一坐标[少用一种标记](Ternary/ScarletjayMissing.lean)时，互补价格和恒定就足以把价格写成字母权重之和。[逐轴选择](Ternary/ScarletjayExterior.lean)允许不同分组在同一坐标上缺失不同标记。

## 同一对坐标必须同时失败（[附录 ACI](paper/cometjay.tex)）

由[整体反射恒等式](Ternary/CometjayFromIdentity.lean)即可求和。若双覆盖不超过 $2^d$，[同一个轴对](Ternary/CometjayCriterion.lean)必须既没有传递矩阵又不满足整体抵消。

## 两种检验可在同一覆盖中混用（[附录 ACH](paper/mosslark.tex)）

只要[还开放的坐标对](Ternary/MosslarkResolve.lean)都有矩阵，就能直接用反射定理。对没有矩阵的坐标对应用整体抵消，[恢复所有查询的反射恒等式](Ternary/MosslarkGlobal.lean)。

## 按实际重数整体抵消（[附录 ACG](paper/reedfin.tex)）

[共同外部测试下的带符号总和](Ternary/ReedfinTerms.lean)为零就能[消去反射误差的二阶差分](Ternary/ReedfinClear.lean)，不要求单个盒子本身的混合项为零。

## 把反射误差写成整数函数（[附录 ACF](paper/tanglejay.tex)）

[均匀权重](Ternary/TanglejayUniform.lean)给出一对相反的斜率。对同一实际列表定义[总误差](Ternary/TanglejayResidue.lean)，此时还不需要任何局部矩阵。

## 冻结差分的乘积公式（[附录 ACE](paper/pearlwing.tex)）

[把两轴从乘积中取出](Ternary/PearlwingFactors.lean)，再[对盒子列表逐项求和](Ternary/PearlwingMixed.lean)。局部价格为零时也成立。

## 用冻结运算消去一对坐标（[附录 ACD](paper/lakejay.tex)）

当一对开放轴没有局部矩阵时，用[冻结差分](Ternary/LakejayFreeze.lean)把这个查询化成开放轴更少的查询。[归纳](Ternary/LakejayInduct.lean)允许不同例外轴对共享坐标。

## 允许所有二元串再加一条全 2 串（[附录 ACC](paper/ospreyjay.tex)）

[允许每个投影选择不同的检验](Ternary/OspreyjayJoint.lean)，但全局指定字母保持一致。所有二元串加上全 2 串产生的投影均能通过；在三维及以上，这个完整的允许集合[不能通过单路径判据](Ternary/OspreyjayDistinction.lean)。

## 同一组权重允许两种局部结构（[附录 ACB](paper/cinderjay.tex)）

给指定字母权重 2，其余各为 1。每个投影可以是[两列同时取指定字母或同时不取](Ternary/CinderjayLocked.lean)，也可以是[按缺失路径配对](Ternary/CinderjayMatching.lean)，后者要把两个指定字母配在一起。

## 判据本身的充要条件（[附录 ACA](paper/gulljay.tex)）

[零行列和矩阵必然给出质量平衡](Ternary/GulljayDual.lean)。所以小覆盖在每组允许的权重下都要有[一个阻断投影](Ternary/GulljayObstruction.lean)。这不是原猜想成立的必要条件。

## 全部坐标共同选择三个权重（[附录 ABZ](paper/copperjay.tex)）

[在每个连通分量上比较归一化行列质量](Ternary/CopperjayBalance.lean)。若同一组权重同时适用于所有坐标对，就有[任意维严格下界](Ternary/CopperjayCriterion.lean)。不允许在不同投影中随意更换同一坐标的权重。

## 从分量平衡到整数矩阵（[附录 ABY](paper/rockjay.tex)）

把[两端各有一个单位的路径](Ternary/RockjayPaths.lean)组合成[在已出现格上为零的矩阵](Ternary/RockjayFlow.lean)。允许负数，所以无需额外的非负运输条件。

## 缺失图上的质量平衡（[附录 ABX](paper/grayjay.tex)）

用[在缺失边两端相等的整数函数](Ternary/GrayjayMass.lean)检验行列质量。平衡且顶点质量非零时没有孤立点，可以[为同一分量选取一致的代表](Ternary/GrayjayRepresentatives.lean)。

## 一对坐标只检查一次（[附录 ABW](paper/beachjay.tex)）

[四个查询的总价](Ternary/BeachjayMenu.lean)相同。只要有一轴冻结就可以用零矩阵，因此[只检验两轴都开放的情形](Ternary/BeachjayBound.lean)。

## 权重允许达到总量的一半（[附录 ABV](paper/woodjay.tex)）

[三个正权重](Ternary/WoodjayBias.lean)中至多一个能达到总量的一半。将它选为指定字母，就能[允许某种双元素侧的上价格为零](Ternary/WoodjayTests.lean)，不必把边界情形排除在外。

## 带权查询的总账（[附录 ABU](paper/limejay.tex)）

[所有查询的总价](Ternary/LimejaySum.lean)与标记无关。求和得到[精确 $k$ 重覆盖的下界](Ternary/LimejayLower.lean) $2^d+k-1$，允许各坐标采用不同的权重。

## 局部下界只需要一个公共点（[附录 ABT](paper/icejay.tex)）

[指定点的覆盖](Ternary/IcejayPoint.lean)保证上价格总和为正，结合整除性得到[单个查询串的下界](Ternary/IcejayLocal.lean)。全冻结的查询额外保留重数带来的盈余。

## 标记权重不恒定的反射恒等式（[附录 ABS](paper/mistjay.tex)）

[同时归纳和与差](Ternary/MistjayTransport.lean)，得到[带权反射恒等式](Ternary/MistjayIdentity.lean)。每个坐标可以有不同的整数权重，不要求各标记的权重相等。

## 在两个坐标之间传递权重（[附录 ABR](paper/dawnjay.tex)）

[有序轴对的矩阵条件](Ternary/DawnjayLinks.lean)只检查实际出现的两个侧。去掉首轴后，[差值检验](Ternary/DawnjayTargets.lean)还要携带该轴的标记权重。

## 允许上下价格有不同零点（[附录 ABQ](paper/firejay.tex)）

每轴有一组[带指定字母的价格](Ternary/FirejayQuery.lean)，只要求命中该字母时上价格为正。把这些字母拼成[同一三元点](Ternary/FirejayBook.lean)，便能用覆盖性保证总上价格为正。

## 若盒数不超过猜想门槛，每个三元串都要被某一对坐标阻断（[附录 ABP](paper/bayjay.tex)）

[任意选定标记串都必须有分离它的投影](Ternary/BayjayWall.lean)。允许所有二元串，再允许仅一个位置为 2、其余全零的串，虽然共允许 $2^d+d$ 种，却有[同一个短路径证书](Ternary/BayjayFringe.lean)。该条件仍不能处理任意满投影。

## 六个顶点的连通性恰好等价于矩阵检验（[附录 ABO](paper/stonjay.tex)）

[用二元势函数的差检验零行列和矩阵](Ternary/StonjayPotential.lean)，证明缺失图连通不只是充分条件，也是[精确的判别条件](Ternary/StonjayCriterion.lean)。另对全部 512 张支撑图和每张图的九个格子独立核对。

## 沿未出现的格子连通（[附录 ABN](paper/pinejay.tex)）

把没有出现的标记对画成三行三列之间的边。[矩形增补](Ternary/PinejayEdges.lean)保持行列和为零，因而[只要所选行列在缺失图中连通](Ternary/PinejayRoute.lean)就能构造隔离矩阵。

## 严格下界与指数加项（[附录 ABM](paper/mossjay.tex)）

若同一个标记串在每一对坐标上都能被隔离，[实际覆盖的费用等式](Ternary/MossjayExcess.lean)立即给出 $2m≥k(2^d+1)$。双覆盖在所选点命中的两个盒子若都至少有 $r$ 个单元素侧，则[至少需要 $2^d+2^r$ 个盒子](Ternary/MossjayReward.lean)。

## 被避开的点保留单元素侧权重（[附录 ABL](paper/cloudjay.tex)）

[全零端恰为 $k·2^d$](Ternary/CloudjayLeft.lean)。全一端中，每个命中所选三元点的盒子按其单元素侧数 $r$ [贡献 $2^r$](Ternary/CloudjayRight.lean)。这两端的单独估计无条件成立。

## 先合计再消去混合差（[附录 ABK](paper/dustjay.tex)）

[把所有实际盒子相加](Ternary/DustjayPool.lean)后，各自可能非零的混合差才互相抵消，得到[精确等式 $F(0)+F(1)=2m$](Ternary/DustjayBalance.lean)。不限全局标记串数量。

## 每个盒子对应一个二元乘积（[附录 ABJ](paper/windjay.tex)）

[单盒价格之和恒为 $2^d$](Ternary/WindjayTicket.lean)。取二阶混合差后，只需在第一个标记匹配的盒子上[同时实现其余坐标的价格](Ternary/WindjayMixed.lean)，不用在所有盒子上做插值。

## 选中格的矩阵迫使同一行有空位（[附录 ABI](paper/amberjay.tex)）

要求每对坐标都能用零行和、零列和矩阵在已出现的标记对中选出一个格子。这[迫使选中行有缺失标记](Ternary/AmberjayGaps.lean)，从而可在缺失处[放置负权重](Ternary/AmberjayPrices.lean)，不改变实际盒子的读数。

## 双轴零和矩阵与任意外部权重（[附录 ABH](paper/inkbird.tex)）

[矩阵在两个侧上的限制](Ternary/InkbirdRows.lean)等于标记处的矩阵元乘两个符号。每次固定一对坐标，允许它们使用自己的外部权重，但须[对整个覆盖使用同一组权重](Ternary/InkbirdCancel.lean)。

## 在乘积中单独保留两个坐标（[附录 ABG](paper/greenjay.tex)）

不再限制标记串数量。[拆出两个坐标](Ternary/GreenjayProduct.lean)后，利用[带符号的乘积权重](Ternary/GreenjayMeasure.lean)检验任意精确覆盖；不需要除以可能为零的因子。

## 达到或低于猜想门槛至少要六种标记串（[附录 ABF](paper/goldjay.tex)）

[逐盒保留费用和逐点重数](Ternary/GoldjayLedger.lean)后，得到[实际双覆盖的严格下界](Ternary/GoldjayStrict.lean)：至多五种标记串时 $m>2^d$，允许重盒，不要求对称。没有把五种标记串的假设推广到任意覆盖。

## 把原项目的盒子逐个插入表中（[附录 ABE](paper/snowjay.tex)）

[命中等价于观测比特串等于单元素侧位置串](Ternary/SnowjayRead.lean)。一个实际盒子只插入一个匹配槽，[费用恰为一](Ternary/SnowjayInsert.lean)；重复出现的盒子按次数计算。

## 五张表的严格下界（[附录 ABD](paper/sunjay.tex)）

每个固定结果可以走不同分支，但[统一的整数下界](Ternary/SunjayTable.lean)可以直接平均：双覆盖至少 $2^d+1$，更高重数时至少 $5·2^d/4$。另验证[单点表的费用为一](Ternary/SunjayPoint.lean)。

## 同时固定所有全同列（[附录 ABC](paper/kitejay.tex)）

把全同列的观测固定到任一比特串，再修改这些列的标记。[同一个三元点](Ternary/KitejaySeparate.lean)就可实现五张新表的读取，[固定后费用的平均](Ternary/KitejayFibre.lean)等于原费用。

## 每张表的每个四格至少一个盒子（[附录 ABB](paper/sandjay.tex)）

有非零差时，[逐个四格计数](Ternary/SandjayCount.lean)给出 $4m≥5·2^d$；否则 $2m≥k(2^d+1)$。[两种情形](Ternary/SandjayBound.lean)在双覆盖时都严格超过原门槛，暂要求没有全同列。

## 两个不同的相等性测试迫使差值恒定（[附录 ABA](paper/rosejay.tex)）

若每列都非常列，同一差值可从[两个不同字母的测试](Ternary/RosejayRigid.lean)读出。第三个字母让两组取值接上，因而[每张表的每个四格都有非零差](Ternary/RosejayEverywhere.lean)。

## 四个替代位置恰好占满（[附录 AAZ](paper/fawnjay.tex)）

一个非零差就迫使另外四串占据四个替代位置。[没有重复余地](Ternary/FawnjayBijection.lean)，所以[每个伙伴的混合差](Ternary/FawnjayPartners.lean)在每个三元点上都恰与原差相反。

## 同一覆盖上的四点差（[附录 AAY](paper/skyjay.tex)）

[四点的交替和](Ternary/SkyjayCorners.lean)在五张表上[合计为零](Ternary/SkyjayConservation.lean)。其余坐标固定在同一个三元点上；两列同时反向时符号不变。

## 把统一避开的点也计入（[附录 AAX](paper/juniperjay.tex)）

若每张表在自己的选中位置上都平坦，则[对面子立方体和被避开的点共同计数](Ternary/JuniperjayAverage.lean)给出 $2m≥k(2^d+1)$。双覆盖满足 $m≤2^d$ 时，[任意避开方案都必有非零混合差](Ternary/JuniperjayInteraction.lean)。

## 每列选一个低频字母（[附录 AAW](paper/reedjay.tex)）

每列五个位置中必有[出现至多一次的字母](Ternary/ReedjayRare.lean)。统一避开它们后，每张表看到的是[经过固定翻转并在指定位置清零的比特串](Ternary/ReedjaySample.lean)。

## 五张带标记的二元表（[附录 AAV](paper/rainjay.tex)）

每个标记串用[一张表](Ternary/RainjaySlots.lean)记录盒子的出现次数。每个三元点在五张表上[各读出一项](Ternary/RainjayRead.lean)，五项和等于覆盖次数。同一张表的任意比特串都可实现，但五张表不能任意独立取值。

## 相对顶点的不等式（[附录 AAU](paper/fernjay.tex)）

如果指定位置集内部任意两个不同位置的[二阶混合差均为零](Ternary/FernjaySquares.lean)，那么把这些位置全部清零后，[表值之和至多翻倍](Ternary/FernjayMirror.lean)。其他位置不受平坦性限制。

## 单步编辑与整条纤维（[附录 AAT](paper/larkjay.tex)）

[每一步只替换一个坐标](Ternary/LarkjayPath.lean)。若在指定位置集上每次编辑都保持函数值，就能[从任意起点走到同一纤维的任意终点](Ternary/LarkjayBridge.lean)。

## 固定标记串上的二元积分（[附录 AAS](paper/marshjay.tex)）

[把每个盒子写成单元素位置的比特串](Ternary/MarshjayBits.lean)，在真值表上求和。[按位翻转及交换两次求和](Ternary/MarshjayTranslation.lean)不改变总量。

## 只需每对满列至多四种标记对（[附录 AAR](paper/cliffwing.tex)）

每对满列上的[标记对种类至多四种](Ternary/CliffwingFew.lean)，则任意精确 $k$ 重覆盖（$k≥1$）的盒数至少为 $2^d+k-1$。这包括[全局只有四种标记串](Ternary/CliffwingTemplates.lean)的情形；不限制每串使用多少盒。证明先从实际投影中[逐项取出三个不同首标记](Ternary/CliffwingEdges.lean)。

## 满投影中避开四个禁位（[附录 AAQ](paper/limetail.tex)）

若两列都出现三种标记，联合出现的标记对至多四种，则能找到一个置换避开全部已出现的位置。[六种置换的内核判定](Ternary/LimetailAssignments.lean)给出[显式整数矩阵](Ternary/LimetailMatrix.lean)。

## 小覆盖必有一对矩阵检验失败的满列（[附录 AAP](paper/leafjay.tex)）

[任意坐标对的矩阵可以传给各个后缀](Ternary/LeafjayTransport.lean)。若盒数不超过 $2^d$，[一定能找出两个满列](Ternary/LeafjayLocal.lean)，使所有实际盒子在这两列上没有共同的列和为零的整数矩阵见证。

## 只检验三种标记都出现的坐标（[附录 AAO](paper/waterjay.tex)）

[任取一对坐标读出标记](Ternary/WaterjayAxes.lean)。对缺标记的列逐一选一个缺失字母，[其余列上的矩阵检验在投影后保持](Ternary/WaterjayPlan.lean)。

## 双轴矩阵判据给出的严格下界（[附录 AAN](paper/archwing.tex)）

有 $h$ 个坐标各缺少一种标记，其余坐标逐对满足矩阵条件时，精确 $k$ 重覆盖的[盒数至少为 $2^d+(k-1)2^h$](Ternary/ArchwingLower.lean)。[所有轴均缺标记时取等](Ternary/ArchwingExtremes.lean)。不需要置换对称性，也不要求各坐标对使用同一个矩阵。

## 全部查询的准确计数（[附录 AAM](paper/thistlejay.tex)）

[每个盒子在所有查询上贡献 $3^d$](Ternary/ThistlejaySum.lean)，而[等级之和为 $6^d$](Ternary/ThistlejayPrices.lean)。有 $h$ 个坐标缺少标记时，不开放活跃轴的查询额外贡献 $(k-1)3^d2^h$。

## 整除性迫使每个查询有正的最低费用（[附录 AAL](paper/nightjay.tex)）

第二种价格按盒[能被查询等级乘积整除](Ternary/NightjayDivisibility.lean)。反射恒等式将整除性传给第一种总价，从而[每个查询的第一种总价至少为 $S$](Ternary/NightjayThreshold.lean)。没有开放活跃轴时恰为 $kS$。

## 不依赖坐标对称性的反射恒等式（[附录 AAK](paper/firelark.tex)）

[两个带符号的测试同时归纳](Ternary/FirelarkInduction.lean)。若实际盒子共同满足矩阵条件，精确 $k$ 重覆盖在每个查询上都满足[两种总价之和恰为 $2kS$](Ternary/FirelarkReflection.lean)，其中 $S$ 是各轴等级的乘积。

## 活跃坐标对的矩阵条件（[附录 AAJ](paper/nightsun.tex)）

对每对活跃坐标独立选[一个列和为零的整数矩阵](Ternary/NightsunLinks.lean)，同一对坐标的全部盒子必须共同满足条件。通过向后投影来定义[同时递推的两种测试](Ternary/NightsunTests.lean)。

## 把一个外部字母带入后缀（[附录 AAI](paper/treejay.tex)）

[三个权之和为零](Ternary/TreejayFold.lean)时，在双元素侧求和等于减去缺失字母的权。利用[列和为零的矩阵](Ternary/TreejayPass.lean)可在下一轴保留这一性质。

## 带符号点权（[附录 AAH](paper/emberjay.tex)）

[沿首轴拆开点权](Ternary/EmberjayMeasure.lean)，再[对多重覆盖计算盒内点权之和](Ternary/EmberjayCoverage.lean)。每个出现次数都进入求和，不要求盒子互异。

## 每个坐标的四种查询（[附录 AAG](paper/dawnfinch.tex)）

一个坐标可开放，也可固定在某个字母。已知某标记在整列缺失时，单独处理。[两套整数价格](Ternary/DawnfinchTables.lean)满足[单侧的整除、支撑与总价关系](Ternary/DawnfinchPrices.lean)。

## 所有重数的精确盒数谱（[附录 AAF](paper/limebird.tex)）

正维 $d$ 中，同标记精确 $k$ 重覆盖的[全部可取盒数](Ternary/LimebirdSpectrum.lean)正是 $2^{d-1}c$，其中整数 $c$ 从 $⌈3k/2⌉$ 到 $3k$。[只在一轴安排系数](Ternary/LimebirdBuild.lean)就能逐个取到。双覆盖恰有四种大小。

## 任意重数同标记覆盖的标准形（[附录 AAE](paper/greywing.tex)）

固定编号，不假设坐标置换对称。每个同标记精确 $k$ 重覆盖都由[唯一一组非负整数](Ternary/GreywingClassification.lean)给出，且[精确盈余](Ternary/GreywingSurplus.lean)为 $4m-3k·2^d=2^d(b+3U)$。双覆盖取等时只有一轴的负向系数为一。

## 逐点验证与恢复原覆盖（[附录 AAD](paper/starjay.tex)）

在正维中，[首侧区分不同标记](Ternary/StarjayEntries.lean)。[构造逐点精确覆盖，反向恢复每个盒子的重数](Ternary/StarjayRecover.lean)，而非仅恢复点的覆盖次数。

## 从系数构造实际盒族（[附录 AAC](paper/frostbird.tex)）

[逐轴二叉分支](Ternary/FrostbirdBook.lean)在叶子输出指定重数，不作去重。[与点匹配的路径](Ternary/FrostbirdMatch.lean)给出对应标记的重数；总盒数满足 $2m=2^d(2b+3U+3V)$。

## 各轴费用的唯一性（[附录 AAB](paper/firewing.tex)）

对一个轴分别计算命中和不命中时的差，即可[恢复该轴唯一的非负约化系数](Ternary/FirewingUnique.lean)。逐轴还原得到[同标记覆盖的唯一标准形](Ternary/FirewingEquivalence.lean)，无须假设坐标置换不变。

## 任意重数下的整数标准形（[附录 AAA](paper/riverlark.tex)）

[标准形](Ternary/RiverlarkNormal.lean) 将每个重数写成固定标记费用、各位置命中费用和未命中费用之和，每个位置至多收取一种费用。[逆向验证](Ternary/RiverlarkLayer.lean) 说明所得表的总覆盖重数正是 $\sum B+\sum u+2\sum v$。

## 去掉一轴的精确费用（[附录 ZZ](paper/icewing.tex)）

选择较小的重数作为剩余层，令命中和未命中的增量为 $u,v$，两者至少一个为零。[逐轴分解](Ternary/IcewingPeel.lean) 完全非负，且[覆盖重数恰减少 $u+2v$](Ternary/IcewingBudget.lean)。

## 去掉坐标对称性：单轴增量与背景无关（[附录 ZY](paper/moonlark.tex)）

对于全部盒子同标记的任意整数重覆盖，令 $G_a(x)$ 为点 $x$ 对应的标记 $a$ 盒子的出现次数。[逐点恒等式](Ternary/MoonlarkTables.lean) 迫使一次命中与一次不命中的重数之差[既不依赖标记，也不依赖其他坐标](Ternary/MoonlarkStep.lean)。

## 坐标置换不变时的最小与次小盒数（[附录 ZX](paper/oceanbird.tex)）

对所有 $d\ge6$，[前两个不同的可取盒数](Ternary/OceanbirdSpectrum.lean) 恰为 $2^{d+1}$ 和 $2^{d+1}+d$。[次小构造](Ternary/OceanbirdSplit.lean) 将一份二分划中恰有一个双元素侧的 $d$ 个盒子换成 $2d$ 个点盒。

## 实际盒子的多重集替换（[附录 ZW](paper/fieldthrush.tex)）

[逐个扣除指定的盒子](Ternary/FieldthrushRemainder.lean)，然后[换入逐点重数完全相同的盒族](Ternary/FieldthrushExchange.lean)。这个操作保留精确覆盖和置换不变性，允许原始覆盖含重复盒子。

## 只有一条侧例外的轨道（[附录 ZV](paper/coppersong.tex)）

把 $d$ 个盒子中各自唯一的缺零双元素侧[拆成两个单元素侧](Ternary/CoppersongSpike.lean)。[计数证明](Ternary/CoppersongOrbit.lean) 保证位置轮换后每个盒子的出现次数保持不变。

## 极值族完全分类与长度空档（[附录 ZU](paper/finchlet.tex)）

六维起，坐标置换不变的覆盖若非同标记盒少于 $2d$，则恰为[两个标记对应的二分划](Ternary/FinchletLabels.lean) 之和，标记允许相同。由此[排除盒数严格介于 $2^{d+1}$ 与 $2^{d+1}+d$ 之间的所有情形](Ternary/FinchletGap.lean)。

## 每个标记的所有重数都相同（[附录 ZT](paper/goldbird.tex)）

所有词上的缺额均为零，因此[每个盒子都必须同标记](Ternary/GoldbirdTight.lean)。在两个字母间移动一次计数，证明[各标记的重数函数是整数仿射函数](Ternary/GoldbirdConstant.lean)，端点界进一步迫使斜率为零。

## 近极值时所有字母计数类取等（[附录 ZS](paper/pipette.tex)）

[同一主色下两个计数类的词表不相交](Ternary/PipetteTwin.lean)，且只能用点盒补缺，合计至少需要 $2d$ 个非同标记盒。因此在严格门槛内，[所有计数类的得分均为二](Ternary/PipetteComplete.lean)。

## 紧邻单色点的两个计数类必须同时补缺（[附录 ZR](paper/antwing.tex)）

[非同标记盒若命中某个字母出现 $d-1$ 次的词，就只能是点盒](Ternary/AntwingFixed.lean)。在少于 $2d$ 个非同标记盒时，同一主色的[两个相邻计数类的得分相同](Ternary/AntwingPaired.lean)。

## 所有内部计数类均无缺额（[附录 ZQ](paper/skyrunner.tex)）

只要六维及以上的置换不变覆盖中非同标记盒少于 $2d$，就能用[不可复用的实际见证](Ternary/SkyrunnerCharge.lean) 证明[全部内部计数类取等](Ternary/SkyrunnerMiddle.lean)，这里内部指最大字母出现次数不超过 $d-2$。

## 两类计数的线性下界（[附录 ZP](paper/plumelet.tex)）

[非常值词的计数类](Ternary/PlumeletGrow.lean) 至少有 $d$ 个不同的词。若任一字母出现次数均不超过 $d-2$，则从五维开始[至少有 $2d$ 个词](Ternary/PlumeletInterior.lean)。

## 近极值时的不同标记盒数量（[附录 ZO](paper/chinwing.tex)）

在置换不变的覆盖中，[每个非同标记盒在三个二元面上的命中总数至多为一](Ternary/ChinwingStrict.lean)。[加强的费用式](Ternary/ChinwingStability.lean) 表明，六维起若总数少于 $2^{d+1}+d$，非同标记盒就少于 $2d$ 个。

## 六维起完全坐标对称情形的精确解（[附录 ZN](paper/waterdove.tex)）

如果作为多重集的覆盖在所有坐标置换下不变，最少盒数恰为 $2^{d+1}$。[上界构造](Ternary/WaterdoveOrbit.lean) 用任意两份固定标记的二分划，允许两份相同。[精确极值定理](Ternary/WaterdoveOptimum.lean) 不能通过简单平均推广到一般覆盖，因为平均可能产生非整数重数。

## 对称覆盖的下界与避开单色点盒的代价（[附录 ZM](paper/cloudlark.tex)）

每个 $d\ge6$ 的坐标置换不变双覆盖都有 [至少 $2\cdot2^d$ 个盒子](Ternary/CloudlarkLower.lean)。若单色点盒至多一个，则[更强的下界](Ternary/CloudlarkBarrier.lean) 为 $10m\ge (15+8\cdot3^{\lfloor d/12\rfloor})2^d$。少于 $2\cdot2^d+d$ 个盒子时，单色点盒恰有两次出现。

## 十二步递推给出四个大计数类（[附录 ZL](paper/ladybird.tex)）

[初始十二个维数](Ternary/LadybirdTwelve.lean) 由内核直接计算。每增加十二个坐标，四个计数类的词数都[至少乘以 12,288](Ternary/LadybirdProfiles.lean)，从而多得到 $3^{\lfloor d/12\rfloor}$ 因子。

## 四个计数类的共同门槛（[附录 ZK](paper/goldwing.tex)）

[拼接不等式](Ternary/GoldwingCount.lean) 给出词数的乘法下界。若单色点盒至多一个，则[特殊盒至少要有四个计数类中最小的词数](Ternary/GoldwingJoint.lean)，不假设四类见证彼此不相交。

## 固定计数的无重复词表（[附录 ZJ](paper/stonebird.tex)）

[按首字母递推](Ternary/StonebirdWords.lean) 生成指定计数的词；[无重复性](Ternary/StonebirdDistinct.lean) 保证该列表的长度可以用于见证计数。

## 四种计数轨道不能同时取等（[附录 ZI](paper/dodo.tex)）

从双色词得到[互补次数不等式](Ternary/DodoRows.lean)。混合的二进制重数行一旦与另一个次数行在全部排列下共同取等，两行就必须相同。[四轨道矛盾](Ternary/DodoObstruction.lean) 将这种相等传递到一对互补次数上。

## 单色点盒至多一个时的取等门槛（[附录 ZH](paper/blossomwing.tex)）

在五维及以上的置换不变覆盖中，若单色点盒至多一个，则[三种常值双元素盒各恰有一个](Ternary/BlossomwingCorners.lean)，且没有单色点盒。只要三色均有、至少两色重复且具有该计数的词比特殊盒还多，[同标记盒已占满两次覆盖](Ternary/BlossomwingThreshold.lean)。

## 同一有序计数中的见证不可复用（[附录 ZG](paper/cloudwing.tex)）

两个不同的词若字母计数逐项相等，就不能只相差一个位置。因此，[至多一个双元素侧的盒](Ternary/CloudwingThin.lean) 不能在该计数的两个词处重复补缺。[逐次移除见证](Ternary/CloudwingDistinct.lean) 给出所需特殊盒的下界。

## 两类字母计数的刚性（[附录 ZF](paper/dryad.tex)）

结合[命中不等式](Ternary/DryadHistogram.lean) 与盒形分类可知，单色点仅由同标记盒覆盖；若三色都有且至少两色各出现两次，则[任何非同标记命中盒](Ternary/DryadRich.lean) 都必须具备全部三种单元素侧。

## 缺额必须由实际盒子填补（[附录 ZE](paper/windhover.tex)）

[三个标记的贡献](Ternary/WindhoverTest.lean) 之和不超过二。只要一个有序字母计数出现缺额，每个具有该计数的实际点都需要一个[非同标记盒](Ternary/WindhoverScore.lean)。

## 规范盒在一个点上的重数（[附录 ZD](paper/sandwing.tex)）

固定标记和实际点后，[恰有一个可能的同标记盒](Ternary/SandwingPaint.lean)。在置换不变的覆盖中，[出现重数](Ternary/SandwingOrder.lean) 仅取决于这个点有几次命中该标记，而不是整个轨道的大小。

## 五维起对称覆盖的盒形限制（[附录 ZC](paper/rosetail.tex)）

若覆盖作为多重集在任意坐标置换下不变，[重复双元素侧](Ternary/RosetailOverlap.lean) 强制所有标记相同。[盒形分类](Ternary/RosetailShapes.lean) 进一步表明，非同标记盒至多有一个双元素侧，且与其相交的单元素侧各至多出现一次。

## 同一盒内的三位置轮换（[附录 ZB](paper/emutail.tex)）

若覆盖在坐标置换下不变，同一盒中有公共字母的三条侧必须完全相同。否则，[三次轮换](Ternary/EmutailRotate.lean) 产生三个不同的盒，命中同一个实际点。[重数限制](Ternary/EmutailExtract.lean) 由此得到。

## 同标记盒的精确极值（[附录 ZA](paper/gliderwing.tex)）

首坐标用三个双元素侧，其余坐标按各自标记使用[二分划](Ternary/GliderwingCuts.lean)。[构造与取等证明](Ternary/GliderwingSharp.lean) 表明上述两类盒子即使允许混合，最小盒数也恰为 $3\cdot2^{d-1}$。这个构造指定了首坐标，并不要求坐标置换对称。

## 任意标号下的亏损门槛（[附录 YZ](paper/nightbird.tex)）

每个盒子的[亏损](Ternary/NightbirdCosts.lean) 定义为 $D=\max(0,2F-4-2^d C)$。若盒数小于 $2^d$，[在每种标号下](Ternary/NightbirdBalance.lean) 都必须有 $\sum D\ge2\cdot2^d+4$。只要存在一种共同标号，使全部盒子同标记或至多有一个双元素侧，盒数就至少是 $3\cdot2^{d-1}$。

## 两类盒子的共同估计（[附录 YY](paper/greenbrow.tex)）

[同标记盒](Ternary/GreenbrowFlat.lean) 可以有任意多个双元素侧；[至多一个双元素侧的盒](Ternary/GreenbrowThin.lean) 则可任意混用标记。两类都满足 $2F\le4+2^d C$。

## 六种侧的计数公式（[附录 YX](paper/amberwing.tex)）

在第 $i$ 个二元面上，[交集大小](Ternary/AmberwingLabels.lean) 为零，或为 $2^{v_i}$，其中 $v_i$ 为缺色 $i$ 的双元素侧数量。另证[单色角点的充分条件](Ternary/AmberwingTips.lean)。

## 三个二元面与三个单色角点（[附录 YW](paper/rustywing.tex)）

[按实际点计数](Ternary/RustywingTotal.lean)，每份二重覆盖在三个二元面上的总命中数是 $6\cdot2^d$，在三个单色角点上是 $6$。这一步不要求坐标置换不变。

## 七轴实例：四个中心同时使用（[附录 YV](paper/woodnymph.tex)）

[按两个余数选出四个中心](Ternary/WoodnymphSample.lean)，总增益为 $16$，得到 [20 个普通盒和 112 个掩码盒](Ternary/WoodnymphActual.lean)。独立脚本对全部 32 个颜色类分别构造实际盒子，并逐一核对每类覆盖的 2187 个点。

## 严格超过所有原循环方案（[附录 YU](paper/longtailed.tex)）

[严格比较定理](Ternary/LongtailedCompare.lean)：对每个 $n\ge2^{26}$，新构造能给出一个盒数严格小于该维所有旧循环方案的二重覆盖。旧方案允许任意改变宽度，也允许初始填充。这个结论不是对所有覆盖的下界。

## 任意维数的平方根级相对超额上界（[附录 YT](paper/jackbird.tex)）

[构造性定理](Ternary/JackbirdUpper.lean)：对每个 $n\ge0$，存在恰有 $2^n+e$ 个盒子的二重覆盖，满足 $ne^2\le125^2\,4^n$。所以 $n\ge1$ 时 $f(n)\le(1+125/\sqrt n)2^n$。这是上界，不把 $f(n)\ge2^n$ 当作前提。

## 七档价格覆盖所有维数（[附录 YS](paper/cinereous.tex)）

[七次批量扩维](Ternary/CinereousLadder.lean) 用参数 $90,79,70,63,57,52,48,45$ 完成一次尺度加倍，保留中间各档的保证。[相邻尺度首尾相接](Ternary/CinereousBands.lean)，没有维数缺口。

## 从单一维数推广到全部足够大的维数（[附录 YR](paper/meadowpipit.tex)）

[先从所需维数倒扣本轮扩维开销](Ternary/MeadowpipitAdvance.lean)，再使用上轮对所有维数的保证。这样不需要任何整除条件；七轮后可以[把尺度加倍](Ternary/MeadowpipitRange.lean)。

## 每轮固定价格下的批量扩维（[附录 YQ](paper/browncap.tex)）

若 $16He\le x2^n$，且 $y\ge32,\ 4x+32\le5y$，则[用同一价格扩维](Ternary/BrowncapDiscount.lean) 共 $H/4$ 次后，[超额满足新预算](Ternary/BrowncapIterate.lean)，将参数从 $x$ 改为 $y$。

## 每个尺度都有可用的混合覆盖（[附录 YP](paper/snowbird.tex)）

[同一棵树](Ternary/SnowbirdTrees.lean) 同时满足支撑与增益约束。任给整数 $y\ge32$、$K=2^h$（$h\ge1$），[同一个实际构造](Ternary/SnowbirdPrices.lean) 满足 $16K^2b+(y-32)2^d\le yKr$，维数 $d\le591K$。

## 按树高分配坐标（[附录 YO](paper/kingrail.tex)）

令 $q_h=(h+3)(h+4)/2$，每个新根分配 $3q_h^2$ 个坐标。[总维数](Ternary/KingrailBlocks.lean) 至多 $591\cdot2^h$；[增益递推](Ternary/KingrailDensity.lean) 只用平均值，不假设整棵树的分支都能打开。

## 子树的平均增益（[附录 YN](paper/juniperwing.tex)）

[按根地址分层求和](Ternary/JuniperwingTable.lean)，得到[平均增益的增长因子](Ternary/JuniperwingCount.lean) 至少是根地址开放率的两倍。不需要假设筛选后的颜色类仍保持这个开放率。

## 选择净收益足够的同色中心（[附录 YM](paper/rubythroat.tex)）

按两种颜色余数分别筛选，全程扣除实际中心数的成本。任给非负整数 $p,t$，都可选出[一个混合覆盖](Ternary/RubythroatFind.lean) 满足 $pK^2 b+2t\,2^d\le 2(p+t)Kr$，其中 $K=2^h$、$h>0$。

## 从预留格到实际覆盖（[附录 YL](paper/wrenlet.tex)）

[逐个中心做替换](Ternary/WrenletGrowth.lean)，多保留一个普通盒。若共选 $b$ 个中心、总增益 $r$，则有 $b+r$ 个普通盒和 $2^d-r$ 个掩码盒。[扩维](Ternary/WrenletLift.lean) 把超额 $e$ 变为 $(2^d-r)e+b2^n$。

## 同时扣除整组预留格（[附录 YK](paper/stripehead.tex)）

从原划分扣除同色中心用到的全部格后，[剩余清单](Ternary/StripeheadReserve.lean) 同时保留了准确长度和逐点覆盖等式。

## 第二个余数少用一位，颜色总数减半（[附录 YJ](paper/queenbird.tex)）

两个同色中心都要用同一个格时，若它们在不同子树内移动，逐位比较会迫使两个起点相同。[联合不相交定理](Ternary/QueenbirdOrigins.lean) 因而保护整个预留集合，而不只保护第一步。

## 单个预留集合内的逐位控制（[附录 YI](paper/stumpbill.tex)）

[第一颜色](Ternary/StumpbillStrict.lean) 能检测是否发生变化，但不能判断改变了哪个子树。[逐位传递](Ternary/StumpbillSlope.lean) 在两棵树竞争同一格时提供了额外信息。

## 用两个余数比较左右子树（[附录 YH](paper/harlequin.tex)）

[逐位比较定理](Ternary/HarlequinCross.lean) 处理从两边进入同一格的情况。若只在同一侧变化，[截断再相加](Ternary/HarlequinParallel.lean) 只需要第二个余数的低 $h-1$ 位。

## 一棵树的全部预留格（[附录 YG](paper/maskedowl.tex)）

[组装分支](Ternary/MaskedowlNode.lean) 时，额外格只在一个子树内部继续改变。[完整性定理](Ternary/MaskedowlSeat.lean) 保证每个中心独立计算出的费用都能实现，且它自己不会重复使用格子。不同中心之间还需排除冲突。

## 一次分叉同时供给两个子树（[附录 YF](paper/helmetbird.tex)）

两个子树可以有不同的形状和费用。[联合替换](Ternary/HelmetbirdJoin.lean) 同时给出普通盒、剩余掩码和逐点覆盖恒等式，[清单](Ternary/HelmetbirdLedger.lean) 核对实际费用。

## 三块同时计数（[附录 YE](paper/greyshrike.tex)）

[乘积恒等式](Ternary/GreyshrikeProduct.lean) 保留列表中的重复出现次数。[三块划分](Ternary/GreyshrikeTriple.lean) 是其特例，下一步还需处理只在局部重新安排的盒子。

## 链上地址与可分叉格数（[附录 YD](paper/palehead.tex)）

[地址和后继](Ternary/PaleheadSites.lean) 直接对应原来的盒子。每一条非空链只有一个不能向下走的格，因而可以[合计可用格数](Ternary/PaleheadCount.lean)，而不必假设所有格都能分叉。

## 从最优划分中找可同时使用的分叉（[附录 YC](paper/reedtail.tex)）

每个非空链只有一个末端。用 [链长矩估计](Ternary/ReedtailChains.lean) 证明：在 $3q^2$ 个坐标上，至少 $1-1/q$ 的初始格有唯一的下一格。配对时，[两条新的普通盒分支](Ternary/ReedtailFork.lean) 分别保留了重新划分相邻掩码的能力。

## 无条件渐近下界提高到 $177/7$（[附录 YB](paper/papyrus.tex)）

[全维有限不等式](Ternary/PapyrusTransfer.lean) 推出
$$
\liminf_{d\to\infty}\frac{d f(d)}{2^d}\ge\frac{177}{7}=25+\frac27.
$$
[精确的有理数量词结论](Ternary/PapyrusBound.lean) 不对重窗口、分量或盒子结构加条件。有限阈值很大；该结果仍与原猜想差一个维数因子。

## 逐点余量与直径预算的联合估计（[附录 YA](paper/rosewing.tex)）

[两类互斥的定价](Ternary/RosewingWeights.lean) 共用一次直径预算。求和后仍保留每条线的平方余量，得到[局部证书](Ternary/RosewingField.lean)。

## 逐线抵消两个扩展的费用（[附录 XZ](paper/alula.tex)）

[整数平方恒等式](Ternary/AlulaCentring.lean) 允许正负剖面。[逐点求和](Ternary/AlulaPool.lean) 保留各线剖面和的平方作为非负余量。

## 相同方向也纳入求和（[附录 XY](paper/greaterwing.tex)）

[重合指标的代价](Ternary/GreaterwingDiagonal.lean) 只用二轴页面质量与一条线的和。[全部三元组求和](Ternary/GreaterwingIntegrate.lean) 使两个扩展方向可独立取遍整个方向集。

## 无重数上限的联合能量（[附录 XX](paper/bobwhite.tex)）

[三轴定理](Ternary/BobwhiteGrid.lean) 只要求每个位置的重数为偶数。[实际窗口上的结论](Ternary/BobwhiteWindow.lean) 保留同一份盒族在三个方向上的取值。

## 小质量三轴枚举（[附录 XW](paper/batbird.tex)）

[零键与其余十五键](Ternary/BatbirdCorner.lean) 分开核验。[完整分支证明](Ternary/BatbirdPass.lean) 覆盖总长度不超过八的全部 41 组排序长度，无需把 Python 输出作为前提。

## 三轴联合测试中的额外平方项（[附录 XV](paper/tricolour.tex)）

保留同一条线在两个方向上的质量差，分别处理[总质量至少九](Ternary/TricolourScores.lean)和[小质量排序](Ternary/TricolourInspect.lean)。

## 总质量至少九时的三页合计（[附录 XU](paper/bricktail.tex)）

[大页面的精确公式](Ternary/BricktailAffine.lean) 把问题压缩到有限个长度三元组。[三页合计定理](Ternary/BricktailTriple.lean) 保留三个页面共同的奇偶矩阵。

## 按页面空位数细分价格（[附录 XT](paper/dovelet.tex)）

对同一个奇偶矩阵下的两个省略列表，用页面空位数区分相同线和的局部结构。[无序归约](Ternary/DoveletLift.lean) 和 [十六组检验](Ternary/DoveletCases.lean) 均由 Lean 证明。

## 同一条线的两个扩展（[附录 XS](paper/stiltfinch.tex)）

用三组整数给不同扩展的质量定价。[逐点恒等式](Ternary/StiltfinchPricing.lean) 保留负项，[页面定价](Ternary/StiltfinchPage.lean) 与字母重排无关。

## 任意维取等族的最小局部宽度恰好为二（[附录 XR](paper/barbtail.tex)）

哪怕重新分组、重选标签并改变顺序，中心与一片叶子的先后顺序也只有两种，分别迫使违反单向包含或出现两个不同模式。[最小局部宽度为二](Ternary/BarbtailOptimal.lean)，而全局最小标签数为 $2^r+1$。

## 重选标签也不能使相交影子的可动集合相同（[附录 XQ](paper/daggerbill.tex)）

中心和一片叶子的末四位由实际盒子强制。辅助侧即使改为自由槽，标记集合也只能扩大。因此[两影子始终相交且可动坐标集不同](Ternary/DaggerbillRelabel.lean)。

## 任意重分组、重选标签和重排坐标都过不了旧后缀检验（[附录 XP](paper/ashwing.tex)）

两类冲突列各至少两个。只要原普通盒类型都还在，[任意偶数分组及其标签都无法通过原来的统一后缀检验](Ternary/AshwingRobust.lean)。这回分离的是实际取等覆盖，不再只是预先给定的抽象标签表。

## 强制末四位的三个模式（[附录 XO](paper/feathertail.tex)）

中心的两个实际普通盒在末四位全部不同，两翼各有两处不同与两处固定单元素侧。因此[任何逐组拟合的标签](Ternary/FeathertailPaths.lean)在末四位分别只能是 AAAA、AAss、ssAA。

## 换掩码、换分组也不能拆散一个原组（[附录 XN](paper/blueplume.tex)）

只要求新的混合覆盖仍包含每一种原普通盒，且新分组逐组为偶数。两个相交盒子必须归到同一组。因此[原组能用新标签中的一个整体解释](Ternary/BlueplumeRegroup.lean)，不仅是逐盒解释。

## 即使逐盒重新选择，也需要指数多个标签（[附录 XM](paper/peregrinus.tex)）

每个实际盒子唯一确定放开所有双元素侧之后的模式。每一种模式都在构造中实际出现，所以[最少需要 $2^r+1$ 个标签](Ternary/PeregrinusRequired.lean)，并非原先选了冗余的表示。

## 局部宽度仅为二时界已取等（[附录 XL](paper/pearleye.tex)）

中心在影子图中有 $2^r$ 个后邻居，却在每个面上只碰到一个。任意 $r$ [都通过宽度二的判定器](Ternary/PearleyeCheck.lean)，说明宽度四定理中 $b$ 的系数不能再提高。

## 标记影子组成一个连通星图（[附录 XK](paper/flamefinch.tex)）

每个叶子影子都与中心相交，但叶子互不相交。中心有四个可动位置，每个叶子只有两个。[全体影子连通](Ternary/FlamefinchStar.lean)，而且放开固定双元素侧后仍有 $1+2^r$ 个不同标签。

## 任意辅助维数的精确取等覆盖（[附录 XJ](paper/greycap.tex)）

令 $d=4+r$。构造有 $b=1+2^r$ 个非空组，普通盒 $6+4\cdot2^r$ 个，掩码 $13\cdot2^r-5$ 个。[总费用正好是 $2^d+b$](Ternary/GreycapEquality.lean)，不仅是一个抽象计数例子。

## 两翼使用另一种辅助坐标二分（[附录 XI](paper/bluebreast.tex)）

用 $\{0\}$ 与 $\{1,2\}$ 形成 $2^r$ 个格子，每个格子放一个四盒组和八个掩码。两种二分不同，但[逐点重数恒等式仍成立](Ternary/BluebreastBalance.lean)。

## 任意辅助维数只保留一个中心普通组（[附录 XH](paper/greenbreast.tex)）

用 $\{0,1\}$ 与 $\{2\}$ 二分每个辅助坐标。仅在全部落在前一侧的格子里保留中心普通组，其余用掩码。[总费用恰好多一](Ternary/GreenbreastReplace.lean)。

## 添加辅助坐标（[附录 XG](paper/leafbirdtail.tex)）

给整组盒子和标签添加同一个前置侧，[点重数乘以该侧的指示函数](Ternary/LeafbirdtailPrepend.lean)。这允许主体与两翼在同一辅助坐标上使用不同的二分。

## 构造取等族的四维替换单元（[附录 XF](paper/sootywing.tex)）

对 81 个点[逐点用 Lean 内核验证](Ternary/SootywingTiles.lean)，六个普通盒可以替换为五个掩码。两翼可独立选一侧使用普通组，另一侧由掩码和公共余项补足。

## 局部宽度判定器（[附录 XE](paper/thrushlet.tex)）

[Thrushlet.test](Ternary/ThrushletCertificate.lean) 对指定顺序精确检查单向包含与局部宽度。固定门槛时，时间为维数与标签数的多项式。判定失败不表示下界失败。

## 不枚举所有窗口的联合宽度判定（[附录 XD](paper/kitefinch.tex)）

深度只由给定门槛决定。每次挑一个标签、删去其整个模式，最终检查所挑标签能否在同一面同时可达。[搜索与宽度判据等价](Ternary/KitefinchWidth.lean)。

## 一次删去整个投影类别（[附录 XC](paper/lancebill.tex)）

对固定面，挑一个可达标签，删去所有同模式标签，所需名额恰好少一个。[等价递归](Ternary/LancebillEliminate.lean)允许重复标签，不会把不同面上的模式混合比较。

## 同面可达不要求同一点相交（[附录 XB](paper/rufftail.tex)）

同一面要能碰到多组影子，只需在外部坐标有共同允许的符号。面内见证位置可以不同。[判定器](Ternary/RufftailSimultaneous.lean)不需要枚举背景。

## 局部宽度四与五，标签总数不限（[附录 XA](paper/rockpigeon.tex)）

若相交时后者可动坐标包含于前者，在每个当前面只数剩余标签限制到该面后的不同单元素模式。局部宽度至多 4 则 $n\ge2^d+b$，至多 5 则 $5n\ge5\cdot 2^d+2b$，有普通组时都[严格超过阈值](Ternary/RockpigeonSurplus.lean)。

## 按顺序删掉已经处理过的标签（[附录 WZ](paper/bronzewing.tex)）

只检查当前及后续标签。先前标签在已分配给当前锚点的整面上都不可能出现，[剩余标签的可动坐标自动落在当前面内](Ternary/BronzewingContainment.lean)。

## 定价锚点与实际组标签分离（[附录 WY](paper/sharpwing.tex)）

用于切分窗口的锚点不必是实际组标签。只需覆盖全部标记影子，在未被先前锚点接管的面上检查投影条件，便得到[全局不等式](Ternary/SharpwingAtlas.lean)。

## 四标签与五标签在每个面上的统一费率（[附录 WX](paper/pygmyowl.tex)）

先用[窗口测试推出填充条件](Ternary/PygmyowlTags.lean)，再按投影后实际非空组数分别处理。四个标签能逐组计入 1，五个标签能[逐组计入 2/5](Ternary/PygmyowlCredit.lean)，不再对每个小面一律扣掉 3。

## 每个面可以使用不同的局部类别（[附录 WW](paper/kingquail.tex)）

整组投影或整组丢弃，同时[复现三项统计](Ternary/KingquailRecover.lean)。只要当前面的投影类别支持所选费率，[就可逐面定价](Ternary/KingquailFace.lean)，不要求投影仍满足精确混合覆盖方程。

## 每个非空组的分数盈余（[附录 WV](paper/hookbill.tex)）

如果不同面都能按同一比例支付首盒标记，就能[在全局按此比例给每组计入盈余](Ternary/HookbillRate.lean)。比较时仍逐个统计实际盒子的标记。

## 只要求单向包含的影子拼接（[附录 WU](paper/blackspur.tex)）

两个标记影子相交时，只要求后者可动坐标包含于前者。按先后顺序去掉已定价部分，[剩余区域仍按整面拼接](Ternary/BlackspurRegion.lean)，不再要求相交时两个坐标集完全相同。

## 保留更多坐标的投影（[附录 WT](paper/silvercap.tex)）

只要一个面碰到某组的标记影子，并且保留了该组的全部可动坐标，就能[整组投影](Ternary/SilvercapEntry.lean)，同时保留第二位、标记总数和首盒标记。组在原影子中的活跃状态可以随面内位置改变。

## 重窗较稀时，指数降至四分之三（[附录 WS](paper/whistlingduck.tex)）

对任意维双覆盖，若 $H=O(M/d^{3/2})$，则 $m=\Omega(2^d/d^{3/4})$。特别地，没有重窗时 $m\ge2^d/(7d^{3/4})$。反过来若 $W\ge14d^{3/4}M$，必有 $W^4\le16d^9H^4$。[Lean 中的整数证明](Ternary/WhistlingduckSparse.lean)不使用浮点数或实数开方。无条件的 $4H\le M$ 不足以代入稀疏条件。

## 第四根两侧取整的任意维不等式（[附录 WR](paper/snowcrest.tex)）

当 $Q^4\le d<(Q+1)^4$ 时，[所有精确双覆盖](Ternary/SnowcrestFine.lean)都满足 $(Q+1)^3W\le 7(Q+1)^3Q^3M+d^3H$。分别向下、向上取整，不额外放大重窗项。

## 把两端的费用放在同一尺度上（[附录 WQ](paper/siberianjay.tex)）

取容限 $7Q$、线价阈值 $36Q^3$ 后，[列权重总和](Ternary/SiberianjayArrival.lean)和[加权需求](Ternary/SiberianjayBalance.lean)分别得到上界。重窗项保留维数的四次方，避免后面开方取整时损失常数。

## 用三个截断度数给出反向估计（[附录 WP](paper/orangebreast.tex)）

[一条线有一个度数足够大的子窗](Ternary/OrangebreastSiblings.lean)时，它能支付全部三个截断度数。小度数窗则按原价计数，由此得到[需求总量下界](Ternary/OrangebreastNeeded.lean)。

## 每个收入只转给一个源（[附录 WO](paper/lightwing.tex)）

固定字母以后，一条线上恰有一个发出该字母的源。用[单源转账](Ternary/LightwingPickup.lean)接回全部好项，不需为两个可能的换色位置再乘二。另有[源端总费用](Ternary/LightwingDemand.lean)。

## 统一结算源端和到达端的例外（[附录 WN](paper/goosefinch.tex)）

[到达端](Ternary/GoosefinchDepth.lean)把第四轴的真实线价移到重窗上计费，[源端](Ternary/GoosefinchPairs.lean)把两个方向的例外费用控制在 $7dM+16d^2H$。

## 用两段不等式控制所有列（[附录 WM](paper/screamer.tex)）

[三次式的两段估计](Ternary/ScreamerTangent.lean)使右侧的例外费用只乘一次自由参数，而不乘最大的列和。对窗口、字母求和得到[总收入上界](Ternary/ScreamerArrivals.lean)。

## 每个失败的三元组只需支付一次比较（[附录 WL](paper/capercaillie.tex)）

把列权重和的[三次矩](Ternary/CapercaillieMoment.lean)拆成共同列和单对费用。深度超标时保留一个真实线价，另外用[共同列宽度](Ternary/CapercaillieTotal.lean)控制好项。

## 三个方向同时开线的上限（[附录 WK](paper/ridgetop.tex)）

固定目标窗、一个源字母和容限 $q$。每个移动方向是一行，每个出现缺口的方向是一列。对三行，满足源位置和目标位置两种费用限制的[共同列至多 $6q$ 个](Ternary/RidgetopWidth.lean)。证明只需选定一个共同列；若另一列对六项费用都没有贡献，三个扇中[至少两个同向](Ternary/RidgetopThrice.lean)，与碰撞定理矛盾。

## 先删除未知的交线（[附录 WJ](paper/redcrest.tex)）

两个扇在同一有序方向对上相遇时，不能直接假定交线无标记。只保留在两个移动方向中[至少漏掉一个中心字母](Ternary/RedcrestScreen.lean)的相关盒子，两张面的其余标记[仍然齐全](Ternary/RedcrestFaces.lean)，因而得到与原方法费用相同的[碰撞定理](Ternary/RedcrestClash.lean)，但对源位置的要求更弱。

## 追踪满线上的实际盒子（[附录 WI](paper/bluehood.tex)）

每个在源满线上留下标记的盒子[至少能回到一条中心线](Ternary/BluehoodVisibility.lean)，否则它会填上二维面的洞。由此可证它[一定漏掉移动方向的目标字母](Ternary/BluehoodOmission.lean)，所以同一批盒子可同时在另两个字母处计数。

## 从三个二维面得到有向扇（[附录 WH](paper/olivewing.tex)）

在同一条有收据的线上，两个不同字母处[必有一个共同标记盒](Ternary/OlivewingBridge.lean)。当两个方向在同一次移动后出现空位时，三个二维面的检验就能[选定一条满线](Ternary/OlivewingFan.lean)，不再要求移动涉及的整个三维面干净且轻。

## 用一个实际盒子决定方向（[附录 WG](paper/moorhen.tex)）

只看源窗处两个有收据的方向。若这个二维面干净且每窗至多两次标记，[唯一的洞](Ternary/MoorhenPuncture.lean)避开两条中心线；若一个实际盒子漏掉两个字母 $a,b$，则对应的行、列中[至少有一条满线](Ternary/MoorhenOrient.lean)。这里不要求整个三维面干净。

## 恢复原来的稀疏范围（[附录 WF](paper/tawnyeye.tex)）

对任意精确双覆盖，[无条件](Ternary/TawnyeyeTrade.lean)有 $W^5\le2d^4M^5+16d^5M^4H$。因此在原来的条件 $dH\le aM$ 下，[新下界](Ternary/TawnyeyeSparse.lean)为 $(2^d)^5\le(2+16a)d^4m^5$。反过来，若 $dm\le u2^d$ 且 $d\ge4u^5$，则 $M\le32u^5H$；这里 $u$ 为非负整数。仍未排除重窗占标记总量固定比例的情形。

## 取整和重窗平方项（[附录 WE](paper/lackey.tex)）

用已有的 $20W\le(d+80)M$ 同时限制[三个整数阈值](Ternary/LackeyRound.lean)。把含 $H^2$ 的误差[压回线性项](Ternary/LackeyAbsorb.lean)后，[大、小两个范围](Ternary/LackeyCancel.lean)都得到同一形式的不等式。

## 把损失放到阈值里（[附录 WD](paper/yellowwing.tex)）

设 $9t\le8s,\ 11s\le8r$。将低度数部分与高位截断分开，[整线价格](Ternary/YellowwingTogether.lean)足以支付阈值为 $s$ 的完整截断量。对 $128M\le W$ 取 $t=\lfloor6W/M\rfloor$，[新的切线估计](Ternary/YellowwingEnvelope.lean)给出 $106dW^3\le M^2 S_*$。

## 在两次开线相遇时保留后一个价格（[附录 WC](paper/topknot.tex)）

四轴面有重窗时，对两次支付分别使用上界 $d$ 和 $b_l$；无重窗时保留原来的三指标费用。由[分情况计价](Ternary/TopknotCross.lean)得[第二矩估计](Ternary/TopknotFlow.lean)，重窗项从 $256d^6H$ 降到 $256(r+2)d^5H$（当 $r+2<d$）。

## 只按最后一个方向截断（[附录 WB](paper/tangara.tex)）

[移动到开线位置](Ternary/TangaraClip.lean)只改动最后一个坐标，整条线的价格因此保持不变。将第三个方向作为定价方向，[第一矩估计](Ternary/TangaraOrdered.lean)中重窗项从 $128d^4H$ 改为 $128(r+2)d^3H$，需求项改用前一节的 $S_*$。

## 用三个子窗收回定价损失（[附录 WA](paper/grayhood.tex)）

对任意三个子窗的度数 $a,b,c$，令 $B=\max(a,b,c)$，有 $8B(a+b+c)\le11(a^2+b^2+c^2)$。因此最拥挤的子窗决定价格后，[三者合计](Ternary/GrayhoodSiblings.lean)仍保住至少 $8/11$ 的截断量；[汇总](Ternary/GrayhoodThreshold.lean)得到 $58dW^3\le M^2 S_*$（$64M\le W$，取 $r=\lfloor5W/M\rfloor$）。

## 在重窗一端结算整条线（[附录 VZ](paper/tigerfinch.tex)）

三个字母子窗和星号父窗使用同一个[整线价格](Ternary/TigerfinchCrest.lean)，按三个子窗中的最大度数定价。即使各方向混有星号，[总价](Ternary/TigerfinchReserve.lean)仍不超过 $(r+2)d$，因此[重窗费用](Ternary/TigerfinchPanel.lean)可在重窗一端先求和，而非按所有原位置逐个收取。

## 少重窗时的四分之五指数（[附录 VY](paper/bluecap.tex)）

记 $W=4^d,\ M=2^dm$，有至少四次标记的窗口数为 $H$。[无条件不等式](Ternary/BluecapTrade.lean) $W^6\le2d^4WM^5+6d^6M^5H$ 给出[推论](Ternary/BluecapDensity.lean)：若 $d^2H\le aW$，则 $(2^d)^5\le (2+6a)d^4m^5$；反过来，若 $4d^4m^5\le(2^d)^5$，则 $3d^2H\ge W$。

## 按实际度数取整（[附录 VX](paper/cloudfinch.tex)）

同一套[分段整数权重](Ternary/CloudfinchTangent.lean)同时用于传递和碰撞计数。若 $64M\le W$，在阈值 $r=\lfloor5W/M\rfloor$ 处有[加权需求下界](Ternary/CloudfinchThreshold.lean) $80d W^3\le M^2 S$。

## 先求和再收取三轴费用（[附录 VW](paper/topaza.tex)）

[同一窗口的开线费用平方和](Ternary/TopazaSquare.lean)至多为 $50 R d^4 M+256 d^6 H$。先对异常项中没有出现的坐标应用[联合预算](Ternary/TopazaPack.lean)，再汇总异常。

## 按实际请求数调整价格（[附录 VV](paper/whiskerwing.tex)）

将每个位置的权重乘以它的请求数后统一封顶。这样在[两个横向方向中任选一个求和](Ternary/WhiskerwingPurse.lean)，都能控制总费用。配合[加权三次矩](Ternary/WhiskerwingCubic.lean)，可以在后续计数时不再把每个横向方向都按最高价结算。

## 四轴碰撞只需按三轴计费（[附录 VU](paper/specklewing.tex)）

当两个开线记录共用中心和有序轴对时，要么四轴区域有重窗，要么出现[只涉及三个轴的异常项](Ternary/SpecklewingWash.lean)。[八个省略字组成的局部例子](Ternary/SpecklewingInterior.lean)说明只检查经过中心的平面会漏掉内部重窗。

## 把开线记录留在仍有标记的位置（[附录 VT](paper/violetcap.tex)）

每个符合条件的三轴匹配，只改变一个字母就能得到仍携带原请求的[中心位置](Ternary/VioletcapAdvance.lean)。固定中心和有序轴对后，不同第三轴使用的缺失字母[必然相同](Ternary/VioletcapAgree.lean)。

## 两平面的交线障碍（[附录 VS](paper/whiteneck.tex)）

两个相交平面各有十二次标记、交线全空时，只要在平面上出现的盒子都是三轴双元素侧，就至少要有 48 次标记。但如果每个位置至多两次，最多只有 44 次。[形式证明](Ternary/WhiteneckExposed.lean) 不要求删盒后的内部位置保持偶数。

## 删去一批窗口后仍有九轴强连通源集（[附录 VR](paper/barbthroat.tex)）

压力图宽度不超过 8 时，[十至十二维下界](Ternary/BarbthroatFloors.lean) 改进为 **1058、2082、4115**。若 m≤2^d，则删除费用 2^(d−7)q+w 分别低于 126、234、151 时，无论如何选择剩余压力方向，[仍有至少九轴的强连通源集](Ternary/BarbthroatDeletion.lean)。特别是十二维允许任意删掉 150 个窗口。

## 一到八轴源集共用一组删除价格（[附录 VQ](paper/variedwing.tex)）

十维起令 k=d−8。如果删去 q 个乘积标记的窗口和 w 个单独的窗口后，某种压力方向选择仍有至多八轴的源集，则 [2^k(m+2q)+2w≥248·4^k+29·3^k，且 2^k(m+2q)+w≥247·4^k+30·3^k](Ternary/VariedwingRobust.lean)。若源集至多七轴，第一式也能只收 w。

## 八维放宽下界继续提高到 248（[附录 VP](paper/ridgetail.tex)）

假设只有 247 个盒，[每一行都由整数倍相加和取整](Ternary/RidgetailSqueeze.lean) 得到，先推出点盒数为零，再加入 2x₁+x₂≥16，最后迫使四阶盒数同时 ≤45 和 ≥46。因此[不要求覆盖点窗口仍须至少 248 盒](Ternary/RidgetailBound.lean)。搜索程序只用于寻找系数，Lean 不调用优化器。

## 八维分层不等式的整数版本（[附录 VO](paper/redcap.tex)）

保留[六层价格](Ternary/RedcapLow.lean) 的各自整数不等式，而不先取一个加权和。轮廓 (0,7,1,49,41,63,42,23,21) 能通过这些价格和总宽度检验，却违反了上一节来自空方向的新约束。

## 沿没有线盒的方向同时计费（[附录 VN](paper/shama.tex)）

一般 r≥2 维，没有点盒时，记一阶和二阶盒数为 b,c。对所有 b+2p≤10 的非负整数 p，都有 [2rp≤4c+pb](Ternary/ShamaBlank.lean)。关键是没被线盒使用的方向上，三张切片都没有点盒，因此各需至少三条线。[八维推论](Ternary/ShamaPrice.lean)：2b+c≥16；b≥8 时至少 18。

## 压力图八轴情形推进到十二维（[附录 VM](paper/sunlark.tex)）

若压力图的每个强连通分量至多八轴，十、十一、十二维所需盒数分别[至少为 1056、2078、4104](Ternary/SunlarkNine.lean)。特别是十二维若不超过 4096 盒，就必须有至少九轴的强连通源集。更一般地，d=8+k≥10 时，只要删去 q 个乘积标记的窗口后存在至多八轴源集，就有 [2^k(m+2q)≥247·4^k+30·3^k](Ternary/SunlarkWidth.lean)。十三维该式只给 8132，尚未达到 8192。这是压力图结论，并非无条件的任意维证明。

## 压力图的源集需要多少删除费用（[附录 VL](paper/whitetail.tex)）

在各未标记窗口任选一个受压方向，指向所有其他星号轴。删除 q 个乘积的标记窗口，另删 w 个窗口后，若仍有 2 至 7 个顶点的无入边源集且 w=0，则 [128(m+2q)≥133·2^d](Ternary/WhitetailSources.lean)。十二维 m≤4096 时，要产生八轴源集必须有 [16q+w≥63](Ternary/WhitetailEight.lean)。这是压力图，而不是投影活跃图。

## 五至八维的星号下界联动（[附录 VK](paper/chattybird.tex)）

四维新下界代入同一套递推后，[五至八维下界](Ternary/ChattybirdLift.lean) 从 37、69、129、241 提到 **39、72、133、247**。这是无需覆盖点窗口的放宽条件；[精确双覆盖下界](Ternary/ChattybirdTable.lean) 与这些数字不能直接相加。

## 四维放宽覆盖要求后仍至少 21 盒（[附录 VJ](paper/slimbill.tex)）

在任意正维，没有点盒就能找到一个方向，使[三个切片都含点盒](Ternary/SlimbillCut.lean)。对四维 20 盒假设，记满阶盒数为 e。沿这个方向应用三维新定理可得 2e+657≤5W，而 W≤128+e、W≤133，矛盾。[四维下界 21](Ternary/SlimbillBound.lean) 现在不要求点窗口被覆盖；不是把原四维最小值再次提高。

## 四维 20 盒的切片余量至多为一（[附录 VI](paper/antvireo.tex)）

假设满足星号条件的四维列表只有 20 个盒，[三个深度的价格](Ternary/AntvireoLayer.lean) 迫使它没有点盒，且[十二个切片的总宽度](Ternary/AntvireoWidth.lean) W 只能为 132 或 133。满阶盒数至少为 W−128。

## 含点盒的三维最小列表至多一个满阶盒（[附录 VH](paper/blacktop.tex)）

三维星号条件下，只要存在点盒，就有 [t+54≤5m](Ternary/BlacktopPointed.lean)。当 m=11 时至多有一个满阶盒。关键是两张切片都需要平行于 k 的三条线，单看切片上界允许 3+3，但两张切片[合计所用的原始盒](Ternary/BlacktopDemand.lean) 只能提供 6−bₖ<6 条线。

## 互补方向上的实际容量（[附录 VG](paper/lyrebirdfinch.tex)）

在有两个点盒的 11 盒三维列表中，令 pᵢⱼ 表示只在 i,j 两轴使用双元素侧的盒数。[切 i 后 j 方向的线数](Ternary/LyrebirdfinchCap.lean) 在每张切片中至多为 bⱼ+pᵢⱼ=20−Wₖ−bᵢ。由于[无点切片必须有一个方向含至少三条线](Ternary/LyrebirdfinchFork.lean)，宽度达到 18 的 k 轴就能排除由 j 方向满足该要求。

## 三维极端轮廓的方向选择（[附录 VF](paper/buntingbird.tex)）

假如 11 个盒中有点盒且至少两个满阶盒，则[点盒恰有两个](Ternary/BuntingbirdMass.lean)，并且[可选三个互异方向](Ternary/BuntingbirdOrientation.lean)：bᵢ≤1，Wₖ≥18，而 Wⱼ=17 时必有 bᵢ=0、bₖ>0。这种选法让一个方向的宽度限制另一个方向的可用盒数。

## 宽度 17 时复用同一张最小切片（[附录 VE](paper/redpollfinch.tex)）

三维有满阶盒时每个方向的三切片总盒数至少为 17。若总盒数为 11，某个方向恰有宽度 17，则[同一张五盒切片](Ternary/RedpollfinchPrice.lean) 同时给出 4t≤2+3a+2b 和 t+2bᵢ≤b+1。因而 t≥b 时这个方向没有一阶盒。

## 三维星号条件下的满阶上界（[附录 VD](paper/brushtail.tex)）

三维四个阶数的盒数记作 a,b,c,t。[三组定价](Ternary/BrushtailPrice.lean) 给出任意大小 m 都有 t≤m−6；当 m=11 时还有 9a+4b≤36 和 t≤1+a+b。这没有使用精确双覆盖才有的体积等式。

## 同一支撑表在三张切片之间的传递（[附录 VC](paper/sapayoa.tex)）

对任意盒列表，沿方向 i 双元素侧的 k 阶盒数记为 u(i,k)。[三个切片的 k 阶盒总数](Ternary/SapayoaSlices.lean) 等于 x(k)−u(i,k)+2u(i,k+1)，单个切片的上界则把系数 2 换成 1。[满阶盒](Ternary/SapayoaTop.lean) 在每个方向必定贡献两次。这里按出现次数计，即使投影重合也不能漏计。

## 无点盒时的平行线要求（[附录 VB](paper/xenicus.tex)）

只要求普通盒在每点的重数为偶数，并在没有标记的非点窗口内有压力方向，不要求每点都被覆盖。没有点盒时必有一个方向承载至少三个线盒，且该方向线盒数为奇数。[角点](Ternary/XenicusCorner.lean) · [平行线](Ternary/XenicusVacancy.lean) · [最小二维切片](Ternary/XenicusSquare.lean)

## 能通过新检验但没有共同列序的三模板（[附录 VA](paper/xenops.tex)）

前七列就能让三个模板的标记区域两两不交，同时保证任何列序都过不了旧的后缀检验。此后可以任意、独立地追加等长模板，费用仍至少为 `2^d+b`，其中 b 是非空组数。这里比较的是给定模板，不排除某个具体覆盖能换一种分组。[模板](Ternary/XenopsPattern.lean) · [任意后缀定理](Ternary/XenopsSplit.lean)

## 无论怎样重排列都无法兼容（[附录 UZ](paper/forestking.tex)）

若 E、F 同时自由而 G 固定的列和 G、F 同时自由而 E 固定的列各至少两列，则任何列序都不能让这三个给定模板通过旧的后缀判据。两个方向中先出现第二次的那一个要求剩余后缀完全相同，但另一个方向还要再出现一次。[扫描不等式](Ternary/ForestkingOrder.lean) · [重排不变性](Ternary/ForestkingColumns.lean)

## 直接检查模板兼容性（[附录 UY](paper/paintedwing.tex)）

逐列测试两个模板是否有共同符号。只要某一列没有公共符号就不相交；否则必须逐列比较哪些坐标自由。无需枚举所有窗口。[逐列判定](Ternary/PaintedwingTouch.lean) · [可执行检查器](Ternary/PaintedwingCheck.lean)

## 任意数量单元素侧的局部合并定理（[附录 UX](paper/bluebird.tex)）

若每组删去固定列后满足有序进位条件，且标记区域相交时两组自由坐标集相同，则 `n≥2^d+b`。单元素侧的个数不限；仍须检查标记区域的相交条件，实际点集不交本身并不够。[区域外](Ternary/BluebirdOutside.lean) · [主定理](Ternary/BluebirdGroups.lean)

## 整组投影或整组消失（[附录 UW](paper/russetwing.tex)）

活动组直接投影全部盒子，未活动组用空列表。自由列不一定全部为双元素侧：只需删去固定列后的组具有有序进位性质，全双元素侧只是一个充分条件。[投影](Ternary/RussetwingActive.lean) · [两种状态](Ternary/RussetwingInactive.lean)

## 不要求投影后仍为混合覆盖的局部证书（[附录 UV](paper/silveryeye.tex)）

把每个普通组的第二位、盒子标记总数和指定盒的标记同时传到低维，并验证有序进位条件即可。不同投影组可以相交，投影掩码也可以重复。[三项转移](Ternary/SilveryeyeTransfer.lean) · [充分条件](Ternary/SilveryeyeSufficient.lean)

## 把每组的一单位加价放到实际盒子上（[附录 UU](paper/pinkwing.tex)）

每个窗口先要求一单位，再按各组首个普通盒子的标记追加需求。所有盒子的标记总数足够支付该需求，当且仅当 `n≥2^d+b`，其中 `b` 为非空组数。局部投影会保留这一个指定的实际见证。[需求定义](Ternary/PinkwingFlag.lean) · [计数等价](Ternary/PinkwingBudget.lean)

## 只在确有重叠时要求坐标集相同（[附录 UT](paper/goldenthroat.tex)）

按任意顺序把每个窗口分给首个包含它的标记区域。若有交集的两个区域使用相同的自由坐标，剩余区域仍由完整坐标面组成。因此各局部求和式可相加，不会重复利用窗口。[重叠检验](Ternary/GoldenthroatOverlap.lean) · [合并定理](Ternary/GoldenthroatGlue.lean)

## 在整张坐标面组成的区域内求和（[附录 US](paper/monarchfly.tex)）

保留坐标的任意替换若不改变区域归属，就可将每张坐标面的不等式合并。重叠区域要先分开，不能把重复窗口的收入算两次。[逐坐标归纳](Ternary/MonarchflyIntegral.lean) · [限制求和](Ternary/MonarchflyDomains.lean)

## 在不同坐标面上传递第二位（[附录 UR](paper/hihi.tex)）

先选一个激活背景，证明投影后的组仍是偶重组；区域外的迹总量则是两个偶数的乘积，故第二位为零。区域内普通标记与第二位都使用完整的投影列表。[第二位](Ternary/HihiBits.lean) · [普通标记](Ternary/HihiMarks.lean)

## 逐组提出公共的固定槽因子（[附录 UQ](paper/bandbird.tex)）

组内固定位置的迹体积因子相同，能够从整个迹总量中提出。在标记区域内该因子为一；区域外为偶数，但未必为零。[公共因子](Ternary/BandbirdSlots.lean) · [迹总量](Ternary/BandbirdVolume.lean)

## 任意坐标面上的掩码价格（[附录 UP](paper/fairyfly.tex)）

在其余符号固定的窗口面上，先筛出固定槽迹体积为奇数的掩码，再投影至自由坐标。每个保留的掩码恰支付 `2^k`，重复盒依次计数，不要求投影后仍然不交。[体积分解](Ternary/FairyflyFactor.lean) · [总价格](Ternary/FairyflyMass.lean)

## 带星号的标记区域（[附录 UO](paper/ravenhawk.tex)）

固定单元素槽除了自己的字母还允许星号。每组可选不同的自由坐标集，在相应标记区域内变动这些坐标，成员资格不变。[坐标集](Ternary/RavenhawkFrame.lean) · [区域](Ternary/RavenhawkShadow.lean)

## 任意多、任意大的单单元素侧团分量（[附录 UN](paper/brushturkey.tex)）

若每个普通盒至多有一个单元素侧，普通盒相交图的每个连通分量都是团，那么混合费用至少为 `2^d`，普通盒非空时至少为 `2^d+1`。团数及每团盒数不设上限，掩码不设限制。仍未解决任意非团分量和多单元素侧的情形。[分量归约](Ternary/BrushturkeyComponents.lean) · [最终定理](Ternary/BrushturkeyBound.lean)

## 从真实混合覆盖推出全局补偿（[附录 UM](paper/prinia.tex)）

普通盒分成非空偶重组，各组每列或全为双元素侧，或为共同的单元素侧。若每个普通盒至多有一个单元素侧，真实点重数强制不同组分离。无需假设各组共用坐标顺序，掩码仍然任意。[组间不交](Ternary/PriniaApart.lean) · [混合下界](Ternary/PriniaPanels.lean)

## 两个实际见证强制条带分离（[附录 UL](paper/potoobird.tex)）

若两条带相交，从第一组选出一个盒子命中第二组唯一可能的单元素侧，再反向独立选择另一个盒子。剩余列都是两个双元素侧，必相交，故这两个实际盒子相交。不需要两组单元素侧同轴或同色。[选择](Ternary/PotoobirdDemand.lean) · [自动分离](Ternary/PotoobirdMeet.lean)

## 把共同双元素侧也固定下来（[附录 UK](paper/rufouswing.tex)）

对每一组，固定所有常量列，其余列必由双元素侧组成且合起来覆盖三个字母。每个盒子的单元素侧数由模板精确记录。这里不假设任意多个自由列上的指定字母都能同时命中。[构造条件](Ternary/RufouswingSlot.lean) · [存在性](Ternary/RufouswingTight.lean)

## 分离条带的全局补偿恒等式（[附录 UJ](paper/sparrowlark.tex)）

令 `b` 为组数，`b₀,m₀` 分别为全双元素组数及掩码数，`n` 为混合费用。若每组至多一个固定单元素槽，则 `n+1≥2^d+b+b₀+m₀`。对任意多单元素槽的分离族，给出了保留额外费用的精确等式。[全局计数](Ternary/SparrowlarkBudget.lean) · [守恒式](Ternary/SparrowlarkConservation.lean)

## 不再给组大小设上限（[附录 UI](paper/goshawk.tex)）

全局奇星定价和局部条带守恒式相加后，整个 `β(C)` 消去，不需要按盒数枚举奇偶质量。只有至少两个固定单元素侧时，局部盈余的系数才会超过二。[单组](Ternary/GoshawkItem.lean) · [任意子族](Ternary/GoshawkAccounts.lean)

## 零个与正数个固定单元素侧的区别（[附录 UH](paper/mannikin.tex)）

若有共同单元素侧，实字母与星号可互换，故任何在零点取零的迹统计量的全局奇偶质量相等。若没有单元素侧，则二倍奇星质量为 `2β(C)-T|C|`。[换位](Ternary/MannikinSwitch.lean) · [两种费用](Ternary/MannikinGlobal.lean)

## 全局奇星窗口的掩码费用（[附录 UG](paper/ricebird.tex)）

奇星窗口共有 `(T²−T)/2` 个。全双元素掩码在其上不作标记，其他掩码恰标记 `T/2` 个。后面的全局费用保留这项差别。[窗口数](Ternary/RicebirdGlobal.lean) · [掩码费用](Ternary/RicebirdPrice.lean)

## 所有局部费用共用同一条奇偶通道（[附录 UF](paper/snowcap.tex)）

条带内的星号奇偶就是窗口自身的奇偶。只要条带分离，所有组的奇星盈余之和便不超过全局奇星盈余，而不必动用偶星盈余。[逐窗不重用](Ternary/SnowcapLamps.lean) · [联合求和](Ternary/SnowcapPacking.lean)

## 逐组守恒式（[附录 UE](paper/dawncaller.tex)）

令 `Q` 为各普通组的奇偶位与掩码标记数之和、`P=Q-1`。物理条带两两分离时，每组内奇星窗口的盈余减去偶星窗口的盈余，恰为 `(T+β(C)-T|C|)/2^s`。这是同一覆盖内的精确等式。[消去其他组](Ternary/DawncallerIsolate.lean) · [局部定理](Ternary/DawncallerSpare.lean)

## 条带分离消除普通盒交叉项（[附录 UD](paper/humminghawk.tex)）

若另一组的某个盒子在本条带有正迹，保留所有实字母，必要时将星号改成真实字母，就同时落在两条带上。分离时另一组在整条带的迹恒为零；掩码用符号抵消处理。[构造](Ternary/HumminghawkIntersect.lean) · [消去](Ternary/HumminghawkMiss.lean)

## 两条奇偶通道的精确质量（[附录 UC](paper/moonbird.tex)）

对符合模板的部分二重覆盖，乘上 `2^s` 后，两条通道的质量之和是总奇偶质量，偶通道的两倍恰为 `2^d · |C|`。奇通道由此唯一确定。[低位归纳](Ternary/MoonbirdBottom.lean) · [精确公式](Ternary/MoonbirdTwo.lean)

## 固定槽与自由槽递归（[附录 UB](paper/starchaser.tex)）

固定槽可整列删除，符号归一化后得到因子二。自由槽的三个实字母保留子列，星号则把迹总量加倍并切换奇偶性。没有假定自由槽整列删除后仍是部分二重覆盖。[继承条件](Ternary/StarchaserFit.lean) · [递归式](Ternary/StarchaserTests.lean)

## 一个真实盒子足以抵消掩码的符号和（[附录 UA](paper/pitohui.tex)）

只要一个普通盒子符合模板，每个掩码与它不交，因而在相应条带上两种星号奇偶的标记数相同。并未要求掩码不进入条带。[逐槽计算](Ternary/PitohuiPort.lean) · [列表抵消](Ternary/PitohuiMasks.lean)

## 物理条带上的正负奇偶检验（[附录 TZ](paper/rockthrush.tex)）

固定槽只取侧内的真实字母，自由槽仍容许四种符号。按星号数的奇偶分成两组，若固定单元素槽有 `s` 个，两组的基数差恰为 `2^(d-s)`。固定双元素槽不损失这一差值。[条带](Ternary/RockthrushStrip.lean) · [精确计数](Ternary/RockthrushBalance.lean)

## 三色短缺同时出现在同一连通区域（[附录 TY](paper/honeybuzzard.tex)）

任取一个坐标和字母顺序 v、w、u。最低维混合反例必须有三个不同的实际短缺尾盒 a、b、c，从 a 到 b 只需两种图边，从同一个 b 到 c 只需 w、u 的边。证明用有向路径的最后一次上行。[抽取](Ternary/HoneybuzzardRises.lean) · [三色联合结论](Ternary/HoneybuzzardJoint.lean)

## 双层有向图精确判定嵌套换色（[附录 TX](paper/tropicfinch.tex)）

下层沿 v、w 的异号边走，上层沿 w、u 的异号边走。每个尾盒都允许下行，仅 w 对应的短缺尾盒允许上行。从 v 的下层短缺点出发，不能到达 u 的上层短缺点，当且仅当这种嵌套换色可行。[图](Ternary/TropicfinchReach.lean) · [双向证明](Ternary/TropicfinchOrders.lean)

## 两层相互嵌套的换色（[附录 TW](paper/thickknee.tex)）

按照 v、w、u 的顺序，先在 A 上把 v 换成 w，再在 A 内的 B 上把 w 换成 u。两块只需分别对相应的异号交叠边集合封闭，便能保持逐点平衡。[恒等式](Ternary/ThickkneeNested.lean) · [判据](Ternary/ThickkneePlan.lean)

## 每一对颜色的短缺尾盒必须沿交替路径相连（[附录 TV](paper/helmetbill.tex)）

从全部 v 色短缺点出发，沿实际相交、系数差异号的边不断扩展。如果始终到不了 w 色短缺点，换色就给出原下界。[有限步可达性](Ternary/HelmetbillWalk.lean) · [必要路径](Ternary/HelmetbillPair.lean)

## 沿实际相交且差值异号的尾盒换色（[附录 TU](paper/mountainwren.tex)）

两个字母的物理系数之差在两个尾盒上严格异号，而且这两个盒子相交，才在它们之间连边。图中任意多个完整分量同时换色，所有保留点上的和仍为二。[局部求和](Ternary/MountainwrenSwap.lean) · [换色](Ternary/MountainwrenEdges.lean)

## 允许逐个尾盒选择颜色（[附录 TT](paper/pettybird.tex)）

不再要求同一坐标统一取一个根字母。只要各尾盒分别选出的符号系数非负，且在每个保留点仍加成二，就能推出原下界。困难在于各点必须同时满足方程。[选择定理](Ternary/PettybirdSelect.lean) · [失败见证](Ternary/PettybirdBlock.lean)

## 总质量四的掩码可以跨尾盒结算（[附录 TS](paper/flyrobin.tex)）

质量为 3、5、6 的尾盒预留两个原盒，其他尾盒预留一个，余下 R 个都可以跨类使用。若补全选中了 B 个质量四的尾盒，则两份覆盖的总费用恰为 `n−R+B`。[预留](Ternary/FlyrobinSpare.lean) · [全局恒等式](Ternary/FlyrobinExact.lean)

## 把整数方程变成实际尾盒上的有限补全（[附录 TR](paper/fourspot.tex)）

总质量为奇数的尾盒各取一个普通盒，其余符合条件的尾盒可以用作掩码。能完成一次精确覆盖当且仅当上一节的局部费用方程有解，不是原猜想的等价判定。[构造](Ternary/FourspotFill.lean) · [反向证明](Ternary/FourspotConverse.lean)

## 一笔原始费用同时支付两份低维覆盖（[附录 TQ](paper/verdin.tex)）

只需找到一份非负整数系数 y 的二重覆盖，使 `0≤y≤t`、`y≡t mod 2`，且单个原盒给出总质量四时不能取 y=2。另一份覆盖直接取 `(t−y)/2`。[逐类费用](Ternary/VerdinRate.lean) · [定理](Ternary/VerdinTest.lean)

## 尾盒总质量（[附录 TP](paper/dovesong.tex)）

把三个切片的系数逐个尾盒相加得到 t。若 `2x+y=t`，只要 y 的覆盖重数是二，x 的覆盖重数也必是二。仅有一个原盒的尾盒只能有总质量 1、2、4。[总量](Ternary/DovesongTotals.lean) · [单盒](Ternary/DovesongOne.lean)

## 把三个物理切片和三个符号切片放在同一个尾盒集合上（[附录 TO](paper/antbird.tex)）

对切片字母 v，尾盒 c 的物理权重 `e_v(c)` 介于零和二之间，且 `2e_v+z_v=z_0+z_1+z_2`。这些等式逐个实际尾盒成立。[侧表](Ternary/AntbirdSides.lean) · [切片恒等式](Ternary/AntbirdSlices.lean)

## 每个坐标必须有三个不同的负净尾盒（[附录 TN](paper/forestfinch.tex)）

记 `S_v(c)`、`P_v(c)` 为尾盒恰是 c、当前侧为单点 v 或缺 v 的双元素侧的总权重。每个字母 v 都要有 `S_v(c) > 2P_v(c) + Σ_{w≠v}S_w(c)` 的尾盒，且这三个尾盒不能相同。[按色求和](Ternary/ForestfinchHue.lean) · [单射](Ternary/ForestfinchTriad.lean)

## 任一坐标的一次有符号切分（[附录 TM](paper/whiteface.tex)）

固定一个坐标和一个字母。只要在测试一的那一半，按保留的实际盒子合并后没有负系数，就可以从低维结论推出原下界，无须这个字母完全不作单元素侧出现。[切分](Ternary/WhitefaceHalf.lean) · [判据](Ternary/WhitefacePositive.lean)

## 每个不足额的块都有外来的面（[附录 TL](paper/nestingbird.tex)）

最低维混合反例中，每个基点数少于块大小的真子块都必须接触来自块外的非零符号支撑。分块内部可以任意交叠。[相交等价](Ternary/NestingbirdMeet.lean) · [局部结论](Ternary/NestingbirdCut.lean)

## 任意分块上的联合补偿（[附录 TK](paper/quelea.tex)）

若低维下界成立，则任意分块要么有净负类，要么满足 `2^d + ΣW ≤ n + ΣJ`。损耗可以抵消其他块的额外费用，而不必逐块抵消。[全局不等式](Ternary/QueleaGlobal.lean) · [充分条件](Ternary/QueleaClosed.lean)

## 净负类与额外正类的实际见证（[附录 TJ](paper/whydah.tex)）

净负类需要原盒在至少一个固定坐标上发生匹配单元素侧切换。没有基点的正净类至少需要两个这样的坐标，且必须来自同一个实际盒子。[符号](Ternary/WhydahCross.lean) · [见证](Ternary/WhydahDirection.lean)

## 合并投影时的精确损耗（[附录 TI](paper/graywing.tex)）

正净类没有基点才可额外记一，正净类中多出的基点和非正类中的全部基点则要扣回。[纤维求和](Ternary/GraywingCoins.lean) · [净费用](Ternary/GraywingBooks.lean)

## 任意布尔分块的两笔总数（[附录 TH](paper/canopybird.tex)）

每个原盒只给含有其基点的块记一次账，彼此不交且穷尽测试立方体的分块总大小为 `2^d`，总基点数为原盒数。[逐盒正性](Ternary/CanopybirdTile.lean) · [双重求和](Ternary/CanopybirdRent.lean)

## 非负净系数给出真正的降维覆盖（[附录 TG](paper/hawkeagle.tex)）

全部净系数非负时，每个正系数只能为一或二，分别变成普通盒或掩码。新覆盖的费用恰等于正净类数。[逐盒上界](Ternary/HawkeagleLight.lean) · [降维定理](Ternary/HawkeagleFloor.lean)

## 按保留盒逐类消去（[附录 TF](paper/crimsonchat.tex)）

先合并整个投影完全相同的项，再判断符号。负项不等于净负类。[重排](Ternary/CrimsonchatPool.lean) · [符号见证](Ternary/CrimsonchatImage.lean)

## 保留任意三元坐标的符号投影（[附录 TE](paper/skylarkfinch.tex)）

在其余坐标固定布尔测试，原盒的单元素侧与双元素侧都按实际贡献计算。对每一个保留点，有符号覆盖重数仍恰为二。[模式](Ternary/SkylarkfinchPanel.lean) · [逐点等式](Ternary/SkylarkfinchImage.lean)

## 任意维数的符号面交叠定理（[附录 TD](paper/cranehawk.tex)）

混合覆盖总成本 n 和任意根 r 都满足 2^d + H_r ≤ n + B_r ≤ n + 2I_r。这里 H_r 数至少两处单元素侧与根匹配的盒子，I_r 在每个顶点只数首类以外不同的活跃自由方向集合。费用不再乘以贡献的绝对值。若有一个根满足 B_r ≤ H_r 即可排除亏损，但尚未证明这样的根总存在。[Lean](Ternary/CranehawkJoint.lean)

## 宽度三的联合接收上限（[附录 TC](paper/frostwing.tex)）

全一顶点必须有一个受阻方向，其余发送点至少有两个零位方向受阻。按半单位计数，每个接收点的流入最多为四。[Lean](Ternary/FrostwingIn.lean)

## 按自由方向集合逐类计费（[附录 TB](paper/shiningbird.tex)）

宽度 k 的发送点数乘以 max(1,k−2) 不超过同类接收点数的 k 倍；除了 k=3 都已得到二倍上限。[Lean](Ternary/ShiningbirdWidth.lean)

## 同一短缺顶点至多有两个清晰方向（[附录 TA](paper/owletnightjar.tex)）

四单位项在每个清晰方向都含因子二，因此宽度为 k 的短缺类至少通向 max(1,k−2) 个接收点。[Lean](Ternary/OwletnightjarDivides.lean)

## 自由方向上置一的位数决定符号（[附录 SZ](paper/myrtlefinch.tex)）

在三个自由方向中，短缺顶点只能有一位或三位置一；相邻翻转会改变同一类的符号。[Lean](Ternary/MyrtlefinchSign.lean)

## 单类短缺必有唯一四单位贡献者（[附录 SY](paper/leaftosser.tex)）

若局部费用仍未结清，则常规项恰有一个且贡献为四。每个不清晰的自由方向都通向同一类的接收点。[Lean](Ternary/LeaftosserReply.lean)

## 同一顶点上的有效竞争（[附录 SX](paper/sapphirefly.tex)）

只给有不同方向负项参与的两单位类预留费用，多类顶点的费用至多是超出首类的类数的两倍。[Lean](Ternary/SapphireflyCharge.lean)

## 两单位类的正负配对（[附录 SW](paper/eagleowl.tex)）

正负两单位的类在整张表中一一抵消，两个活跃类不可能在没有常规贡献时同时取绝对值二。[Lean](Ternary/EagleowlParity.lean)

## 同一顶点上重合的符号面只计一类（[附录 SV](paper/blossomhead.tex)）

按根点单元素侧所在的方向集合归并贡献，记录抵消前的活跃类。[Lean](Ternary/BlossomheadNet.lean)

## 任意维数排除七顶点分量（[附录 SU](paper/teita.tex)）

七盒全双元素侧情形出现行列距离和矛盾。配合星号补全，任意实心七盒部分双覆盖都能用至多七个掩码分割。约化后每个非空普通分量至少有八个顶点，闭类每个顶点至少可计入 653 单位盈余。[八点下界](Ternary/TeitaEight.lean) · [闭类补偿](Ternary/TeitaCredit.lean)。

## 七盒每一列的三种贡献（[附录 ST](paper/redwing.tex)）

一个全双元素侧坐标的有序距离贡献为各字母截面数乘其补数之和。实心七盒的截面阶数只能是 (0,7,7)、(4,4,6)、(4,5,5) 的排列，贡献分别为 0、30、32。[公式](Ternary/RedwingWeights.lean) · [逐列核验](Ternary/RedwingCensus.lean)。

## 七行距离和与列贡献的间隙（[附录 SS](paper/eremomela.tex)）

实心全双元素侧七盒部分双覆盖的有序距离和在 112 到 119 之间。但若每个坐标仅贡献 0、30 或 32，就只能至多 96 或至少 120。[逐行距离和](Ternary/EremomelaRows.lean) · [列分解](Ternary/EremomelaBand.lean)。

## 六个交叠单元的深度和刚性（[附录 SR](paper/bronzemannikin.tex)）

六个深度至少为二的二进单元若分割中心盒，各自深度至多四，深度和只能是 16 或 17。最大深度由取整等号推出，而非预先截断。[整数取整](Ternary/BronzemannikinUnits.lean) · [行刚性](Ternary/BronzemannikinCells.lean)。

## 将星号填入未用字母（[附录 SQ](paper/helmetshrike.tex)）

在空缺字母处插入星号截面，同时把单元素侧补成双元素侧。限制任意新掩码即可拉回原空间。若七盒问题存在反例，在同维中也存在全双元素侧的反例。[拉回](Ternary/HelmetshrikeReclaim.lean) · [补全](Ternary/HelmetshrikeFill.lean) · [下降](Ternary/HelmetshrikeDescend.lean)。

## 限制映射与单元素侧下降（[附录 SP](paper/brushfinch.tex)）

若对任意新掩码列表都能在原空间取不增成本的限制，并逐项保持普通盒的命中，则实心性向前传递、掩码分割可向后拉回。这也适用于把任意指定轴移到首位的操作。[限制引理](Ternary/BrushfinchPullback.lean) · [任意坐标](Ternary/BrushfinchSlot.lean) · [下降量](Ternary/BrushfinchCost.lean)。

## 七盒的未付清列（[附录 SO](paper/spurfowl.tex)）

实心七盒部分双覆盖中，若一列非常值且包含单元素侧，除非它缺少一个物理字母且星号阶数至多为四，否则已经可以付清七个掩码。剩余情况正好可以用星号截面补全。[全占用](Ternary/SpurfowlOccupied.lean) · [有空位](Ternary/SpurfowlVacant.lean)。

## 两个物理切片的联合掩码费用（[附录 SN](paper/malimbe.tex)）

固定第三个字母后，另两片共享的盒族先按较小的那片补全，再在两个字母上同时使用分割。差额只需分别支付两片的独有盒族内部相交对。[精确数量](Ternary/MalimbeCommon.lean) · [联合费用](Ternary/MalimbeJoint.lean)。

## 只用一个补全给两切片的共同部分分割（[附录 SM](paper/woodshrike.tex)）

若 C+A 是部分双覆盖、C=C₀+D，只需给 C₀ 的分割补上 D 内部和 D 与 A 之间的交叠单元，就得到整个 C 的分割。这个分割也可复用在 C+B 上。[交叉单元](Ternary/WoodshrikeBridge.lean) · [复用定理](Ternary/WoodshrikeShare.lean)。

## 四个单元素侧以内的星号截面（[附录 SL](paper/oriolefinch.tex)）

实心部分双覆盖若在某一轴上只有至多四个单元素侧，其星号截面不仅重数为偶数，而且重数至多为二。结论与总盒数及其他轴的结构无关。[两个分解不可能同时双重命中](Ternary/OriolefinchVanish.lean) · [截面定理](Ternary/OriolefinchStar.lean)。

## 任意维数排除六顶点分量（[附录 SK](paper/yellowfront.tex)）

六个普通盒组成实心部分双覆盖时，其支撑总能用至多六个掩码分割。所以约化混合覆盖的任何非空普通分量并至少含七个顶点。这里的分量是实际相交图分量，不是坐标投影图的强连通分量。[两种分支](Ternary/YellowfrontPairs.lean) · [最终定理](Ternary/YellowfrontSeven.lean)。

## 六个实际交叠掩码（[附录 SJ](paper/blackbun.tex)）

三个三位向量各只有四种偶重量状态。内核逐一验证 64 种组合，再把每项解释为两个实际盒的交集，剔除空集，得到至多六个互不相交的掩码。[恒等式](Ternary/BlackbunIdentity.lean) · [构造](Ternary/BlackbunTile.lean) · [分割](Ternary/BlackbunPartition.lean)。

## 三组盒对的联合标准形（[附录 SI](paper/rivertern.tex)）

两组非原始分解必须各出现一次，而且共用同一个异或侧和同一个异或剩余盒。论证只假设首组相交，无须假设六盒组成完全图。[分解](Ternary/RiverternChange.lean) · [联合强制](Ternary/RiverternJoint.lean)。

## 两项分解只有三种选择（[附录 SH](paper/halfcollar.tex)）

若原分解为 sU、tV，则另两种分解必须是 sW、zV 或 tW、zU，其中 z=s⊕t、W=U⊕V。非原始分解的实际存在还保证 z 和 W 可以用合法侧和盒子表示。[侧的次序](Ternary/HalfcollarOrder.lean) · [逐点恢复](Ternary/HalfcollarRows.lean)。

## 从共同奇偶信号提取两侧的张成空间（[附录 SG](paper/leaflove.tex)）

剩余两盒即使一盒严格包含另一盒，也能通过两次实际取值的异或恢复第一侧。[二元张成](Ternary/LeafloveSpan.lean) · [取列](Ternary/LeafloveExtract.lean)。

## 相交实心盒对的独立坐标切口（[附录 SF](paper/tuftbill.tex)）

在任意侧不同的坐标删去这一轴后，两个剩余指示函数仍不同；否则对称差只需一个盒子。[坐标插入](Ternary/TuftbillInsert.lean) · [独立性](Ternary/TuftbillPivot.lean)。

## 共同奇区只支付两次（[附录 SE](paper/yellowcrown.tex)）

首列均为双元素侧时，三个缺色组尾部的共同奇区若能划分为 $q$ 个合法盒，则整体支撑的掩码费用至多 $2q$ 加三个组的内部边数。在每组两项的情形，一组内两盒分离就能把费用压到六。[一般式](Ternary/YellowcrownPayout.lean) · [六项](Ternary/YellowcrownDisjoint.lean)

## 同一奇偶信号的三种双项表示（[附录 SD](paper/crestedhawk.tex)）

首列三个双元素侧各出现两次。三组尾盒的逐点计数两两相加均为零或二，因而奇偶相同。不同组里不能出现同一个尾盒，但并不要求尾盒的物理支撑分离。[共同奇偶性](Ternary/CrestedhawkParity.lean) · [不同表示](Ternary/CrestedhawkDistinct.lean)

## 六项切片的归约（[附录 SC](paper/jackalhawk.tex)）

首列不恒定时，四个切片的项数只能是 $(3,3,3,3)$ 或 $(0,4,4,4)$ 的排列。除星号切片为空这一种外，三个真实字母切片能直接拼成至多六个掩码盒。[分类](Ternary/JackalhawkCensus.lean) · [归约](Ternary/JackalhawkReduction.lean)

## 至多四盒时的实际划分（[附录 SB](paper/parrotfinch.tex)）

每个非空、至多四项的部分双覆盖都能把支撑区划分成至多“项数减一”个合法盒。只在三个真实字母切片上拼接，不对星号切片使用这一上界。[证明](Ternary/ParrotfinchFour.lean) · [拼接](Ternary/ParrotfinchGlue.lean)

## 三项切片强制整列活跃（[附录 SA](paper/gouldian.tex)）

单元素侧标记星号和自身字母，双元素侧标记两个字母。删去首轴后四种标记切片逐点都是偶重，每个非空切片至少有三项。恰有三项时，三项的原侧各不相同，所以其他三种切片也全部非空。[最小值](Ternary/GouldianMinimum.lean) · [取等](Ternary/GouldianClosure.lean)

## 任意两盒的对称差障碍（[附录 RZ](paper/nightowl.tex)）

约化覆盖中，两个普通盒的对称差既不为空，也不可能恰为一个合法盒。这同时适用于彼此分离的两个盒子。条件在取子表和删除公共常列时保留。[交换](Ternary/NightowlExchange.lean) · [继承性](Ternary/NightowlParts.lean) · [常列](Ternary/NightowlConstant.lean)

## 实际盒族的任意邻域（[附录 RY](paper/kiwi.tex)）

对任意测试盒 $b$，设 $k$ 是其双元素轴数，$D$ 数相交而丢失至少一个双元素轴的盒子。相交盒数不超过 $(q+1)\max(1,D)+H_q(k)$，对每个非负整数 $q$ 同时成立。$k=10$ 时，度数超过 31 必有至少三个例外邻居。[原坐标模型](Ternary/KiwiRealise.lean) · [度数约束](Ternary/KiwiDegree.lean)

## 任意例外盒的维数定价（[附录 RX](paper/citrilfinch.tex)）

任意 $b>0$ 个例外盒、$a$ 个好盒满足 $a\le 2(k-j)b+2(3/2)^j$，还可用整数斜率递推取更小的上界。十维 $b=1,2,3,4$ 时分别得到 $19,30,39,46$，没有假定这些上界能达到。[插值](Ternary/CitrilfinchTriple.lean) · [整数斜率](Ternary/CitrilfinchFrontier.lean)

## 同形例外消去（[附录 RW](paper/bluegill.tex)）

所有例外盒相同时，成对消掉它们后逐点重数既是偶数又至多三，所以剩余盒族是部分双覆盖。[证明](Ternary/BluegillFlat.lean) · [插值式](Ternary/BluegillScale.lean)

## 好盒与例外盒联合切片（[附录 RV](paper/roughleg.tex)）

只要求好盒的逐点重数不超过二、总重数为偶数。两例外盒不同时，存在同一坐标令三个子问题均有例外盒，且两组盒数分别按二倍守恒。[切片](Ternary/RoughlegSlices.lean) · [选择坐标](Ternary/RoughlegSpread.lean)

## 由局部双元素轴数给出度数上限（[附录 RU](paper/orangechat.tex)）

记 $k$ 为中心盒的双元素轴数。至多一个邻居损失其双元素轴时，中心度数加一必须属于恰好 $k$ 维的全双元素侧谱。故度数在 $k=0$ 时至多一，$k=1,4$ 时至多 $2k$，其他情形至多 $2k-1$。这里既不要求整座分量完全，也不要求邻居同键。[Lean](Ternary/OrangechatOrder.lean)

## 允许邻域中有一个邻居损失双元素轴（[附录 RT](paper/wryneck.tex)）

对一个中心 $b$，只数与它相交且至少损失一个双元素轴的邻居，记作 $D_b$。补全重数处处至多 $2+2\lfloor D_b/2\rfloor$；因此 $D_b\le1$ 即为部分双覆盖。对真实顶点，$D_b=0$ 等价于邻居两两相交。[重数](Ternary/WryneckDrop.lean) · [等价](Ternary/WryneckClique.lean)

## 任意邻域的统一补全（[附录 RS](paper/sunangel.tex)）

任选测试盒 $b$，把每个非空交叠单元补成与 $b$ 同键的盒子。新列表在 $b$ 内保留每个交叠单元及原重数，且在整个立方体上重数都是偶数。一般情形还不能断言补全后的重数至多为二。[逐点恒等式](Ternary/SunangelRecover.lean) · [偶性](Ternary/SunangelGraft.lean)

## 不要求连通的统一密度障碍（[附录 RR](paper/greenfinch.tex)）

约化后设 $s,p,b$ 分别为普通盒数、掩码数和闭类顶点数，$B$ 为每个闭类顶点的类大小减六之和。若 $s+p+\delta\le2^d$，则 $1440s+2520\delta+295b+179B\le568e_A$。因此在相同维数内，任何反例都能约化成 $71e_A\ge180s+315$ 的反例。平均度门槛从 $86/17$ 提高到 $360/71$。**不排除更稠密的普通图。** [Lean](Ternary/GreenfinchReduced.lean)

## 连通图的平均度门槛提高到 360/71（[附录 RQ](paper/needletail.tex)）

对任意部分双覆盖证明 $630\beta+70Z\le 2^d(270m+142e+E_{11})$。各键类均开放或交叠图连通时，普通盒平均度不超过 $360/71$ 就足够，掩码数任意。该门槛严格高于 $86/17$，不要求控制最高度或二阶矩。[Lean](Ternary/NeedletailSupport.lean)

## 异键交叠的方向定价（[附录 RP](paper/millbird.tex)）

上升方向按 20 计，其他异键方向按 30 计，同一无向边合计不超过 $70U_{bc}$。结合整个键类的容量，把同一个开类流量不等式中原来的 $84U$ 降为 $70U$。[逐边证明](Ternary/MillbirdTandem.lean) · [求和](Ternary/MillbirdClass.lean)

## 把双向边费合计给上升方向（[附录 RO](paper/honeyguide.tex)）

若外部相交边两端的双元素轴集合严格包含，就把两份有向费用都给从小集合到大集合的方向。上升关系在整个键类内同时成立，从而 $2\sum_{b\nearrow c} n_bX_{bc}\le 2^d\sum_b a_b$，其中 $a_b$ 是异键邻居数，$n_b$ 是键类大小。[Lean](Ternary/HoneyguideCredits.lean)

## 一个外部盒在整个键类上合计至多占一份（[附录 RN](paper/treefinch.tex)）

若 $b$ 与异键的 $c$ 相交，且 $b$ 的双元素轴都在 $c$ 的双元素轴中，那么 $c$ 与 $b$ 的整个键类 $K$ 相交。把 $c$ 限制到 $K$ 的单元素侧，得到同键辅助盒。由实际覆盖的点重数，$\sum_{a\in K}X_{ac}\le 2^d$，不再给每条边各算一份。[Lean](Ternary/TreefinchCapacity.lean)

## 排除五个顶点的普通分量（[附录 RM](paper/beecreeper.tex)）

五点时四个交叠单元必须在每个顶点处各占四分之一，因而任意两点的距离都是二。这会迫使同一条边的三个补全盒完全相同，矛盾。于是每个非空普通分量至少有六个顶点。对闭键类中的每个顶点，原来的 36 单位补偿提升为 $89+53(n_v-6)$。[排除](Ternary/BeecreeperSix.lean) · [补偿](Ternary/BeecreeperCredit.lean)

## 开放键类也不允许距离一（[附录 RL](paper/waterpipit.tex)）

总成本不增时普通盒数已最少的混合覆盖中，普通盒不能重复。相同键的两个盒子至少有两轴的省略字母不同，否则交叠可改成掩码，对称差只需一个普通盒。若一个盒子包含另一个，被包含盒还必须切掉大盒的至少两个双元素侧。[Lean](Ternary/WaterpipitTwins.lean)

## 周长六三角形的第三个盒子唯一（[附录 RK](paper/weaverbird.tex)）

同一键类内以省略字母的汉明距离计长。固定 $b,c$，相同处不动、不同处取第三个字母，得到预测盒 $u$。任意第三盒 $a$ 的三角形周长等于 $2r_{au}+3w_a$，这里 $w_a$ 为三盒无共同字母的坐标数。若没有三重交点且周长为六，就必有 $a=u$。[Lean](Ternary/WeaverbirdPerimeter.lean)

## 任意子族的并集替换（[附录 RJ](paper/longclaw.tex)）

约化混合覆盖中取非空的普通分量之并 $D=A+B$。若 $A$ 的并集可以划分成 $q$ 个真盒，$B$ 有 $e_B$ 条内部边，则 $q+e_B>|D|$，这里允许 $A$ 内部有交叠。取任意一对作 $A$，给出两端度数的联合约束；若 $|D|=5$，所有有向切割深度至少为二。[Lean](Ternary/LongclawTwo.lean)

## 两个盒子之差的精确成本（[附录 RI](paper/redbird.tex)）

相交时，覆盖 $b\setminus c$ 的最少盒数等于 $b$ 中被 $c$ 切成单点的双元素轴数。即使允许盒子重叠或伸到 $b$ 外，只要不能碰 $c$，下界仍然成立；按首次偏离的坐标划分即达上界。[构造](Ternary/RedbirdSubtract.lean) · [最优性](Ternary/RedbirdOptimal.lean)

## 混合侧强制缺边（[附录 RH](paper/whitecap.tex)）

在任意部分双覆盖中，若相交的 $b,c$ 在某轴分别用双元素侧和单元素侧，就一定还有一个盒子碰到 $b$ 却与 $c$ 完全不交。故闭邻域的包含必推出双元素轴集合的同向包含。每个完全分量恰为一个闭键类。[Lean](Ternary/WhitecapExposed.lean)

## 约化混合覆盖无须连通性，也没有三角形例外（[附录 RG](paper/barnowl.tex)）

若总成本不增时无法再减少普通盒数，任何非空普通分量至少有五个顶点，五点时必须是完全图。设 $s,p,b$ 分别为普通盒数、掩码数、闭类顶点数。若 $s+p+\delta\le2^d$，则 $430s+756\delta+36b\le170e_A$。因此约化覆盖只需检验普通交叠图平均度是否至多 $86/17$。约化可能改变平均度，**未排除一般高平均度反例**。[Lean](Ternary/BarnowlDensity.lean)

## 独立集与剩余交叠盒给出的真实替换（[附录 RF](paper/coucal.tex)）

在总成本不增的范围内取普通盒数最小的混合覆盖。从任意非空普通分量并中删去独立集 $I$，余下 $B$ 必须满足 $e_B>|B|$。否则，将 $I$ 的盒子和 $B$ 的所有非空两两交集改成掩码，就得到了真实的更小普通盒族，不只是形式上的奇偶表示。[Lean](Ternary/CoucalMinimal.lean)

## 多分量判据允许 31 个例外三角形（[附录 RE](paper/pipipi.tex)）

对于普通盒 $A$ 加掩码 $M$ 的混合覆盖，若普通交叠图的平均度不超过 $86/17$，且三成员闭类不超过 31 个，则 $|A|+|M|\ge2^d$。实际上，若有 $b$ 个闭类顶点，其中 $c$ 个属于三成员闭类，那么 $11c\le7b+377$ 也足够。只有相互隔离的三成员闭类计入 $c$，并不限制开放类内部的三角形。[Lean](Ternary/PipipiAverage.lean)

## 闭类例外只剩独立的三顶点分量（[附录 RD](paper/quailthrush.tex)）

设 $c$ 只数恰有三个成员的闭类内的盒子（每个这样的分量贡献三），$G$ 是全部闭类节省的费用。证明 $756\beta+2^d G\le2^d(326m+170e+8c)$。原来的 $E_{11}$ 被精确缩减；只要 $c=0$，平均度 $86/17$ 的判据便不再需要连通。一维三盒例子说明固定其他系数时，八不能再小。[Lean](Ternary/QuailthrushComponents.lean) · [取等例](Ternary/QuailthrushSharp.lean)

## 纯分量计费只有一个例外（[附录 RC](paper/pinefinch.tex)）

选取四档斜率后，单个闭类顶点按 $326+85r$ 计费，其中 $r$ 是物理度数。只有 $r=2$ 需额外八个单位；其余顶点至少节省十四个单位。度数一、三、四、五分别节省 33、14、36、89。[Lean](Ternary/PinefinchRate.lean)

## 每个盒子按自己的度数选熵斜率（[附录 RB](paper/shorelark.tex)）

若每个度数 $r$ 都存在 $j$ 使 $a(2^j(j+2)+r)\le2^j f(r)$，便有 $6a\beta\le 2^d\sum_b f(r_b)+aP$。可以逐点选斜率，不必全图共用一个参数。[Lean](Ternary/ShorelarkSum.lean)

## 按开放状态切开真实交叠图（[附录 RA](paper/ploverling.tex)）

将开放类放在 $A$，闭类放在 $B$。若 $C$ 个窗口同时与两个支撑区域奇交，则 $\beta_L+2C=\beta_A+\beta_B$。分别计费得到 $756\beta_L+1512C+84Z_A\le2^d(326|A|+170e_A+378|B|+126e_B)$。没有假设两边窗口独立。[Lean](Ternary/PloverlingDivide.lean)

## 开放类估计推广到任意部分支撑（[附录 QZ](paper/greenthroat.tex)）

保留偶窗盈余，证明 $756\beta+84Z\le2^d(326m+170e+E_{11})$。因而若交叠图连通或所有键类都开放，平均度上限 $86/17$ 对部分覆盖也成立；无需把补集分割成盒子。[Lean](Ternary/GreenthroatOpen.lean)

## 部分双覆盖的全套熵斜率（[附录 QY](paper/booby.tex)）

任取整数 $k\ge0$，均有 $6\cdot 2^k\beta\le 2^d(2^k(k+2)m+2e)+2^k P$，其中 $P$ 是共同双元素侧惩罚。若每条边的两个端点都在同一个键类中，$P=0$；此时平均度至多八足以保证 $\beta\le 2^dm$。不同部分可以分别选斜率。[Lean](Ternary/BoobyPure.lean)

## 无需补齐空缺的部分双覆盖估计（[附录 QX](paper/sandgrouse.tex)）

允许每个点被覆盖零次或两次。若有 $m$ 个盒子、$e$ 对相交，$\beta$ 个窗口与双覆盖区域相交于奇数个点，则 $9\beta\le 2^d(2e+4m)$。特别地，每个平均度不超过五的分量单独满足 $\beta\le 2^d m$。证明在分量本身重算薄窗和临近关系，保留偶窗盈余。[Lean](Ternary/SandgrousePrice.lean)

## 混合覆盖的连通判据与共同侧插值（[附录 QW](paper/kingeider.tex)）

若普通盒交叠图连通，平均度不超过 $86/17$ 即足够；若不同类的相交盒至多共享 $k$ 个相同双元素侧，平均度上限可取 $5+3/(1+4k)$。两个结论都允许任意多掩码，均为充分条件，**不等于任意维数的无条件证明**。[Lean](Ternary/KingeiderConnected.lean)

## 熵估计对每个掩码也精确消账（[附录 QV](paper/woodcreeper.tex)）

每对复制的掩码使熵切线多出 $10T$ 的余量，且不造成端点不平衡。因此 $12V\le T(8s+e_A+12p)+2\sum h_{bc}U_{bc}$，求和只涉及普通盒之间的交叠。[Lean](Ternary/WoodcreeperImbalance.lean)

## 仅用普通盒计算封闭类费用（[附录 QU](paper/reedbunting.tex)）

无需把掩码计入等价类。若混合反例短缺 $\delta$ 盒，则 $430s+756\delta\le170e_A+E_{11}(A)$。当普通盒的每个类都与其他类有交叠时，平均度上限可取 $86/17$。[Lean](Ternary/ReedbuntingMixed.lean)

## 任意掩码数下的平均度五判据（[附录 QT](paper/skuabird.tex)）

普通盒数为 $s$，掩码数为 $p$，普通盒间相交对数为 $e_A$。将掩码各复制一遍，每对都是孤立边，能退回完整的一份费用。因此 $9T\le2e_A+4s+9p$。若差 $\delta$ 盒，则必须有 $2e_A\ge5s+9\delta$。[Lean](Ternary/SkuabirdMixed.lean)

## 完整保留非空窗口少用的边费用（[附录 QS](paper/snowbunting.tex)）

将非空窗口未用的半单位价格全部保留。没有任何可能三角形顶点的边可退回至少两倍的首端标记数；两个完全相同的盒子组成的边至少退回 $2\cdot2^d$。[Lean](Ternary/SnowbuntingRepeated.lean)

## 连通交叠图无须任何最大度或二阶矩假设（[附录 QR](paper/heronbill.tex)）

设 $E_{11}$ 对闭类内每个盒子累加 $(11-n_b)_+$，其中 $n_b$ 是所在类的大小。任意双覆盖都满足 $756\cdot2^d\le326m+170e+E_{11}$。交叠图连通或所有类都开放时，平均度至多 $86/17$ 即足够。此处是实际盒子的无向交叠图，不是坐标之间的有向图。[Lean](Ternary/HeronbillConnected.lean)

## 跨类邻居的整单位抵扣（[附录 QQ](paper/redshank.tex)）

非单盒类里的盒子在本类已有邻居，任一跨类单元至多占它体积的一半。将这个二分折扣与实际度数合并，可把每个跨类邻居从加权账单中扣一次。[Lean](Ternary/RedshankFees.lean)

## 按类大小加权，不需要选代表元（[附录 QP](paper/pochard.tex)）

对每个开放类内的出现次数收费，交换两层求和顺序，就能把一整类的外流量转化为逐盒的加权费用；这允许按类大小自由定价。[Lean](Ternary/PochardWeighted.lean)

## 只要有一个点接触别类，就必须支付全类的下限（[附录 QO](paper/mountainjay.tex)）

跨类边上的任一点恰由两端覆盖，两端来自不同类。因此一类在某窗口有奇数个标记，当且仅当它有跨类边。即使接触区只含一点，全类向外的标记端点数也至少是 $2^d$。[Lean](Ternary/MountainjayClass.lean)

## 非零类奇偶信号至少需要一个完整单位的跨类流量（[附录 QN](paper/velvetwing.tex)）

若同类盒在某个窗口的标记数为奇数，则这样的窗口至少有 $2^d$ 个；每个窗口均要求一个本类已标记端点通过已标记边连向别类。[Lean](Ternary/VelvetwingFlow.lean)

## 只忘记双元素侧的颜色（[附录 QM](paper/redhead.tex)）

将单元素侧的位置和字母都相同的盒子归为一类。每一类都是团。跨类交叠的两端标记总数至多为单端标记数的三倍，这一界不依赖共同侧数。[Lean](Ternary/RedheadLeakage.lean)

## 用度数二阶矩代替最大度，增益按对数衰减（[附录 QL](paper/knot.tex)）

令 $\Delta_* = \sum_b\deg(b)^2/(2e)$。若 $\Delta_*\le1+2^{t-1}$ 且平均交叠度至多 $5+7/(5+16t)$，则任意维都有 $m\ge2^d$。条件只限制二阶矩，允许个别高度数顶点；也可以将 $\Delta_*$ 替换为最大度。[Lean](Ternary/KnotLogarithmic.lean)

## 局部分裂直径至多二时平均度上限提高到 16/3（[附录 QK](paper/snowfinch.tex)）

对任意非负整数 $t$，令 $P_t$ 为各中心上分裂距离超过 $t$ 的邻居对总数。只需 $2^{t+1}(1+4t)e+P_t\le2^{t+1}(4+10t)m$ 即可排除反例。不假设局部深度或最大度受限。[Lean](Ternary/SnowfinchDiameter.lean)

## 让未标记端点与远单元对按任意阈值交换（[附录 QJ](paper/smew.tex)）

阈值 $t$ 不再固定为二。先在每行扣除 $t$ 倍未标记端点数，再用两倍的局部熵与实际远单元对的超额共同标记数支付剩余费用。[Lean](Ternary/SmewGroup.lean)

## 交叠单元的共同标记数精确公式（[附录 QI](paper/beardedreedling.tex)）

两单元分裂集合相差 $D$ 轴、另有 $w$ 轴固定相反字母，则共同标记数恰为 $2^{d-D-w}$。实际双覆盖要求 $w\ge1$，从而每一对超过阈值 $t$ 的单元贡献至多 $2^d/2^{t+2}$。[Lean](Ternary/BeardedreedlingPrice.lean)

## 逐盒选择递归二分或小直径（[附录 QH](paper/seagull.tex)）

若平均度至多 $26/5$ 却违反猜想，必须存在同一个盒子，既不能递归二分，又有两个交叠单元的分裂坐标集相差至少三项。只满足其中一项不足以构成反例。[Lean](Ternary/SeagullMixture.lean)

## 只计同窗交叠单元之间超过二的分歧（[附录 QG](paper/owlfinch.tex)）

用分裂坐标集的对称差定义距离，同一盒中同时标记的 $K$ 个交叠单元必须联合支付奇分裂坐标。未标记窗口的剩余费用只来自距离超过二的单元对，而且能除以 $K-1$。[Lean](Ternary/OwlfinchResidual.lean)

## 局部分割允许递归二分时，不需要最大度上限（[附录 QF](paper/fairywren.tex)）

不要求不同盒、不同分支使用同一坐标顺序。每次二分利用两个子块恰好一半的标记交叠抵消新费用，证明 $24\cdot2^d\le 11m+5e$。因此平均度至多 $26/5$ 即可，不再限制最大度和维数。[Lean](Ternary/FairywrenTree.lean)

## 同一分割内两个子块的标记交叠（[附录 QE](paper/silverwing.tex)）

若两个子族及其并都各自恰好分割一个盒子，两个子块的共同标记数严格等于 $2^{d-1}$。这一等式只利用真实交叠单元的分割结构。[Lean](Ternary/SilverwingEqual.lean)

## 只检查每个盒子内部的交叠分割（[附录 QD](paper/waterthrush.tex)）

对盒子 $b$，把每个窗口的奇分裂坐标数减去该盒处未标记端点数，取正部后求和为 $C_b$。若总费用不超过 $2^d e$，则平均交叠度至多 $26/5$ 时就有 $m\ge 2^d$。[Lean](Ternary/WaterthrushHalf.lean)

## 在每个盒子的同一坐标上先做奇偶消去（[附录 QC](paper/silverbill.tex)）

同一窗口中，以同一个盒为起点的分裂若发生偶数次，就可以全部消去。受压星号的每个字母子窗口仍至少贡献两个奇端点。[Lean](Ternary/SilverbillBound.lean)

## 相邻门槛的有理数混合（[附录 QB](paper/whipbird.tex)）

用同一批窗口上的两个相邻截断值加权，得到有限个整数不等式。最大度不超过六、七、八时，平均度上限分别可取 $225/44$、$3328/653$ 和 $422/83$，与维数无关。[Lean](Ternary/WhipbirdExamples.lean)

## 按有向交叠计算完整溢出分布（[附录 QA](paper/striatedfinch.tex)）

深度为 $r$ 的交叠在所有自身标记窗口上，恰有 $X_{bc}$ 倍的二项计数。删除全为字母的一项，就得到未标记端点的精确溢出费用；不假设不同交叠相互独立。[Lean](Ternary/StriatedfinchTail.lean)

## 只用最大度与平均度的判据（[附录 PZ](paper/swamphen.tex)）

交叠单元在各起点盒中构成二进分割。用少一个单元的严格部分和证明有向深度至多为起点度数减一。特别地，最大度至多六且平均度至多 $56/11$ 时，在任意维都有 $m\ge 2^d$。[Lean](Ternary/SwamphenDegree.lean)

## 用分裂深度代替共享侧上限（[附录 PY](paper/broadwing.tex)）

设有向交叠在起点盒内的余维至多 $k+1$，则平均度至多 $5+3/(1+8k)$ 即可推出猜想中的下界，不限制共享双元素侧的数量。超出深度上限时还有显式的溢出费用判据。[Lean](Ternary/BroadwingLift.lean)

## 只在非空窗口为未标记端点付费（[附录 PX](paper/coppersmith.tex)）

在非空窗口全部转发，空窗口全部关闭。共同的双元素侧免计费，未标记端点至少损失一个可见分裂；可收费的未标记端点总数不超过 $2T(2e+4m)-18V$。[Lean](Ternary/CoppersmithSpare.lean)

## 同窗联合可达费用（[附录 PW](paper/reedwarbler.tex)）

单端到达只有在同一窗口中经未标记顶点、沿共享同一双元素侧的边，确实能够抵达分裂出口时才付附加费。[Lean](Ternary/ReedwarblerCongestion.lean)

## 只计真正可达的共享侧（[附录 PV](paper/bronzeeye.tex)）

对每笔单端到达，只有能沿正容量通道到达深度至少二的分裂出口的共享轴才计费。若不存在这样的路径，平均度至多八即足够，不再限制共享轴总数。[Lean](Ternary/BronzeeyeThreshold.lean)

## 把全局费用化成割容量（[附录 PU](paper/crestedlark.tex)）

定价拆成无法消去的交叠熵与非负网络割。供给、通道和出口只用实际盒对的交叠数据计算。[Lean](Ternary/CrestedlarkBill.lean)

## 不用遍历窗口的二元定价（[附录 PT](paper/mangotree.tex)）

每个盒子每条轴只需一个开关。相同双元素侧的费用是二乘二表，不同侧的双元素端报价只取 $X$ 或 $T/2$。[Lean](Ternary/MangotreeGlobal.lean)

## 交叠图上的逐窗换边（[附录 PS](paper/skatebird.tex)）

每个压力轴的三个子窗合计至少产生六次割边计费；未标记顶点可按轴、按窗口独立选择是否中转。[Lean](Ternary/SkatebirdTransport.lean)

## 混合边熵估计与七边费用结合（[附录 PR](paper/seedcracker.tex)）

[插值定理](Ternary/SeedcrackerDepth.lean)：若混合相交边的两端至多在 $k$ 轴上有完全相同的双元素侧，平均度门槛提高到 $5+3/(1+4k)$。任意 $d\ge1$ 均可取 $k=d-1$；这是充分条件而非全称证明。

## 平均交叠度不超过五即足够（[附录 PQ](paper/flowerpiercer.tex)）

[全局不等式](Ternary/FlowerpiercerGlobal.lean)：令 $T=2^d$，$H=\sum_x(J+4N-9-s-4w)_+$，则 $9T^2+S+4W+H\le T(2e+4m)$。因此若 $2e\le5m$，就有 $m\ge T$；任何反例必须满足 $2e\ge5m+9$。这还不是无条件解答。[Lean 判据](Ternary/FlowerpiercerDegree.lean)。

## 共用一条边的三个三角形（[附录 PP](paper/titmouse.tex)）

[书页型补偿定理](Ternary/TitmouseDouble.lean)处理两个公共顶点的情况。一次跨页补弦会强制第三个外顶点在该轴只有一个字母，与另两个外顶点实际不相交，因此连向它的两条边均免费。

## 三角形与四环只共用一个顶点（[附录 PO](paper/groundlark.tex)）

[单交点定理](Ternary/GroundlarkOne.lean)：四环内部边若有正费用，就要求两条实际对角线同时存在。这与三角形边要求的跨环补弦矛盾，故至少两条边免费。

## 三角形和四环的联合约束（[附录 PN](paper/emeraldtoucan.tex)）

[双对角线引理](Ternary/EmeraldtoucanTips.lean)把不接触三角形的四环边的正费用转化为两条实际对角线；[跨环补弦引理](Ternary/EmeraldtoucanPivot.lean)约束三角形边的竞争。两环没有共同顶点时总费用至多八个半单位。

## 分离标记三角形与边不交的四环（[附录 PM](paper/firetail.tex)）

[分解引理](Ternary/FiretailSquare.lean)证明有标记三角形的七边窗口中，余下四边形成四个不同盒值上的四环。不能把边不交误当成顶点不交；两环还可能共用四环的一对相对顶点。

## 七环的半价总费用至多十（[附录 PL](paper/cootbill.tex)）

[七环补偿定理](Ternary/CootbillCost.lean)：若七条边按半单位计的总价超过十，则每个顶点都触发一次补弦，进而每条边都能折价至多一，总价反而至多七。该结论尚未包含有标记三角形的七边窗口。

## 无标记三角形的七边窗口只能是七环（[附录 PK](paper/marshwren.tex)）

[七环判定](Ternary/MarshwrenCircuit.lean)逐边追踪剩余图的奇偶性，证明七条边形成七个不同盒值上的一个环。每条边的[提示值](Ternary/MarshwrenLocation.lean)只能在相邻两个顶点中选取。

## 在剩余图上逐条删除标记边（[附录 PJ](paper/paintedfinch.tex)）

[奇偶不变量](Ternary/PaintedfinchExtend.lean)允许沿两个奇度端点之一继续删边。若剩余图所有度数均为偶数，则剩余边数不能是 1 或 2；若为 3 就出现[标记三角形](Ternary/PaintedfinchSmall.lean)。

## 在盒值上删边而不假设没有重复盒（[附录 PI](paper/rosybill.tex)）

[删边计数引理](Ternary/RosybillSum.lean)利用实际交点证明无标记窗口中每条标记边的两个端点各只出现一次，因此能按盒值删边、按出现次数核算费用。

## 两次邻接补弦必定强制两个不同的星号位置（[附录 PH](paper/chukar.tex)）

[双星号引理](Ternary/ChukarTwo.lean)证明两次补弦若用同一轴，将迫使一条额外的路径边在薄三角形中存留。[邻居数引理](Ternary/ChukarOnly.lean)将两个可能的提示值转化为至多两个实际邻居。

## 缺弦强制相邻三角形的星号位置（[附录 PG](paper/treehunter.tex)）

[邻接强制引理](Ternary/TreehunterShadow.lean)证明：当两个窗口相差一轴，三角形补回一条缺弦时，只要相邻的另一条弦在实际覆盖中存在，同一轴就必为那个相邻三角形的强制星号。

## 所有无标记窗口都保留至少一条提示边（[附录 PF](paper/sittella.tex)）

[割奇偶引理](Ternary/SittellaSurvive.lean)不限制 $J_x$。若邻近的三角形窗口在星号侧，而 $N(x)=0$ 的窗口在字母侧，则三角形的三条边全都保留。反向时至少保留通向第三盒的一条边。

## 将局部省下的费用保留到全局不等式（[附录 PE](paper/greenlet.tex)）

[全局返还项](Ternary/GreenletRebate.lean)：以半个单位计价，记新费用为 $P(x)$，旧费用为 $C(x)$，则每个窗口均有 $R(x)=2C(x)-P(x)\ge0$，且 $21\cdot4^d+2F+3S+12W+\sum_x R(x)\le2^d(5e+9m)$。

## 两个强制星号带来的半价补偿（[附录 PD](paper/indigochick.tex)）

[三角形折价引理](Ternary/IndigochickPrice.lean)把三盒在某轴没有公共字母这一事实转化为私有出口。两个这样的轴给出两个不同出口，从而可以对至多有两个目标邻居的竞争行使用半价定理。

## 固定翻转下修复缺边的唯一性（[附录 PC](paper/fruitdove.tex)）

[唯一修复](Ternary/FruitdoveUnique.lean)：在任意固定的逐轴翻转规则下，若窗口未标记某一条边，则其邻居中至多一个能标记该边；规则不必由这条边本身给出。

## 相邻目标不超过两个时的半价定理（[附录 PB](paper/citrine.tex)）

[半价定理](Ternary/CitrineDiscount.lean)：设 $G$ 为目标，$E$ 为全价行，$B$ 为每行至多看见两个目标的折价行。若其余行邻接目标的标签一致，每个目标都有私有出口且接触 $B$ 的目标至少有两个，则 $2|G|\le 2|E|+|B|$。目标一侧不再限制邻接的折价行数。

## 可折价邻行至多一个时不损失秩（[附录 PA](paper/desertlark.tex)）

[私有出口引理](Ternary/DesertlarkKernel.lean)表明：在其余行邻居标签唯一的条件下，若目标都有私有出口，且接触双邻居折价行的目标有两个私有出口、至多接触一行，则全价行数不少于目标数。

## 两条不同标记的邻接贡献（[附录 OZ](paper/fantailshrike.tex)）

[能量转移不等式](Ternary/FantailshrikeTransfer.lean)把所有私有出口处的平方和控制在双邻居行的相邻平方和之内；同一行至多有两个目标邻居，标签可以不同。

## 按标签分别计算独占的出口（[附录 OY](paper/longbill.tex)）

同一收费行可以同时是不同组的独占出口，只需每一组各自有唯一邻点。若算子在这行取零，这些邻点的平方都得到补偿。若邻点全属同一组，行能量恰为零。[定义](Ternary/LongbillPrivate.lean) · [求和](Ternary/LongbillCredit.lean)

## 单个邻点的平方与整组能量（[附录 OX](paper/crowtit.tex)）

一个输出行若只有一个邻点有贡献，带符号算子在这一行精确保留该邻点的平方。另一方面，任取一组输入，限制到组内后与其余部分的像仍然正交。这允许保留每行的正负贡献，而不是一有歧义就付整行费用。[平方](Ternary/CrowtitSingle.lean) · [正交](Ternary/CrowtitEnergy.lean)

## 无附加侧条件的平均度门槛提高到 4.8（[附录 OW](paper/berrypecker.tex)）

令 $m$ 为盒子数，$e$ 为实际相交的盒对数，$F$ 为五环窗口数。新界为 $21\cdot4^d+2F+3S+12W\le2^d(5e+9m)$，其中 $S,W$ 是删去已标记顶点后得到的两个非负计数。因此 $5e\le12m$ 足够，反例必须满足 $5e\ge12m+21$。若混合边至多共享四个完全相同的双元素侧，平均度五也足够。[联合定价](Ternary/BerrypeckerPrice.lean) · [平均度](Ternary/BerrypeckerDegree.lean) · [消元](Ternary/BerrypeckerInterpolate.lean)

## 让三角形的固定星延伸到免费五环（[附录 OV](paper/gyrfalcon.tex)）

对每条交叠边，只给存在歧义的五环窗口收费。其余五环窗口只要保留一条通向第三盒子的边，就仍固定原来的星号。把这一点代入稀疏边界定理，得到逐边的总费用界。[固定星](Ternary/GyrfalconPin.lean) · [延伸](Ternary/GyrfalconPacket.lean) · [求和](Ternary/GyrfalconTransfer.lean)

## 五环至多有一条歧义边（[附录 OU](paper/trumpeter.tex)）

对五环上的每条边，分别检查同一覆盖中相邻的三角形窗口。若同一边能看到两个不同的第三盒子，就会排除在它之前的两条边也有这种歧义。由五环的循环次序，最多只剩一条。[相邻窗口](Ternary/TrumpeterLocation.lean) · [实际弦约束](Ternary/TrumpeterConflict.lean) · [计数](Ternary/TrumpeterBill.lean)

## 翻转坐标迫使一条弦实际不相交（[附录 OT](paper/whimbrel.tex)）

研究同一条边的相邻标记窗口时，可以把所有边的变化同时投影到同一个坐标。满足指定变化的三边绕路，必迫使两条候选弦之一在原盒子中就不相交，而不只是当前窗口没有标记。[坐标](Ternary/WhimbrelDirection.lean) · [弦](Ternary/WhimbrelChord.lean)

## 五边形与真实邻点（[附录 OS](paper/treetop.tex)）

若窗口没有盒子标记且恰有五个交叠标记，忽略孤立点后一定是一个五环。证明直接处理盒子列表和重复值；环上的弦在当前窗口不亮，但在原交叠图中仍可能存在。[五环](Ternary/TreetopRing.lean) · [邻点](Ternary/TreetopRotate.lean) · [重复值](Ternary/TreetopValues.lean)

## 只给一部分外边界付费（[附录 OR](paper/plumetail.tex)）

在翻转图中，对每个目标点选一组含它的点。如果未收费处的闭邻域对这组点的归属没有歧义，而且扩张到这些未收费邻点后仍固定某一颗星，那么目标点总数不超过收费点数。无需假设两个外部点之间也相容。[限制向量](Ternary/PlumetailIsolate.lean) · [边界定理](Ternary/PlumetailReach.lean)

## 联合定价把平均交叠度门槛进一步提高（[附录 OQ](paper/frogmouth.tex)）

若每对有单、双元素侧混合的相交盒子最多在 $k$ 轴取相同的双元素侧，那么 $(3+8k)e\le(12+18k)m$ 足够。不混合的边不受这个限制。总可取 $k=d-1$（$d\ge1$）；取 $k=0$ 时平均度门槛为八。[消元](Ternary/FrogmouthEliminate.lean) · [Lean 侧条件](Ternary/FrogmouthCriterion.lean)

## 交叠分割的熵与真正需要付费的混合边（[附录 OP](paper/turnstone.tex)）

把每个盒子的双元素侧数按有向边分摊，重合二点迹恰好抵消两端共同形成的部分。只剩下每个盒子被相邻盒子分割的熵，以及共同双元素侧数乘单端标记次数。[Lean 熵界](Ternary/TurnstoneScore.lean) · [费用判据](Ternary/TurnstoneCost.lean)

## 共同双元素侧给出的精确返还（[附录 OO](paper/saltator.tex)）

对相交的盒对，令 $h$ 为取完全相同双元素侧的坐标数，$r$ 为第一个盒子被交集固定的双元素侧数。第一个端点和边共同标记的窗口有 $2^{d-r}$ 个，重合二点迹数恰是双端标记数的 $h/2$ 倍。[Lean](Ternary/SaltatorAll.lean)

## 用同一个四字母表计算三个交叠量（[附录 ON](paper/stoneturner.tex)）

把单端标记、双端标记和重合二点迹放在同一递推中计算。出现重合二点迹时，要么这一轴三个局部迹全为一，要么三个全为二。[Lean](Ternary/StoneturnerRecur.lean)

## 将任意顶点价格分配给有向相交边（[附录 OM](paper/scaup.tex)）

盒子被标记时只留下一个点，因此只有一条关联边被标记。按被标记的端点分别计数，可在每个窗口准确转移任意盒价，还能把单端标记总量和前面的配对补偿直接相连。[Lean](Ternary/ScaupAccount.lean)

## 每对重合二点迹返还四个计分单位（[附录 OL](paper/tuftedduck.tex)）

在每个窗口内同时去掉所有相同二点迹的盒对。原窗口的总迹模四不变，每个子窗口的总迹模二不变。余下盒子仍至少付六分，因此原来的基本不等式能按每对额外加四分，也适用于加权计数。[Lean](Ternary/TuftedduckScore.lean)

## 同一窗口内重合的二点迹可以同时抵消（[附录 OK](paper/riverchat.tex)）

若两个盒子在窗口里截出相同的两个点，那么任何子窗口都无法区分它们。证明使指定盒子变为奇数迹的切片能取在原窗口之内，因此不会破坏其他盒对的抵消。[Lean](Ternary/RiverchatMatched.lean)

## 消去三角形的每条边只需付一次费（[附录 OJ](paper/sabrewing.tex)）

若按盒值删去 $r$ 条边后没有三角形，则 $e+r\le3m$ 足够，原判据为 $e+2r\le3m$。同时得到含配对补偿的无条件下界 $15\cdot4^d+18W+3S\le2^d(4e+6m)$。[加权定理](Ternary/SabrewingWeighted.lean) · [Lean 判据](Ternary/SabrewingCriteria.lean)

## 只对剩余图有三条边且全为偶度的窗口收费（[附录 OI](paper/scrubwren.tex)）

对一条实际相交边，记删点后的出现次数为 $h$，其中剩余图恰为一个三角形的次数为 $t$。即使窗口在别处有顶点被标记，也有 $2t\le\min(2^d,2h)$。[Lean](Ternary/ScrubwrenCap.lean)

## 删掉所有已标记顶点后，半数界仍成立（[附录 OH](paper/triller.tex)）

只要求三角形的两个端点在剩余图中没有额外邻居，允许它们与任意多个已标记顶点相连。翻回星号时第三盒仍未标记，保留下来的边不会因删点而消失。[Lean](Ternary/TrillerPatch.lean)

## 无三角形限制的平均交叠度门槛提高到 4.5（[附录 OG](paper/pinkfoot.tex)）

令 $m$ 为实际盒数、$e$ 为相交盒对数，均按出现次数计。证明 $15\cdot2^d\le4e+6m$，因此只要 $4e\le9m$ 就有 $m\ge2^d$。若恰好少一个盒子，必须有 $4e\ge9m+15$。[薄窗计数](Ternary/PinkfootCensus.lean) · [Lean 主定理](Ternary/PinkfootGraph.lean)

## 每条交叠边同时约束所有第三盒（[附录 OF](paper/duskywing.tex)）

若标记的边在三角形中，且两个端点都没有连向三角形以外的标记边，称为干净。相邻干净窗口的第三个盒子不能更换。因此每条边所有干净窗口的并集至多占标记该边的窗口的一半；第三个盒子仍可连向别处。[Lean](Ternary/DuskywingHalf.lean)

## 三条交叠边共同标记的实际约束（[附录 OE](paper/forktail.tex)）

固定两个盒子，仅在它们取不同双元素侧时翻转。若在公共字母端两个盒子都和第三盒相交并标记，翻回星号后至少保留一条关联边。三个盒子没有公共点时，同时标记三边还必然固定某个星号。[翻转](Ternary/ForktailJoint.lean) · [固定轴](Ternary/ForktailPin.lean)

## 允许不同连通块固定不同坐标（[附录 OD](paper/hawkowl.tex)）

若在目标集合内沿翻转边移动不会离开所在组，而且每组都固定了某个活跃坐标为星号，则目标集合至多占允许区域的一半。不需要一根全局公共轴。[Lean 定理](Ternary/HawkowlBound.lean)

## 四字母窗口上的自伴性（[附录 OC](paper/coalcrest.tex)）

证明按窗口枚举得到的内积与原论文的计数归一化一致，翻转算子自伴且保正交。[Lean](Ternary/CoalcrestAdjoint.lean)

## 可跳过坐标的带符号翻转算子（[附录 OB](paper/shortwing.tex)）

把黄皓的带符号立方体矩阵递归写在四字母窗口上。只激活指定坐标，算子的平方恰是活跃维数乘恒等算子。[Lean](Ternary/ShortwingSquare.lean)

## 不要求各组互斥的半数引理（[附录 OA](paper/torrentduck.tex)）

用整数消元和正交性证明：若在目标区域内可以分别截取每一组，且没有非零向量连同其像都支撑于该组，则目标区域至多占允许位置的一半。[Lean 消元](Ternary/TorrentduckKernel.lean) · [半数引理](Ternary/TorrentduckHalf.lean)

## 同一对轴上的三色共同支撑（[附录 NZ](paper/littleowl.tex)）

筛出起点取某种双元素侧、终点取单元素侧的实际盒子，再投影掉这两根轴。在严格箭头的同一见证窗上，正向三种颜色计数全奇，反向三种全偶。每条保留的箭头对**同一个终点**每色至少需要四个实际盒子，且正反向之和不能由三个盒子在双星号窗口上表示其奇偶性，即使允许错一个窗口。[Lean 奇偶分离](Ternary/LittleowlSeparate.lean) · [强连通结论](Ternary/LittleowlEnough.lean)

## 三盒核心的强连通门槛从五轴提高到八轴（[附录 NY](paper/tailorbird.tex)）

在任意维若 $m\le2^d$，即使只保留能经受所有 $8q+w\le25$ 删除的严格箭头，仍有至少八个富轴强连通。压力图限制在三盒无法修复的轴上，分量至多七轴就能推出严格下界。十维的一盒核心至少需要九轴分量。大维数可提高抗删除盒数门槛，例如二十维提升到 116 盒。[Lean 主定理](Ternary/TailorbirdStrict.lean) · [富轴推论](Ternary/TailorbirdRich.lean)

## 七个割只需检验两个端点（[附录 NX](paper/scarletwing.tex)）

对任意 $d\ge10$，单轴和七轴两项预算足以控制所有中间大小。不仅可以删去容易覆盖的箭头，还可以让不同箭头选择不同的盒数和单窗数组合。[Lean 统一估计](Ternary/ScarletwingTests.lean)

## 只留下抗删除的严格箭头（[附录 NW](paper/clapperrail.tex)）

保留能抵抗给定区域内每一种删除的严格箭头。若每种轴集大小都通过相应的费用检验，就能在这个更稀疏的图中找到大的源分量。每个分量内的入箭头保证单元素侧，出箭头保证该轴的全部压力窗不能被小盒族擦除。[Lean 图定理](Ternary/ClapperrailWall.lean) · [核心轴推论](Ternary/ClapperrailCore.lean)

## 同一条严格箭头抵抗整个费用区间（[附录 NV](paper/whistler.tex)）

十维 $m\le1024$ 时，对任意七轴集，都能先固定一条严格入箭头，再任意选择 $8q+w\le25$ 的删除方式，仍有见证窗。其起点在该轴集的漏窗中能抵抗 $8q+w\le179$ 的所有删除。两种预算都允许标记盒和单窗混用。[Lean 证明](Ternary/WhistlerPair.lean)

## 普通盒、带指定星号的盒与单窗统一计费（[附录 NU](paper/bluefinch.tex)）

十维若 $m\le1024$，任意七轴集的漏窗都需要 同时满足 $8a+w\ge540$ 和 $8a+2w\ge577$。这里 $a$ 是指定星号盒数加普通标记盒数的两倍，$w$ 是额外删除的单窗数。因此只用带指定星号的盒，至少要 73 个。[Lean 证明](Ternary/BluefinchExclude.lean)

## 保留外部星号，标记盒费用减半（[附录 NT](paper/longspur.tex)）

起点为 $i$ 的见证窗必有 $x_i=*$。在切到这根轴时，三个字母分支都不需要这笔修复费；星号分支才按普通价支付。不同起点可以各自保留自己的星号约束，再合并费用。[Lean 切片证书](Ternary/LongspurSplit.lean)

## 跨界箭头的两个端点都可以预先固定（[附录 NS](paper/gumleaf.tex)）

只保留指向**本身无压力**的星号轴的箭头。在十维 $m\le1024$ 时，对任意七轴集，先固定外部起点及内部终点，再任意擦掉一个标记盒和另外九个窗口，仍有窗口见证这条箭头。[Lean 证明](Ternary/GumleafHard.lean)

## 压力图的源强连通分量至少有八轴（[附录 NR](paper/cardinal.tex)）

若 $d>0$ 且 $m\le 2^d$，在每个未标记窗口**任意只选一个**压力方向，让它指向该窗其余星号轴。所得图的每个源强连通分量都至少有八轴，十维和十一维至少九轴。因而压力图分量至多七轴时，严格有 $m>2^d$。这里不是早期的投影活跃图；证明既不逐个给五轴窗口定价，也不要求分量独立。[Lean 选边](Ternary/CardinalAssign.lean) · [主结论](Ternary/CardinalWidth.lean)

## 每个至多七轴的非空集合都要从外部获得压力（[附录 NQ](paper/bristlebird.tex)）

若 $m\le 2^d$，每个这样的轴集都有漏窗。十维时，任意一个、七个、八个指定轴分别至少有 9,842、540、77 个不同漏窗；十一维任意八轴至少有 6 个。反过来，若 $2\le r\le 7$ 且 $q$ 个标记盒足以擦掉所有漏窗，则 $128(m+2q)\ge129\cdot 2^d$。[Lean 证书](Ternary/BristlebirdGains.lean)

## 只给指向指定轴集的漏窗计费（[附录 NP](paper/rosyfinch.tex)）

在 $r$ 个指定轴中有星号、却没有压力方向的未标记窗口才算漏窗。设 $k=d-r$，用 $q$ 个标记盒擦除后还剩 $w$ 个漏窗。则 $2^k(m+2q)+2w\ge b_r4^k+e_r3^k$；把漏窗两两配对还能将 $2w$ 换成 $w$，代价是右端减 $4^k-3^k$。[切片](Ternary/RosyfinchWalk.lean) · [Lean 双界](Ternary/RosyfinchForce.lean)

## 不要求覆盖点，七维仍至少 129 盒（[附录 NO](paper/treepipit.tex)）

非点压力下界在一至八维依次为 $2,5,11,20,37,69,129,241$。二至七维都严格超过 $2^r$；七维只比排除 128 盒所需的加权总价高 7,644，三维的额外一个盒子起了作用。[Lean 价格](Ternary/TreepipitLayer.lean) · [下界表](Ternary/TreepipitNumbers.lean)

## 三维漏点仍需十一个盒子（[附录 NN](paper/copperbird.tex)）

二维的五盒临界族只能含秩一盒。这使三维只用非点条件也能排除十盒：若有全双元素盒，三轴的切片总数至少为 51，却至多为 50；否则至多为 47，必有一轴上的三个切片同时取等，代回层不等式得到 $162\le160$ 的矛盾。[Lean 二维刚性](Ternary/CopperbirdRigid.lean) · [三维下界](Ternary/CopperbirdCube.lean)

## 只对非点窗口要求压力（[附录 NM](paper/meadowlark.tex)）

放宽到允许漏掉实际点，但点覆盖数仍为偶数。每个没有标记、至少含一个星号的窗口都须有压力方向。把点层权重设为零后，端点定价仍可用，一、二维分别至少要 2、5 个盒子。[Lean 非点条件](Ternary/MeadowlarkTest.lean) · [层不等式](Ternary/MeadowlarkLayer.lean)

## 十至十二维都需要九个独立压力列（[附录 NL](paper/stork.tex)）

若 $m\le2^d$，在十、十一、十二维，任意八列分别至少漏掉 119、197、63 个未标记行。还能提前固定九列，任删 $q$ 个盒子的标记行后，仍分别有至少 $60-8q$、$66-16q$、$16-16q$ 个行互不相交的单位三角子矩阵（负数取零）。若允许删完再选，则可分别先删 15、14、3 个盒子。这些是反例必须具备的结构，不是排除反例的证明。[Lean 固定九列](Ternary/StorkPacking.lean) · [后选与漏行](Ternary/StorkAfter.lean)

## 固定同一组八列，得到行互不相交的三角子矩阵（[附录 NK](paper/whiteeye.tex)）

$d=7+k\ge10$，若 $m\le2^d$，能在删除前固定八列的顺序。任删 $q$ 个盒子标记的行后，还能取出至少 $\max(0,\lceil(4\cdot4^k+16\cdot3^k)/k\rceil-2^{k+1}q)$ 个互不共用行的单位三角子矩阵。十维未删时至少 230 个，删 10 个盒子后仍至少 70 个。每个位置的候选行都在更早的列上为零，所以不同位置不可能重复使用同一行。[Lean 同时构造](Ternary/WhiteeyeDisjoint.lean) · [打包定理](Ternary/WhiteeyePacking.lean)

## 只核验最后一档，就能选出固定八列（[附录 NJ](paper/thrush.tex)）

令 $d=7+k\ge10$，$m\le2^d$。记 $P_{k,c}(q,w)=2^{k+1}q+cw$，并把预先指定的删除代价与随后允许的 $k$ 倍删除代价相加，记为 $B_{k,c}$。只要整个允许范围统一满足 $B_{k,1}<4\cdot4^k+16\cdot3^k$ 或统一满足 $B_{k,2}<5\cdot4^k+15\cdot3^k$，就能固定八列的共同三角顺序。两种门槛各有自己的选列结果。[Lean 证明](Ternary/ThrushSeven.lean)

## 同一列顺序抵抗一个范围内的混合删除（[附录 NI](paper/flyeater.tex)）

允许同时删去盒子的整片标记行和零散窗口。每步用各候选列最昂贵的一份删除方案给其余方案定上界，因此只需一个共同的线性定价，不要求不同列用同一个删除方案。若删 $q$ 盒后还能任删至多 $t-1$ 行，就能构造出每个非空列子集的至少 $t$ 个互异见证行，每行恰好命中一次。[Lean 选列](Ternary/FlyeaterSteps.lean) · [互异见证](Ternary/FlyeaterMany.lean)

## 定量计算任意一组压力列漏掉了多少行（[附录 NH](paper/mistletoebird.tex)）

设 $d=r+k$，$r$ 维 lit 下界为 $b$，实际双覆盖下界为 $b+e$。对任意至多 $r$ 列，删掉 $q$ 个盒子标记的行后，若还有 $w$ 个未命中的未标记窗口，则令 $G=b4^k+e3^k-2^k(m+2q)$，有 $2w\ge G$ 和 $w\ge G-4^k+3^k$。改进来自全部 $3^k$ 个纯字母分支仍是实际双覆盖，配对时也不必多付一单位。[Lean 两个下界](Ternary/MistletoebirdBound.lean)

## 分开计算整盒删行和单独删行（[附录 NG](paper/hornedowl.tex)）

任意两个窗口都能被同一个盒子标记。若初始删除 $q$ 个盒子的标记行，另列出 $w$ 个窗口就能包含所选压力列漏掉的所有行，则在末端维数有 $b\le m+2q+\min(2w,w+1)$。沿所选列以外的轴切割时，一个盒子进入两个分支，一个单独窗口却只进入一个。因此配对要留到最后一步。[Lean 配对](Ternary/HornedowlPair.lean) · [逐行切片](Ternary/HornedowlSplit.lean)

## 任意维数下固定八列，抵抗指数多个删除盒（[附录 NF](paper/greylark.tex)）

设双覆盖 $m\le2^d$，$d\ge8$。给定初始删除盒族 $D$，只要 $256(|D|+(d-7)q)<5\cdot2^d$，原压力矩阵就有固定八列，在随后任意 $q$ 个盒子删行后仍线性无关，而且每个非空子集都有恰好一次命中的行。十维可先固定八列再删 6 个盒子的行，或先删 19 个再选八列；二十维分别是 1575 和 20479。后者删完后没有七列能命中全部剩余行。没有断言这八列同属一个强连通分量，仍未排除所有反例。[Lean 一般判据](Ternary/GreylarkSteps.lean) · [换序与算例](Ternary/GreylarkLimits.lean)

## 先选列，后删行：让每个非空子集都能被单独命中（[附录 NE](paper/pintail.tex)）

初始删除盒族为 $D$。若对每个 $0\le j<s$ 都有 $m+2(|D|+(d-j)q)<b_j2^{d-j}$，则可提前固定 $s$ 列，保证再删任意 $q$ 个盒子的标记行后，每个非空子集都存在只在其中一列取 1 的剩余行。关键是若每个备选列都能分别被消除，把这些删除方案合并就会违反投影下界。[Lean 选列](Ternary/PintailSelect.lean) · [独立性](Ternary/PintailRank.lean)

## 只要求未标记行存在压力方向的维数下界（[附录 ND](paper/goosander.tex)）

把非线性端点定价推广到 lit 盒族，逐维核验 $r=0,\ldots,8$ 的下界 $2,3,6,11,21,39,72,133,247$。前八项都严格大于 $2^r$。这里不要求每一点重数都是模四余二，不能直接套用先前更强的模四下界。[Lean 定价](Ternary/GoosanderLayer.lean) · [整数证书](Ternary/GoosanderFloors.lean)

## 删除任意盒子的标记行后，多少压力列能命中全部剩余行？（[附录 NC](paper/browncreeper.tex)）

只要求点重数为偶数，并且每个未标记窗口都有压力方向，称这样的盒族为 lit。若 $r$ 维 lit 盒族都至少有 $b$ 个盒子，在 $d=r+k$ 维删掉任意 $q$ 个盒子标记的行后，只要有至多 $r$ 列能命中剩余全部未标记行，就必须有 $m+2q\ge b\,2^k$。证明把删除盒各追加两次，再沿所选列以外的轴取四种切片。命中只需有一个 1，不要求异或为 1。[Lean 归约](Ternary/BrowncreeperProjection.lean)

## 任意自适应顺序下都必须出现指数多个互不相交的亏损切片（[附录 NB](paper/brushbird.tex)）

写 $d=6+k$。只考虑前 $k$ 次切割中第一次出现星号后进入的子树。若双覆盖有 $m+\delta\le2^d$ 个盒子的预算，则对每个 $1\le a\le15$，记 $N_a$ 为这些子树中亏损超过 $a$、但全部严格后代都不超过 $a$ 的节点总数，有

$$((15-a)3^k+(a+\delta)2^k)^2\le9a^2(4^k-3^k)N_a.$$

固定 $a<15$，同一门槛下互不相交的切片数至少按 $(9/4)^k$ 增长。十维中，若盒数不超过 1024，对门槛 1、2、4、8 分别至少需要 840、187、37、5 个。不同门槛的计数不能直接相加。还未证明实际覆盖无法容纳这些切片。[Lean 主定理](Ternary/BrushbirdForce.lean) · [整数推论](Ternary/BrushbirdNumbers.lean)

## 从第一次出现星号的位置合并各层亏损（[附录 NA](paper/catbird.tex)）

三个字母子树继续向下计费，星号子树从这里开始按超标节点数计费。加权柯西不等式将各层系数精确合并为 $9a^2(4^k-3^k)$，无需开平方或假设各切片独立。[Lean 证明](Ternary/CatbirdSum.lean)

## 在任意自适应切片顺序下计数互不相交的亏损切片（[附录 MZ](paper/hawkfinch.tex)）

每次切哪一轴都可根据已见符号决定。若 $m+a<2^d$，最后超出门槛的切片数 $N$ 满足 $(2^d-m)^2\le9a^2N$。对偶覆盖，取 $a=1$ 时数到的恰是最后一层的全空线。这个结论单独用于总盒数接近 $2^d$ 时较弱，后文将改从字母切片的强制盈余计费。[Lean 证明](Ternary/HawkfinchLine.lean)

## 把亏损的平方分摊到最后一次超出门槛的节点（[附录 MY](paper/antpitta.tex)）

在四叉切片树中，只数亏损超过 $a$ 且所有严格后代都不再超过 $a$ 的节点。若当前亏损 $g>a$，这些互不包含的节点至少有 $g^2/(9a^2)$ 个，且每个亏损都在 $(a,2a]$。中间回落后再次超标也会计入。[Lean 证明](Ternary/AntpittaCount.lean)

## 删除五个盒子后，非零且互异的压力列仍然线性无关（[附录 MX](paper/seaparrot.tex)）

在临界实例中删掉至多 $2\delta+4$ 个盒子的标记行，消失的二元列和只能由零列组成。增加到 $2\delta+5$ 个时，任何消失列和里的非零列都必须有完全相同的搭档。回到原覆盖，附录 MT 的同一组强连通轴可承受任意三个盒子的删除。零列和重复列的分类只针对临界矩阵。[Lean 证明](Ternary/SeaparrotTwin.lean)

## 每个入选星号都必须单独支付全部字母盈余（[附录 MW](paper/fairybird.tex)）

设 $E_i$ 是三个字母切片超出严格下界的盈余之和。删除列和的盒族，在每个入选轴 $i$ 都至少要有 $2\delta+3+E_i$ 个单元素侧；混合轴再加一，有一、二个入选入邻点时分别再加二、三，三个入邻点且有共同单元素侧时再加四。这里的计数只算在该轴真正能标记星号的盒子。[Lean 证明](Ternary/FairybirdThree.lean)

## 在任意切片顺序上共用一张整数盈余表（[附录 MV](paper/woodsnipe.tex)）

同一个删除盒族在所选轴的任意部分赋值上都给出非负整数盈余，四个分支之和精确等于父值的两倍。两轴变化可以逐层计入，三轴时利用完整保留侧型的分支。这把含混合轴的列和提高到可承受 $\delta+3$ 次删除。[Lean 证明](Ternary/WoodsnipeDelete.lean)

## 恰有两个变化分支时，一个字母分支保留邻轴的全部侧型（[附录 MU](paper/ochrewing.tex)）

在三色混合轴上，如果另一轴只在至多两个分支里变化，就可以选出一个字母分支，完整保留另一轴的所有侧型。用它同时约束三个轴，四个子费用总和由六提高到至少七。[Lean 证明](Ternary/OchrewingTriple.lean)

## 在原覆盖的同一组轴上同时强制三种障碍（[附录 MT](paper/hatchetwing.tex)）

若精确双覆盖不超过 $2^d$ 个盒子，则原覆盖的 $C_3$ 中有一个至少五轴的强连通诱导子图，其大小使有根定价判据失效，且**这同一组压力列**在任意两个盒子删除其标记行后仍在二元域上满列秩。先取全测试临界后代，再从那里开始有根定价归约，不要求两轮归约的掩码相同。[Lean 证明](Ternary/HatchetwingHard.lean)

## 只要含有混合轴，任意列和还能再多承受一次删除（[附录 MS](paper/campion.tex)）

非空列和只要含有一个混合轴，就能经受任意 $\delta+2$ 个盒子的删除。对于单列，成功删除至少需要 $2\delta+3+[i\text{ 为混合轴}]$ 个在该轴带单元素侧的盒子。普通盒在该轴的每种双元素侧也必须各自出现至少这么多次。[Lean 证明](Ternary/CampionDelete.lean)

## 亏损加一个盒子的任意删除仍保持压力矩阵满列秩（[附录 MR](paper/turaco.tex)）

临界实例亏损为 $\delta$。以所有同时未命中的窗口为行、各轴为列，记录是否受压。任取 $k>0$ 列，若用 $q$ 个盒子删掉它们奇偶和为 1 的全部行，则 $(2^k-1)q\ge 2^k(\delta+1)$。所以任意删除 $\delta+1$ 个盒子命中的行后，矩阵在二元域上仍然满列秩。[Lean 证明](Ternary/TuracoRobust.lean)

## 单独保留全部测试的临界实例归约（[附录 MQ](paper/tody.tex)）

从违反严格下界的偶填充实例出发，可以沿普通盒的实际切片链到达一个仍通过全部点测试的临界实例。它的每个非空投影都必须满足任意全测试修复后的严格费用界。这与此前只保留非点测试、但要求更强低维归纳假设的归约不同，不能把两者的假设直接合用。[Lean 证明](Ternary/TodyDescent.lean)

## 去掉缺少共同未命中见证的箭头后，仍有至少四轴强连通核心（[附录 MP](paper/puffleg.tex)）

如果存在大小不超过 $2^d$ 的精确双覆盖，那么在附录 LV 得到的同一失败实例中，即使删除所有缺少普通盒与掩码同时零命中见证的压力箭头，原来的至少五轴封闭强连通块里仍有至少四轴的封闭强连通子集。四轴是对**更小的图**的下界，不能当作原图的五轴界有数值提高。[Lean 证明](Ternary/PufflegHub.lean)

## 两箭头汇聚的三元组必有出口（[附录 MO](paper/sunbittern.tex)）

若实际未命中压力图中两个不同顶点同时指向同一轴，三者中必有一个指向三元组外。证明只用孙切片上一个单位的活跃增益，不再要求两个单位。[Lean 证明](Ternary/SunbitternMore.lean)

## 只保留实际未命中压力箭头，仍须留下两个不同目标（[附录 MN](paper/monkbird.tex)）

删掉所有没有掩码零命中见证的压力箭头后，任意封闭集内从任一混合轴出发，仍可只增添星号，得到一条高短缺路径。它的实际损失窗口没有共同自由星号，集内至少还有两个不同的未指定目标。[Lean 证明](Ternary/MonkbirdExit.lean)

## 最后一个高短缺切片的全部方向同时受限（[附录 MM](paper/crossbill.tex)）

从任一混合轴的星号出发，不断延伸到带活跃修正的短缺至少为 3、再也无法延伸而保持该性质的路径。此时短缺只能是 3 或 4，而且**每个自由轴**的四个子短缺都在 0 到 2 之间，至少两个恰为 2。[Lean 证明](Ternary/CrossbillBranches.lean)

## 每个混合轴都迫使实际损失窗口出现三种不同符号（[附录 ML](paper/greatauk.tex)）

同一失败实例中，每个混合轴都有三个实际受压窗口，普通盒和掩码均未命中，每个窗口都另含星号，且在同一个其他坐标上取三个两两不同的符号。这比只排除覆盖整个压力集的单盒修复更强。[Lean 证明](Ternary/GreataukAxis.lean)

## 联合修复只须覆盖奇数次翻转的窗口（[附录 MK](paper/firefinch.tex)）

任意切片是否修复成功，等价于新增掩码是否覆盖所有同时未命中且受压次数为奇数的相应窗口。计费只算新增掩码中的存活者。带活跃修正的短缺至少为 3 时，任何一个盒子都不足以修复残余非点测试。[Lean 证明](Ternary/FirefinchAvoid.lean)

## 多轴同时切片：测试丢失的充要条件（[附录 MJ](paper/crake.tex)）

无须封闭性，也不要求切片内普通盒全部消失。原本通过测试的窗口，在完成任意给定的切片后失效，当且仅当普通盒和掩码都未命中它，且**已切星号中受压方向数为奇数**。中间步骤失效也可在后续恢复；两次翻转恰好抵消。两种测试层级的预算都能用这个原维数判据验证。[Lean 证明](Ternary/CrakeLoss.lean)

## 不用低维归纳假设的两单位活跃门槛（[附录 MI](paper/cattleegret.tex)）

将此前的全覆盖假设削弱为局部条件。固定所有出现过普通单元素侧的轴后，若还剩 $r$ 个轴，则仅需切片上的非点测试通过。全无普通盒时允许存活数为 $2^r-1$，而只要一个普通盒存活，下界就升到 $2^r+1$。若全部测试通过，亏损必由指定星号上的压力触发。[Lean 证明](Ternary/CattleegretQuiet.lean)

## 第二位恰等于全部受压星号的奇偶和（[附录 MH](paper/wheatears.tex)）

对任意偶盒族，只要指定轴上的普通存活数为零，交叠体积和的第二个二进制位就等于指定星号中受压方向数的奇偶性。该恒等式无需封闭性。对实际含星零价叶，每个洞上必有奇数个方向受压，且该位是所有自由星处为 0、所有洞处为 1 的唯一命中奇偶模式。[Lean 证明](Ternary/WheatearsOdd.lean)

## 零价切片的压力线性关系由洞完全决定（[附录 MG](paper/stilts.tex)）

只要某方向在切片的某处受压，就能在掩码未命中的洞上找到该方向的受压见证。任意两个方向集合的受压数奇偶性若在所有洞上相同，则在整条切片上都相同。证明把每个压力方向编码成一个具体盒族，并允许与另一条短缺路径配对。[Lean 证明](Ternary/StiltsLinear.lean)

## 每个实际受压方向都必须支付三个高价（[附录 MF](paper/redstart.tex)）

把零价叶上“存在某个方向”加强为“每个出现过压力的方向”。只要某个星号有一个字母替换后的价格至多为 1，就能在整个外部切片上排除该方向的压力，而不仅是在未命中的洞上。[Lean 证明](Ternary/RedstartEvery.lean)

## 两个含星零价叶必有共同的外部见证（[附录 ME](paper/elepaio.tex)）

同一封闭块中任意两个含星的完整零价赋值，即使星号位置不相交，也能共用一组块外字母，同时使普通盒与掩码命中数均为零、普通盒交叠体积总和模 4 为 2。这直接适用于附录 LV 的实际反例归约。[Lean 证明](Ternary/ElepaioZero.lean)

## 短缺路径上的洞可以检出每一次奇偶变化（[附录 MD](paper/tinkerbird.tex)）

两份任意盒族的命中奇偶性若在所有带自由星号的窗口上一致，却在某处不同，则任何同自由轴的短缺路径上都有一个洞，其外部字母正好检出这个差异。特别地，给定非点奇偶性后，洞上的取值唯一决定整条切片的奇偶模式。[Lean 证明](Ternary/TinkerbirdUnique.lean)

## 两条短缺路径必有同一个外部洞（[附录 MC](paper/treepie.tex)）

若掩码命中路径上所有带外部星号的窗口，存活数却小于 $2^r$，则恰短缺一个，每个自由轴都有至少两个字母继续短缺。任取两条自由轴集合相同的短缺路径，即使掩码和指定符号不同，也能用同一组外部字母同时避开两边的掩码。[Lean 证明](Ternary/TreepieCommon.lean)不预设轴顺序。

## 七轴边界根价最低为 134，乘积族的最小值也已确定（[附录 MB](paper/bristlehead.tex)）

允许重选全部点价格，七轴构造根价最低仍为 134，高出门槛 6。对 $n\ge7(k+1)$ 的循环乘积，最低根价恰为 $2^n+7^{k+1}-1$，而单星亏损仍至少 $2\cdot7^k$。[Lean 最小值定理](Ternary/BristleheadSharp.lean)同时给出可达性与下界。

## 完整非点价格固定时，根价最低能降到多少（[附录 MA](paper/tapaculo.tex)）

对每行至少有一处类型 2 的逐对冲突行族，允许任意升降点价格。最小根价恰为 $2^n+|R|-[\text{每行都含类型 }0]$。若能降价，则每个二元点矩形都必须含一个降 1 的点。[Lean 最优性定理](Ternary/TapaculoMinimum.lean)不要求修改是单调的。

## 单调逐点降价的刚性（[附录 LZ](paper/snowcock.tex)）

若完整非点价格固定，完整点价格只能不变或降 1，则根价一旦降低，所有合法的部分赋值上都恰好减去同一个二元矩形的指示函数。[Lean 分类定理](Ternary/SnowcockLoss.lean)从根处分裂和所有扩展继承零值推出这一结论。

## 纯点二元矩形可以整体扣除（[附录 LY](paper/fieldfare.tex)）

若某个每轴删一个字母的点矩形上价格恒为 1，可把根价降 1 并保留全部带星价格。若同规模没有严格根亏损的带根障碍，则全测试型障碍的高价点必须击中每个这样的矩形。[Lean 证明](Ternary/FieldfareForce.lean)只改价格，不声称可直接从实际覆盖删盒。

## 任意重选整层点价格都修复不了带符号柱体反例（[附录 LX](paper/guira.tex)）

只须完整非点价格不降、原单星零价保留。若有 $m$ 行用过因子 2，根价至少 $2^n+m-1$，各单星至少 $2^{n-1}-m$。带根障碍就会同时要求 $m\le1$ 和 $m\ge2$。[Lean 排除定理](Ternary/GuiraExclusion.lean)适用任意维数、任意逐对冲突行族。

## 整层点窗口改价的整数比较原理（[附录 LW](paper/seabird.tex)）

两个正规价格若在完整非点窗口上 $p\le q$，在完整点窗口上 $p\le q+1$，则根处仍有 $p\le q+1$，与维数无关。一单位损失取等时，每个方向都至少有两个字母继续取等。[Lean 证明](Ternary/SeabirdCompare.lean)在每层使用整数取整，而非只在最后估计总量。

## 从原始反例提取同一实际失败实例，而不只提取规模（[附录 LV](paper/ptarmigan.tex)）

若双覆盖不超过 $2^d$ 盒，可沿真实切片找到失败盒族、共用掩码和一个 $5\le n\le d$ 的封闭强连通混合块；对应原轴在三盒核心中仍强连通。该块及同一实例的所有非空封闭混合块都产生带根障碍。[Lean 归约](Ternary/PtarmiganRooted.lean)说明证明 $\mathcal Q(5),\ldots,\mathcal Q(d)$ 就足够，但尚未证明它们全部成立。

## 记录从原始普通盒族到失败实例的实际切片链（[附录 LU](paper/tinamous.tex)）

严格界若失败，沿普通盒族做一串真实的字母或星号切片，可到达所有真后代都通过、根却失败的实例。其每个混合轴都映回原三盒不可补偿核心，压力箭头也沿同一映射保留。[Lean 降维定理](Ternary/TinamousDescent.lean)不声称辅助掩码也是原掩码的切片。

## 所有封闭混合块共用同一份掩码（[附录 LT](paper/bullfinch.tex)）

如果所有真后代都通过三项归纳预算，当前偶盒族却失败，那么可先选一份掩码，再任意选非空封闭混合块；每个块的实际存活数价格都构成带根障碍。[Lean 证明](Ternary/BullfinchActual.lean)的量词顺序是先存在掩码，再对所有块成立。

## 把单星缺口变成结论而不是假设（[附录 LS](paper/goldeneye.tex)）

新判据 $\mathcal Q(n)$ 保留根价、纯字母下界和取等时的二分支条件。仅用根处分裂就能推出每颗单星至少亏 2；若取等时每个字母都多付 1，单星至少亏 3。[Lean 定理](Ternary/GoldeneyeStar.lean)也说明 $n\le4$ 时没有这种带根约束的障碍。

## 同一实例的根价与全深度奇支撑（[附录 LR](paper/honeysucker.tex)）

每条非空纯字母路径都保留原测试级别的下界。若有奇见证，可选同一个路径族：从空路径开始，无论下一步选哪个未用轴，都有至少两个字母继续留在族内；族中每条非空路径至少多付一单位。[Lean 证明](Ternary/HoneysuckerFork.lean)不要求事先固定轴顺序。

## 七轴起所有规模的单星价都可同时指数级不足（[附录 LQ](paper/twite.tex)）

对 $n\ge7(k+1)$，存在满足全部分裂规则的价格，使每轴 $p(i=*)+2\cdot7^k\le2^{n-1}$，根价为 $2^n+7^{k+1}$。[Lean 一般定理](Ternary/TwiteGap.lean)证明任意固定常数的宽限都不够。这是抽象判据的障碍，不是覆盖猜想的反例，也未裁决五、六轴判据。

## 带符号柱体的乘积（[附录 LP](paper/seedeater.tex)）

两组行拼接后仍逐对冲突。任一单轴分数精确乘上另一组的行数，再在总维数上加一次二进制基准。[Lean 证明](Ternary/SeedeaterScore.lean)允许两边的维数、行数都不同。

## 七轴已否定抽象单星价格判据，不是否定覆盖猜想（[附录 LO](paper/yellowhammer.tex)）

用七点循环锦标赛构造七行。每一列分别有 1、3、3 个 0、1、2，因而所有单星价格都是 $64-2=62$，达不到 63。[Lean 已证明 $\neg\mathcal P(7)$](Ternary/YellowhammerFailure.lean)。此例根价为 135，不能当成 128 盒以内的覆盖。

## 从带符号总分构造非负整数价格（[附录 LN](paper/oropendola.tex)）

把 $S_R(X)$ 加到 $2^{n-|X|}$ 上，得到满足全部价格规则的非负整数。甚至尚未指定星号时也精确分裂，完整零价处的三个替换价都恰为 2。[Lean 证明](Ternary/OropendolaQuote.lean)同时给出根价格 $2^n+|R|$，可用它区分抽象价格与真实覆盖。

## 带符号柱体在完整窗口上的翻转（[附录 LM](paper/piculet.tex)）

两个行向量只要在某轴上选了互补的二元支撑，完整窗口就不可能使它们同时非零。由此得到取值仅为 $-1,0,1$ 的总分；负分必有一颗星，换成任一字母都翻成正分。[Lean 证明](Ternary/PiculetSum.lean)也处理了部分赋值的四分支求和。

## 反例同时要求强连通集合和同规模的价格障碍（[附录 LL](paper/pardalote.tex)）

若有大小不超过 $2^d$ 的精确双覆盖，则某个 $5\le n\le d$ 同时满足两件事：存在 $n$ 个不能用三盒补偿的轴构成强连通压力子图；存在一套 $n$ 轴价格，所有单星价格都至多为 $2^{n-1}-2$。[Lean 同时验证了必要条件与充分归约](Ternary/PardaloteGeneral.lean)。二者只保证规模相同；抽象价格反例本身不是覆盖反例。

## 任意多个四轴块：不要求独立，也不禁止跨块箭头（[附录 LK](paper/creeper.tex)）

任意维下，在无法用三个盒子补偿的混合轴上建立压力图。若各强连通分量都至多四轴，则普通盒和掩码盒合计[至少有 $2^d+[A\ne\varnothing]$ 个](Ternary/CreeperStrict.lean)。特别地，只需富轴三色箭头图各强连通分量至多四轴，就能得出严格双覆盖下界。与附录 KW 不同，四轴层的个数和位置都没有限制。

## 任意多个四轴压力分量的联合归纳（[附录 LJ](paper/malkoha.tex)）

在无法用两个盒子补偿的混合轴上作压力图。每个强连通分量至多四轴时，[三个预算在任意维数及所有切割后代同时成立](Ternary/MalkohaForest.lean)。证明允许分量间有箭头，取最小非空闭合集来选下一次切割，不假定各块独立。

## 用任意盒子同时覆盖一个方向的受压窗口（[附录 LI](paper/woodswallow.tex)）

补偿盒不必选自实际盒族。只要至多 $k$ 个盒子能标记该轴的所有受压窗口，就能[用至多 $k$ 个掩码修复星号子问题的全部测试](Ternary/WoodswallowColumns.lean)。这个判据能沿切割传递；每个省略色类都给出一种选择。$k=2$ 足以完成三项归纳，$k=3$ 用于全测试情形。

## 一个混合轴同时关闭三项归纳（[附录 LH](paper/monal.tex)）

在三色齐备时，普通字母子问题、带奇支撑的字母子问题和星号子问题分别提供不同下界。三个字母与星号的盈余之和等于母问题盈余的两倍。[用整数性同时完成三个归纳目标](Ternary/MonalStep.lean)，因此不再需要另设“其他层至多三轴”的前提。

## 在完全免检点窗时仍只亏一个（[附录 LG](paper/parrotbill.tex)）

在后代已满足三项下界的归纳步骤中，任意非空压力闭合块只要满足附录 LE 的价格条件，就[至少有一轴的两类单元素侧盒数合计不低于 $2^{d-1}-1$](Ternary/ParrotbillExit.lean)。带星的完整赋值才需要一致窗口通过测试；这种窗口必然不是点。因而这个结论可以在递归中重复使用。

## 只对已指定的星号要求闭合（[附录 LF](paper/weka.tex)）

窗口在 $i$ 有星号且普通标记数为零，沿 $i$ 的四个标记数之和模 4 余 2，就称该窗口在 $i$ 受压。只有同一个受压窗口在 $j$ 也有星号，才画压力箭头 $i\to j$。[压力箭头沿切割反向提升](Ternary/WekaSpoke.lean)，普通覆盖重数处处为偶数时它一定是三色箭头，反向不作假设。

假设所有至少经过一次切割的后代已经满足全测试、非点测试及带奇支撑的三项下界。对非空赋值，[共同补全证明](Ternary/WekaBurst.lean)只需禁止已指定的星号向自由轴发出压力箭头，已指定的字母可以向外指。证明没有在原维数调用待证下界。

## 一至四轴统一只允许亏损一单位（[附录 LE](paper/crane.tex)）

令 $n$ 为非空块的轴数。在四轴定价定理的相同规则下，$n\le4$ 时总有 $p(i=*)+1\ge2^{n-1}$。[三轴证明](Ternary/CraneTriangle.lean)只需双星零格的补全规则：先证明每条边界都有正格，再由偶价性排除全部高行，最后所有边界都必须全正，超出预算。

## 四轴单星价格从六提高到七（[附录 LD](paper/sandhill.tex)）

在附录 KQ 的原条件下，只对已有星号的部分赋值要求四个子价格之和等于母价格的两倍；全赋值出现带星零价时，某个星号的三种替换都要至少为二。[Lean 定理 `Sandhill.seventh`](Ternary/SandhillSeven.lean) 证明必有单星价格至少为 7。用于平移量为 8 的盈余时，这把容许的亏损从 2 降到了 1。结论本身不是任意维的原猜想。

## 同一个零格只作一次选择（[附录 LC](paper/pittas.tex)）

从实际四轴数组出发，双星零格只选择一次补全方向。这一次选择同时提供三个平行面的高格数和另两个字母层的高线。[Lean 逐层核对了全部 12 层的坐标顺序](Ternary/PittasLayers.lean)，所以前述相差 12 的两种估计确实作用于同一批格子，不需额外的兼容性假设。

## 六张面板与十二层相差 12（[附录 LB](paper/antwren.tex)）

双星面板的一个零格只能分配一次，三个平行层共用同一份分配。若四星价格为零，把提供三个高邻点的方向排在最后，否则统一使用一种票价。[逐项对齐两种求和](Ternary/AntwrenLedger.lean)后，四星价格项抵消，下界严格超过上界 12。

## 两种分组中的奇偶余量（[附录 LA](paper/stonechat.tex)）

记四星价格为 $z$。对同一笔票价、线价与税，按双星面板分组时，每组至多 $28800-600z$；按固定坐标的三层分组时，三种适用的类型都至少给出 $43203-900z$。特别地，$z=1$ 时[三个中心中至少有一个奇价](Ternary/StonechatGroup.lean)，恰好补上 300。

## 字母层中共用实际高格的计数（[附录 KZ](paper/leafbird.tex)）

一张平面上分配到的高行、高列可能相交；横向还要支持平行层共同使用的高线。[同一个高格数同时控制这两类要求](Ternary/LeafbirdBudget.lean)。再用四格行、列的偶价性，就能把附录 KY 的全部不等式用于实际字母层。

## 三条边界线的 1732 种约化类型（[附录 KY](paper/koel.tex)）

每条线只记录两个方向分到的零格数、正格数和半线价。按中心价格的奇偶性以及是否至少为二进行约化。[Lean 验证](Ternary/KoelReceipt.lean)了全部 1732 种类型和任意非负整数价格到这些类型的归约。三个平面的取向必须一致。

## 同一面板在三个平行层间的共同费用（[附录 KX](paper/bluebill.tex)）

给出新的四类平面票价和三类行列费用。对每张三元面板的 $2^9$ 种正支撑、以及零格在两个方向间的全部分配，[六条行列的费用同时支付两个方向的横向需求](Ternary/BluebillPanel.lean)。系数是明列的整数，Lean 对照每个有限参数进行验证，不依赖优化器的正确性。

## 任意维：一个底层四轴块加任意多个上层三轴块（[附录 KW](paper/barkingowl.tex)）

只对富轴排名。三色箭头指向同层或更低层，底层至多四轴，其他每层至多三轴，层数不限。此时普通盒和掩码盒合计[至少有 $2^d+[A\ne\varnothing]$ 个](Ternary/BarkingowlMain.lean)，故精确双覆盖严格超过 $2^d$。允许跨层指向同一底层坐标，不要求盒族分块独立。这里是三色箭头图，不是奇偶投影图。

## 封闭四轴块的实际星号切片至多亏二（[附录 KV](paper/fishowl.tex)）

将附录 KU 的共同替换方向代入附录 KQ 定价定理。在外部混合轴按三轴分层时，即使它们任意指向封闭四轴块，也[总有一个块内方向的普通盒与掩码盒的单元素侧数之和至少为 $2^{d-1}-2$](Ternary/FishowlExit.lean)。

## 任意大小封闭集：每个亏损都有共同的替换方向（[附录 KU](paper/goawaybird.tex)）

取一个没有向外三色箭头的坐标集 I，外部 r 维的混合轴按每层至多三轴排列。若某个赋值的幸存盒不足 $2^r$，则[一定能找到同一个星号，换成任一字母都有至少 $2^r+1$ 个幸存盒](Ternary/GoawaybirdFirst.lean)。I 本身没有大小限制。证明沿任意删除顺序定位第一个相合测试丢失的步骤。

## 同一丢失窗口的三色奇偶性（[附录 KT](paper/fernbird.tex)）

在附录 KS 的封闭性和外部排名条件下，若没有普通盒幸存、删星前所有相合测试以及带自由星号的测试均通过、删星后有相合测试丢失，则三个双元素颜色的标记数具有相同的奇偶性，在丢失处同时为奇。任选一个颜色都能给三个字母切片提供同一个奇偶支撑，故[各切片至少有 $2^r+1$ 个幸存盒](Ternary/FernbirdHigh.lean)。

## 封闭坐标集之外允许任意多层三轴块（[附录 KS](paper/broadbill.tex)）

固定一组不向外发出三色箭头的坐标，外部混合轴只要求按每层至多三轴排列。若通过所有与赋值相合且在外部有星号的测试，剩余 r 维的幸存盒[至少有 $2^r-1$ 个](Ternary/BroadbillTotal.lean)，亏损时不能有普通盒幸存。若还携带奇偶支撑，下界提高到 $2^r+1$。

## 奇偶支撑补回全部点测试的豁免（[附录 KR](paper/treecreeper.tex)）

只要求普通盒族为偶、混合轴按每层至多三轴向下排列、通过全部非点窗口测试。若存在辅助盒族 B，其标记数在非点窗口全偶、在至少一个点为奇，且每个奇点都被普通盒覆盖，那么[普通盒和掩码盒合计至少有 $2^d+1$ 个](Ternary/TreecreeperStrict.lean)。关键是每个方向都至少有两个字母切片继承这种支撑。

## 四轴星号定价：不再预设箭头数（[附录 KQ](paper/trogon.tex)）

只在含星号的赋值上要求价格守恒。如果任意零价的完整星号窗口都能选一个星号，换成任一字母均达到二价，则[某轴的单星价格至少为 6](Ternary/TrogonSix.lean)。无需给出共同词族，也不要求每个轴有两个目标。应用时仍须验证实际覆盖的零价替换条件。

## 四个三元立方体的联合定价（[附录 KP](paper/baldibis.tex)）

将四维星号窗口按星号个数分层。假设双星格与相邻单星线合计偶价，双星或三星零价格都能退去一个星号得到三个至少二价的邻居，且三星或四星中至少有一个正价格。则[四张星号面的总价不可能分别都不超过 40](Ternary/BaldibisPrices.lean)。双星层的每个半价项在两次计数中精确抵消。

## 三元方阵的高价整线界（[附录 KO](paper/poliolimnas.tex)）

在总价至多 40 的三维三元数组中，有 h 个单元的价格至少为 2。若 L 条坐标线上的三个单元全都达到这一价格，则 [`4L ≤ 3h+3`](Ternary/PoliolimnasLanes.lean)。证明只需对三张九格切片的三个计数查表，避免了枚举整个价格数组。

## 任意维：至多四个富轴的严格下界（[附录 KN](paper/scops.tex)）

[若一份精确双覆盖的大小不超过 `2^d`，则必须至少有五个不同的富轴](Ternary/ScopsRich.lean)。富轴指普通盒在该坐标出现单元素侧，且三种双元素侧分别至少出现 4 次。对任意维混合覆盖，只要富轴不超过四个，普通盒与掩码盒总数就至少为 `2^d+[普通盒非空]`。

证明允许其余任意多个坐标出现单元素侧。在这些非富轴上，最多增加三个掩码就能[修复星号切片的全部丢失测试](Ternary/ScopsPass.lean)，由四个子切片的盈余支付。该结论限制的是富轴总数，和奇偶投影图的强连通分量大小不同。

## 任意维：至多四个混合坐标的严格下界（[附录 KM](paper/littleauk.tex)）

[若普通盒仅在至多四个坐标出现单元素侧，总成本至少为 `2^d+[普通盒非空]`](Ternary/LittleaukMixed.lean)。不限制总维数、标签数、普通盒个数，也不要求四个方向之间的箭头稀疏。

每个方向都有两个目标时用附录 KL；若有方向最多只有一个目标，则[沿该目标再切一次](Ternary/LittleaukSpare.lean)，用非点测试给四个子切片定价。两种情形都能找到亏损至多 2 的星号切片，再与字母切片联合结算。

## 任意维的实际计数定价与四轴星号切片下界（[附录 KL](paper/songlark.tex)）

在覆盖全部混合坐标的 r 个坐标上，已赋值 m 个时，令 N 为同时满足指定项的普通盒和掩码盒总数。用[实际价格 `N+2^(r−m)−2^(d−m)`](Ternary/SonglarkBook.lean)同时支付所有切片：价格非负，非空普通面至少值 2，零价面必有共同的三色支撑。

当 r=4 且每个坐标至少有两个目标时，[至少一个单星号切片的实际总数不低于 `2^(d−1)−2`](Ternary/SonglarkRelease.lean)。这一步把附录 KJ 的抽象矛盾转化为实际盒子计数。

## 任意维、任意多个混合坐标的联合亏损证书（[附录 KK](paper/cisticola.tex)）

选定包含全部混合坐标的 r 个坐标，在每个坐标上指定字母或星号。按奇交保留同时满足全部指定项的实际盒子。设剩下 s 个普通盒、m 个掩码盒，则[总数至少为 `2^(d−r)−1+2[s>0]`](Ternary/CisticolaExpense.lean)。

若发生亏损，只能恰好差一，且 s=0。更重要的是，某个指定的星号坐标上三种双元素侧各有实际普通盒作证，三个见证必须[同时满足其余全部指定项](Ternary/CisticolaFrame.lean)。这一结论没有四轴限制。

## 排除四轴联合定价系统（[附录 KJ](paper/riflebird.tex)）

[Lean 已排除同时满足三条条件的四轴系统](Ternary/RiflebirdImpossible.lean)：非空面至少值 2 且价格按切割守恒；单星号价格至多 5 且非空零价赋值必须有共同支撑；每个方向至少有两个目标。

最后两对互相缺箭头的坐标也无法同时成立。一个固定字母与星号各花 4，另两个字母都在剩余方阵迫出[至少三行正价](Ternary/RiflebirdCross.lean)，各花 2。总费用至少 12，而上限只有 10。该定理本身是条件性的，应用到盒覆盖还需要构造相应价格和支撑。

## 四轴定价：缺箭头只能互相配对（[附录 KI](paper/fantail.tex)）

在附录 KH 的四轴定价假设下，[任意一条箭头都排除两端同时出现单元素侧](Ternary/FantailClean.lean)。关键是对同一盒族统计两轴共同可见的切割对：两个坐标都出现三种双元素侧时，若其中一个还有单元素侧，至少有 10 对；若两个都有，[至少有 11 对](Ternary/FantailColumns.lean)，超过预算。

若缺少从 j 到 i 的箭头，则[反向箭头也必定缺失](Ternary/FantailMates.lean)，并且在 i 上用单元素侧的所有盒子在 j 上使用同一个单元素侧。这排除了缺箭头构成有向四环的情形。

## 三条入箭头会使邻轴星号超支（[附录 KH](paper/rufous.tex)）

在附录 KG 的定价中，若单星号价格至多 5，且非空零价赋值都有三种双元素侧的共同支撑，则[每个坐标最多接收两条箭头](Ternary/RufousFan.lean)。三条入箭头会迫使一个双星号至少值 6，邻轴的三个字母切片又各至少值 2，超过两倍预算 10。

在四个坐标上，若每个坐标至少指向两个目标，则入度和出度必须全为 2，所有双星号都为正价。对每个坐标 i，在 i 上为单元素侧的普通盒，必须在[唯一不指向 i 的其他坐标上使用完全相同的侧](Ternary/RufousRemaining.lean)。这是带定价假设的结构定理。

## 三轴联合变动迫使星号价格为零（[附录 KG](paper/rosella.tex)）

在按四种切割分摊、非空面至少值 2 的整数定价中，若两个坐标各有三种双元素侧，另一个坐标的侧不恒定，而当前价格至多 5，那么[前两个坐标都没有单元素侧，且对应星号子面价格均为零](Ternary/RosellaBill.lean)。这是对同一批实际侧的联合约束，不能由三个独立的边际计数代替。

关键是[统计哪些子面仍能看到另一坐标的变化](Ternary/RosellaRows.lean)。单元素侧会把两倍价格抬到至少 11；排除单元素侧后，字母子面仍要用足 10。

## 任意维：同一组富轴上的七个不同源投影（[附录 KF](paper/hamerkop.tex)）

违反严格混合下界的列表必须有[同一个非空富轴集合 S](Ternary/HamerkopStall.lean)：对其中每个方向，源窗口在 S 上的投影都无法被三个二符号矩形覆盖，因而至少有 **7 个不同投影**。附录中的原门槛是两个矩形、5 个投影。这里不限制普通标签数。

还有一个同时成立的约束：任取非空子集 G，至少一个属于 G 的方向，不能用「一个二符号矩形 + 一个仅在 G 内允许三个字母的矩形」覆盖其在 S 上的源投影。证明通过[自适应选轴](Ternary/HamerkopChoose.lean)保留下一步能支付宽侧的方向，再用附录 KE 结算。

## 任意维：任意多张嵌套例外表的结算（[附录 KE](paper/silvereye.tex)）

每张表的每个坐标可以放至多两个符号，或三个字母（宽侧）。只要求[各表的宽侧集合按包含关系嵌套](Ternary/SilvereyePure.lean)，二符号侧不必相同。若剩余普通盒全是双元素侧，允许任意多张这种表，遗漏的测试每张表只扣一个单位。

[切片过程中](Ternary/SilvereyeIssue.lean)只追踪当前仍有普通单元素侧的坐标。只有栈顶能在这些坐标上有宽侧，优先从那里切，星号分支就会去掉栈顶。这解决了坐标在切片后变成纯轴、旧例外表却仍允许星号的结算问题。

## 任意维：盈余为一的标签数空档扩大到五类（[附录 KD](paper/hillmyna.tex)）

[实际使用 2–5 种普通标签时，总成本至少为 `2^d+2`](Ternary/HillmynaGap.lean)。因此在 `n=2^d+1` 且普通盒非空时，标签数只能是 **1 或至少 6**。前一种情形有至多 `max(3,2d)` 个普通盒；维数至少 2 时取等要求所有普通侧都是双元素侧。

若需要三张新例外表，附录 KC 将星号处的两个模板压缩为一个，额外损失从三降到一。若只需一张，要么有字母切片多赚一单位，要么三个字母的模板已经覆盖整个星号子族，损失降到零。[四种费用的联合结算](Ternary/HillmynaDebit.lean)都给出至少三单位的两倍盈余。

## 任意维：在会合并的坐标上切开（[附录 KC](paper/petronia.tex)）

[新的选轴定理](Ternary/PetroniaPivot.lean)适用于任意偶覆盖列表，不需要逐点至多二重。若不能按标签分别拆成偶覆盖，就能选出两个同模式、不同字母的标签，在一个冲突坐标上切开。若星号只保留两个原模板，它们删去该坐标后**必定合并成同一标签**。

证明先移走可拆的偶类，再在真正不偶的类上固定其余单元素坐标。如果两个尾标签仍不同，这个固定操作会让其中一类的每个窗口都被迫取偶，与选取矛盾。结论用于原列表，不只用于剩下的子列表。

## 任意维：五种标签，不要求各自偶覆盖（[附录 KB](paper/turnicid.tex)）

每个普通盒只需分别匹配给定五个模板之一。只要普通盒非空，就有[总成本严格大于 `2^d`](Ternary/TurnicidStrict.lean)。这去掉了附录 GJ 对五个模板的独立偶覆盖要求。因此违反严格混合下界至少需要 **6 种普通标签**，即使交图有不完全分量也一样。

星号分支最多要收到三张例外表，单靠存活次数不足以支付。关键在于两张以上的费用迫使**每个字母切片都至少有两种标签**，由附录 KA 分别多收一单位。再与[已有例外表时的递推](Ternary/TurnicidSheets.lean)合用，三张表的情形仍有严格盈余。

## 任意维：只多一个盒子时，标签数出现空档（[附录 KA](paper/pomarine.tex)）

普通盒用到 2、3 或 4 种标签的混合覆盖，费用[至少为 `2^d + 2`](Ternary/PomarineGain.lean)。所以费用恰为 `2^d + 1` 时，如果有普通盒，标签数只能是 1 或至少 5。四模板范围内，此时[普通盒数不超过 `max(3,2d)`](Ternary/PomarineRate.lean)；维数至少为 2 时取等要求所有普通盒都是全双元素侧。

关键是先看字母切片再决定补偿。如果任一字母切片的普通盒匹配同一模板，那么[只需这一张表](Ternary/PomarineOffer.lean)就能保护所有三色共同标记。因此真正需要两张表时，三个字母切片都必须有额外盈余。

## 任意维：四模板不必各自偶覆盖（[附录 JZ](paper/robinchat.tex)）

这是与附录 GJ 不同的情形。现在只要求**每个普通盒分别匹配四个模板之一**，不要求模板内部偶覆盖，也不要求能重分成这样的组。只要有普通盒，就有 [总费用至少 `2^d + 1`](Ternary/RobinchatUnassigned.lean)。因此严格界的反例至少需要 5 种标签。

若相同的单元素位置上出现不同字母，切开一个冲突坐标：每个字母分支都丢掉至少一个模板，星号保留至少两个。于是[新增费用最多两张表](Ternary/RobinchatBill.lean)，整个普通盒族作为一组就足够支付。若没有冲突，则用附录 JY 自动分组。[四标签的行列交叉例子](Ternary/RobinchatExample.lean)已验证[不可能按旧条件重分组](Ternary/RobinchatSeparate.lean)。

## 任意维：从单元素坐标反推分组（[附录 JY](paper/sparrowhawk.tex)）

给普通盒记录所有单元素坐标及字母，把双元素坐标记成自由位，称为标签。**如果单元素坐标集合唯一决定字母**，则每个标签类[自动逐点偶覆盖](Ternary/SparrowhawkPeel.lean)。对混合覆盖，此时[两盒相交当且仅当标签相同](Ternary/SparrowhawkGeometry.lean)。标签数和维数都不限。

对连通且不完全的零或二重盒族，每个单元素坐标数最多的标签都必须有[同位置、不同字母的竞争标签](Ternary/SparrowhawkRival.lean)。还可以同时固定所有其余坐标，使原标签的窗口交量恰为 1，其余标签合计为奇数。

## 四个位置的两项中间费用降低（[附录 JX](paper/sungrebe.tex)）

与[附录 GJ](paper/roller.tex) 相比，**三个普通模板加一张例外表**不再需要额外的 1 单位费用；**四张例外表的前两张有相同的单元素坐标集合**时，即使颜色不同，额外费用也从 3 降为 2。[两条 Lean 结论](Ternary/SungrebeReserve.lean) 均适用于任意维数。

关键是根据[单元素位置是否相同](Ternary/SungrebeClash.lean)选择切片。如果出现颜色冲突，任何字母分支都不能保留全部例外表。[星号分支](Ternary/SungrebeTwin.lean)能保留两张表的共同位置，因而可以用较低费用。这是局部估计的改进，不是此前四模板根节点下界的提高。

## 三个位置的实际例外表计价（[附录 JW](paper/coot.tex)）

这里把[附录 GH](paper/oilbird.tex) 的三模板结论改写成后续可直接调用的[局部不等式](Ternary/CootThree.lean)，不把已有的根节点结论当成新纪录。保留实际收到的例外表；对新开出的表，同时用[存活组数和消失的模板数](Ternary/CootBill.lean)给出上界。即使模板中有指定的双元素侧，也可以直接使用这个版本。

## 任意维：三色奇数见证必须共用整条线（[附录 JV](paper/rockjumper.tex)）

对任意自由坐标及其余坐标的任意顺序，违反严格混合下界都要求[同一条实际触发线](Ternary/RockjumperScar.lean)：星号处普通盒和掩码均无标记，整条线的普通标记数之和模 4 为 2，[三个颜色的见证数全是奇数](Ternary/RockjumperOdd.lean)。至少两个颜色的**全部**见证盒都须在后续坐标中有单元素侧。

这里的共同探针也包含了已经切过的所有坐标，不能在不同窗口拼出三色。证明[允许先把纯双元素列移到末尾](Ternary/RockjumperPass.lean)，连同掩码一起核对标记和奇偶性。这是反例的必要条件，并未证明这种触发线不存在。

## 任意维：不必嵌套，只检查能同时标记的三盒（[附录 JU](paper/shoveler.tex)）

任留一个自由坐标，给其余坐标排序。若非空普通盒的混合覆盖费用不超过下界，则[必有三个实际普通盒](Ternary/ShovelerFailure.lean)：在某个位置分别用三种双元素侧，在自由坐标及此位置之后有共同标记，且至少两个盒在后面有单元素侧。这个结论对每种选择和顺序都成立。

只须找到一种顺序排除这样的三盒，就能[证明严格盈余](Ternary/ShovelerMain.lean)。与附录 JT 不同，未出现全部三色的位置不再限制后缀；即使三色齐全，也必须检查它们是否真的有共同标记。

## 任意维：允许一个完全自由的坐标（[附录 JT](paper/dovekie.tex)）

只要删去一个固定坐标后，普通盒的双元素坐标集按包含关系排成一条链，就有[总费用至少为 $2^{d+1}+[A\ne\varnothing]$](Ternary/DovekieMain.lean)（总维数为 $d+1$）。被删坐标上的侧可逐盒任取，掩码也不受限制。

证明同时跟踪[四个探针的交集](Ternary/DovekieLights.lean)和[可以豁免哪些点测试](Ternary/DovekieExceptions.lean)，不要求不同探针的见证盒互不相同。这并未覆盖删除任何一个坐标后仍有不可比较双元素坐标集的所有情形。

## 任意维：第一档盈余时普通盒的精确最大数（[附录 JS](paper/tattler.tex)）

在附录 JR 的例外色条件下，若总费用至多 $2^d+1$，则[普通盒必须共用一个固定前缀，其余每个方向都是双元素侧](Ternary/TattlerPanel.lean)。不是单个这种面板时，盈余至少为 2。

当 $d\ge1$ 且总费用恰为 $2^d+1$ 时，[普通盒数的精确最大值为 $\max(3,2d)$](Ternary/TattlerMaximum.lean)。从二维起，达到最大值时[所有普通盒都只能有双元素侧](Ternary/TattlerRate.lean)。这是附加结构下的任意维定理，不是对无条件猜想的证明。

## 任意维：只保留标记并集也有下界（[附录 JR](paper/bulbul.tex)）

每步允许一种双元素侧颜色的尾部不受限制，另两种颜色的尾部只能有双元素侧。例外色可随已做的切片变化。这个条件包括普通盒的双元素坐标集相互嵌套的情形，也允许[某些不嵌套的实例](Ternary/BulbulSharp.lean)。

对于这类混合覆盖，[即使新盒族只覆盖原标记并集，仍须至少 $2^d$ 个盒子](Ternary/BulbulCompress.lean)。总盈余同时不小于任一窗口普通标记数的一半，也不小于[普通标记区域内任意一族两两不交标记矩形的数量](Ternary/BulbulPacking.lean)。因此非空普通部分强制严格盈余。证明使用[带正负号的两张标记表](Ternary/BulbulAccount.lean)，不要求新盒族继续满足点覆盖方程。

## 不检查任何点，仍可同时控制各组的峰值（[附录 JQ](paper/greenshank.tex)）

允许若干组全双元素侧普通盒，每组在每个点的覆盖次数只须为偶数，无上限。若普通盒非空，仅在带星号的窗口上通过附录 Greylag 的填充测试，就有[总费用至少为 $2^d$ 加各组最大覆盖次数的一半之和](Ternary/GreenshankPeaks.lean)。各组可以在不同点取最大值。单组且只多一个费用单位时，普通盒自动构成[实际的局部双覆盖](Ternary/GreenshankSpectrum.lean)，可直接使用全双元素侧分类。

## 六维只要有普通盒，最低费用恰为 65（[附录 JP](paper/rockfowl.tex)）

[对相同的 135 个四维切片重新计价](Ternary/RockfowlPrices.lean)，在费用 64 时超出可用预算 16200，除非有满秩掩码。结合附录 JK，得到了[一至六维的精确最低费用 $2^d+1$](Ternary/RockfowlCost.lean)（要求普通部分非空）。此外，[任意维每窗标记次数恒定为 $k$ 的带权盒族](Ternary/RockfowlPascal.lean)在第 $r$ 秩的权重恰为 $k\binom dr$。六维费用 64 只能全为掩码，秩向量是 $(1,6,15,20,15,6,1)$。

## 五维最优线性盈余系数恰为 10（[附录 JO](paper/laughingthrush.tex)）

任意五维混合覆盖都满足 **$9s+10m\ge320$**，即 $s\le10(n-32)$；扭转循环在费用 33 处取等。[满秩掩码情形](Ternary/LaughingthrushTwenty.lean)同样不能在费用 34 时容纳 21 个普通盒：最后只剩一个掩码线数被迫既为 8 又为奇数的矛盾。[统一定理](Ternary/LaughingthrushBest.lean)覆盖一至五维，最佳系数分别是 3、4、6、8、10。

## 五维费用 34 且没有满秩掩码时至多 20 个普通盒（[附录 JN](paper/frigatebird.tex)）

把三个字母保持在同一个轴上，[对每个切片收取至少 17 单位](Ternary/FrigatebirdSeventeen.lean)，并比较取等所需的掩码方向和实际能留下的方形数。[四轴新定价](Ternary/FrigatebirdBill.lean)排除九行临界计数，其中两方形情形要求一个掩码方形同时沿四个坐标方向。提升至五轴后，21 个普通盒需要 4746 单位，最多只有 4717。

## 五维费用 33 时普通盒的最大数恰为 10（[附录 JM](paper/waxbill.tex)）

[十盒是可达的精确最大值](Ternary/WaxbillSharp.lean)，不只是一条松弛不等式。若有 11 个普通盒，新的两条定价使所有 15 个字母切片总共只剩 64 单位余量。[含满秩掩码的切片不能有普通方形](Ternary/WaxbillSquare.lean)，求和后所有三阶普通盒都消失；再对四阶盒计数，[得到模 6 矛盾](Ternary/WaxbillTen.lean)。一般五维费用下也有 $s\le13(n-32)$。

## 两个字母切片所需的掩码方向发生冲突（[附录 JL](paper/takahe.tex)）

[排除了附录 JJ 留下的 17 个普通盒的秩向量](Ternary/TakaheFive.lean)。若四维切片的普通盒秩都至少为三，且掩码中有一个点和四条线，那么 $2S_3+3M_2\ge18$。原来的价格只给出 $3S_3+4M_2\ge24$。[新限制](Ternary/TakaheCollision.lean)使用了同一个三阶盒在两个字母切片中留下的相同二阶支撑。

## 六维混合覆盖：总费用至少 64（[附录 JK](paper/aracari.tex)）

不限制普通盒数量、共同前缀或连通分量。[所有 $0\le d\le6$ 的混合覆盖都满足 $s+m\ge2^d$](Ternary/AracariThrough.lean)。在六维，若有一个六阶掩码盒，等号要求普通盒族为空。

证明的关键是[五维切片之间不能同时取等](Ternary/AracariFloor.lean)。若六维费用至多 63，则所有 18 个五维切片都必须有 5 个一阶、10 个二阶掩码盒，而原覆盖中没有三阶掩码盒。双重计数要求 $5M_1+4M_2=90$ 和 $4M_2=180$，矛盾。该结果针对掩码只收费一次的混合覆盖，与普通双覆盖的 $f(6)\ge79$ 是不同结论。

## 五维混合覆盖：线性系数从 24 降到 17（[附录 JJ](paper/brambling.tex)）

三、四维新价格给出 $s\le17(n-32)$。若 $n=33,\ s=17$，则[唯一可能的秩向量](Ternary/BramblingSeventeen.lean)是
$$
 S=(0,0,0,0,10,7),\qquad M=(1,5,10,0,0,0).
$$
这只是必要条件，未假设存在这样的覆盖。另给出[一个五轴切片价格取等时的限制](Ternary/BramblingLock.lean)，用于检查同一六维覆盖的各个切片。

## 交换切片次序，降低普通方盒的系数（[附录 JI](paper/woodhen.tex)）

记 $a=S_0+2M_0,\ b=S_1,\ c=S_2,\ v=M_1$。在三、四维，逐轴相加只能给出 $3da+(2d+4)b+8c+12v\ge18d$。现在[可把 $8c$ 换成 $6c$](Ternary/WoodhenPrice.lean)。关键是[同一个普通二阶盒不能同时支撑两条满足指定取等条件的轴](Ternary/WoodhenBridge.lean)：沿一个方向切出的三条线会迫使反向三个切片都用三条线，而反向总量最多为六。

## 五维混合覆盖：有普通盒时最少 33 个（[附录 JH](paper/kokako.tex)）

沿用 $n=s+m$。若 $n\le32$，则 [普通盒数为零](Ternary/KokakoBalance.lean)，[掩码盒的各秩数目](Ternary/KokakoEquality.lean) 为 $(1,5,10,10,5,1)$。若 $s>0$ 则 $n\ge33$，而扭转循环以 $s=10$ 达到 33。[每个五维混合覆盖都满足](Ternary/KokakoBound.lean) $s\le24(n-32)$；这里只证明了最优常数在 $10$ 与 $24$ 之间。

## 混合覆盖：一至四维的最优线性盈余（[附录 JG](paper/hillstar.tex)）

普通盒 $s$ 个、掩码盒 $m$ 个，每个掩码在覆盖中算两次、在费用中只算一次。记 $n=s+m$。对 $1\le d\le 4$，
$$
s\le c_d(n-2^d),\qquad (c_1,c_2,c_3,c_4)=(3,4,6,8).
$$
[这四个常数都是最优的](Ternary/HillstarSlope.lean)。四维若 $n\le17$ 且 $s\ge8$，则[普通盒全部是八个满秩盒，掩码恰为一个点和八条线](Ternary/HillstarEight.lean)。这只确定各秩的数目，不声称标号唯一。

## 六维的新下界传递至十六维（[附录 JF](paper/darter.tex)）

| 维数 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 无条件下界 | 79 | 148 | 277 | 519 | 974 | 1832 | 3454 | 6528 | 12368 | 23489 | 44708 |

[七至十一维](Ternary/DarterNine.lean)与[十二至十六维](Ternary/DarterRange.lean)也同时给出取到各下界时的切片约束。例如十维如果恰有 974 盒，则至少 26 个九维切片恰有 519 盒，至少 6 个方向的三片全都达到 519。十维距离 $2^{10}$ 尚差 50。

## 六维无条件下界提高到 79（[附录 JE](paper/galah.tex)）

**[Lean 定理：六维精确二重覆盖至少需要 79 个盒子](Ternary/GalahSeventyNine.lean)**。允许重复，不限定任何支撑、切片或连通分量结构。不宣称 79 可以达到。

最后一组候选中，弱切片恰有两个点盒、六条线且没有二阶盒。只数弱切片中出现的线，两条中心轴合计[至多贡献 17 次命中](Ternary/GalahWeak.lean)，所以弱切片至多两张。将这一约束代回六对交叉切片的费用后，上下界同为 238。取等却要求同一项既等于 11 又是偶数，故 78 不可能。

## 五条线不可能平行（[附录 JD](paper/sheathbill.tex)）

对于六维 78 盒的最后一个秩向量，五条一阶线[只能分成两个方向，分别有 2 条和 3 条](Ternary/SheathbillRear.lean)。

对每个方向，三片的 $2c'+3b'$ 之和可直接用二阶和三阶度数表示，不需要全双元素侧盒数。若五线平行，J 对必须用满四个二阶盒；再合算六笔交叉费用，总支出至少 238，而上限只有 234。

## 六维 78 盒的秩向量唯一（[附录 JC](paper/saddleback.tex)）

若六维 78 盒覆盖存在，则从零阶到六阶的盒数[只能依次为 0、5、10、16、28、12、7](Ternary/SaddlebackTen.lean)。这里说的是必要条件，尚未断言存在或同构唯一。

在另一组候选里，把 J 轴与三个后轴组成的六对切片合并计费。整数下界迫使六笔费用都等于 11，然而总能找到一笔是偶数。推导中允许带两条线的轴本身就是最小切片所在轴。

## 两个点盒会导致奇偶矛盾（[附录 JB](paper/jacamar.tex)）

六维 78 盒若存在，必定没有点盒，恰有 5 个一阶盒和 7 个全双元素侧盒。二至五阶计数[只剩两组](Ternary/JacamarParity.lean)：$(8,21,24,13)$ 或 $(10,16,28,12)$。

关键是[包含两点的切片要多付 4](Ternary/JacamarPoints.lean)。这使 J 对与其余轴之间不能再有二阶盒。若 J 对有 5 个二阶盒，总费用至少 99、至多 98；若只有 3 或 4 个，三个后轴度数都得是 6，但度数之和为奇数。

## 五个秩向量中排除两个（[附录 JA](paper/potoo.tex)）

$(2,2,9)$ 的剩余额度只有 72，三个后轴上的整数余量之和却至少是 96。$(0,7,5)$ 的额度为 264，度数与前部费用合计至少 360。[两者均被排除](Ternary/PotooThree.lean)。

这里还有一条[不限定维数的约束](Ternary/PotooBlanks.lean)：没有点盒、恰有 7 个一阶盒时，若两个无一阶线的方向之间有二阶盒，则二阶盒总数至少比无一阶线的方向数多 2。

## 六维 78 盒的完整秩向量只剩五种（[附录 IZ](paper/honeyeater.tex)）

把唯一最小切片的支出与其余 17 片分开计算。两个 J 轴各自与标记轴形成的九个交叉切片，总价下限由 54 提高到 90。用[两条逐盒恒等式](Ternary/HoneyeaterPayments.lean)保留低阶盒的实际投影费用，可以把七个秩的计数同时限制到[五个候选向量](Ternary/HoneyeaterFive.lean)。

它们的前三项为 $(0,5,8)$、$(0,5,10)$、$(0,7,5)$、$(2,0,14)$ 或 $(2,2,9)$，最后一项都等于 7。向量仅为必要条件，没有断言存在对应覆盖。

## 六维 78 盒必须恰有一个最小切片（[附录 IY](paper/bateleur.tex)）

[18 个切片的大小被完全确定](Ternary/BateleurSpectrum.lean)：一个 41、十七个 42，总和 755。这里仍是假设存在 78 盒覆盖后得到的必要条件，不是构造。

两个最小切片的最后一种候选只有 8 个二阶盒。将无一阶线方向的二阶度数与它通向双线中心的边权相加，[在任意维数的相应等号情形下都等于 4](Ternary/BateleurPartners.lean)。结合反向切片奇偶性，后组三轴内必须恰有 2 个二阶盒，但每条边的权只能为 0 或 4，[矛盾](Ternary/BateleurUnique.lean)。

## 两个最小切片排除恰有 10 个二阶盒的情形（[附录 IX](paper/cockatiel.tex)）

假设六维 78 盒中有两个最小切片和 10 个二阶盒。把三种切片价格同时用于每个盒子，得到前后三轴之间至多有 3 个二阶盒。[反向切片的奇偶性](Ternary/CockatielParity.lean)却要求[至少 4 个](Ternary/CockatielTen.lean)，故只剩 $(0,5,8)$。

反向切片引理不限定维数：若没有点盒，$q$ 方向没有线，且某个 $p$ 切片既无点盒又没有 $q$ 方向的线，则每个 $q$ 切片中 $p$ 方向的线数都是偶数。

## 两个最小切片只剩五线情形（[附录 IW](paper/kookaburra.tex)）

在六维 78 盒的假设下，若有两个 41 盒切片，则[前三阶只能是 $(0,5,8)$ 或 $(0,5,10)$](Ternary/KookaburraFive.lean)。两个候选都没有点盒。

[两条逐盒恒等式](Ternary/KookaburraPrices.lean)同时统计前后轴交叉切片的费用和两个最小切片对低秩盒的需求。七条线的最低费用 2922 已超过上限 2918；两点零线情形则要求匹配中的两条边只花 6 个盒子，实际需要 8 个。

## 六维：无点盒且有 3 条线时至少需要 79 个盒子（[附录 IV](paper/caracara.tex)）

**不再限制二阶以上的任何计数。** 若只有 78 个盒子，附录 IU 要求二阶盒至少 17 个，而把三个后轴的需求与前轴同时计费，得到[至多 15 个](Ternary/CaracaraExclude.lean)。两个界矛盾。

[两个最小切片的联合上界](Ternary/CaracaraTwins.lean)对任意前三阶都适用：$209x_0+130x_1+62x_2\le1442$。只有一个最小切片时，最后的临界情形要求三个交叉切片的费用至少为 36，但实际最多只有 34。这一结论没有排除其他点、线计数的 78 盒覆盖。

## 六维 78 盒：两张 15 盒秩表都不可能（[附录 IU](paper/bellminer.tex)）

**无点盒、恰有 3 条线时，二阶盒至少要有 17 个。** 对偶数 $d\ge6$，若二阶盒数量为奇数且至少为 $2d+3$，[新的联合不等式](Ternary/BellminerDouble.lean)将单个大投影和两个相交大投影的附加费用分别提高到 192 和 244。六维代入后所需总费用分别为 1492、1544，而两个候选仅提供 1488、1536。

若旧计数中的未用金额小于 8，就[必有两条相邻边的重数分别为 2 和 4](Ternary/BellminerLight.lean)。这会强制至少 20 个单位的额外损失。[按三边预留总额分组](Ternary/BellminerSplit.lean)后，只有总额低于 6 的支撑才额外收费，避免与大投影重复计算。这还没有排除二阶盒更多的情形。

## 六维 78 盒：将二阶盒数下界从 13 提高到 15（[附录 IT](paper/bushlark.tex)）

**无点盒、恰有 3 条线时，13 个二阶盒也不可能。** 若恰有 15 个，[只剩两种秩分布](Ternary/BushlarkFifteen.lean)：一个最小切片时为 $(0,3,15,12,29,12,7)$，两个时为 $(0,3,15,14,26,13,7)$。

[偶维奇偶补偿](Ternary/BushlarkParity.lean)不再要求 $x_2=2d-1$，对偶数 $d\ge6$ 的任意奇数 $x_2$ 都成立。进一步去除大投影中 $p\le4$ 的假设；[两个相交的大投影](Ternary/BushlarkDual.lean)将必要费用从 172 提高到 236。这里的 15 是条件下界，并非存在性结论。

## 六维 78 盒：排除前三阶为 (0,3,11) 的全部情形（[附录 IS](paper/wattlebird.tex)）

**没有点盒、恰有 3 条线时，六维 78 盒覆盖必须有至少 13 个二阶盒。** [附录 IR](paper/goose.tex) 中最后两个候选也都被排除。若前三阶为 $(0,3,11)$，一个 41 盒切片就[强制至少 26 个三阶盒](Ternary/WattlebirdLift.lean)，而两个候选分别只有 20、22 个。

[任意维数的新不等式](Ternary/WattlebirdGeneral.lean)利用同一三轴支撑可支付的需求有限：把单个投影的付款截到 8 后仍满足全部需求，三个投影合计最多 12。若 $d$ 为偶数、前三阶为 $(0,3,2d-1)$，而一个二阶支撑的计数 $p\le 4$ 与一个包含它的三阶支撑的计数 $q$ 满足 $p+q\ge12$，则[右侧增加 28](Ternary/WattlebirdFront.lean)：$6x_3\ge5d(d-2)+28$。这不排除其他前三阶的 78 盒覆盖。

## 六维 78 盒：排除前三阶为 (0,3,11) 的全部双切片情形（[附录 IR](paper/goose.tex)）

**若没有点盒、恰有 3 条线和 11 个二阶盒，则 18 个切片中恰有一个 41 盒切片。** [七阶计数只剩](Ternary/GooseLists.lean) $(0,3,11,20,26,10,8)$ 或 $(0,3,11,22,21,14,7)$，并且至少四个 42 盒切片要有不少于 130 个双元素侧。

若有两个最小切片，[奇偶性与外部两个位置的限制](Ternary/GooseForced.lean)先迫使三条线沿共同 J 轴。三阶盒至多 24 个，每个至多承担两个计数单位；[同中心](Ternary/GooseEqual.lean)却需要至少 50 个单位，[异中心](Ternary/GooseDistinct.lean)至少需要 49 个。这只排除了上述前三阶下的双切片，不是对全部六维 78 盒的排除。

## 两个交叉切片之外只剩两个位置（[附录 IQ](paper/lapland.tex)）

六维 78 盒中，两个 41 盒切片的交集有 21 盒，其中 9 个只在前部有双元素侧，另有 6 个在共同的 J 轴及三个后轴上都是双元素侧。每个切片都有 17 个盒子在共同 J 轴上取单元素侧，两个切片合计至少占 28 个，而这一类盒子总共至多 30 个。

[仅剩的两个名额](Ternary/LaplandSpare.lean)同时限制点、线和两条中心边。[若无点且恰有三条线](Ternary/LaplandSpokes.lean)，它们必须平行于共同 J 轴或某个切片的中心轴。此结论不要求两个中心相同，也不要求预先给出二阶盒数。

## 归约到五维 42 盒的九种秩分布（[附录 IP](paper/scoter.tex)）

**若六维恰有 78 盒，至少两个五维切片必须恰有 42 盒且双元素侧总数达到 130。** 若只有一个 41 盒切片，这样的 42 盒切片至少有四个。

[对全部 18 片一起计数](Ternary/ScoterEnergy.lean)，每个秩为 $k$ 的母盒贡献 $k(k+4)$。把双元素侧超过 129 的部分只在 42 盒片上计费，三种剩余情形的[总费用下限](Ternary/ScoterNeed.lean)分别为 4、9、11，单片至多 3。每个收费切片的[秩分布限于九行](Ternary/ScoterNine.lean)。这是必要条件，不是可实现性结论；[排除这些五维切片就足以推出六维至少 79 盒](Ternary/ScoterReduction.lean)。

## 两个最小切片的交集必为四维最优覆盖（[附录 IO](paper/sunbird.tex)）

**若六维 78 盒覆盖有两个不同方向的 41 盒切片，它们的交集恰有 21 盒。** 两个切片的洞都不能落在交线上。这里没有预设中心重合。

若交线上有洞，三条共同的线就会[强制中心重合](Ternary/SunbirdCentre.lean)。同时计算两片的重叠，至少有 38 个母盒落入三类指定支撑；[四种双切的联合定价](Ternary/SunbirdPrice.lean)却给出至多 37 个。[交集定理](Ternary/SunbirdIntersection.lean)排除了 23 盒交集，但没有排除无洞交叉或单切片。

## 六维 78 盒：两极小切片若交叉，只能是 J 型（[附录 IN](paper/bluejay.tex)）

A 型交叉在两侧都要补足四个投影；由完美匹配，其中一侧必须全靠三阶盒补足。将它们与另外两种高重数三阶支撑、双轴费用一并计数，需要至少 97 个单位，但 24 个三阶盒至多提供 96 个单位。

[Lean 已排除两个 A 位置](Ternary/BluejayCross.lean)。结合附录 IM 和 IJ，只剩单极小切片与双极小切片 J 型交叉。尚未证明六维下界 79。

## 六维 78 盒：中心轴上的交叉不可能（[附录 IM](paper/juniper.tex)）

若三个一阶盒平行于轴 $j$，而轴 $i$ 只出现在三份 $ij$ 二阶支撑中，则沿 $i$ 切出的三个切片都恰有三条平行于 $j$ 的线。把三个切片的中心费用相加得到 $2h_{ij}+48\le6h_i$，其中 $h$ 计数包含指定轴的三阶盒。

在中心型交叉中，该不等式迫使 $h_{ij}=0$，但极小切片里的四个 A 对投影只有三个能由二阶盒提供。[第四个投影无处可来](Ternary/JuniperCentre.lean)。

## 共用 J 轴时，11 个二阶盒只占三条互不相交的边（[附录 IL](paper/kingbird.tex)）

沿用附录 IK。两个切片中各有 12 个盒子在投影后只保留两条 J 轴；其中 4 个共同出现，因此至少 16 个三阶盒的支撑是这两条 J 轴加一条标记轴。余下两轴各自至多出现在 8 个三阶盒中。

[二阶支撑必须形成完美匹配](Ternary/KingbirdMatching.lean)，重数为 $4,4,3$。三条一阶线都平行于余下两轴之一，且该轴必在重数 3 的边上。

## 两个极小切片共用 J 轴时只剩一个阶数向量（[附录 IK](paper/prionbird.tex)）

六维 78 盒中，若不同轴上的两个 41 盒切片共用同一对 J 轴，则[各阶盒数只能是 $(0,3,11,24,18,15,7)$](Ternary/PrionbirdRanks.lean)。这同时适用于 A 型和 C 型交叉，不要求两个切片的中心一致。

每个 J 方向都至少有四个以它为唯一单元素侧的五阶盒。再对同一组 [125 种局部情形](Ternary/PrionbirdPrices.lean)使用两套费用，分别以 504 和 24 个单位的差额排除更低的高阶盒总量。这是必要条件，不是构造。

## 六维 78 盒：18 个切片中至多两个是最小切片（[附录 IJ](paper/firecrest.tex)）

**三个最小切片的情形已全部排除。** 两个平行切片由附录 IE 排除，三个不同轴的 A 型由附录 IG 排除。最后的 J 型只需检查 48 种逐盒数据，得到[同一组孔数必须同时满足](Ternary/FirecrestConflict.lean)
$$
240+4552z\le4552y,\qquad 332y\le324+616z,\qquad y\ge3z.
$$
第一式要求 $y\ge z+1$。当 $z=0$ 时，第二式要求 $332\le324$；当 $z\ge1$ 时，后两式要求 $380z\le324$。

因此[全部切片大小之和至少为 754，双元素侧总数至少为 286](Ternary/FirecrestWidth.lean)。尚未排除的（最小切片数，切片大小之和）只有 $(1,755)$、$(2,754)$、$(2,755)$ 三种候选，后两种的切片不平行。

## 前后九对轴的联合费用提高到 510（[附录 II](paper/partridge.tex)）

三个不同方向的最小切片形成 J 三元组时，沿前后各一轴的 81 个截面，逐个用点线估计原本得到 486。每个已知最小切片上的后轴费用恰为 62 而非 54，由此[提高到 510](Ternary/PartridgeMixed.lean)，不限母覆盖大小。

在 78 盒假设下，若 $g$ 是六阶盒数，后部预留量同时至少为 $144+2g$ 和 $189-4g$。利用 $g$ 为整数得到[至少 160](Ternary/PartridgeReserve.lean)。两条估计用的是同一批六阶盒。

## 三个 J 型切片实际碰到多少个盒子（[附录 IH](paper/brolga.tex)）

选择三个最小切片，各片上另两条切轴都是 J 轴。记三条交线上孔数之和为 $y$，共同格的孔标志为 $z$。同一个孔在交线上由后部一阶盒数唯一识别，所以 $y\ge3z$。

按后部秩 1、2、3 计数，至少碰到一片的盒子分别恰为 [$9-3y+3z$、$12-4y+4z$、$36+2y-2z$](Ternary/BrolgaCount.lean)。这里按原始盒子做容斥，交线上有六个后部全双盒会各出现两次，必须先扣掉。不要求三片的中心一致，也不限制总盒数。

## 排除三个 A 型标记，三标记只能形成 J 三元组（[附录 IG](paper/solitaire.tex)）

六维 78 盒中若有三个最小切片，则[在每片上另两条切轴恰好是它的 J 对](Ternary/SolitaireTriple.lean)。三个 A 型切片会迫使双元素侧总数 $K\le282$，但此前已有 $K\ge285$。

更一般地，三个 A 型标记在任意盒数 $m$ 下都满足 [$96K+2832\le384m$](Ternary/SolitaireGap.lean)。证明保留了每两个切片共同计到的四个点。逐盒不等式覆盖六个双元素标志和三个命中标志的全部 512 种取值，不必预先过滤不可能的组合。

## 中心相交的两个最小切片必须共享全部四个剩余标签（[附录 IF](paper/megapode.tex)）

不限制六维母覆盖的大小。若 41 盒切片 $s=u$ 的中心轴 $c$ 上也有一个 41 盒切片，原来的反向标签定理只确定第二片以 $s$ 为中心。现在证明[两片的 J 对和 A 对必须分别一致](Ternary/MegapodeAlign.lean)。

固定任意后轴字母，六个全双方块恰留下四个。逐行数十二个关联，扣掉方块的八次贡献，两种条带[也各恰留下四个](Ternary/MegapodeFour.lean)。因此交面上每条 J 轴都有四个盒子只在该轴取单元素侧，不能属于另一片总是同步取双元素侧的 A 对。

## 六维 78 盒：彻底排除两个平行最小切片（[附录 IE](paper/batara.tex)）

**在任意六维 78 盒的精确二重覆盖中，[每轴至多有一个 41 盒切片，三个切片大小之和至少为 125](Ternary/BataraUnique.lean)。** 不要求有横向最小切片，也不预设两片的中心相同。

最后一种定向中，先限制三条前轴共同出现的三阶盒数，再交替把 $k_t$ 的下界从 17 提到 18，把 $k_s$ 的上界从 21 降到 20。与两条后轴的加强估计合用，得到[最后的两单位矛盾](Ternary/BataraClose.lean) $2604>2602$。附录 IC–IE 共 21 张整数证书，全部在 Lean 中按实际盒子核验。

尚未排除 1、2、3 个最小切片分别位于不同轴的情形。本结论本身不把 $f(6)$ 的下界提高到 79。

## 同中心时，三条一阶线只能沿 J 对（[附录 ID](paper/lorikeet.tex)）

两片中心相同时，若线方向在后部另两轴中，直接出现 $10836>10835$ 的矛盾。沿中心 $c$ 时，先迫使 $2e_c+h_c\ge11$、$2e_b+h_b=14$，再迫使[至少一个三阶盒同时在 $t,c$ 取双元素侧](Ternary/LorikeetEdge.lean)。最后得到 $16288>16285$。

至此六种定向还剩[同中心且线沿 J 对](Ternary/LorikeetAxis.lean)。切片上看见的中心线也可能来自二阶盒的投影，不能直接当作原盒族的一阶线。

## 两个平行最小切片不能取不同的中心（[附录 IC](paper/swiftlet.tex)）

对附录 IB 的异中心情形，公共线方向为 $t$ 或 $b$ 时分别直接得到 $203>198$、$4246>4136$ 的矛盾。沿 $c$ 时，先由 $2445>2444$ 迫使轴 $a$ 的二阶度数至少为 5，再得 $19186>19184$。

[三个异中心方向全部排除](Ternary/SwiftletCommon.lean)。四张证书均由 Lean 在二进制支撑上逐项验证，再对实际盒族求和；无需信任浮点解或外部求解器。

## 两个平行最小切片只需考虑六个整数系统（[附录 IB](paper/motacilla.tex)）

六维 78 盒中若同轴有两个 41 盒切片，记切轴为 $s$，共同的 J 对为 $t,j$。其余三轴上，两个中心要么都是 $c$，要么分别是 $c,a$。再利用切片和轴的交换对称性，三条一阶线的公共方向各只剩[三种选择](Ternary/MotacillaCases.lean)。

保留二、三阶盒在六轴上的完整支撑，而不只保留边际次数。凡在 $s$ 上取双元素侧的盒必与至少一个最小切片相交。这把 35 种支撑压到同中心时 23 种、异中心时 25 种。Lean [在同一实际盒族上逐盒比较费用](Ternary/MotacillaCompare.lean)，不假定两个切片可以独立补全。

## 低秩盒构成的边和三元组必须满足联合度数约束（[附录 IA](paper/thornbill.tex)）

把 11 个秩二盒和 22 个秩三盒分别看成边和三元组，重复出现的照计。对任意两轴，[九个截面的点线价格可以写成只涉及一阶度数和二阶共度数的不等式](Ternary/ThornbillCross.lean)。每条后轴还满足[三条更强的整数约束](Ternary/ThornbillRear.lean)，其中两条来自整除取整。

这一步不再需要给高秩盒分配具体位置，也没有把某个整数规划求解器的返回值当成证明。

## 三条前轴至少要从低秩盒中得到 82 次加权关联（[附录 HZ](paper/mesite.tex)）

设 $s$ 是双标记轴，$t,j$ 是共用 J 轴；$L_i$ 统计前三个正秩中在 $i$ 上有双元素侧的盒数。六维 78 盒时，[必须有 $L_s\ge20$ 且 $2L_s+L_t+L_j\ge82$](Ternary/MesiteLow.lean)。

把两个最小切片需要的 24 个秩四投影和三条前轴的高秩费用一起计算，[每个秩四父盒最多只能贡献 2](Ternary/MesiteCosts.lean)。这样可以不枚举高秩盒，直接约束由 3 条线、11 个秩二盒和 22 个秩三盒组成的低秩部分。

## 双标记方向迫使唯一秩分布（[附录 HY](paper/kinglet.tex)）

在六维 78 盒假设下，若某个方向有两个 41 盒切片，则[七个秩的数量只能是 $(0,3,11,22,23,11,8)$](Ternary/KingletRanks.lean)，[其余 16 个切片全部恰有 42 盒](Ternary/KingletDepth.lean)。

证明不固定两片的中心，只要求 J 轴已经对齐。把两条 J 轴、三条后轴和六种交叉方向统一计费，[逐盒不等式](Ternary/KingletTable.lean)给出 $125636\le1440\cdot78+512(x_5+2x_6)$，比允许 $x_5+2x_6=26$ 的数值多 4。取整后全局账户必须达到上限。

## 两个平行最小切片的 J 轴对必定相同（[附录 HX](paper/groundjay.tex)）

**六维 78 盒覆盖中，只要某一方向有两个最小切片，[就能为它们选定同一对 J 轴](Ternary/GroundjayAligned.lean)。** 不再需要其他方向存在标记，也没有假定两片的中心相同。

为排除整对互换，取 A、J 之间的四个交叉轴对，每一对都在九个截面上应用点线下界。[64 行整数证书](Ternary/GroundjayTable.lean)汇总后给出 $23908\le23868$ 的矛盾。仍需排除 J 轴已经对齐的情形。

## 两个平行最小切片只能对齐或整对互换（[附录 HW](paper/palmchat.tex)）

沿用六维 78 盒假设。由一个共同秩二投影追踪两份支撑表：[要么 J 轴对相同，要么 A、J 两对完整交换且中心不动](Ternary/PalmchatDichotomy.lean)。

证明中同一对若都是 A，换中心将迫使 $628\le624$；若从 A 变成 J，换中心将迫使 $80\le78$。[逐盒核对](Ternary/PalmchatTables.lean)分别覆盖 63 与 62 种合法情形，未给第三个字母的切片指定支撑表。

## 两个平行最小切片至少共用两个秩二投影（[附录 HV](paper/bellbird.tex)）

假设六维 78 盒覆盖沿同一轴有两个最小切片。在不假定两片的 J 轴或中心一致的情况下，[至少两个秩三盒必须同时穿过这两片](Ternary/BellbirdBridge.lean)。它们投影后的双元素轴对在两份支撑表中都必须出现。

若 $Z$ 为这类盒的个数，$N_k$ 为沿切轴取单元素侧的秩 $k$ 盒数，$U$ 为切轴上仅覆盖第三个字母的秩二盒数，则 [24 行逐盒不等式](Ternary/BellbirdPrice.lean)给出 $8Z\ge10+7x_0+2N_1+8N_3+8U$。这还没有排除两个平行最小切片。

## 排除整个 $2+1$ 型（[附录 HU](paper/puffbird.tex)）

**若六维 78 盒覆盖在同一轴上有两个 41 盒切片，其他五轴就都不能有 41 盒切片。** 因而这种情形下切片大小总和至少为 754，双元素侧至少有 286 个。目前只剩下 $2$、$1+1+1$、$1+1$、$1$ 四种最小切片分布；这还不是 $f(6)\ge79$。

证明把两个碰撞格的 76 单位低阶体积、横向切片的空格限制和第三列的换向费用放回同一份覆盖。Lean 核对[全部 118 种允许的单盒参数](Ternary/PuffbirdTable.lean)，再对实际盒列表求和：左端至少 506328，右端至多 506304。[排除定理](Ternary/PuffbirdIsolated.lean)不需要外部求解器、Python 输出或另加共同前轴的假设。

## 同时避开横向标记与第三列（[附录 HT](paper/seriema.tex)）

在六维 78 盒的 $2+1$ 型中，设两个碰撞格不在的那一列为 $y$。两种重复颜色[各有一个四阶盒既避开横向标记又避开 $y$](Ternary/SeriemaBoth.lean)。这里允许双元素侧从横轴换到列轴：若附录 HS 的盒子落在 $y$ 上，改取另一碰撞行中同色的掩码。它既不能在该格重复同色，也不能延伸到异色碰撞格。新旧两次计数可以重用同一盒子，不能相加成四个不同盒子。

## 横向切片的空格只能用一次（[附录 HS](paper/cacique.tex)）

在六维 78 盒的 $2+1$ 型中，给定双标记轴 $s$、横向标记 $t=v$ 及第三前轴 $j$，至少有[两个不同的四阶盒](Ternary/CaciqueTwo.lean)在 $s$ 上取选中字母、在 $j$ 上取单元素侧、在 $t$ 上恰取 $v$ 的补集，且后部三轴均为双元素侧。

每种重复颜色在两个平行切片上各需一个这样的列补对。如果二者都经过 $t=v$，就要占用横向切片上同一种颜色的两个不同空格；附录 HR 证明该颜色只有一个空格。

## 任意最小切片上的单空格定理（[附录 HR](paper/cockatoo.tex)）

这一步不要求总盒数为 78。在六维覆盖的任一 41 盒切片中，只看后部全双、至少一条横轴取双元素侧的盒子。它们按后部掩码分为六种颜色。每色恰有一个 $2\times 2$ 方块，[另有一对格在方块漏掉的行、一对格在漏掉的列](Ternary/CockatooRim.lean)。这三项不会重叠，在九格中[恰留一个空格](Ternary/CockatooVacancy.lean)。各色空格不必相同，且不是说该格在原覆盖中为空。

## 四个强制方块和两个剩余位置（[附录 HQ](paper/puffin.tex)）

仍取六维 78 盒的 $2+1$ 型。在未选中的平面 $s=\alpha$ 上看后部全双、前部在 $t,j$ 都是双元素侧的方块。给两个碰撞格编号后，[两种重复颜色的四个方块位置完全确定](Ternary/PuffinForced.lean)。[其余方块只有两种位置可选](Ternary/PuffinOthers.lean)，都必须经过 $t=v$；这里限制的是位置，不是方块的总数。

## 每一轴至多被四个五阶盒遗漏（[附录 HP](paper/starling.tex)）

六维 78 盒的 $2+1$ 型还必须满足：对任意轴 $i$，恰在 $i$ 取单元素侧的五阶盒[至多 4 个](Ternary/StarlingFour.lean)。这比仅知道五阶盒总数至多 12 更强。

五阶盒与六阶盒使用同一组后部掩码。每个含五阶盒的格子至少有三个后部全双盒，所以[这种颜色不能在此格重复出现](Ternary/StarlingPrice.lean)。已经用了两次的两种颜色覆盖每个前轴的全部字母，不能再提供五阶盒；其他四种颜色各至多提供一个遗漏指定轴的五阶盒。

## 两个重合格不能同列（[附录 HO](paper/chiffchaff.tex)）

在 78 盒的 $2+1$ 型中，全六轴双元素盒恰有两种颜色各出现两次。它们在六个未标记格中[每格合计恰好出现两次](Ternary/ChiffchaffCurtain.lean)。两次重合不但在不同行，也在[不同的列](Ternary/ChiffchaffSites.lean)。

所以[每个五阶盒至少出现于一个已标记切片](Ternary/ChiffchaffVisible.lean)：否则它会同时经过两个未标记行，并碰到两个重合列中的至少一个，在已满的位置多放一个后部全双盒。

## 两个未标记行都必须出现掩码重合（[附录 HN](paper/towhee.tex)）

两个平行最小切片和一个横向最小切片若共用同一组三个前轴，且各片另两个前轴都是 J 轴，那么[全六轴双元素盒数至多为 8](Ternary/TowheeEight.lean)，不要求覆盖有 78 盒。

在六维 78 盒的 $2+1$ 情形，这个数又至少为 8，故必须取等。在平行方向剩下的字母上，横向两个未标记字母**各自都强迫一个格子恰有两个后部全双盒**，并且[它们来自两个后部掩码相同的六阶盒](Ternary/TowheeSite.lean)。关键在于[任意两种不同颜色在一行合计至多出现三次](Ternary/TowheeCharge.lean)。这没有排除所有 $2+1$ 型。

## 最小切片的 J 轴必有两个四维最优截面（[附录 HM](paper/tinamou.tex)）

在任意六维精确二重覆盖中，若一个字母切片有 41 盒，沿它的任一 J 轴再切，[三片大小必为 21、21、23](Ternary/TinamouMinima.lean)。即使过孔的那一片，也[恰有 6 个四个方向全是双元素侧的盒子](Ternary/TinamouRows.lean)。不需要假设六维有 78 盒。

证明追踪三个后轴上实际遗漏的字母。每种掩码在后轴对角线上[恰好避开每个词一次](Ternary/TinamouOnce.lean)，前两个遗漏字母确定第三个。若一个格子有 $H$ 个后部全双盒，其中 $M$ 个与某个给定全双盒相同，则[交叠计数](Ternary/TinamouPrice.lean)给出 $H+7M\le16$。这排除了同一行内重复使用相同的后部掩码。

## 三个最小切片也不能共孔（[附录 HL](paper/mockingbird.tex)）

六维 78 盒情形中，只要一个方向有两个最小切片、另一个有一个，就能[排除平行孔与横向孔重合](Ternary/MockingbirdExclusion.lean)。第三个方向不需要任何标记。证明把二次切片的奇偶估计推广到[允许点盒](Ternary/MockingbirdDiscount.lean)的情形：共孔会要求 $4322\le4314$。

于是两个平行孔的横向位置[必须一致](Ternary/MockingbirdAlignment.lean)。按附录 HJ 的记号，剩余结构满足 $Z\le15$、$5+N\le Y$、$N\le10$。这些是必要条件，尚未排除对齐的情形。

## 六维 78 盒：排除四个最小切片（[附录 HK](paper/goldfinch.tex)）

**若存在六维 78 盒的精确二重覆盖，[18 个切片中至多 3 个能达到 41 盒](Ternary/GoldfinchWidth.lean)，双元素侧总数至少为 285。**

在剩下的 $2+1+1$ 型中，[第一条整数不等式](Ternary/GoldfinchLimit.lean)迫使秩分布从 $(0,3,11)$ 开始。再把同一交叉面按相反次序切两遍，指定方向的线数被强制为偶数；其他方向每片合计至少 3 条。由此得到[至少 9 个不同的低阶盒](Ternary/GoldfinchTransfer.lean)，代入第二条不等式要求 $216\le215$。该证明仍没有排除最小切片更少的覆盖。

## 四个最小切片的孔必须对齐（[附录 HJ](paper/killdeer.tex)）

在六维 78 盒的假想覆盖中，若有四个最小切片，则只能按 $2+1+1$ 分布。[两个平行孔的横向坐标完全相同](Ternary/KilldeerAlignment.lean)，而且都避开另两个标记字母。此时核心盒[至多有 15 个](Ternary/KilldeerAligned.lean)，两个横向最小切片各自的 7 个低阶盒[互不复用](Ternary/KilldeerSeparate.lean)。

关键是反过来固定后部词，数前部三维覆盖的点缺口。如果三个孔重合，两个平行切片要求至少 18 个核心盒，但反向计数只允许 17 个。这里给出的是四切片情形的必要条件。

## 六维 78 盒：至多一个方向能有两个最小切片（[附录 HI](paper/guillemot.tex)）

假设有两个这样的方向。四个最小切片上的[三个后部词必须一致](Ternary/GuillemotTransverse.lean)。用这三个词分组，核心盒总数 $Z$ 至多为 18。另一方面，前部三轴全取单元素侧的盒数 $N$ 满足 $31+N\le2Z$，所以 $N\le5$。如果两个切片的孔重合，就已经需要 7 个这样的盒子。四个孔因此各不相同，核心盒的[容量随之降到 15](Ternary/GuillemotSaving.lean)，与至少 16 盒的需求矛盾。

故 78 盒情形至多有四个最小切片，[双元素侧总数至少为 284](Ternary/GuillemotWidth.lean)。这里并未假设第三个方向也有最小切片，还没有排除全部 78 盒情形。

## 最小切片中十二个盒子的实际字母（[附录 HH](paper/blackbird.tex)）

六维任意精确二重覆盖中，任取 41 盒的切片，保留五维支撑恰为两个 J 位置的十二个盒子。观察它们在另外三轴上的单元素侧，得到[恰好三个不同的三字母词，各重复四次](Ternary/BlackbirdDiagonal.lean)，而且每一列三个字母各不相同。这里不假定母覆盖是 78 盒。

原因是除唯一的孔外，每个前部格子内同一后部字母恰对应两个点；沿另一个坐标的[直线奇偶性](Ternary/BlackbirdStrand.lean)迫使这两个点完全相同。由于前部任意两个二乘二方块必有交集，这个约束适用于全部十二盒。

## 六维 78 盒：彻底排除满轴（[附录 HG](paper/grouse.tex)）

**不要求各切片的角色相同**。若六维有 78 盒的精确二重覆盖，则[每个方向的三个切片大小之和都至少为 124](Ternary/GrouseFull.lean)，即每轴至多两个最小切片。

证明先用四阶父盒限制 J 位置，再用一个二阶父盒的另一个双元素侧确定两个切片的中心。所有在满轴取双元素侧的三阶盒都必须在该中心取单元素侧；把它们的个数记为 $q$，于是同时得到 $735+q\le W\le\min(755,714+2q)$，要求 $q\le20$ 和 $q\ge21$。此前允许的整类情况因此被排除；仍未排除所有 78 盒结构。

## 六维 78 盒：满轴不可能有横向标记（[附录 HF](paper/chickadee.tex)）

若某轴的三个切片都有 41 盒，称它为满轴。即使其余三个位置的角色随切片改变，[三片也不能共用同一对 J 位置](Ternary/ChickadeeAlone.lean)。因此在 78 盒假设下，满轴之外的所有切片都至少有 42 盒。

证明保留单元素侧上的真实费用：[精确等式](Ternary/ChickadeeBalance.lean)给出 3795 的总额，而最低需求是 3804，至少差 9。还需处理满轴三片的 J 位置不全相同的情形。

## 六维 78 盒：重复最小方向只允许 J 型交叉（[附录 HE](paper/chough.tex)）

这里回到**不带分组假设**的原始精确二重覆盖。假设六维有 78 个盒子，同一轴上至少两个字母切片都达到五维最小值 41。那么其他有最小切片的轴[只能在 J 位置](Ternary/ChoughOrientation.lean)，并且所有这些切片共用同一对 J 位置。

对任意两轴 $s,t$，记 $F_{st}$ 为均在这两轴取双元素侧的五阶盒数，$D_k$ 为轴 $k$ 的三个切片大小之和。所有六维覆盖都满足[联合预算](Ternary/ChoughQuota.lean) $2(\sum_{k\ne s,t}D_k+F_{st})+x_0+218\le16m$。这直接排除 C 型交叉。A 型被迫多出一个标记方向，剩余三行的[需求与容量](Ternary/ChoughJoint.lean)分别为 $52>50$、$54>51$、$56>50$。

这不排除 J 型，也不是 $f(6)\ge79$ 的证明。

## 六维补偿定理：严格差 22（[附录 HD](paper/currawong.tex)）

**在 $d\le6$ 维的混合覆盖中，普通盒若分成 $b$ 个非空偶固定模板组，则 [总费用 $K\ge 2^d+b$](Ternary/CurrawongSix.lean)。** 特别地，普通交图每个连通分量都是团时，可令 $b$ 为分量数。这推进的是带额外补偿的定理，并非一般覆盖的维数纪录。

关键是把同一实际切片内的五维单星估计[同时提升到六维的 30 个有序轴对](Ternary/CurrawongTransfer.lean)，再与四星层的 60 单位、总点体积 1458 和附录 HB 的两个边数上界结合。令 $P=K-b$，得到[整数证书](Ternary/CurrawongCertificate.lean) $1214P\ge76504>76482=1214\cdot63$。51 个局部参数组合的比较直接由 Lean 验证，不依赖浮点求解器或 Python。

## 任意星号深度的二项式约束（[附录 HC](paper/shoebill.tex)）

高、低位信号与掩码按并集覆盖全部窗口时，星号子节点的费用加上发生进位的信号数不超过父费用。于是得到[整数下界](Ternary/ShoebillFloor.lean) $g_0=1,\ g_{j+1}=\lceil 5g_j/3\rceil$，前七项为 $1,2,4,7,12,20,34$。

对普通盒分成偶固定模板组的实际混合覆盖，把每个掩码看作两个相同盒子的一组。记每组盒数减一为 $m$，单元素列数为 $s$，变化列数为 $\ell$。同时对每个 $k$ [都有](Ternary/ShoebillLayers.lean)

$$
\sum_{\text{组}}\left[m\binom{s}{k}+\ell\binom{s}{k-1}\right]\ge\binom{d}{k}g_{d-k}.
$$

特别地，六维取四个星号的 15 个分支合计至少要 60 个单位。整个推导不需要穷举排列。

## 同一组的两个有向边数上界（[附录 HB](paper/fulvetta.tex)）

对任意维数、点重数为零或二的非空固定模板组，记盒子数为 $n$，有变化的列数为 $\ell$，附录 GR 的有向边数为 $e$。令 $q=n-\ell$，则 [$e\le\min\{\ell(\ell-1),q(q-1)\}$](Ternary/FulvettaProfile.lean)，而且 $q\ge2$，$q=2$ 时没有边。因此六盒组在**任意维数**都至多有六条边，有边时恰有三列变化。

证明在[拆分实际遗漏词时保持两列投影](Ternary/FulvettaSeparate.lean)，使 $e$ 和 $n-\ell-2$ 都精确相加。六盒实例同时取到两个上界。另证 $n>2\ell$ 时只有 $(\ell,n)=(0,2),(1,3),(4,9)$ 三种可能。

## 五维单星短缺的补偿（[附录 HA](paper/bowerbird.tex)）

普通盒分成 $b$ 个非空偶固定模板组时，记总费用减去组数为 $P=K-b$，在任一坐标 $i$ 取星号后的私人费用之和为 $P_i$（含保留的掩码）。每个实际五维切片都满足 [$P+2P_i\ge64$](Ternary/BowerbirdRepair.lean)，标准二分取等。若 $P_i\le14$，更有 $P+15P_i\ge252$。

关键是同一个组必须有两个不同的目标坐标才能产生进位。若两组目标并起来覆盖其他四轴，利用附录 GZ 的三角形结论，可以在两组中[各选一个实际相交的盒子](Ternary/BowerbirdContact.lean)，这与两个组各自具有零或二重覆盖矛盾。

## 缺角至多五盒，两个目标轴必填满九格（[附录 GZ](paper/bustard.tex)）

任意维的零或二重固定模板组中，选三个双元素侧坐标。若前两轴的九格投影缺一格，则固定其余坐标、留下这三轴时，[至多五个盒子出现](Ternary/BustardStrips.lean)，并且可以取等。

若同一触发轴指向两个不同目标轴，则它们的投影[必覆盖全部九格](Ternary/BustardTriangle.lean)。否则缺角的两臂各产生一个非零低位信号；同一模板中的两个非零低位信号必在一个实际点同时为一，需要六盒，与五盒矛盾。这也给出了附录中团闭包结论的一个局部证明。

## 双星七单位强制五维多付两单位（[附录 GY](paper/babbler.tex)）

五维混合覆盖中设普通盒分为 $b$ 个非空偶固定模板组，记 $P=K-b$。若任意两轴取星号后私有值与存活掩码合计只有七，则[其中一个单星分支至少要十九](Ternary/BabblerCharge.lean)，从而 $P\ge34$。[当 $P=32$ 或 $33$ 时，所有次序的双星分支都至少为八](Ternary/BabblerPhysical.lean)。

三个六点平面两两相交。把每个平面还原到原始覆盖，对应的是固定标签上的整条触发线。若两条触发线方向不同，就会在实际点交叉，违反普通组之间的点支撑互斥。因此三个平面共用一个触发方向；只切标签轴时，每组都比双星后至少多付四单位。

## 五维的 60 与 53 矛盾（[附录 GX](paper/raven.tex)）

在 $d\le5$ 维混合覆盖中，若普通盒分为 $b$ 个非空偶固定模板组，总费用[至少为 $2^d+b$](Ternary/RavenCliques.lean)。这包括普通交图的所有分量都是团的情形，不再要求不同组的三色变化位置错开。

证明中有一个[任意维数的新不等式](Ternary/RavenGlobal.lean)：每个零或二重模板组含 $n$ 个盒子，有 $r$ 个双元素侧坐标，满足三色变化条件的有序坐标对数为 $e$，则 $34e\le3n2^r+12(n-1)$（非空组）。六盒例子取等。全局相加后，五维若费用低于 $32+b$，便至多有 53 次关联，而附录 GW 要求至少 60 次。

## 末三轴截断与五维的 60 次必要关联（[附录 GW](paper/nighthawk.tex)）

已经[去掉附录 GU 的首轴双元素侧限制](Ternary/NighthawkAccount.lean)。在至少三维的混合覆盖里，普通盒分成偶固定模板组时，递归到剩三轴可把附录 GQ 的进位上界截断：若前面至多一个星号，直接改成零；否则最多保留一。这个改动不会削弱原来的估计，在附录 GS 的实际分支上把二降为一。

若有 $b$ 个非空组，四维总费用至少为 $16+b$。五维若总费用低于 $32+b$，则[每一对有序不同坐标都至少有三组满足附录 GR 的三色变化条件](Ternary/NighthawkEvery.lean)，合计至少 60 次。

## 三轴上的高低位混合定价（[附录 GV](paper/nunbird.tex)）

允许任意多个零或二重模板组的高位信号、任意模板组的低位信号以及掩码，共同以普通并集覆盖 64 个窗口。按各自的递归值收费，仍然至少要七个单位。**只需低位信号彼此在点上不相交**，便[至少需要八个单位](Ternary/NunbirdPrice.lean)，不要求高位信号有任何相互兼容性。

若有一个高位组至少含三个盒子并至少有两个双元素侧坐标，也必须支付八个单位。[证明](Ternary/NunbirdReduce.lean)用四层投影的严格余量排除该类高位组，其余高位组可由代价不增加的掩码替换。

## 一次星号与两次星号的分界（[附录 GU](paper/nene.tex)）

在四维混合覆盖中，若普通盒分成偶固定模板组，且首轴都是双元素侧，那么首轴取星号后，[各组递归值与存活掩码数之和至少为八](Ternary/NenePrice.lean)。不限制掩码侧型。因为普通组每贡献一个点信号，便占满整条三点线；而一个掩码不能充当必须相交的六点平面。

多加一个标签轴就会失效：[五维实际覆盖](Ternary/NenePacking.lean)由 30 个普通盒和 69 个掩码组成。前两轴同时取星号，私有值之和七，联合值八，[进位上界恰为一并被取到](Ternary/NeneCost.lean)。这说明不能把单星结论无条件迭代，并非原猜想的反例。

## 七组是最少的，而且一定交叠（[附录 GT](paper/fruitcrow.tex)）

在三轴叶子上，用固定模板盒族的低位信号覆盖 64 个窗口，哪怕只要求每个窗口至少被覆盖一次，[也至少需要七组](Ternary/FruitcrowSeven.lean)。取等时，恰好有三组是单点模式、每种二轴模式各一组，还有一组全双元素侧，没有一轴模式。

其中两个不同朝向的六点平面必然相交。因此若要求点窗口上的支撑互不相交，[至少需要八组](Ternary/FruitcrowSeparate.lean)。若异或恒为一，七组取等时至少有一个点被三组同时覆盖。这个结论针对局部低位信号，不把它当作全局覆盖定理。

## 同一实际覆盖中的七组共同进位（[附录 GS](paper/drongo.tex)）

在一个[六维混合覆盖](Ternary/DrongoCover.lean)里，36 个普通盒分成七组，另有 288 个掩码。前三轴全取星号时，普通盒与掩码都没有直接标记。七组的奇偶信号各自的递归值均为 1，[合起来的异或却恒为 1，递归值为 8](Ternary/DrongoJoint.lean)，改变后三轴的处理顺序也无济于事。

若只保留“信号是固定模板盒族的低位”这一个局部条件，那么这种差距可以[放大到 $7^r$ 对 $8^r$](Ternary/DrongoBarrier.lean)。只有第一层的例子在这里被实现为实际覆盖。这个结果否定逐组相加的局部定价规则，**不否定原猜想**。

## 用三个坐标定位共同进位（[附录 GR](paper/curassow.tex)）

任意大小的非空固定模板零或二重组，按任意坐标顺序，附录 GQ 中的[单组整数值都恰好等于组大小减一](Ternary/CurassowExact.lean)。在某个前缀之后，若下一轴 $j$ 上有半个单位被舍去，必有[三个坐标 $i<j<k$](Ternary/CurassowLocate.lean)：按 $i$ 轴所漏的字母分成三类，每类在 $j$ 轴上至少有两种侧，在 $k$ 轴上也至少有两种侧。

于是，若普通分量都是团，存在一种坐标顺序使每个 $j$ 至多在一个分量中满足上述三轴条件，就得到[总费用至少为 $2^d$ 加上分量数](Ternary/CurassowSparse.lean)。只需检查各分量的侧表，不用枚举所有窗口。这里没有限制团的大小和个数，也不要求它们的可变轴彼此不交。

## 一组一份整数余量与共同进位（[附录 GQ](paper/railbird.tex)）

用四种切片递归计算能少用多少掩码：叶子取奇偶位，每层将四个子值的和除以二**向下**取整。即便原始奇窗口数超支，任意大小的非空固定模板组，以及任意至多 13 盒的非空零或二重组，各自[最多节省组大小减一](Ternary/RailbirdPersonal.lean)。

令 $b$ 为组数、$K$ 为总费用。各组在同一前缀处被舍弃的半个单位可以合并。设 $D$ 为依照附录递归计算的进位上界，则[每个坐标顺序都必须满足 $K+D\ge2^d+b$](Ternary/RailbirdCollision.lean)。若存在一个顺序使每个前缀至多一组被舍去半个单位，就得到 $K\ge2^d+b$，不要求各组有相同模板。

顺序的作用并非形式上的：对[同一个 14 维、1664 盒的部分二重覆盖](Ternary/RailbirdCylinder.lean)，交换两个坐标块，整体节省值从 1696 下降至不超过 1536。它不覆盖所有点，并不是反例。

## 不限大小的团与十三盒超支的精确值（[附录 GP](paper/bluethroat.tex)）

在混合覆盖中，若普通盒交图的每个连通分量要么是**任意大小的团**，要么至多 13 盒，则普通盒数 $a$、掩码数 $m$、普通分量数 $b$ 满足 [**$8a+7m\ge7\cdot2^d+9b$**](Ternary/BluethroatGraph.lean)。还可根据各分量大小模 7 的余数加强。不限制分量个数；尚未涵盖 14 盒以上的非完全分量。

另一个结论适用于任意侧：只要某个至多 13 盒的零或二重组超出线性预算，就一定处于至少七维，恰好有 13 盒，且[超支恰为 $1/4$ 个盒子](Ternary/BluethroatExact.lean)，不可能介于零和 $1/4$ 之间。

## 十三盒超支只能出现在固定模板上（[附录 GO](paper/wheatear.tex)）

对 13 盒的零或二重族，若有一列既不全是双元素侧，也不全是同一单元素侧，则[奇窗口数至多为 $415\cdot2^d/32$](Ternary/WheatearRigidity.lean)，严格低于线性预算 $13\cdot2^d$。选盒数最少的字母切片，再从另两个字母中选较小的漏色类。该切片要么自身留有余量，要么能用附录 GN 的联合交叠抵扣费用。

因此当所有普通分量至多 13 盒时，要使总费用比 $2^d$ 少 $r$，至少需要 [**$4r+1$ 个确实超支的十三盒分量**](Ternary/WheatearDeficit.lean)。少一个盒子也需要五个这样的分量，而非仅仅四个。这里还没有排除五个或更多分量同时超支。

## 三个同色投影的联合交叠节省（[附录 GN](paper/waxwing.tex)）

取一个坐标，把漏掉同一字母的双元素侧投影到余下坐标。给自由切片定价时，只需付这些投影在各窗口的标记次数的奇偶值。若它们同时出现在一个每列全为双元素侧或固定单元素侧的零或二重字母切片中，则可以[定量扣回重复的标记](Ternary/WaxwingRecover.lean)。

特别地，三个投影同在六盒或七盒切片内，分别至少省下 $5N/8$ 或 $5N/16$，其中 $N$ 为余下维数对应的二次幂。逐对取下界只能得到 $3N/8$ 或 $3N/16$。[改进的关键](Ternary/WaxwingTriangle.lean)是每个盒子的全部搭档交叠之和固定，三个最小交叠不能同时出现。一般公式不限制盒数。

## 任意侧的精确奇窗口上界推进到十三盒（[附录 GM](paper/woodcock.tex)）

对每点覆盖零次或两次的 $n$ 个普通盒，令 $N=2^d$。即使允许混用单元素侧与双元素侧，$2\le n\le13$ 时，[奇窗口数乘 $16/N$ 的最优上界](Ternary/WoodcockAll.lean)依次仍为
`16, 32, 48, 64, 84, 100, 120, 144, 160, 176, 192, 212`。每一项都能由[全双元素侧盒族达到](Ternary/WoodcockPure.lean)，维数可以充分大。

因此 13 盒组最多超出线性预算 **1/4 个盒子**。若所有普通分量至多 13 盒、总费用为 $K$，则 [**$53K>52N$**](Ternary/WoodcockFraction.lean)。想节省一个盒子，至少需要四个 13 盒组；每多一个二至五盒组，还要再增加四个 13 盒组。这个界依赖分量大小条件，不是任意维猜想的证明。

## 任意多个十二盒分量，奇窗口计数的最后一个安全规模（[附录 GL](paper/shearwater.tex)）

把普通盒任意分成逐点偶覆盖的组。每组至多 **12** 个盒子、普通盒非空，就有[总费用严格大于 $2^d$](Ternary/ShearwaterEscape.lean)。所以反例的普通盒相交图必须有至少一个连通分量达到 **13** 个盒子。这里没有分量个数、模板个数或维数的限制。

对本身未必能补全、但每点恰好覆盖零次或两次的任意 $n$ 盒族，若 $n\le12$，则[奇窗口数至多为 $n2^d$](Ternary/ShearwaterTwelve.lean)。取等时，每列要么全取双元素侧，要么全取相同的单元素侧。关键是三个固定字母切片保留原来的重数上限，只有自由切片需要用较松的偶重数估计。附录 CK 的七维 13 盒例子给出 $1696>13\cdot128=1664$，说明不能靠直接延长这个奇窗口上界来处理下一阶。这不是原猜想的反例。

## 普通盒交图的每个连通分量至多九盒（[附录 GK](paper/rosefinch.tex)）

允许任意多个分量，不要求它们是团。若每个分量至多有九个普通盒，只要普通盒非空，[总费用必严格大于](Ternary/RosefinchEscape.lean) $2^d$。更一般地，可以用任意多个逐点偶覆盖组代替连通分量，只要各组的奇窗口数不超过组内盒数乘 $2^d$，且**只有取等的组**需要符合模板。

普通计数在仿射九盒处正好取等。新的[带符号检验](Ternary/RosefinchHigh.lean)在单元素侧位置取星号权 2、字母权 0，其他位置取星号权 $-1$、字母权 1。挑单元素侧最少的普通盒做检验，若所有组都取等，则其他图案的组全部相消，同图案掩码又必与该组共同命中窗口。[精确铺满](Ternary/RosefinchTile.lean)因此不可能。这一步排除了九盒取等的组任意多次共存却没有盈余的情形。

## 四个模板保留全部加项，五个模板也有严格界（[附录 GJ](paper/roller.tex)）

逐点偶覆盖的普通组可以任意多。若每组匹配至多四个给定模板之一，则[总费用至少为 $2^d+b$](Ternary/RollerCover.lean)，其中 $b$ 是非空组数。给五个模板时仍至少为 $2^d+b-3$。若 $b$ 小，还可改用实际需要的模板数；所以只要有普通盒，[五个模板也保证费用大于 $2^d$](Ternary/RollerCollect.lean)。例如五个孤立团至少要 $2^d+2$ 个盒子。

关键是允许部分分支暂时差一个单位，即使它们碰上了附录 GH 的三个例外同时在场的障碍。再利用固定单元素侧只在一个字母分支存活，以及四个分支合计后可以取整，在根部收回这一个单位。[四维例子](Ternary/RollerWheel.lean)用 12 个普通盒和 8 个掩码取等，且这四组不能改用三个模板。

所以任何普通盒非空而总费用不超过 $2^d$ 的混合覆盖，要么有[六个两两不相交的普通盒](Ternary/RollerPacking.lean)，要么出现相邻两点换搭档且两搭档不交的结构。这仍是反例的必要条件。

## 给任意后缀集合定价（[附录 GI](paper/pratincole.tex)）

不再要求每笔补偿是矩形。给一个窗口集合定价：零维看它是否非空，每往上一层，就将四个子价格相加后除以二并向上取整。[每一层可以共用一个价格单位](Ternary/PratincoleReserve.lean)，另给各个产生三色共同标记的组一个私有单位。

把普通盒任意分成 $b$ 个非空偶数组。若总费用小于 $2^d+b$，那么对每种坐标顺序，必有[同一个轴](Ternary/PratincoleJam.lean)让某一组的三色共同标记价格至少为 3，或两个不同组的价格都至少为 2。这里只删除较早的坐标，不筛选盒子。价格不超过三种遗漏色中最少的出现次数；反向则不成立。[实际三维例子](Ternary/PratincoleDemo.lean)的首轴三色各出现三次，却只需一个单位，四个真正丢失的窗口甚至无法同时放进一张旧式例外表。

## 三个模板不再要求统一顺序（[附录 GH](paper/oilbird.tex)）

把普通盒分成逐点偶覆盖的组。若每组符合三个模板之一，则对任意维数、任意掩码、任意非空组数 $b$，[总成本至少是](Ternary/OilbirdCover.lean) $2^d+b$。特别地，普通盒相交图恰有三个分量且各为团时，至少要 $2^d+3$ 个盒子。

[新方法](Ternary/OilbirdGame.lean)允许在不同分支选择不同的下一刀。三个标签中取两个状态相同的，若自由坐标集合不同，就切一个恰好只在其中一个模板上自由的坐标。若两集合相同，则先切共同固定的位置，直到两个标签可以合并。附录 FX 的固定顺序判据对 `AAAA, AAss, ssAA` 的所有排列都失效，新证明仍然适用。这三个模板确实出现在[四维等号例子](Ternary/OilbirdActual.lean)中：14 个普通盒加 5 个掩码，恰好等于 $2^4+3$。

因此，只要普通盒非空而总成本不超过 $2^d$，就必有[四个两两不交的普通盒，或相邻点上的换盒结构](Ternary/OilbirdFour.lean)。另有[三维反例](Ternary/OilbirdWarm.lean)说明为什么不能把三个标签一开始都当成已发出的例外；它不是原猜想的反例。

## 不共享时彻底排除六盒情形（[附录 GG](paper/noddy.tex)）

若普通盒非空，每个富坐标有至多 6 个普通盒在该轴取单元素侧，并且没有普通盒在两个富坐标上同时取单元素侧，则混合覆盖必有[严格下界](Ternary/NoddyClose.lean)

$$
|A|+|M|\ge 2^d+1 .
$$

**不限制**富坐标个数、箭头图分量大小、非富坐标上的单元素侧次数，也不限制普通盒总数。在必要的投影上，掩码不必互不相交。

[只检查非点窗口](Ternary/NoddyInduct.lean)时可以删掉所有全双元素侧掩码。按单元素侧出现次数 $0,\ldots,6$ 分别计 $0,0,0,0,1,3,6$ 个八分之一单位，切片时费用和势能的变化一起算。再用[奇数星号窗口上的交叠估计](Ternary/NoddyTangent.lean)，两条不等式中未知的全双元素侧掩码数恰好相消。这一步尚不能直接用于共享同一单元素侧盒的富轴。

## 四个活跃源反而比三个便宜（[附录 GF](paper/mynah.tex)）

在六个单元素侧普通盒的目标上，实际奇数贡献的来源至多四个。三个源可以合计收费 6；若有四个，合计[至多收费 5](Ternary/MynahPrice.lean)。因为一列若为 $(2,2,2)$，其余三列就都得是 $(4,1,1)$ 的排列。[三源](Ternary/MynahCoil.lean)和[四源](Ternary/MynahFork.lean)都有局部取等的例子。

因此附录 GE 的六盒容量从 8 降至 6。在所有富轴各有至多 6 个单元素侧、不同富轴不共用这样的盒子时，必要集合中至少[三分之一](Ternary/MynahShare.lean)的坐标恰有 6 个。这里的取等例子并不是原猜想的反例。

## 把实际丢失与修复费用放在同一张图上（[附录 GE](paper/motmot.tex)）

假如有普通盒非空、费用不超过 $2^d$ 的混合覆盖，[在原坐标中必有同一个至少四点的富轴集合和一张有向子图](Ternary/MotmotExtract.lean)。目标 $j$ 的入度至多为 $s_j-2$。边 $i\to j$ 的价格是目标单元素侧盒中，源轴上三种双元素侧的最少出现次数。每个源在 $s_i\le8$ 时至少要有 3 单位出价；若它与集合中其他坐标不共用单元素侧盒，不论大小都至少要有 4 单位。

[最小投影上的总预算](Ternary/MotmotShare.lean)还要同时支付两倍总亏损乘以轴数、所有字母切片超过严格下界的部分，以及不共用时的额外费用。特别地，若原覆盖所有富轴均不共用单元素侧盒且每轴至多 6 个，则上述集合中至少五分之一必须恰有 6 个。这里没有假设投影的亏损等于原覆盖的亏损。

## 任意盒数下的共同星号上界（[附录 GD](paper/lyrebird.tex)）

只看三种颜色是否出现，六个盒子就能让任意多坐标同时三色。改为看[切片丢失一次检测时必须出现的奇数贡献](Ternary/LyrebirdDrop.lean)，可以对任意盒数得到统一上界。

取任意一组坐标 $S$，令 $m_S$ 为在 $S$ 上全部取单元素侧的普通盒出现次数。只看 $S$ 中所有坐标都为星号的窗口。在这些窗口上，**能产生丢失的不同源坐标**（不在 $S$ 内）至多有 $m_S-2$ 个（$m_S>0$ 时）；不同源允许用不同的窗口。取等时，这批盒子在其余任一坐标上只要出现单元素侧，整列便完全相同。[证明](Ternary/LyrebirdJoint.lean)只要求普通盒族逐点偶覆盖，不限制最大重数。

上界对奇数贡献是[逐维可达](Ternary/LyrebirdSharp.lean)的。这里限制了可能产生亏损的方向数，并未断言这些贡献一定造成无法补偿的亏损。

## 五个单元素侧也不够（[附录 GC](paper/kea.tex)）

进一步把附录 GA 的门槛从 5 提到 **6**。若普通盒非空而总数不超过 $2^d$，则附录 GB 的[同一组富坐标中至少有一个坐标](Ternary/KeaCollapse.lean)有六个或更多的普通单元素侧。这个结果不要求有向图稀疏，也不限制维数或掩码。

在至多五个普通盒的偶列表中，[三个三色坐标就用尽了全部变化](Ternary/KeaFive.lean)：这三个坐标全取双元素侧，其余每个坐标上的侧都相同。若各富坐标的单元素侧数都不超过 5，入度和出度便都必须是 3。此时同一个普通盒上同时取单元素侧的两个组内坐标，可以让前驱[合并一次修复](Ternary/KeaDiscount.lean)；不出现这种重叠又会迫使修复费用至少为 4。两种可能都矛盾。

## 非点窗口就能迫使严格盈余（[附录 GB](paper/jay.tex)）

对任意非空偶普通盒族，只要每一侧都取两个元素，**删去全部点窗口的检查**，只对带星号的窗口要求通过填充测试，仍有[普通盒与掩码盒总数至少 $2^d+1$](Ternary/JayStep.lean)。不要求普通盒在物理点上最多覆盖两次。这个界在一维取等。

用于一般混合覆盖：在同一组至少四个富坐标上，如果源坐标与组内任何其他坐标都没有共同的单元素侧盒，那么[所有出口合用的修复清单](Ternary/JayReserve.lean)仍然至少要有 4 个掩码。这个结论以普通盒非空、总数不超过 $2^d$ 为前提。修复时每个目标可选不同的颜色，在源和目标以外必须逐轴匹配，目标的单元素侧允许换色。这个价格不要求单元素侧数有上界，也不要求修复按目标分别收费。

## 富坐标上的单元素侧不能都少于五个（[附录 GA](paper/icterine.tex)）

不限制箭头图的分量大小。只要每个富坐标上的单元素侧至多有 4 个，普通盒非空的混合覆盖就有[严格下界](Ternary/IcterineBarrier.lean) $|A|+|M|\ge 2^d+1$。这里的富坐标要求普通盒里至少有一个单元素侧，且三种双元素侧各至少 4 个。

关键是[四盒的偶性](Ternary/IcterineCollision.lean)限制了入度：一个这样的目标至多接收两条箭头。由平均可找出至多两个出口的源，在星号切片中[每个出口补一个掩码就够了](Ternary/IcterineBuy.lean)。因此总数不超过 $2^d$ 时，必有一个富坐标至少有 5 个单元素侧；其中至少两个同色，它们与另一组至少四个普通盒形成 $K_{2,4}$，跨组的每一对都不相交。按出现次数计数，不要求组内也不相交。

## 唯一出口要有九个单元素侧（[附录 FZ](paper/hawfinch.tex)）

这里按[三色共同见证](paper/hoopoe.tex)定义箭头。若普通盒非空、普通盒与掩码盒的总数不超过 $2^d$，则有[同一组至少四个富坐标](Ternary/HawfinchTraffic.lean)，其中每个坐标至少有一个组内出口。

若 $i$ 的唯一出口是 $j$，则至少 **9 个**普通盒在 $i$ 取单元素侧，在 $j$ 上的三种双元素侧各至少出现 3 次。还有第三个组内坐标 $k$，使得对 $j$ 的每种颜色都能选出一个盒子，在 $i,k$ 同时取单元素侧。这比单独要求两条反向关系更强。

[分层判据](Ternary/HawfinchTier.lean)允许每层任意大，只要求箭头不升层、每个坐标在同层最多有一个出口。因此，即使有任意长的有向环也可能得到严格下界。这里的图不是奇偶投影图，未要求后者分量有多大。

## 两个完全子图与相邻点换盒（[附录 FY](paper/goldcrest.tex)）

不用事先给出模板或坐标顺序。普通盒交图若恰有两个连通分量、每个分量中任意两盒相交，[Lean 证明](Ternary/GoldcrestClique.lean)含掩码在内的总数至少是 $2^d+2$。三维用 6 个普通盒和 4 个掩码盒取等。关键是只要一个分量中有一个单元素侧，同一坐标上[其他盒都必须取这个单元素侧](Ternary/GoldcrestFixed.lean)。

[进一步的必要条件](Ternary/GoldcrestBarrier.lean)：若普通盒非空且总数不超过 $2^d$，要么有三个两两不相交的普通盒，要么有只差一个坐标的两点，覆盖它们的两个盒子中有一个不变，另外两个互不相交。这里只保证这个二选一结论，还不能排除两种情形。

## 头部轴集不同的混合覆盖（[附录 FX](paper/flycatcher.tex)）

若普通盒能分成 $b$ 个非空偶数组，每一组在自己的头部轴上全用双元素侧，在其他轴上固定各自的侧，便可作如下[两两检查](Ternary/FlycatcherCheck.lean)。从左到右读坐标；若两组此前各自都出现过头部轴，当前轴又是共同头部轴，则其后两组的模板须完全相同。这里模板只记头部位置和固定侧，不记头部省略的颜色。

通过检查时，任意维数、任意掩码盒都有 $n\ge 2^d+b$，其中 $n$ 是普通盒和掩码盒的总数。头部可以交叉，也可以互不包含。证明把[未通过的窗口](Ternary/FlycatcherBudget.lean)按直积区域计费，合并相同的区域后再切片。更一般的[三色共同支撑判据](Ternary/FlycatcherStatic.lean)不要求普通组满足模板假设。[三维等号例](Ternary/FlycatcherSharp.lean)有 9 个普通盒、2 个掩码盒，恰好达到 $8+3=11$。检查失败只表示这条充分条件不能直接用。

## 无条件渐近系数超过 25（[附录 FW](paper/euphonia.tex)）

对原问题的任意精确双覆盖，[新的 Lean 定理](Ternary/EuphoniaBound.lean)给出

$$
\liminf_{d\to\infty}\frac{d f(d)}{2^d}\ge\frac{3737400}{149477}=25+\frac{475}{149477}.
$$

将三轴联合能量按第三个方向先求和，空格、双标记格和更多标记的格分别留下不同的[平方损失](Ternary/EuphoniaSquare.lean)。[局部估计](Ternary/EuphoniaField.lean)保留了这些损失；用附录 FS 的转移即得结论。取 $b=20443$ 时，$32d\ge K_b$ 就能推出 $25\cdot2^d\le d f(d)$。阈值很大，此处提高的是系数，还没有证明所有维数都满足 $f(d)\ge2^d$。

## 重复方向的费用与空格的精确损失（[附录 FV](paper/dunnock.tex)）

将附录 FU 的三轴估计放回实际覆盖。对有 $u$ 个干净方向的切片，[重复方向的总误差](Ternary/DunnockDiagonal.lean)至多为 $1545378u^2\sum P$，而不是按所有空格收费。对一个 $P=0$ 的点，记 $R$ 为线和等于 2 的方向数，$F_k$ 为第 $k$ 个方向上的开口数，$e_k$ 表示该线和为零。[所有有序三元组的净损失](Ternary/DunnockNet.lean)恰为

$$
3750 R(7R-2u)^2+7350\sum_k(13F_k-5e_kR)^2.
$$

若 $R>0$ 且存在零线，只要 $91\nmid u$，就[至少损失 7350](Ternary/DunnockStrict.lean)。这是实际覆盖的必要约束，不是说 $u=91$ 时一定能构造出取等覆盖。

## 无局部盒数上限的三轴联合不等式（[附录 FU](paper/cassowary.tex)）

把每格的半重数记作 $P$，$V=\sum P$。保留空格上两条横线的联合开口，并把三个方向的分数相加，[Lean 证明](Ternary/CassowaryGrid.lean)所有来自同一份盒子列表的三轴网格都满足 $\mathcal E\ge57V$。局部至多八盒时加强到 $77V$，而且一个五盒例子恰好取等：$V=20$，$\mathcal E=1540$。

小规模部分由 [Lean 内核检查](Ternary/CassowaryPass.lean) 41 种长度三元组，[同时重标号](Ternary/CassowaryOrder.lean)而不改变能量。独立程序复算了排序前 123679 个有标号多重集对应的 1373 个测试（含并列）。这是局部定理，还要控制方向重复时的误差。

## 三张平行切片的共同奇偶型（[附录 FT](paper/blackcap.tex)）

在一个三轴局部网格内，按第三轴排除的字母把盒子分成三组。每组投影到前两轴的覆盖次数模二相同，所以三组的奇数格数量 $q$ 只能同时为 $0,4,6$ 之一。若三组合计至少九个盒子，按附录 FT 的价格，[三张切片总分](Ternary/BlackcapHigh.lean)分别至少为 **271798、856、741**（已扣除平移量），同时至少为局部盒子总数的 76 倍。这比逐片独立取下界强：其中一片可以有负分。

[Lean 内核穷举](Ternary/BlackcapTests.lean)处理两组合计至多八个的表格，[解析估计](Ternary/BlackcapRebate.lean)处理更大的切片。独立的 Python 复算不做行列对称约化，共检查 59377 对。此处的“九”是局部盒子数，不是维数；结论尚未处理低于九的三组总数。

## 无条件渐近下界再提高（[附录 FS](paper/anhinga.tex)）

把四标记点上的均分约束与整张网格的三方向计数合在一起，再按每个窗口上**最远**的盒对付费，得到

$$
\liminf_{d\to\infty}\frac{d f(d)}{2^d}\ge \frac{126856}{5191}>24.4375.
$$

这是对原始精确双覆盖的下界，不限标记重数、盒型或强连通分量大小。[局部不等式](Ternary/AnhingaPrice.lean)为 $31714 S\le(15573u+30720)M+144146Y$，其中 $Y=\sum(2t-u)_+$，$t$ 是同窗盒对的最大距离。[Lean 结论](Ternary/AnhingaBound.lean)包含带显式常数的全维不等式、$391/16$ 的一个阈值，以及极限下界的任意严格有理逼近。这仍是 $2^d/d$ 量级，不能推出 $f(d)\ge 2^d$。

## 把不均分的四标记点从账单中删除（[附录 FR](paper/zapata.tex)）

在附录 FQ 的基础上，四标记点只在半重数为 $(1,1,2)$ 的线上付费。即使删掉 $(1,2,3)$ 中那个 2 的费用，[交叉和双开口的两项估计](Ternary/ZapataSum.lean)仍成立。记新的一、二阶矩为 $B_1,B_2$，$I=\sum(P-2)_+$，$Y=\sum(2t-u)_+$，则有

$$
4B_1\le3J_1+3Y+uI,\qquad 16B_2\le9J_2+21uY+7u^2I.
$$

此外，[每条线上的共同计数](Ternary/ZapataSpent.lean)给出 $2R_1+A+2B_1\le u(L+I)$。前例中的两个矩从 $(8,12)$ 进一步降到 $(4,8)$。## 只向经过轻点的偶线计费（[附录 FQ](paper/yelkouan.tex)）

在干净网格中只保留经过至少一个 $N=2$ 位置的非活跃线，以 $K_1,K_2$ 表示重位置上剩余方向数的一、二阶矩。[双轴交叉](Ternary/YelkouanBudget.lean)与[三轴联合计数](Ternary/YelkouanSum.lean)中的原矩 $J_1,J_2$ 都可换成 $K_1,K_2$。借助附录 FP 的四标记条件，得到

$$
4K_1\le3J_1+3\sum_v(2t(v)-u)_++5u\sum_v(N(v)/2-2)_+ .
$$

[额外费用](Ternary/YelkouanCost.lean)必须来自远距盒对或重数至少六的位置。例子中旧矩 $(16,36)$ 降至 $(8,12)$。## 从实际盒对推出邻点差异（[附录 FP](paper/xantus.tex)）

在 $u$ 个干净方向上，令 $p=N/2>0$，$g_i$ 是同一条线另两个字母位置的半重数之差的绝对值，$F$ 是 $g_i>0$ 的方向数。以 $t$ 表示附录 FO 的最大盒对距离，则

$$
up\le2\sum_i g_i^2+p(2p-1)(2t-u)_+.
$$

因此对 $1\le p\le r$，[只有很少方向出现差异的窗口](Ternary/XantusSample.lean)满足 $2^k[\mathbf1_{\{1\le p\le r,\ 4rF\le u\}}]\le[N]$，只需 $k\ge1$ 且 $128r^2k<u$。在恰有四个标记的窗口，若 $a$ 个方向活跃、$\beta$ 个方向将四个标记均分成两组，则有更直接的[联合约束](Ternary/XantusQuartet.lean) $3a+4\beta\le6t$。文中给出的七词偶网格能在一个窗口同时取等。## 同一窗口中最远盒对的尾界（[附录 FO](paper/vireo.tex)）

在一个面板上取 $u$ 个方向，要求在该面板留下标记的盒子在这些方向上都取双元素侧。令 $t(v)$ 为窗口 $v$ 上**所有**标记盒对中，取不同双元素侧的方向数的最大值，空窗口取零。记 $[\,\cdot\,]$ 为面板的加权求和，$N$ 为标记数。对每个整数 $k\ge1$ 都有

$$
2^k[\mathbf1_{\{(2t-u)_+^2>8uk\}}]\le[N].
$$

[证明](Ternary/VireoAssign.lean)让每个窗口只付一次费用，不必预设重数上界，也不要求 $N$ 为偶数。[尾界](Ternary/VireoTail.lean)控制的是出现远距盒对的窗口，不是这些盒对的总数。## 同一切片上所有方向子集的必要条件（[附录 FN](paper/upland.tex)）

若 $m<2^d$，则能找到至少五个方向组成的集合 $A$，以及同一外部取值下由奇线连通的窗口集合 $P$。令 $\Delta(P)=|P|-\sum_{v\in P}N(v)>0$。新条件不限制强连通分量大小：

- 对每个真子集 $B\subsetneq A$，只保留 $B$ 中各方向的投影奇偶位全部为零的窗口，所得集合的[亏损仍至少为 $\Delta(P)$](Ternary/UplandReturn.lean)。
- 对每个 $i\in A$，在同一个 $P$ 内都至少有 $\Delta(P)$ 个洞，满足 $i$ 是 $A$ 中唯一奇方向，而沿 $i$ 走向另外三个位置时，每处都有 $A$ 内的其他方向变奇。

因此若每个候选 $A$ 的每个切片都能找到一个没有这种洞的方向，[原下界就成立](Ternary/UplandEscape.lean)。这仍是充分条件，尚未证明它必然满足。## 先选一批盒子，再任意选择检验（[附录 FM](paper/teal.tex)）

若 $d|L|\le C2^d$，固定 $p/q<3186/131$，则在充分高维时有**同一份**子列表 $X$，满足 $qd|X|\ge p2^d$。对它的任意子列表 $E$，令 $U(E)$ 是标记窗口的并集，$U(E)^+$ 再加上一步变为星号的窗口。存在只依赖目标比值的 $H$，令 $K=HC$，则

$$
d2^d|E|\le K|U(E)^+|,\qquad 2^d|E|\le6K|U(E)|.
$$

这条[对所有子列表的估计](Ternary/TealExpand.lean)允许在看到 $X$ 之后再选检验。对 $1\le k\le d$ 和任意 $s$ 个附录 FL 的检验，若 $12Ks\le2^k$，则在 $X$ 中至少有一项均值偏差超过 $18\sqrt{dk}$ 的盒子数[不超过 $2Ks2^d/(2^k d)$](Ternary/TealTails.lean)。每次检验允许不同的例外盒子。## 同一批盒子通过整组检验（[附录 FL](paper/sanderling.tex)）

给窗口指定任意一组非负整数值函数，每个函数在任意一位改变时变化至多 1。对函数 $f$，分别计算全部窗口上的均值 $\bar f$，以及盒子 $B$ 标记的 $2^d$ 个窗口上的均值 $\bar f_B$。允许先看覆盖再选函数，也不要求函数按坐标相加。

对 $m\le c2^d$、任意固定的 $p/q<3186/131$，即使同时检验多项式多个函数，也能在充分高维时找到[至少 $(p/q)2^d/d$ 个盒子](Ternary/SanderlingRadius.lean)，使每个盒子对每个函数都满足

$$
|\bar f_B-\bar f|\le O(\sqrt{d\log d}).
$$

若 $dm/2^d$ 有界且检验数固定，宽度可缩小为 $O(\sqrt d)$。取 $f$ 为星号数就把附录 FG 的 $O(d^{3/4})$ 缩小到 $O(\sqrt{d\log d})$，不必增添附录 FK 的盒数假设。[有界差分估计](Ternary/SanderlingConcentration.lean)和[一步上影的联合计费](Ternary/SanderlingRadius.lean)均用自然数在 Lean 中证明。## 平方根尺度的联合限制（[附录 FK](paper/redpoll.tex)）

假设 $dm\le c2^d$，固定 $p/q<3186/131$。现在可以把附录 FG 的 $O(d^{3/4})$ 缩小到 $O(\sqrt d)$。存在仅取决于固定参数的 $C,T$，使充分大的维数下：

1. [只数双元素侧数满足 $|2k(B)-d|\le C\sqrt d$ 的盒子](Ternary/RedpollWidth.lean)，仍至少有 $(p/q)2^d/d$ 个。
2. [同时要求](Ternary/RedpollRoot.lean)窗口的标记数 $N(v)\le T$、星号数满足 $|4s(v)-d|\le C\sqrt d$，而且**每个**标记盒子都满足第一条的限制，仅这些窗口的标记总数仍至少为 $(p/q)4^d/d$。

关键是把星号数偏离与单盒的异常标记分开。[前者的一步上影](Ternary/RedpollLayers.lean)只多跨一层，不需要按维数放大。这里的假设比 $m\le 2^d$ 强，不能把平方根结论直接用于任意假想反例。
## 删除费用改为一步上影（[附录 FJ](paper/parula.tex)）

对窗口集合 $U$，把原集合以及从其中某个窗口任选一位改为星号所得的窗口合在一起，记作 $U^+$。只改一次，重复只算一次。

若删除一批盒子仅影响 $U$ 内的标记，且 $|U^+|=o(4^d)$，剩余盒子 $R$ 仍有

$$
\liminf_{d\to\infty}\frac{d|R|}{2^d}\ge \frac{3186}{131}.
$$

[新定理](Ternary/ParulaDeletion.lean)不再一律按 $d|U|$ 收费。对于改一位为星号仍在集合内的 $U$，现在只需要 $|U|=o(4^d)$。关键在于：请求来自一个确实带星号的父窗口，因而[去掉请求方向后仍能看到上影](Ternary/ParulaVertical.lean)。
## 同时删除一族签名和两端盒子（[附录 FI](paper/oystercatcher.tex)）

任选 $s$ 个坐标，在每个坐标任选一个字母或星号。某个侧是否和该符号恰交于一点，给出一个二进制位。全部选星号时，签名就记录所选坐标中哪些是单元素侧。

若任意盒子列表 $E$ 只用了 $r$ 种签名，$U(E)$ 是被它们标记的窗口并集，则有[无覆盖假设的估计](Ternary/OystercatcherTables.lean)：

$$
(1.2401)^s\left(\frac{|U(E)|}{4^d}\right)^{514}
\le r\left(\frac{|E|}{2^d}\right)^{256}.
$$

固定 $c$ 和 $p/q<3186/131$。对 $m\le c2^d$ 的精确双覆盖，当 $d$ 充分大且 $r d^{514}=o(1.2401^s)$ 时，任意删除这 $r$ 种签名的全部出现项，再去掉 $|2k(B)-d|>C d^{3/4}$ 的盒子，仍至少剩下 $(p/q)2^d/d$ 个。这里 $C$ 只依赖于固定参数。[Lean 定理](Ternary/OystercatcherResidual.lean)给出有限阈值。
## 只计有限重数的窗口（[附录 FH](paper/nightingale.tex)）

令 $N(v)$ 为和窗口 $v$ 恰交于一点的盒子数。固定 $c$ 及 $p/q<3186/131$，则有与维数无关的常数 $K,T$。在充分大的维数：

- 若 $m\le c2^d$，则[逐窗截断](Ternary/NightingaleSharp.lean)后仍有 $qd\sum_v\min(K,N(v))\ge p4^d$；
- 若 $dm\le c2^d$，则可以[完全不计超过门槛的窗口](Ternary/NightingaleLow.lean)，仍有 $qd\sum_{N(v)\le T}N(v)\ge p4^d$。

两种估计都能同时排除星号数异常、或有任何一个标记盒子双元素侧数异常的窗口。证明中让[超过上限的窗口自己支付删除费用](Ternary/NightingaleCharge.lean)。这和附录 EX 强制出现高重数窗口并不矛盾：这里的门槛可以依赖目标比值。
## 只数中间一段的盒子（[附录 FG](paper/merganser.tex)）

固定 $c$ 和目标比值 $p/q<3186/131$。存在只依赖于这些参数的 $D,K$，使 $d\ge D$、$h^4\ge Kd^3$ 时，每个大小不超过 $c2^d$ 的精确双覆盖 $L$ 都满足

$$
qd \cdot |\{B\in L: |2k(B)-d|\le h\}|\ge p2^d.
$$

这里 $k(B)$ 是盒子 $B$ 的双元素侧数，按出现次数计数。[这条下界](Ternary/MerganserStrip.lean)不需要计算区间外的盒子。证明分别在全部窗口与单个盒子的标记窗口上计算[四阶矩](Ternary/MerganserMoments.lean)，再[同时删除异常窗口](Ternary/MerganserBand.lean)。结论是中间一段内的数量下界，不是所有盒子都集中在这里。
## 删除盒子后仍有效的下界（[附录 FF](paper/loon.tex)）

把精确双覆盖的出现项任意分成保留部分 $R$ 和删除部分 $E$。令 $U$ 为至少与一个被删盒子恰交于一点的窗口集合，重叠只算一次。[删除定理](Ternary/LoonDeletion.lean)给出

$$
|U|=o(4^d/d) \quad\Longrightarrow\quad
\liminf_{d\to\infty}\frac{d|R|}{2^d}\ge\frac{3186}{131}.
$$

不限制被删盒子的数量，也不要求剩下的盒子仍覆盖所有点或保持偶重。关键是把[遇到被删窗口的切片](Ternary/LoonSampling.lean)与不满足清洁条件的请求分开计费。论文还给出了[任意窗口删除的有限不等式](Ternary/LoonExposure.lean)。这不是任意子列表都能保留下界的结论。

## 联合补偿后的无条件下界（[附录 FE](paper/kiskadee.tex)）

所有维数的精确双覆盖都满足[一族显式有限不等式](Ternary/KiskadeeBound.lean)，从而

$$
\liminf_{d\to\infty}\frac{d f(d)}{2^d}\ge \frac{3186}{131}=24+\frac{42}{131}.
$$

[新的局部估计](Ternary/KiskadeeField.lean)是 $531S\le(262u+366)M+876X$。关键在于消去重窗口的二阶矩后，左侧还保留了正的重窗口项，无须先用总亏损估计重窗口的数量。[局部到全局的转换](Ternary/KiskadeeBridge.lean)对任意一组满足条件的系数都适用。

Lean 验证的是有理数量词形式：若 $131p<3186q$，则存在显式门槛 $D$，使任意 $d\ge D$ 的覆盖都满足 $p2^d\le qd\,m$。取参数 $65536$ 可得系数 $24.32$。维数门槛很大，结论仍是 $2^d/d$ 量级，原猜想未解决。

## 同一预算支付双向开启和两类交叉（[附录 FD](paper/jacana.tex)）

空线能沿两个横向开启时，三张平面中必有一张所有行和为偶数，也必有一张所有列和为偶数。即使两张重合，两个方向的计数仍可相加。[这个奇偶性约束](Ternary/JacanaFork.lean)与[满线交叉的平面估计](Ternary/JacanaCross.lean)可共用同一批重窗口。

[Lean 中的联合不等式](Ternary/JacanaSum.lean)为

$$
4U+3u\sum(G+G^+)\le 6u^2J_1+6uJ_2+4\sum O.
$$

$J_1,J_2$ 是重窗口非活跃方向数的一阶、二阶矩，最后一项处理两个开启方向相同的情况。仍不限制标记重数。

## 匹配线的奇偶性与重复计费（[附录 FC](paper/hornbill.tex)）

[共同遗漏数的奇偶性](Ternary/HornbillPages.lean)排除了两张满线平面面积分别为 $8,10$ 的匹配；$8,12$ 则确实可行，文中给出七个词的例子。[第二次沿线计数](Ternary/HornbillSecond.lean)还排除了能沿回程方向开启的目标。

设 $G^+$ 只数面积至少为 $12$ 的异常交叉，$U$ 是每条空线在同一点的开启方向数的平方和（按点、按线方向累加）。新的[三次矩估计](Ternary/HornbillBill.lean)为

$$
\sum D^3+8U\le 8\sum RO+4\sum DG+2\sum DG^++4\sum D^2 .
$$

比附录 EZ 少付 $8U+2\sum D(G-G^+)$，不需要标记重数上限。这是局部改进，不是任意维原猜想的证明。

## 不限维数与重窗口数的下界（[附录 FB](paper/hoatzin.tex)）

三元立方体精确双覆盖的最少盒数满足

$$
\liminf_{d\to\infty}\frac{d f(d)}{2^d}
\ \ge\ \frac{25008}{1037}=24+\frac{120}{1037}.
$$

[Lean 的量词形式](Ternary/HoatzinBound.lean)：给定 $1037p<25008q$，存在显式门槛 $D$，使任意 $d\ge D$ 以及任意这样的盒子列表都满足 $p2^d\le qd\,m$。例如系数 $24.11$ 取参数 $4096$ 即可。门槛非常大，不能用它代替低维的有限判定。

改进来自[同时保留重窗口活跃度的一阶、二阶矩](Ternary/HoatzinFunds.lean)。设 $M$ 为网格上的标记总数，$S$ 为活跃方向总数的两倍，$X$ 为轻窗口超过半数活跃的总正偏差（以两倍计），$u$ 为干净轴数。[不限制标记重数的局部不等式](Ternary/HoatzinField.lean)是

$$
2084 S\le(1037u+794)M+2426X.
$$

再用[距离估计控制正偏差](Ternary/HoatzinOver.lean)。这是无条件渐近系数的改进，仍未证明 $f(d)\ge2^d$。

## 同一平面内的联合补偿（[附录 FA](paper/gallinule.tex)）

沿用附录 EZ 的 $D,R,G,O$，记 $a$ 为活跃方向数，$u$ 为干净轴数，$T$ 为重点数，$J_s=\sum_{P\ge2}(u-a)^s$，$X=\sum_{P=1}(2a-u)_+$，$D_s=\sum D^s,\ R_s=\sum R^s$。

在同一个平面上，若空角点与重点共存，而每个重点所在的行列均为奇数和，那么[重点必然填满对面的四个位置](Ternary/GallinulePlane.lean)。与全一行列相交的费用一起计数，得到[对任意整数 $r\ge2$ 成立的联合界](Ternary/GallinuleJoint.lean)：

$$
4R_2+(r+1)\sum G\le D_2+4ruJ_1+u^2T+4R_1.
$$

取 $r=23$，结合[同一方向的开线二阶矩](Ternary/GallinuleMoment.lean)，即可[同时消去附录 EZ 的两种混合费用](Ternary/GallinulePrice.lean)：

$$
16D_3\le(2u+64)D_2+(u^2+264u)R_1+184u^2J_1+66u^3T+192uJ_2+48u^2X.
$$

无须假设单点标记数有上限。结果约束的是同一组干净轴上的网格，尚不是原猜想。

## 任意标记重数下的三次计数（[附录 EZ](paper/flamingo.tex)）

固定同一组干净轴和全部外部符号。令 $P=N/2$。在网格的每个点，$D$ 数整条线上 $P$ 都为一的方向；$R$ 数从当前空点出发、另外两处 $P$ 都为一的方向。$G$ 数两个这样的全一方向相交、但所在平面的 $P$ 之和超过八的有序轴对。$O$ 数空线能被另一个方向的两种改动都打开为全一线的有序轴对。

[任意维网格上的定理](Ternary/FlamingoCubic.lean)为

$$
\sum D^3\le 8\sum RO+6\sum DG+4\sum D^2.
$$

关键是[沿两个不同的方向依次计数](Ternary/FlamingoTransfer.lean)：两个截面上的共同遗漏数同时为零，就能排除第三个截面的隐藏补全。随后每条线上至多一个中间点能使用同一目标。这样不必因为三轴区域内某处有重窗口就把整个区域都计为例外。这一步尚未消除右端的两种费用。

## 三个方向共用的精确开线费用（[附录 EY](paper/eider.tex)）

在任意三个干净轴上固定外部符号。若一条空线在两个横向坐标中，分别把该坐标改成任一其他字母都得到整条恰有两个标记的平行线，就把这条空线计入 $R$，三个方向合计。对标记数 $N(x)\ge4$ 的重窗口，令 $s(x)$ 为这三个方向中非活跃方向数。

[联合计数定理](Ternary/EiderActual.lean)不限制标记数的上界：

$$
4R\le\sum_{N(x)\ge4}\left(1+\binom{s(x)}2\right).
$$

出现一次这种双向开线就排除了另两个方向的所有空线。若同方向有两条，则三个平行截面在同一横向位置各有一个重窗口。[六个遗漏字组成的例子](Ternary/EiderEquality.lean)在偶重数网格模型中恰好取等。这个局部结论尚未给出一般猜想。

## 任意固定标记上限下的多项式改进（[附录 EX](paper/dotterel.tex)）

设 $M=2^d m$，$H_r$ 为至少有 $2^r$ 个标记的窗口数。对每个固定 $r\ge1$，取附录 EW 中的任意充分行宽 $q\ge b_r$，令 $t=qr$、$p=2r q^r$、$B_t=t^2+3t8^t+1$。[无条件权衡式](Ternary/DotterelSupply.lean)为

$$
dM(4^d)^p\le(2dM)^p(B_t M+4^t dH_r).
$$

- **不论固定上限多大。** 若 $H_r=O(M/d)$，则 $m=\Omega(2^d/d^{1-1/p})$。这包含每个窗口的标记数不超过任意固定常数的情形。指数增益可能极小；门槛为四时仍用附录 EV 的更强估计。
- **反向限制。** 若 $dm/2^d$ 有界，则对每个固定的 $r$，充分大维数下都有 $H_r=\Omega_r(M)$，隐含常数还依赖于该界。也就是说，每个固定门槛以上都要有足够多的不同窗口，不是仅仅出现一次大重数。[两种推论](Ternary/DotterelTail.lean)都有显式常数。

证明在同一窗口寻找遗漏字母分歧最多的一对盒子，将[成组的请求](Ternary/DotterelTransfer.lean)转移到另一个仍有标记的窗口。[完整数组计数](Ternary/DotterelGrid.lean)不要求横截选择互相独立。重数没有固定上界时尚不能据此排除反例。

## 任意阶的共同支撑（[附录 EW](paper/cormorant.tex)）

把互不相交的坐标分为 $r$ 行，每行至少有显式门槛 $b_r$ 个坐标。若每行任选一轴，都能找到同一个盒子恰在这些轴漏掉基准字母、在其余位置作标记，且整个面板的这些轴上都没有带星的标记，则[某个窗口至少同时被 $2^r$ 个不同盒子标记](Ternary/CormorantForce.lean)。各组选择可以使用不同的盒子。结论不要求覆盖重数为二。

[证明](Ternary/CormorantCommon.lean)先在第一行找两项，使两张尾部标签表完全相同，再让两个交叉标签分别恒定。每递归一次，可以放在同一窗口的盒子数就翻一倍。[有序构造](Ternary/CormorantSharp.lean)说明 $2^r$ 在抽象标签问题中恰好最优。这里要求所有横截选择都出现，还不是对一般覆盖的全局估计。

## 重窗口稀疏时的多项式改进（[附录 EV](paper/brant.tex)）

对任意 $d\ge1$ 的精确双覆盖，记 $m$ 为盒数，$M=2^dm$ 为总标记数，$H$ 为至少四个标记的窗口数。每个重窗口在 $H$ 中只计一次。[无条件权衡式](Ternary/BrantBound.lean)为

$$
(4^d)^6\le64d^5M^6+32d^6M^5H.
$$

- 若 $dH\le aM$，则 $m\ge 2^d/\big((64+32a)^{1/6}d^{5/6}\big)$。特别是 $H=0$ 时，分母为 $2d^{5/6}$。在这一范围内，原先对 $2^d/d$ 的对数改进变为多项式改进。
- 反过来，若 $dm\le a2^d$ 且 $d\ge128a^6$，则 $M\le64a^6 H$。因此若盒数长期只有 $2^d/d$ 的常数倍，重窗口数就不能是 $o(M)$。

证明在全体窗口上数三条同点活跃轴，既给[同色三元组](Ternary/BrantCover.lean)定价，又单独给[两个开启方向重用同一空线](Ternary/BrantCollision.lean)定价。两次均追溯到同一个空父窗原先选择的方向，无须假设不同切片独立。重窗口有正密度时仍未证明原猜想。

## 三轴切片的刚性与唯一开启方向（[附录 EU](paper/auk.tex)）

对同一面板，若每个变动轴取星号时都没有标记，且每窗至多两个标记，则一条空线**至多被一个横向坐标的改变变为满线**。否则按两个方向分别计数，同一三维网格至少有 24 个、至多有 22 个正位置。

反过来，若同一点有四条活跃轴，则每一条都必须在面板内开启某条空线。[二色构造](Ternary/AukForce.lean)只使用两轴平面上的唯一空位；两轴同色时，[平行层的实际共同遗漏计数](Ternary/AukRigid.lean)强迫三个层的大小是 4、8、8，两个八点层完全相同，且恰有一个候选方向开启。[面板定理](Ternary/AukQuartet.lean)适用于任意维。证明不靠枚举；另用 334 个有标号的轻网格交叉检查。

## 重窗口与同向切片联合计费（[附录 ET](paper/zosterops.tex)）

不限制投影图、重窗口数量或盒子形状。对 $a\ge1$，令 $A=37070a+18444$、$B=18525a+18444$，[有限维不等式与任意有理逼近](Ternary/ZosteropsBound.lean)给出

$$
12A\,2^d\le ((B+1)d+K_a)f(d),\qquad
\liminf_{d\to\infty}\frac{df(d)}{2^d}\ge24+\frac{16}{1235}.
$$

改进来自同一网格中的两项计数。设 $T$ 是重窗口数，$U$ 是重窗口上活跃方向总数的四倍，$Q_0$ 是所有方向中不含重窗口的平行切片数。在 $u$ 个干净方向上，[第二个重窗口](Ternary/ZosteropsTwin.lean)既占去一个切片，又给出不同的邻点，因此 $4TQ_0+U\le8uT$ 且 $U\le4T(T-1)$。利用这两条约束，[递归估计](Ternary/ZosteropsCovered.lean)可以同时支付部分活跃方向的费用。新结果把超过 24 的部分提高到附录 EA 的三倍以上；维数门槛仍然很大，尚未达到 $2^d$。

## 单行估计的平方根误差不能消去（[附录 ES](paper/yellowleg.tex)）

给定任意方向权重 $w_i$，可以[构造一个真正的精确双覆盖](Ternary/YellowlegFluctuation.lean)，使一行的实际短缺量等于所有符号和的绝对值之和：

$$
2^k\sum_iw_i-2\sum_iw_i X_i = \sum_{\varepsilon\in\{-1,1\}^k} \left|\sum_iw_i\varepsilon_i\right|.
$$

构造在每个二元角点选出总权重较大的字母，只沿这种字母所在的坐标延伸到根色。任何非空的擦除集合只能用同一个字母补回，因此最多有两种补法；余下空缺可用点盒补齐。[不论怎样补齐，第一层收款都不会变](Ternary/YellowlegPinned.lean)。

所有权重取 1 时，[短缺量在 $2^k\sqrt{k/2}$ 与 $2^k\sqrt{7k/5}$ 之间](Ternary/YellowlegSharp.lean)。因此附录 ER 的主项和误差阶都是最优的。例子并不要求总盒数少，故不能据此排除利用多行相容性或总预算继续改进。
## 所有根层给出的平方和界（[附录 ER](paper/warbler.tex)）

在任意混合覆盖、任意根，取一个 $s_B=0$ 的普通盒，令它的 $k$ 个漏根双元素侧确定一个大小为 $m=2^k$ 的二元角。沿第 $i$ 个方向改成根色后，令 $X_i$ 为 $s_C=1$ 的盒子在该面上的覆盖次数之和（掩码计两次）。令 $Z=\sum_i \max(0,m-2X_i)^2$。现在有[全整数指数界](Ternary/WarblerScale.lean)和[与方向数无关的平方和界](Ternary/WarblerSquares.lean)：

$$
(s+1)^{sZ} \le 4^{m^2}s^{sZ}\quad(s=1,2,\ldots),\qquad 5Z<7m^2 .
$$

所以任意 $\ell$ 个方向合计至少收到 $m(\ell-\sqrt{7\ell/5})/2$，主项是附录 EQ 两两估计的两倍。若普通双覆盖的盒数不超过 $2^d$，则每个根都必须有同一行，除满足 EQ 的所有限制外，还对所有 $0\le z\le k,\ 5(k-z)^2\ge7k$ 的整数 $z$ 满足[更强的费用下界](Ternary/WarblerNecessary.lean)

$$
2(m-2)\sum_i H_i> z^2m .
$$

这是关于实际覆盖的无条件局部估计；要证明原猜想，还需排除每个根都有这种行的情况。
## 分方向估算第一层补偿（[附录 EQ](paper/veery.tex)）

在附录 EP 的根点上，对每个 $s_B=0$ 的普通盒，分别看它漏掉根色的 $k$ 个双元素侧。沿第 $i$ 个方向把根外二元角中的一个字母改为根色，只统计与这些点相交、且 $s_C=1$ 的盒子 $C$。令 $H_i$ 为这些盒子中最大的 $2^{k_C}$，无接触时取 1。

若存在一个根，使每个这样的普通盒都满足

$$
\sum_{i=1}^k \frac1{H_i}\ge 4\left(1-\frac2{2^k}\right),
$$

则该精确双覆盖的[盒数严格大于 $2^d$](Ternary/VeeryMarket.lean)。特别地，存在四个 $H_i=1$ 的方向就足够，不论其余方向的费用有多高。

反过来，若盒数不超过 $2^d$，则**每个根**都有同一个盒子同时满足[全部限制](Ternary/VeeryObstruction.lean)：$k\ge2$，上式严格反向；任意正整数 $n$ 下，至多 $4n-1$ 个方向满足 $H_i\le n$，且 $4(2^k-2)\sum_iH_i>2^k k^2$。尚未证明这种集中在所有根上同时出现会产生矛盾。

## 只看第一层边界的全局下界（[附录 EP](paper/tropicbird.tex)）

回到原始二重覆盖。任取根点 $r$，令 $s_B$ 为盒子 $B$ 与根同色的单元素侧数，$k_B$ 为恰好漏掉根色的双元素侧数。用第一、第二层的[实际交叠数](Ternary/TropicbirdRow.lean)可以证明

$$
2^d\le \#\{B:s_B=0\}+\sum_{B:s_B=1}2^{k_B}.
$$

特别地，只要存在一个根，使所有 $s_B=1$ 的盒子都满足 $k_B=0$，就能证明该覆盖的盒子数**严格大于** $2^d$。对 $s_B\ge 2$ 的盒子无任何附加限制。

更一般地，对每个 $s_B=0,\ k_B\ge 2$ 的盒子，只检查与它的第一层边界实际相交、且 $s_C=1$ 的盒子 $C$。若每次都有 $k_C=0$ 或 $4\cdot 2^{k_C}\le k_B$，则[严格下界同样成立](Ternary/TropicbirdStrict.lean)。论文还给出混合覆盖的版本。未证明任意覆盖总有满足判据的根。

## 哪些锦标赛能实现？（[附录 EO](paper/spoonbill.tex)）

对任意非空有限轴集，给定两个对跖遗漏词和全部单轴行：

- 若只要求半径四内命中数至多为 2，则[每个锦标赛都能实现](Ternary/SpoonbillRadius.lean)。
- 若要求整个偶网格都不超过 2，则充要条件是**没有两个有向三角形恰好共用一个顶点**。
- 更强地，附录 EN 的同一构造[同时实现所有可行的局部上限](Ternary/SpoonbillCharacter.lean)。固定轴集外的点坐标为基准字母后，所得面上没有重窗，当且仅当这个轴集内没有上述障碍。若另一个实现也在该非空面上无重窗，则限制后的遗漏词列表只差排列。

证明对同一点的所有命中盒[染两种颜色](Ternary/SpoonbillCap.lean)，证明每种颜色至多有一次命中。这解决了带对跖盒的全双元素侧局部分类，不假设所有实际覆盖都由这种面组成。

## 从任意布尔表构造偶网格（[附录 EN](paper/razorbill.tex)）

给定任意有限的 0–1 表 $T$（不必来自锦标赛），可以反向构造一个含两个对跖盒和全部指定行的全双元素侧偶网格。对每个轴集 $J$，候选遗漏词只在 $J$ 上取基准字母，其他位置取 $J$ 内各行的异或。取舍判据是一个只涉及 $J$ 内部的[奇偶方程组](Ternary/RazorbillAccept.lean)仅有空解。固定这个候选规则和正对跖盒后，选法[唯一](Ternary/RazorbillUniqueness.lean)。

若 $T$ 是锦标赛，每个选中的非空 $J$ 都有奇数个轴，不允许从一部分到另一部分全部同向，也[不允许两个轴对其余各轴的方向完全相同](Ternary/RazorbillTwins.lean)。构造保证命中数为偶数，不保证至多为 2，不能把它直接当作原问题的二重覆盖。

## 五轴正则锦标赛恰需十个重窗（[附录 EM](paper/quetzal.tex)）

在含两个对跖盒的全双元素侧偶网格中，允许出现重窗，只要求改变至多四轴时的命中数不超过 2。若两个有向三角形仅在一个轴相交，就必有两个相邻的重窗，恰好改变这五轴。即使支撑集相同，只要共同轴不同，这些重窗也不会重复。[解码证明](Ternary/QuetzalDecode.lean)

在五轴正则锦标赛上，五个共同轴同时给出**至少十个不同的重窗**。[13 盒示例](Ternary/QuetzalExample.lean)在 243 个点上恰好达到十个，已由 Lean 内核检查。这里的结论是局部偶网格上的精确界，并非所有实际覆盖都满足四轴邻域内无重窗的前提。

## 从两个对跖盒恢复整个带标号盒族（[附录 EL](paper/peafowl.tex)）

考虑所有侧都是双元素的盒族，每个点恰被命中零次或两次。若有两个盒在**每个方向**上都不同，就能从它们及每个单轴方向给出的一个盒，恢复完整的遗漏字列表，而不只得到盒数和满线数。

把这两个遗漏字逐轴改名成全 1 和全 2。其余遗漏字只有两类：每轴一个只在该轴为 0 的字；锦标赛的每个有向三角形一个恰在三角形上为 0 的字。后一类的其他字母由[三行异或](Ternary/PeafowlVote.lean)唯一决定。[五轴排除](Ternary/PeafowlFork.lean)证明，两个有向三角形不可能恰好只共用一个顶点。[完整列表定理](Ternary/PeafowlLabel.lean)还排除了重复和其他所有遗漏字。

这是任意维的局部结构定理。有重窗、含单元素侧或没有对跖盒的情形不自动符合假设。

## 单点掩码的尖锐费用界（[附录 EK](paper/owlet.tex)）

设混合覆盖有一个点掩码 $r$，其余盒子的单元素侧都不匹配 $r$。对 $d\ge 2$，记总费用为 $n$、普通盒数为 $s$，则

$$
n\ge 2^d+1,\qquad s\le 2d+d(n-2^d-1).
$$

当 $n=2^d+1$ 且 $s>0$ 时，**必有 $s=2d$**。每个普通盒的所有侧都是双元素侧，且只在一个方向上不含根字对应的字母。每个方向恰有两个这样的普通盒。这里没有预设普通盒全是双元素侧。[Lean 定理](Ternary/OwletMixed.lean)

证明同时使用每个坐标的两种非根字母。在布尔正方形的两个奇顶点上，两坐标颜色的相关量必须相反。由此得到带有共享边界的星形结构；用[邻域计数引理](Ternary/OwletCollar.lean)控制同一边界被不同中心使用的总量。定理给出扭转循环构造的数目刚性，尚未排除不同异常面相互干扰的一般情形。

## 每个根字上的指数级额外正项（[附录 EJ](paper/nightjar.tex)）

令 $c_r(B)$ 为盒子 $B$ 的单元素侧恰好取根字 $r$ 对应字母的次数，$P_r=\sum_B 2^{\max(0,c_r(B)-1)}$。对任意精确双覆盖、任意根字，都有

$$
P_r-2^d \ge \frac{2^d}{\min(d+7,2d+3)} .
$$

此前的通用结论只有 $P_r-2^d\ge1$。若某根字使每个盒子至多匹配一次，则 $P_r$ 就是盒数；若完全没有匹配，还可把盒数的额外下界提升至 $2\cdot2^d/(d+4)$。[Lean 定理](Ternary/NightjarRoot.lean)

证明把唯一正项的测试分为两类。有负项时考察模 4；没有负项时，用同一方向上的两个真实字母，迫使相邻较低层多付一个正项。按汉明重量加权后，同一项不会被任意多次复用。

另有[混合覆盖定量界](Ternary/NightjarMixed.lean)。只要普通盒非空，附录 EB 的受保护根判据也[必然给出严格不等式](Ternary/NightjarStrict.lean)。多重匹配时 $P_r$ 可以大于实际盒数，所以一般猜想仍未解决。

## 精确双覆盖的全星外部投影定理（[附录 EI](paper/murre.tex)）

给定任意 $d$ 维盒子列表 $A$，取 $k\ge1$ 且 $3^k\ge|A|$。考虑 $d+k$ 维的精确双覆盖，保留前 $k$ 轴全部为单元素侧的盒子，再删除这 $k$ 轴。所得列表可以恰好是 $A$（包括顺序和重复），**当且仅当 $A$ 每点的覆盖次数均为偶数**。这里对 $A$ 不要求全双元素侧，也不要求逐点重数上限。[Lean 充要条件](Ternary/MurreTrace.lean)

[构造](Ternary/MurreEmbed.lean)把各个出现项放在不同外部位置，再逐点用边补足。用到的[边补全定理](Ternary/MurreSolve.lean)是：正维三元立方体上，每个顶点的需求为 1 或 2，只要总和为偶数，就能用边的多重集逐点实现；若总和为奇数，可以任选一个顶点少补 1。

于是附录 EH 的线性费用[确实出现在完整双覆盖的干净面板上](Ternary/MurreBound.lean)。内部宽度 $u$ 只需 $1+\lceil 3(u-1)/8\rceil$ 条额外轴。这个结论排除了仅用单面板可实现性修补该定价的思路，并不说明实现这些面板的覆盖很小。

## 偶数重全双侧网格的线性障碍（[附录 EH](paper/lapwing.tex)）

允许每点覆盖次数为任意非负偶数。设 $M$ 是网格总标记数，$F$ 是三个位置都恰有两次覆盖的坐标线数。对每个正宽度 $u$ 都存在同一份实际双元素侧盒族，使

$$
0<M\le 2\cdot3^u,\qquad
6F\ge uM\prod_{j=1}^{u-1}(1-2^{-j})\ge \frac{4725}{16384}uM.
$$

[构造与同时选择](Ternary/LapwingScore.lean)先选一张对所有方向共同有效的二元标签表，再选其中一个较小的标签类。每条计入的线都由三种遗漏色各一个实际盒子支撑，见[投影公式](Ternary/LapwingProject.lean)和[三点等价](Ternary/LapwingLight.lean)。

[直接推论](Ternary/LapwingBound.lean)：从 $u=14$ 起，放开重数上限后，附录 DZ 中无重窗网格的常数定价就有反例。这不否定原猜想；这里的网格本身允许空点和重合四次以上的点。

## 同一组坐标上的双矩形障碍（[附录 EG](paper/kittiwake.tex)）

称一个没有普通标记也没有掩码标记的星号窗口为方向 $i$ 的源，如果它在 $i$ 上是星号，且沿 $i$ 的四个普通标记数之和模 4 等于 2。每轴允许的符号为三个字母和星号。

在富轴的每个非空子集 $S$ 中，若能选到一个方向 $i\in S$，使该方向所有源在 $S$ 上的投影落在两个矩形的并中（每个矩形在每轴至多用两个符号），就得到[严格下界](Ternary/KittiwakeBound.lean)。不要求联合见证图可分成小块。两个矩形可以在每条横轴上合起来覆盖四种符号，但同一个源必须整体落在其中一个矩形内。

[反向结论](Ternary/KittiwakeModes.lean)：若普通双覆盖的盒数不超过 $2^d$，必有同一非空富轴集 $S$，其中每个方向至少需要五种不同源投影，并在至少两条横轴上各出现至少三种符号。附录还给出了[可逐支改变矩形的归纳规则](Ternary/KittiwakeRule.lean)和另一项三符号判据。仍未排除上述障碍。

## 完全双向三轴块的联合切分（[附录 EF](paper/jackdaw.tex)）

仍用附录 EE 的富轴和共同见证箭头。如果能把富轴分成有序块，每块至多三个坐标，箭头只在块内或指向更低的块，那么有非空普通盒的混合覆盖就满足[严格下界 $n\ge 2^d+1$](Ternary/JackdawMain.lean)。不限制块数、跨块箭头数和单个坐标的出度。特别地，至多三个富轴时，块内六条箭头可以全部出现。

关键是[同时切分两个方向](Ternary/JackdawPair.lean)。在最低块的完全双向三角形中，切掉一个方向后，其余两条轴各有三种双元素侧留下。利用同一个普通盒在多个固定切片中强制产生的变化，可以在只检查含块外星号的窗口时，把子问题的亏损控制在 1 以内。

此处的箭头以实际盒子为见证，并非投影奇偶图中的箭头。一般情形仍没有证明所有富轴都能这样分块。

## 三种颜色的共同见证（[附录 EE](paper/hoopoe.tex)）

只看普通盒。把既有单元素侧、又有三种双元素侧且**每种都至少出现 4 次**的坐标叫作富轴。在富轴之间，从 $i$ 向 $j$ 画箭头，当且仅当 $i$ 上的每一种双元素侧，都能在某个 $j$ 上取单元素侧的盒中找到。三种侧可以用不同的盒作见证。

如果每个富轴至多指向另一个富轴，非空普通盒族的混合覆盖就满足 [**$n\ge 2^d+1$**](Ternary/HoopoeBound.lean)。富轴个数不限，允许有向环。特别地：

- 至多两个富轴就足够。也允许任意多个坐标在出现单元素侧的同时，三种双元素侧都出现，但其中一种至多出现 3 次。
- 附录 BJ 的“双元素侧类型稀疏”不再需要盒数或拥挤坐标限制。实际上，对任意偶普通列表和满足覆盖测试的掩码列表都成立，不要求掩码不相交。

这里的箭头以实际盒子为见证，与投影奇偶图的箭头定义不同。[证明](Ternary/HoopoeNarrow.lean)在消去轻轴之后，把删去所有点测试的费用控制在 1，再删去某一方向上的全部单星窗口，总费用至多为 2。一般盒族未必满足这个图条件。

## 任意宽度的前缀与嵌套支撑（[附录 ED](paper/greylag.tex)）

[四分支归纳](Ternary/GreylagInduction.lean)去掉了附录 EC 的 13 轴限制，给出两个结论。记 $n$ 为普通盒与掩码盒的总数，掩码盒的形状不受限制。

- 前缀与尾部分别有 $j,d$ 轴。若普通盒分成 $b$ 个非空块，每块是前缀上的全双元素侧部分双覆盖与一个尾盒的乘积，则对**任意** $j,d$ 有 [**$n\ge 2^{d+j}+b$**](Ternary/GreylagBlocks.lean)。不同块可以用不同的尾盒。投影后，无需假设各块与掩码互不相交。
- 若普通盒非空，且能把全部 $r$ 个坐标排成一个顺序，使每个普通盒先取单元素侧、再取双元素侧，切换位置和颜色可以各不相同，则 [**$n\ge 2^r+1$**](Ternary/GreylagStrict.lean)。更一般的条件只要求在每一步切分后，[进位在还有星号的剩余窗口上消失](Ternary/GreylagCarry.lean)。

证明同时处理完整窗口测试和删去所有点测试的情形，后者至多损失一个单位。这个办法仍要求进位满足条件，并不覆盖任意普通盒族。

## 十三轴前缀与任意维尾部（[附录 EC](paper/fulmar.tex)）

把坐标分成 $j$ 轴前缀和 $d$ 轴尾部。每个普通块由一组全双元素侧的前缀盒与同一个尾盒做乘积得到，前缀组在每个点的覆盖次数为 0 或 2。不同块的尾盒可以不同，掩码盒没有形状限制。记 $n$ 为普通盒和掩码盒的总个数。

- **只要 $j\le13$，就有 $n\ge2^{d+j}$**，不限制尾部维数、块数或活跃模式。[Lean 证明](Ternary/FulmarUnion.lean)不需要低维归纳假设。如果所有普通盒恰好在相同的至多 13 个坐标上取双元素侧，其余坐标的单元素颜色任意，则[按尾部字母分组](Ternary/FulmarUniform.lean)就能应用这个结论。
- 当 $j\le21$ 时，令 $b$ 为块数，$H$ 为至少与一个尾盒奇数次相交的尾窗口数。则
  $$2^d(2^{d+j}+b)\le 2^dn+\left\lfloor j(j+31)/288\right\rfloor H.$$
  [二次定价](Ternary/FulmarPrice.lean)在每个活跃块上省下一单位，而[取整费用](Ternary/FulmarRounding.lean)只对窗口并集收一次。

前缀宽度不是总维数。若普通盒没有上述分块，目前不能用该结论排除反例。

## 负贡献之间的干扰（[附录 EB](paper/gannet.tex)）

固定任意根 $r$，把每个盒子在根上匹配的单元素轴记作 $D$。有匹配轴的盒子在二进制测试中占据一个带正负号的面。记 $H_r$ 为 $|D|\ge2$ 的盒子数，按出现次数计。对总费用 $n$ 的任意混合覆盖，[全局不等式](Ternary/GannetBudget.lean)为
$$2(2^d+H_r)\le 2n+\sum_m L_r(m).$$
一个负贡献盒若在每一条匹配轴上都与相邻两个顶点的所有负贡献共用该轴，就能使该顶点的损失 $L_r(m)$ 为零。没有负贡献也不计损失。证明的关键是把这一轴的测试[换成两个非根字母的取值](Ternary/GannetCap.lean)，再结合[符号和整除性](Ternary/GannetLarge.lean)。

如果某个根下任意两个相交的例外面都重合，则 $n\ge 2^d+H_r$，普通双覆盖还满足[严格下界](Ternary/GannetCoherent.lean)。[一族分拆](Ternary/GannetSharp.lean)在每个 $d\ge2$ 都取等，且 $H_r=2^{d-2}$。一般情形仍须控制[同一顶点及其一位邻居中的联合干扰](Ternary/GannetStrict.lean)，不能直接丢掉损失项。

## 任意维下界：无条件越过系数 24（[附录 EA](paper/skua.tex)）

[Lean 定理](Ternary/SkuaBound.lean)给出一族有限维不等式：对任意正整数 $a$，令 $A=116982a+58400$、$B=58481a+58400$，则
$$12A\,2^d\le ((B+1)d+K_a)m.$$
$K_a$ 是文中给出的显式常数。特别地，$d\ge6001K_{200000}$ 时有 $6001\cdot2^d\le250dm$。门槛非常大，这个结论不替代低维数值下界。

证明把每个重窗口在[所有平行切片](Ternary/SkuaDivide.lean)中承担的费用控制在每个干净方向至多一个固定常数，再比较[同一条线的三个子窗口](Ternary/SkuaTrio.lean)。两种不等式中的重窗口项可以[完全抵消](Ternary/SkuaPool.lean)。提高的是 $2^d/d$ 前的系数，尚未得到一般的 $2^d$ 下界。

## 重窗口的数量与盒数（[附录 DZ](paper/heron.tex)）

令 $N(v)$ 表示恰好与窗口 $v$ 交于一点的盒子个数，$H$ 为 $N(v)\ge4$ 的窗口数。每个重窗口只计一次。对任意正整数 $k$ 满足 $2k\le d+1$，[Lean 证明](Ternary/HeronGross.lean)给出
$$42k\,4^d \le \big(27d+21k(1+2^k)\big) 2^d m + 14dk\,3^k H.$$

* 若 $H=0$，取略小于 $\log_2 d$ 的 $k$，得到 $\liminf dm/(2^d\log_2 d)\ge14/9$。若只知道 $H=o(2^d m)$，仍有 $dm/2^d\to\infty$。
* 反过来，若 $dm\le C\,2^d$，其中 $C$ 是正整数，且 $d\ge21C(1+2^C)$，则[至少有 $4^d/(d\,3^C)$ 个不同的重窗口](Ternary/HeronBound.lean)。

证明在每个抽取的面板中[提取实际的全双元素侧盒族](Ternary/HeronWords.lean)，对没有重窗口的部分应用完整直线计数，再对[恰好抽取 $k$ 个坐标时失效的选择](Ternary/HeronFee.lean)计费。这不是无条件的对数改进。

## 任意维下界：渐近系数从 20 提到 24（[附录 DY](paper/plover.tex)）

对每个整数 $n\ge1$，[Lean 定理](Ternary/PloverBound.lean)给出显式的 $D(n)$，使得
$$ d\ge D(n) \quad\Longrightarrow\quad (24n-1)\,2^d\le n\,d\,f(d). $$
因此 **$\liminf_{d\to\infty}d f(d)/2^d\ge24$**。门槛很大，不宜用来替换小维数的数值结果。这是 $2^d/d$ 量级的下界，**任意维原猜想仍未解决**。

先固定一组坐标和组外的窗口。在所有参与的盒子都取双元素侧的坐标上，[两种换字平均有精确比例](Ternary/PloverLink.lean)，比例只取决于两个盒子在哪些坐标上不同。由此可以[控制只有两个标记的窗口上，两个盒子分歧过多的总量](Ternary/PloverBudget.lean)。最后随机抽取坐标，在每个空窗口只选一个奇方向，[限制被排除方向造成的损失](Ternary/PloverMean.lean)。不假设盒子之间独立。

## 任意维下界的渐近系数达到 20（[附录 DX](paper/shrike.tex)）

对任意精确双覆盖，[Lean 定理](Ternary/ShrikeBound.lean)给出
$$ (d+80) f(d) \ge 20\cdot 2^d. $$
因此 $\liminf_{d\to\infty}d f(d)/2^d\ge20$。从 $d=2081$ 起，新估计在取整前严格强于原来的 $39/2$ 系数估计。**这里仍有一个量级为 $d$ 的差距**，不能据此推出任意维的 $2^d$ 下界。

* 在一个盒子的布尔立方体上，若方形中靠近当前顶点的两条边都不是好边，而对面两条都是好边，那么当该顶点只有两个标记时，[至少一个父窗口非空](Ternary/ShrikeTwin.lean)。
* 每个空窗口只选一个奇方向付款。把费用移到方形对角后，[两个标记分别翻到两个不同字母](Ternary/ShrikeSignal.lean)，同一个横向方向又只能在至多两个子窗口付款。这限制了[重复收费的总量](Ternary/ShrikeSpark.lean)。
* [三维布尔立方体的全部 4096 种边标记](Ternary/ShrikeTest.lean)由 Lean 内核逐一核验。Python 复核不参与定理证明。

## 九维达到严格下界（[附录 DW](paper/tanager.tex)）

[Lean 定理](Ternary/TanagerStrict.lean)给出 **$f(8)\ge274$、$f(9)\ge514$**。九维不仅达到猜想的 512 门槛，连 512 盒和 513 盒的覆盖也都不存在。

* 固定坐标与字母所得到的切片不是独立的。对同一轴的三个切片，利用点盒数模 4 的余数[同时提高计价](Ternary/TanagerAxis.lean)，得到 $W_7\le12m-108$ 及依赖点盒数的加强式。
* 假如 $14m-W_8\le318$，各有零至五个双元素侧的盒数[只能是](Ternary/TanagerLimit.lean) $(0,3,15,40,44,72)$。但[三线传递定理](Ternary/TanagerTransfer.lean)限制了同一批二轴盒在不同切片中能补偿的费用。这行数据比必要下界少 **64**，所以 $14m-W_8\ge319$。
* 计入每一维的整数舍入，十至十六维的下界依次为 $966,1819,3433,6494,12313,23400,44566$。这是下界，不是最小覆盖的构造。

## 六维切片总数再降一单位（[附录 DV](paper/curlew.tex)）

对任意六维精确双覆盖，记 $m$ 为盒数、$W_6$ 为固定一轴一个字母所得 18 个切片的盒数之和。[新定理](Ternary/CurlewBound.lean)给出 **$W_6\le10m-25$**，比原来少一。不假设盒数最优，也不要求支撑图有特殊结构。

* 当没有点盒，且线盒、二轴盒的数量分别为 $(7,5)$、$(5,12)$、$(5,10)$ 时，三轴盒至少有 [20](Ternary/CurlewFive.lean)、[11](Ternary/CurlewTwelve.lean)、[16](Ternary/CurlewCentre.lean) 个。
* 关键是[恢复原来的边](Ternary/CurlewFrost.lean)：两个切片在同一方向没有二轴盒时，第三个切片在该方向出现的二轴盒都来自原覆盖的二轴盒。结合[双中心](Ternary/CurlewSplit.lean)或[单中心](Ternary/CurlewSpike.lean)约束，排除仅靠切片总数无法排除的情形。

因此，若存在 78 盒的六维覆盖，18 个切片超过各自 41 盒下界的部分合计至多为 17。这个结论不表示 78 可以达到。

## 三轴盒数量的第二个缺口（[附录 DU](paper/stilt.tex)）

记 $a,b,c,t$ 为恰有零、一、二、三个双元素侧的盒数，按重数计。对 $d\ge5$，已有的三轴盒条件下界在两族维数上都能再加 2：

| $(a,b,c)$ | 维数条件 | 新下界 |
|---|---|---|
| $(6,0,0)$ | $d\equiv5\pmod6$ | [$t\ge d(d-1)+4$](Ternary/StiltGap.lean) |
| $(0,9,0)$ | $d\equiv0\pmod6$ | [$t\ge(d-1)(d-2)+4$](Ternary/StiltNine.lean) |

第一族的五维和第二族的六维都从 22 提高到 **24**。关键是[同一批四个盒子的交叉约束](Ternary/StiltHinge.lean)：如果一个方向用满，另一个方向就不允许出现双向选择。把其余费用按轴而非只按总数相加，又能排除恰有两个五重支撑的情形。

六维还得到两个独立限制：$(0,9,2)$ 时 [$t\ge19$](Ternary/StiltTail.lean)，$(0,7,7)$ 时 [$t\ge15$](Ternary/StiltSeven.lean)。这些是实际覆盖的必要条件，不是对任意维原猜想的证明。

## 任意维下界：保留度数变化的平方（[附录 DT](paper/grebe.tex)）

[Lean 主定理](Ternary/GrebeBound.lean) `Ternary.Grebe.main_bound` 证明了 $2(d+26) f(d)\ge39\cdot2^d$。这把 $d f(d)/2^d$ 的下极限估计提高到 **$39/2$**。直接比较未取整的下界，新式在所有维数都强于附录 DR，自 $d=417$ 起也强于此前的 $(3d+44) f(d)\ge57\cdot2^d$。它仍是 $2^d/d$ 量级，不是对原猜想的证明。

* 固定一个实际盒子，在它的双元素侧上翻转字母。沿未标记边比较两端的好方向数，[把差值的平方保留下来](Ternary/GrebeEnergy.lean)。局部检验由 Lean 内核覆盖三维布尔立方体的 [4096 种边标记](Ternary/GrebeTest.lean)。
* [反向图的每条边](Ternary/GrebeReserve.lean)都迫使一个邻窗多出一个好方向。利用这一项，可以在收到完整方形费用的重窗直接扣减账单。
* [精确保留星号数的一阶矩](Ternary/GrebeMean.lean)使分母的常数项也从 DR 的 40 降至 26。有限维结论仍取各已证下界中的较强者。

## 同一覆盖中两个匹配切片的相容性（[附录 DS](paper/egret.tex)）

六维若没有零秩盒，且恰有 5 个一秩盒、8 个二秩盒，则[三秩盒至少有 21 个](Ternary/EgretRaise.lean)，原下界为 19。秩指一个盒子有多少个双元素侧。关键是某个切片里出现的匹配边，会迫使**另一方向的三个字母切片**都有对应的正计数。把这一条件传回原方向，就能排除原先单独看各切片时允许的组合。

* [六维联合不等式](Ternary/EgretPrice.lean)给出 $298x_0+233x_1+144x_2+77x_3+28x_4\ge4551$。保留[七维截面差的整数余量](Ternary/EgretMixed.lean)，得到七至九维的截面差下界 **107、316、812**。
* 若八维恰有 273 盒，则[24 个切片中至少 22 个恰有 146 盒](Ternary/EgretEight.lean)；至少六个方向的三个切片同时取到这个下界。这里没有假设 273 盒的覆盖确实存在。
* [十至十五维的下界](Ternary/EgretLevel15.lean)依次为 **962、1811、3417、6462、12252、23285**。九维的 $512$ 已由附录 DQ 证明，十维目标 $1024$ 尚未达到。

## 任意维的联合计数下界（[附录 DR](paper/drake.tex)）

对有重复盒的精确双覆盖同样成立：[Lean 主定理](Ternary/DrakeBound.lean) `Ternary.Drake.main_bound` 证明 $3(d+40)f(d)\ge58\cdot2^d$。这把 $d f(d)/2^d$ 的下极限估计从 $19$ 提高到 $58/3$。比较未取整的分数，新公式自 $d=1430$ 起更强。它仍是 $2^d/d$ 量级。

* **同一条线上的两个方向。** 若宽线的两个子窗都在另一方向上活跃，那么每条边在该方向上都是双元素侧。这样，[四个标记的窗口也能参与计费](Ternary/DrakeCirculation.lean)。
* **根据星号数调整费用。** [窗口乘数](Ternary/DrakeTilt.lean)只依赖星号数 $s$。在给定一个秩为 $k$ 的真实盒产生标记后，$2d+6-4s$ 的均值与 $2k$ 相差至多 $6$。[二阶矩估计](Ternary/DrakeVariance.lean)和[整数秩最大值](Ternary/DrakeRoof.lean)给出统一界。
* **另外的有限维改进。** 合并 18 个切片的取整余量，排除附录 DQ 留下的最后一个六维低价候选，得到 [$Q\ge182$](Ternary/DrakeSeven.lean)、[$\Delta_6\ge24$](Ternary/DrakeDepth.lean) 和 [$\Delta_7\ge106$](Ternary/DrakeShort.lean)。若七维恰有 146 盒，21 个六维切片超出每片 78 盒的部分合计至多 8 盒。

## 九维的无条件下界（[附录 DQ](paper/canary.tex)）

任意九维精确双覆盖都至少有 **512** 个盒子，允许重复，不限制投影图。Lean 入口是 [`Ternary.Canary.lower9`](Ternary/CanaryThreshold.lean)。这里证明的是下界，不是存在 512 盒的构造。

1. **五维。** 记 $x_k$ 为恰有 $k$ 个双元素侧的盒数。联合反推同一轴三个字母切片的支撑，证明 $m+x_5\ge47$。[最低价分支](Ternary/CanaryCombine.lean)留下的 12 张表中，7 张无法完成另一方向的三个切片，另外 5 张在[共同截面](Ternary/CanaryCross.lean)上矛盾。[每轴同价的分支](Ternary/CanaryUniform.lean)也被排除。
2. **六至九维。** 对六维价格 $Q=14x_0+10x_1+6x_2+3x_3+x_4$，改用 [$4Q+x_1-x_0\ge731$](Ternary/CanaryCastle.lean)。[两次提升](Ternary/CanaryTower.lean)后有 $\Delta_8\ge313$，故九维的切片短缺为零，$\Delta_9\ge806$。于是 $16m\ge27\cdot273+806=8177=16\cdot511+1$。
3. **继续提升。** [十、十一、十二维的下界](Ternary/CanaryLift.lean)分别为 **961、1807、3407**。这些数仍低于对应的 $2^d$。

以下按研究时间倒序记录各附录当时得到的界。早期附录中关于九维反例的必要条件不再代表当前的开放情形。

## 五维双点情形与六维的七行候选（[附录 DP](paper/bittern.tex)）

五维恰二覆盖若恰有两个点盒且没有线盒，则 [$3x_2+2x_3\ge59$，等价于 $m+x_5\ge47$](Ternary/BitternBound.lean)。一条新约束来自[带点的四维切片](Ternary/BitternMatching.lean)：若它恰好取到最低价格，就必须同时有两条互不相交的四重边。

六维价格 $Q=14x_0+10x_1+6x_2+3x_3+x_4$ 因此至少为 180，低于 182 的必要候选由 10 行缩至 7 行。若九维存在 511 盒覆盖，令 $s=W_9-7371$，则[有序三步限制中至少 $\max(238+476s,1680s-1482)$ 次](Ternary/BitternBill.lean) 落到这七行之一。本节仅给出必要条件，排除 511 盒见附录 DQ。

## 五维三线情形的严格下界（[附录 DO](paper/albatross.tex)）

对任意五维恰二覆盖，若没有点盒且恰有三个线盒，则 [$3x_2+2x_3\ge56$，等价于 $m+x_5\ge47$](Ternary/AlbatrossFinal.lean)。这里 $x_k$ 表示恰有 $k$ 个双元素侧的盒数，重复盒按出现次数计。

Lean 检查了三组临界计数 $(x_2,x_3)=(12,8),(14,5),(16,2)$。[五组初筛后剩下的支撑表](Ternary/AlbatrossLeaves.lean) 都[不能来自同一实际覆盖](Ternary/AlbatrossEliminate.lean)。提升到六维后，又排除 $(0,3,11,24,12)$、$(0,3,13,19,16)$ 两行，六维价格低于 182 的候选由 12 行减到 10 行。九维 511 盒情形后来由附录 DQ 排除。

## 九维反例至多有四个额外盒次（[附录 DN](paper/sandpiper.tex)）

把六维的三行排除结果用于[新的加权下界](Ternary/SandpiperStrong.lean)，再利用[七维的整数条件](Ternary/SandpiperIntegrality.lean)，得到 $\Delta_7\ge104,\ \Delta_8\ge310,\ \Delta_9\ge801$。因此若九维存在 511 盒反例，27 个八维切片的盒数超过 273 的部分相加[至多为 4](Ternary/SandpiperNine.lean)，[至少 23 个切片恰有 273 盒，且至少五个坐标的三个切片全部取等](Ternary/SandpiperSlots.lean)。

| 维数 | 10 | 11 | 12 |
|---|---:|---:|---:|
| 已验证下界 | [959](Ternary/SandpiperTen.lean) | [1804](Ternary/SandpiperEleven.lean) | [3403](Ternary/SandpiperTwelve.lean) |

## 六维排除三个候选，九维反例至少需要 161 个例外切片（[附录 DM](paper/ouzel.tex)）

对任何六维精确双覆盖，若 $(x_0,x_1,x_2,x_3)$ 为 [$(0,3,11,20)$](Ternary/OuzelStar.lean) 或 [$(2,0,12,20)$](Ternary/OuzelPoints.lean)，则 $x_4\ge26$。这里不再假设投影兼容性。证明的关键是[二元纤维在联合切片下仍为偶数](Ternary/OuzelClean.lean)，以及[跨匹配对必有共同三元组](Ternary/OuzelCompanion.lean)。

因此 $Q=14x_0+10x_1+6x_2+3x_3+x_4\ge179$，附录 DJ 的 15 行候选缩至 [12 行](Ternary/OuzelTwelve.lean)。若九维存在 511 盒覆盖，按次序固定三个坐标及其字母，至少有 [161 次](Ternary/OuzelBurden.lean)落在这 12 行中。本节不排除这一可能性。

## 十六个空三元组怎样共同约束第四层？（[附录 DL](paper/rail.tex)）

在[指定的六轴构型](Ternary/RailPlan.lean)中，三对匹配轴之间有四个取值为 5 的三元组，另十六个三元组为空。在低阶奇偶与投影条件下，[每个空三元组](Ternary/RailDemand.lean)都需要至少两单位费用。把全部 48 个关联按四元组重新相加，至少八单位只能由混合四元组提供。因此 [Lean 证明](Ternary/RailReserve.lean) $x_4\ge26$。这里的条件包含实际投影信息，不是只给出前四个秩的盒数。

## 四轴联合奇偶约束（[附录 DK](paper/godwit.tex)）

在四轴上只要求每个点被覆盖偶数次。若 $q$ 个盒子全是双元素侧，则删掉一个坐标后仍有奇数重数点的投影至多有 $\lfloor 2q/3\rfloor$ 个（[Lean](Ternary/GodwitPure.lean)）。

更难的情形是加入五个旧盒子：前三轴上这五个盒子构成偶覆盖，三个二维投影都含奇数重数点；第四轴的单元素侧可以任意分配颜色。[联合定价定理](Ternary/GodwitCharge.lean)把三个投影的总费用限制在 $5q/4$ 以内。关键是[共同出现次数上界](Ternary/GodwitBlend.lean)：当三个字母切片的盒数为 6、7、0 时，前两片不能在三个投影上同时取满。

## 九维反例必须含有多少个例外切片？（[附录 DJ](paper/dunlin.tex)）

若九维存在 511 盒反例，依次固定三个不同坐标和各自的字母，在 $27\times24\times21=13608$ 个**有序**六维切片中，[至少 119 个](Ternary/DunlinBurden.lean)的前五个秩计数落在[指定的 15 行](Ternary/DunlinRows.lean)里。相同坐标按不同顺序固定会重复计数。

更精确地，令 $s$ 为全部 27 个八维切片超过 273 盒的总数（逐片减去 273 后求和）。则 $0\le s\le 11$，所需例外切片数至少为 $119+238s$。证明先在每个八维切片上[计算短缺](Ternary/DunlinLoss.lean)，再用[九维秩的二次矩](Ternary/DunlinIdentity.lean)合并。例外行只是必要条件，尚未证明它们能同时实现，也没有据此无条件得到 512。

## 九维的早期归约：只剩 511 盒（[附录 DI](paper/falcon.tex)）

对同一个覆盖同时使用两条低秩计数不等式，分别控制恰有两个和三个双元素侧的盒数。
将[五条新不等式](Ternary/FalconPrices.lean)与前一维已舍入的切片估计合并，得到：

| 维数 $d$ | $(2d-2)m-W_d$ 下界 | $f(d)$ 下界 | Lean |
| --- | --- | --- | --- |
| 8 | 307 | 273 | [FalconRound](Ternary/FalconRound.lean) |
| 9 | 794 | **511** | [FalconLast](Ternary/FalconLast.lean) |
| 10 | 1910 | 958 | [FalconTen](Ternary/FalconTen.lean) |
| 11 | 4399 | 1801 | [FalconEleven](Ternary/FalconEleven.lean) |
| 12 | 9849 | 3395 | [FalconTwelve](Ternary/FalconTwelve.lean) |

这里 $W_d$ 是沿所有坐标切出的 $3d$ 个截面的盒数之和。
九维有 $16m\ge27\cdot273+794=8165>16\cdot510$，排除了 510 盒，本节尚未排除 511 盒。

## 九维下界提高到 510（[附录 DH](paper/wigeon.tex)）

对原问题的精确双覆盖，记 $W_d$ 为沿每个方向切出的 $3d$ 个截面的盒数之和。

| 维数 | 新的切片总数上界 | 盒数下界 | Lean |
| --- | --- | --- | --- |
| 7 | $12m-103$ | 146 | [WigeonSeven](Ternary/WigeonSeven.lean) |
| 8 | $14m-306$ | 273 | [WigeonEight](Ternary/WigeonEight.lean) |
| 9 | $16m-788$ | 510 | [WigeonNine](Ternary/WigeonNine.lean) |

关键在于[先对整数切片总数舍入，再向上逐维传递](Ternary/WigeonQuote.lean)，
不是对最后的覆盖盒数做一次舍入。三组证书都由 Lean 内核检查。
这一步将九维反例的可能大小缩小到 510 或 511；附录 DI 进一步排除了 510。

## 六维切片总数再降一档（[附录 DG](paper/osprey.tex)）

对任意六维精确双覆盖，令 $m$ 为盒数、$W$ 为 18 个切片的盒数总和。
现已证明 **$W\le 10m-23$**；特别地，若 $m=78$，则 $W\le757$。
当 $(x_0,x_1,x_2,x_3)=(0,3,11,20)$ 时，[下一秩至少为 22](Ternary/OspreyBill.lean)。

证明保留了同一批盒子在三个字母上的共同支撑。[固定方向计数](Ternary/OspreyBalance.lean)
先迫使每个方向恰好落在两个五重三轴支撑上。若一个配对方向的盈余至多为 1，
[它的三个切片](Ternary/OspreyOrder.lean)就必须分别有 7、8、12 个秩二盒。
最后一片必须出现边权为 2、3、3、4 的四环；[定向列约束](Ternary/OspreyDiagonal.lean)
排除了这种情况。原猜想的任意维数情形仍未解决。

## 排除五维十盒临界行（[附录 DF](paper/merlin.tex)）

五维 $(x_0,x_1,x_2)=(0,3,10)$ 强制 $x_3\ge13$，不限覆盖总大小。
[Lean 内核穷举](Ternary/MerlinCases.lean)保留所有切片共有的十个三轴重数，
再用[单轴定价](Ternary/MerlinPivot.lean)和[三个字母的相容性](Ternary/MerlinBridge.lean)排除剩余六行。

[无条件秩不等式](Ternary/MerlinTop.lean)：
五维 $7a+6b+4c+2t\ge82$；六维 $42a+44b+40c+30t+16e\ge1476$。
六维 $10m-W=22$ 时只剩 $(a,b,c,t,e)=(0,3,11,20,20)$，不表示这行可以实现。

## 带标号的支撑约束（[附录 DE](paper/finch.tex)）

[任意两轴的九个切片](Ternary/FinchPair.lean)给出逐方向取整的必要条件，
不限维数、点数、线数，所选两轴间允许有边。
无点且恰有三条线时，[三轴联合定价](Ternary/FinchCapacity.lean)保留
每条边和每个三元组的实际重数；[线性化](Ternary/FinchStock.lean)则只需各边重数和秩三总数。
在五维临界行 $(0,3,10,11)$ 上，[内核归约](Ternary/FinchSieve.lean)
把固定一条互选边后的 5,005 张表压缩为 6 种候选，不假定这些候选可以实现。

## 不限秩二盒数的加强（[附录 DD](paper/martin.tex)）

对所有 $d\ge9$，记 $(a,b,c,t)$ 为秩 0 至 3 的盒数：

- [三条线、无点](Ternary/MartinUniform.lean)：$5(d-2)c+12t\ge10(d-1)(2d-3)-10(d\bmod2)$。
- [两个点、无线](Ternary/MartinPoints.lean)：$5(d-2)c+12t\ge20d(d-2)$。

[九维的单独论证](Ternary/MartinRates.lean)给出 $35c+12t\ge1190$（三条线），
两个点时下界是 1260。三条线且 $c=30$ 时 $t$ 至少为 13，附录 CX 给出的是 7。
十维起还可按[奇权边的端点数](Ternary/MartinBound.lean)再加价。两条不等式不要求 $c$ 接近最小值。

## 相邻边的联合计数（[附录 DC](paper/magpie.tex)）

记 $a,b,c,t,e$ 为秩 0 至 4 的盒数。对 $(a,b)=(0,3)$，
[偶数维](Ternary/MagpieEven.lean) $d\ge6$ 且 $c=2d+1$ 或 $2d+3$ 时，
$5dc+12t\ge10(d-1)(2d-1)+30$。
六维 $W=10m-22$ 时，$(c,t,e)$ 的候选从五组减到
**(11,20,20)、(11,22,15)、(13,17,19)**，还不知道这些候选是否能实现。
[奇数维](Ternary/MagpieOdd.lean)也有改进：九维 $c=18$ 时 $t\ge49$，
此前由附录 CX 得到的是 47。这里限制的是秩分布，并非九维总盒数的新下界。

[联合不等式](Ternary/MagpieJoint.lean)保留每个顶点的相邻边数；
[有限计费表](Ternary/MagpieTables.lean)由 Lean 直接核验，不依赖外部穷举。

## 六维最高层已排除（[附录 DB](paper/dipper.tex)）

**六维任意大小的覆盖都有 $W\le 10m-22$**。这里 $W$ 是 18 个切片的总盒数。
因此若 $m=78$，就有 $751\le W\le758$。附录 DA 的第一行不能实现，
第二行的 5 个候选只给出必要条件。

[证明](Ternary/DipperDepth.lean)先定位三个互不相交的正权边，权分别为 3、4、4。
如果总费用只多出 1 个单位，这个单位必须全部用在权 3 边的一端。
[其余四轴的切片](Ternary/DipperBill.lean)随之被锁定，
[两类切片](Ternary/DipperThick.lean)都容不下奇偶性要求的“两次命中”。
另得[任意维的双重边计数界](Ternary/DipperTiny.lean)。

## 六维的两层边界（附录 DA）

设 $x_k$ 是恰有 $k$ 个双元素侧的盒子数（按出现次数计），
$W=\sum_k(6+k)x_k$ 是六维覆盖的 18 个截面的盒数之和，$m$ 是总盒数。
[附录 DA](paper/petrel.tex) 证明，**不假设 $m=78$**，总有 $W\le10m-21$。
若 $W\ge10m-22$，则一定没有点盒，三个线盒方向相同，
而 $(x_2,x_3,x_4)$ 只可能是

- $W=10m-21$：$(11,20,18)$；
- $W=10m-22$：$(11,20,20),(11,22,15),(13,15,24),(13,17,19),(15,10,28)$。

这是必要条件，不是六种构造。关键步骤是对五个线盒的两个方向联合计费：
两个方向上不能各自任意选最便宜的截面。另得任意维下的配对界：
若至多两个点盒且每个方向至多一个线盒，则 $x_1+x_2\ge 2d+(d\bmod 2)$。
见 [PetrelUnits](Ternary/PetrelUnits.lean)、
[PetrelDepth](Ternary/PetrelDepth.lean) 和 [PetrelLimit](Ternary/PetrelLimit.lean)。

## 六维：排除唯一的 758 边界（[附录 CZ](paper/harrier.tex)）

若 $x_0=2,x_1=0$，则六维 18 个切片的总盒数满足
$W=\sum_r(6+r)x_r\le10m-23$，其中 $m$ 为原覆盖盒数。
因此 $m=78$ 时有 $751\le W\le757$。若还有 $x_6=4$，则
$x_2=12,x_3\ge22,x_4\le15,x_5\ge23$。

[任意维数的取等结构](Ternary/HarrierCore.lean)把正三轴支撑限制在五次出现的情形；
[奇偶性](Ternary/HarrierThin.lean)迫使其中至少两个轴各有一个字母只命中两次。
在六维候选 $(2,0,12,20,18,22,4)$ 上，同一坐标的三个切片必须共用一组旧配对。
[四顶点图的联合检查](Ternary/HarrierSquare.lean)反而禁止任何新边只命中两次。
[最终结论](Ternary/HarrierDepth.lean)不依赖 Python，不改变六维总盒数的已证下界 78。

## 两个点盒与六维边界（[附录 CY](paper/skylark.tex)）

令 $x_k$ 表示有 $k$ 个双元素侧的盒数，$m$ 表示盒数。对 $(x_0,x_1)=(2,0)$，[删去升维时加入的中心轴](Ternary/SkylarkShift.lean)后得到

- $d\ge5$ 时，$12x_3+5d x_2\ge20d(d-1)$；
- $d\ge7$ 时，$12x_3+5(d-1)x_2\ge10d(2d-3)$；
- $d\ge5$ 为奇数且 $x_2=2d+1$ 时，$6x_3+5\ge5d(d-2)$。因此五维 $x_2=11$ 时必须有 $x_3\ge13$。

所有五维覆盖都有 $m+x_5\ge46$ 和[可取等的不等式](Ternary/SkylarkSharp.lean) $111x_0+110x_1+60x_2+24x_3\ge1194$。六维若只有 78 盒且 $(x_0,x_1)=(2,0)$，则 [18 个切片的盒数之和](Ternary/SkylarkDepth.lean)最多为 758；达到 758 时，秩向量只能是 $(2,0,12,20,18,22,4)$。在这一分支，$x_6=4$ 与[所有切片同时满足 $m'+x'_5=46$](Ternary/SkylarkCuts.lean)等价。附录 CZ 进一步排除了达到 758 的情形。

## 三阶齐次下界（[附录 CX](paper/nuthatch.tex)）

令 $n=d-1$，$x_k$ 为有 $k$ 个双元素侧的盒数。对 $d\ge8$、$(x_0,x_1)=(0,3)$，不要求二阶支撑形成匹配，[Lean 证明](Ternary/NuthatchBound.lean)

$$
12x_3+5n x_2\ge20n^2.
$$

- 相比附录 CW，右侧对 $12x_3$ 的要求提高了 $15(x_2-2n)$。九维 $x_2=18,20,22,24,26,28,30$ 时，分别得到 $x_3\ge47,40,35,28,21,14,7$。这些都是条件下界。
- 关键是[被排除列的奇偶性](Ternary/NuthatchMargin.lean)、[只有两个盒子的二阶支撑](Ternary/NuthatchTiny.lean)以及[中心上不同边的联合计数](Ternary/NuthatchPool.lean)。
- 对 $d\ge7$、$(x_0,x_1)=(2,0)$，[移位形式](Ternary/NuthatchShift.lean)为 $12x_3+(5d+10)x_2\ge20d^2$。两类分支分别还有从六维、五维开始适用的较弱版本。

## 任意交叠图上的三阶下界（[附录 CW](paper/wagtail.tex)）

令 $x_k$ 表示恰有 $k$ 个双元素侧的盒数（计重数）。对 $d\ge4$、$(x_0,x_1)=(0,3)$，即使二阶支撑图不是匹配，[联合列计数](Ternary/WagtailJoint.lean)也能给出

$$
12x_3+5(d+2)x_2\ge10(d-1)(2d+1).
$$

- 偶数维且 $x_2=2d-1$ 时，[还可加强为](Ternary/WagtailBound.lean) $6x_3\ge5d(d-2)$。例如六维 $x_2=11$ 要求 $x_3\ge20$，八维 $x_2=15$ 要求 $x_3\ge40$。
- [取等时](Ternary/WagtailExamples.lean)，每个出现的三阶支撑都恰有五个盒，其内部三个二阶支撑均为空，且三个投影都活跃。
- 对 $d\ge3$、$(x_0,x_1)=(2,0)$，[悬挂归约](Ternary/WagtailShift.lean)给出 $12x_3+(5d+25)x_2\ge10d(2d+3)$。以上均为分秩约束，不代表已经证明总盒数猜想。

## 同一覆盖的切片为什么不能独立取等（[附录 CV](paper/quail.tex)）

设 $x_k$ 是恰有 $k$ 个双元素侧的盒数。对所有偶数 $n\ge6$，若 $d=n+1$ 且 $(x_0,x_1)=(0,3)$，则有[严格不等式](Ternary/QuailStrict.lean)

$$(7n-5)x_2+18x_3>24n^2+6n.$$

在九维，体积同余进一步给出 $17x_2+6x_3\ge532$。关键在于：三个字母都取等的空轴不能收到另一空轴的奇列。若所有轴都取等，各方向就只能把费用送到同一中心；中心三个切片的容量之和却至多为 18。

- [五维 42 盒构造](Ternary/QuailTree.lean)达到深度 $\sum_k(5+k)x_k=342$，所以不能再降低这个上限。
- [一个不能实现的九维分布](Ternary/QuailProfile.lean)为 $(0,3,24,20,110,81,119,124,8,18)$，总数 507。它的五维切片总表恰好是五种真实覆盖的非负整数组合，[因而通过所有均匀提升的五维仿射秩不等式](Ternary/QuailBarrier.lean)。但 $17\cdot24+6\cdot20=528<532$，故不存在这样的覆盖。
- **507 是指定线性方法的限制，不是九维新下界。** 这里的限制不包括保留逐轴数据或中间整数取整的证明。

## 排除九维 503 盒（[附录 CU](paper/avocet.tex)）

[当时的九维定理](Ternary/AvocetNine.lean)无条件给出 $f(9)\ge504$。若有反例，九维只能比 $512$ 少 1 至 8 个盒子。[继续提升](Ternary/AvocetRange.lean)得 $f(10)\ge942$、$f(11)\ge1769$、$f(12)\ge3335$。

- 将每个无点切片中达到三的列只记三次，配合只有一个一阶盒的方向也必须承担的费用，得到[五维锐利不等式](Ternary/AvocetPrice.lean) $99x_0+86x_1+60x_2+24x_3\ge1122$。附录 CP 的 43 盒构造仍然取等。
- 对所有偶数 $n\ge6$，[第二条不等式](Ternary/AvocetEven.lean)为 $3nx_0+(2n+2)x_1+6x_2\ge18n$。八维时即 $4x_0+3x_1+x_2\ge24$。
- 若九维只用 503 盒，两条不等式提升后结合分层计数，迫使 $(x_0,x_1,x_2,x_3,x_4)$ 只能是 $(0,3,16,44,75)$ 或 $(0,3,18,37,86)$。[两者的体积模 32 都是 22](Ternary/AvocetInteger.lean)，但精确双覆盖要求余 6。无需对九维盒族做外部穷举。

## 两次投票与缺边图的奇度顶点（[附录 CT](paper/ibis.tex)）

设 $x_i$ 为恰有 $i$ 个双元素侧的盒数，$(x_0,x_1)=(0,3)$，$u=d-1$。记附录 CN 的缺边图有 $G$ 条有序边、$O$ 个奇度顶点。一般情形[按顶点奇偶计费](Ternary/IbisDegrees.lean)给出 $6x_3\ge5G+O$。若 $x_2=2u$，将匹配对排成两个相反的顺序，每个顺序都覆盖全部缺边，而且同一支撑上的两笔半额费用一起取整。[Lean 主定理](Ternary/IbisCount.lean)得到

$6x_3\ge 5u^2+2u.$

- 七、九、十一维的匹配分支分别至少需要 **32、56、88** 个三阶盒。
- 在附录 CS 的两个三阶取等分支，[所有切片的前三秩分布都已确定](Ternary/IbisShape.lean)。对 $(0,9,0,n(n-1))$，恰有 $3n$ 个切片取 $(0,3,2(n-1))$，其余三个取 $(6,0,0)$。
- 因而在该分支，$d=n+1$、$n\ge5$ 时有 [更强的四阶下界](Ternary/IbisCubic.lean) $16x_4\ge(3n+7)n(n-1)$。八、十维的下界从 70、144 提升为 **74、154**。这些数字不是总盒数下界。

## 从重合点盒到四阶盒的三次下界（[附录 CS](paper/hazel.tex)）

设 $x_i$ 计数恰有 $i$ 个双元素侧的盒子。在 $n$ 维，若 $(x_0,x_1)=(2,0)$，两个点盒必定重合。把它们升到多一维的三盒星形后，新增的三阶盒全部不可能是例外三元组。[Lean 证明](Ternary/HazelSquare.lean) 得到 $x_2\ge 2n$ 和

$6x_3+5x_2\ge5\max(3n-x_2,0)^2.$

对任意 $n\ge5$ 的覆盖有一条[统一四项不等式](Ternary/HazelTariff.lean)。在 $n+1$ 维对所有切片求和，[即使三阶盒有超额](Ternary/HazelFourth.lean) 也能定价；[恰好取等](Ternary/HazelCubic.lean)时有：

| $(x_0,x_1,x_2)$ | $x_3$ | $16x_4$ 的下界 |
|---|---:|---:|
| $(0,9,0)$ | $n(n-1)$ | $(3n+5)n(n-1)$ |
| $(6,0,0)$ | $n(n+1)$ | $3(n-2)n(n+1)$ |

结合体积模 32，八维 $(0,9,0,42)$、九维 $(6,0,0,72)$、十维 $(0,9,0,72)$ 三个指定分支的四阶盒分别至少有 70、82、144 个。这些是条件下界，不主张分支可实现，也没有把九维总盒数下界提高到 512。

## 三阶盒的二次下界与 Steiner 刚性（[附录 CR](paper/myrtle.tex)）

设 $x_i$ 为恰有 $i$ 个双元素侧的盒数。若 $d\ge5,\ x_2=0,\ 3x_0+2x_1=18$，则 [Lean 主定理](Ternary/MyrtleGap.lean) 给出 $x_3\ge(d-1)(d-2)$，并按前两秩细分：

| $(x_0,x_1)$ | 结论 |
|---|---|
| $(0,9)$ | $x_3\ge(d-1)(d-2)$，若 $d\equiv0\pmod6$ 再加 2 |
| $(2,6)$ | $x_3\ge(d-1)^2+1$ |
| $(4,3)$ | $6x_3\ge6(d-1)^2+3(d-1)+5$ |
| $(6,0)$ | $x_3\ge d(d-1)$，若 $d\equiv5\pmod6$ 再加 2 |

首行或末行若达到原二次式，所有三阶盒的支撑必须在没有一阶盒的轴上形成 [Steiner 三元系](Ternary/MyrtleSteiner.lean)：每对轴只属于一组三元支撑，每组恰有六盒，每轴的每个字母命中其中四盒。证明的关键是[同一组四个盒子不能同时让两个方向取等](Ternary/MyrtlePeak.lean)。因此六维 $(0,9,0)$ 和五维 $(6,0,0)$ 两个分支都至少需要 22 个三阶盒。这里的 22 是分支内的秩计数，不是总盒数下界。

## 任意秩三角形定价的最优解（[附录 CQ](paper/lyra.tex)）

在只有两个标记的窗口上，若把每个秩 $k$ 的盒子预算均分给它的有效方向，并要求每条三角线单独收足 1，则各秩的最小预算可以同时达到。写 $2k+1=3v+r$，$0\le r<3$，则

$S(k)=\frac{v(v+1)}{2(3v+3-r)}.$

- [充分性](Ternary/LyraTriangle.lean)：三个秩可任意大。最小两秩相等时用相邻整数间的割线；不等时用三个方向误差相消的不等式。
- [必要性](Ternary/LyraWords.lean)：每个正秩都有真实精确双覆盖实现均衡的三个有效方向数。这些见证约束的是单条三角线，不是整个覆盖的最优盒数。
- [最优性](Ternary/LyraOptimal.lean)：任意有限维数范围内可用同一个整数尺度实现所有最优预算。
- [整数证书](Ternary/LyraPeak.lean)：第 12 至 20 维下界全部提高，第 21 至 28 维依次得到 **1157704、2240278、4339927、8419976、16354371、31791221、61854801、120484031**。这套结论不限制分量大小，也不假设是最小反例。

## 五维锐利不等式与八至二十维下界（[附录 CP](paper/linnet.tex)）

令 $x_k$ 为恰有 $k$ 个双元素侧的盒子数。任意五维精确双覆盖都满足

$41x_0+34x_1+20x_2+8x_3\ge390.$

- [证明](Ternary/LinnetPrice.lean)：左边模 16 等于 6，小于 390 就至多 374；截面不等式只留下两个低秩候选，已分别排除。
- [取等构造](Ternary/LinnetSharp.lean)：43 盒，秩向量 $(0,3,8,16,12,4)$，逐点覆盖已验证。390 不能直接提高。
- [逐层提升](Ternary/LinnetLift.lean)：无条件得到 $f(8)\ge270$、$f(9)\ge503$。第 10 至 20 维也全部提高，见下方汇总。
- [九维奇偶修复](Ternary/LinnetRepair.lean)：任意轴满足 $m+|R|\ge535$。若等号成立，三个固定切片及修复后的星号投影中，只有一个比各自的下界多一盒。

## 六维任意六张最小切片的门槛（[附录 CO](paper/kestrel.tex)）

[主定理](Ternary/KestrelThreshold.lean)：在六维精确双覆盖中，18 张五维切片只要任意 6 张有 41 个盒子，就至少需要 **81** 个盒子，且 81 可达到。原先剩下的 $(2,2,2)$ 分布已经排除。因此 $m\le80$ 时至多有 5 张最小切片，$6m+\sum kx_k\ge751$；78 盒候选必须有总秩至少 283。

- [A 型](Ternary/KestrelASix.lean)：把六个方向与字母的组合放到同一个八点子立方体上计数，证明每条剩余三维纤维都恰有 6 个全双元素盒。
- [J 型](Ternary/KestrelFour.lean)：按前面三个坐标中入选字母的个数分层，仅余四组整数解。[联合费用](Ternary/KestrelPrice.lean)将它们缩到唯一的第一层弱点，再利用[同一根后轴的三个余数](Ternary/KestrelResidue.lean)，逼出至少 6 单位的额外体积，与总量模 8 的限制矛盾。

这并不证明无条件的 $f(6)\ge81$；没有六张最小切片的情形仍须处理。

## 低阶支撑的联合定价（[附录 CN](paper/sora.tex)）

设 $x_k$ 为恰有 $k$ 个双元素侧的盒数。若 $x_0=0,\ x_1=3$，令 $r=\max(3(d-1)-x_2,0)$。在任意维数，[不限制二阶支撑图](Ternary/SoraStability.lean)就有

$6x_3\ge 5r\max(r-2,0).$

若唯一的一阶支撑轴不参与二阶盒，右侧可换为 $5r^2$。特别地，$x_2=2(d-1)$ 强迫 $6x_3\ge5(d-1)^2$；除非存在五个盒子共享同一三轴支撑、该支撑内三条边的二阶计数均为零且三个二维投影都有奇重数点，否则 $x_3\ge(d-1)^2$。

证明将[共用同一邻轴的两条支撑](Ternary/SoraFork.lean)与[同一组三阶盒的三个投影](Ternary/SoraUnmatched.lean)联合计费。九维在 $(x_0,x_1,x_2)=(0,3,16)$ 或 $(0,3,18)$ 时，分别推出 $x_3\ge54$ 或 $x_3\ge21$；这不是对九维总盒数的无条件改进。

## 任意维全双元素侧骨架的精确补全费（[附录 CM](paper/pipit.tex)）

给定非空的全双元素侧部分双覆盖，设 $m$ 为普通盒数，$T=2^d$，$q$ 为其任意一棵生成树中四维仿射九盒叶子的个数。允许掩码为任意合法盒子，补集的最少掩码数[恰为](Ternary/PipitPrice.lean)

$c_{\min}=T+1+q-m.$

因此 $q$ 与分解选择无关。证明把[偶星号坐标集合的盈余](Ternary/PipitReserve.lean)分别分给两侧：[固定一个标记盒中的点](Ternary/PipitAnchor.lean)就看见另一侧的真实补全，两组非空星号集合不重叠。每个仿射叶子强制额外一盒，[三族拼接](Ternary/PipitJoin.lean)精确达到下界。

奇窗口费用满足 $128b+150T\le(139m+51q)T$。原骨架下界取等时 $q=0$，此时系数从 $8/7$ 降至 $139/128$。任取 $s,t\ge0$，拼接 $s$ 个五维扭转循环与 $t$ 个仿射叶子，即可[同时取等](Ternary/PipitOptimum.lean)。此定理允许任意掩码，但普通盒的侧仍须全为双元素。

## 全双元素侧部分双覆盖的实际盒族分类（[附录 CL](paper/oriole.tex)）

[结构分类](Ternary/OrioleClass.lean)：在维数至少 2 时，交互图连通的盒族只有两类（允许坐标置换、逐轴独立重标色和重排盒子）：

1. [扭转循环](Ternary/OrioleUnique.lean)：$d\ge3$，每个缺失字母行恰有一处 2，之前全为 $1-b$，之后全为 $b$，$b\in\{0,1\}$。
2. [四维仿射九盒](Ternary/OrioleAffine.lean)：模 3 的 $(r,t,t+r,t-r)$。

关键是对任一非空坐标子集构造[测试点](Ternary/OrioleTest.lean)，由实际重数强制选出唯一首轴。故 **$d\ge9$ 时，拥有最大盒数 $2d$ 的全双元素侧部分双覆盖只有一个等价类**。任意非空盒族的[充要生成规则](Ternary/OrioleComplete.lean)使用上述两类、零维双点、一维三角形、添加常数列及交叉拼接。若一棵生成树含 $q$ 个仿射叶子，则 $4q\le d$ 且 $7q+2\le m$。

## 全双元素侧部分双覆盖的数值分类与两个最优值（[附录 CK](paper/tilia.tex)）

[充分必要条件](Ternary/TiliaRealize.lean)：记 $m$ 为非空盒族的盒数，$F$ 为支撑集的满线总数。所有可实现的 $(d,m,F)$ 恰由四类初始数据、常数列及拼接生成：

- $(0,2,0)$、$(1,3,1)$、$(4,9,72)$、$(d,2d,d(2^d-2))$（最后一类 $d\ge3$）；
- 加常数列时维数加一，$F$ 翻倍；
- 将两个正维三元组 $(j,m,F),(k,n,H)$ 拼为 $(j+k,m+n-2,2^k F+2^j H)$。

这不只是参数拟合：[实际分拆](Ternary/TiliaSplit.lean)与[单盒补全](Ternary/TiliaPatch.lean)给出必要性，反向由真实盒族实现。令 $T=2^d$，奇窗口费用 $b=mT/2+F$。

- [固定维数](Ternary/TiliaPeak.lean)：$d$ 模 4 余 0、1、2 或 3 时，$b$ 的最大值分别为 $(2d+1)T$、$2dT$、$2d(T-1)$、$2d(T-1)$。
- [固定盒数](Ternary/TiliaRate.lean)：写 $m-2=7s+r$，则 $28b+(36+P_r)T\le32mT$，其中 $P=(0,4,8,12,9,13,10)$。[等号首次可达](Ternary/TiliaFrontier.lean)的维数为 $4s+w_r$，$w=(0,1,2,3,3,4,4)$。
- 若 $d\le6$ 或 $m\le12$，则 $b\le mT$；[7 维 13 盒](Ternary/TiliaFirst.lean)首次出现 $1696>1664$。这否定旧的局部费用上界，不是否定原猜想。

## 任意维全双元素侧部分覆盖的交互图（[附录 CJ](paper/junco.tex)）

将每个盒子写成各轴的缺失字母。若两轴的缺失字母对不能被一行加一列盖住，就在这两轴间连边。[结构定理](Ternary/JuncoTheorem.lean)证明：**每个连通分量必为完全图**。若 $d\ge2$ 且存在与其余所有轴相连的轴，则只能有下列两种计数：

- 一般型：$d\ge3$，共 $2d$ 盒；每轴的三类频数为 $(2,d-1,d-1)$，支撑集内的完整三点线共 $d(2^d-2)$ 条。
- 例外型：四维 9 盒，频数为 $(3,3,3)$，共有 72 条完整三点线。

证明使用[最大保留度切片](Ternary/JuncoSection.lean)、[小类损失平衡](Ternary/JuncoBalance.lean)及[真实交叠总量](Ternary/JuncoRow.lean)。[满线不等式](Ternary/JuncoLines.lean)为 $14F\le9(m-2)2^d$，这里 $F$ 是满线总数。分类的是频数而非整个盒族的等价类。

## 全双元素侧部分覆盖：支撑定价系数至少为 8/7（[附录 CI](paper/elm.tex)）

对只覆盖零次或两次的盒族，用 $b$ 记双覆盖区域与窗口交集为奇数的窗口数。[四维九盒构件](Ternary/ElmSeed.lean)去掉一个盒子后，可用其余八个盒子替换已有的一个盒子；[替换定理](Ternary/ElmSplice.lean)保证奇窗口数精确相加（按维数归一化）。

[任意次迭代](Ternary/ElmEight.lean)得到 $d=4s$、$m=7s+2$、$b/2^d=8s+1$。即使允许固定加性常数，也不能用小于 $8/7$ 的斜率给出统一上界。八维十六盒例子的 $b=4352$。这是**部分覆盖**的支撑估计障碍，不是原始猜想的反例。

## 六维任意两个方向，六张切片中只需五张最优（[附录 CH](paper/willow.tex)）

[新定理](Ternary/WillowFive.lean) 将 81 盒门槛的条件从六张最优放宽到五张。对不同方向的切片取共同四维截面，按特定低秩支撑计数。在尚未排除的坐标角色下，$3\times3$ 计数矩阵必为置换矩阵的 7 倍。因此即使第六张切片不受最优性约束，也要分担同样的 7 个计数。

- [联合不等式](Ternary/WillowBudget.lean)：设 $D_i$ 为沿轴 $i$ 的三张切片总盒数，则 $D_s+D_t+2D_j\le 4m+174$。若 $m\le80$，左边至少 495 而右边至多 494。
- [全局限制](Ternary/WillowTripod.lean)：在 $m\le80$ 时，18 张切片中至多 6 张最优；6 张只能按 $(2,2,2)$ 分布。若有满方向则至多 5 张。78 盒候选的总秩至少 282。后续[附录 CO](paper/kestrel.tex)排除了这一等号情形。

## 六维共享四维截面：两个方向同时取等的精确门槛（[附录 CG](paper/violet.tex)）

把至少有一张 41 盒切片的坐标称为标记方向，三张都是 41 盒的称为满方向。一个共同四维截面就能识别两张最优切片所用的坐标角色，进而限制它们在同一个覆盖中出现的方式。

- [坐标相容性](Ternary/VioletTrio.lean)：六维至多有三个标记方向。18 张切片中，41 盒的至多有 9 张。
- [两个满方向](Ternary/VioletShort.lean)：若有两个满方向，至少要 **81 盒**，等号还强迫第三个满方向。[81 盒构造](Ternary/VioletWitness.lean) 在 729 个点上全部恰好二重覆盖，并同时达到 9 张最优切片。构造和下界均已由 Lean 验证。
- [切片总账](Ternary/VioletBudget.lean)：若总盒数 $m\le80$，至多有 7 张 41 盒切片，故 $6m+\sum_k kx_k\ge749$。这把 78 盒候选的总秩下限提高到 281；六维无条件下界仍为 78。

## 六维排除 77 盒：九维达到 501（[附录 CF](paper/umber.tex)）

五维最优覆盖的秩向量固定后，原来只对最优情形有用的信息也可以转成对任意盒数成立的不等式。若五维线性费用 $P$ 总满足 $P\ge B$，并在 41 盒时等于 $B+\delta$，其中 $\delta\ge0$，则 $P+\delta m\ge B+42\delta$。

把三条这样的不等式沿六个方向提升，结合体积和整除性，任何 77 盒候选都会依次被迫满足 $x_0=0,x_1=3,x_2=11,x_3=34,x_4=0$。剩下的体积 1136 不是 32 的倍数，因此不可能由秩 5 和 6 的盒子补足。

- [五维费用](Ternary/UmberPrice.lean) · [六维矛盾](Ternary/UmberSix.lean) · [七至十二维](Ternary/UmberLift.lean) · [十三至十六维](Ternary/UmberHigh.lean) · [十七至二十维](Ternary/UmberRange.lean)
- [九维修复](Ternary/UmberRepair.lean)：任意坐标的奇偶修复满足 $m+|R|\ge533$。若有任意一轴只要 21 盒即可修复，则该覆盖至少有 512 盒。后续[附录 CP](paper/linnet.tex)将这两个门槛提高至 535 和 23。

## 五维最优覆盖的唯一支撑表（[附录 CE](paper/thorn.tex)）

对任意 41 盒五维精确双覆盖，可将坐标命名为 $a,b,c,j,i$，使每个盒子的**双元素侧所在坐标集合**只可能取下列七种值：

| 支撑 | $c$ | $ab$ | $abc$ | $ij$ | $abcj$ | $abci$ | $abcij$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 盒数 | 3 | 4 | 4 | 12 | 6 | 6 | 6 |

因此，按双元素侧个数的秩向量恰为 **$(0,3,16,4,12,6)$**，总标记数恰为 **125**。这里的唯一性允许坐标重排，不表示实际盒子及其字母只有一个等价类。

证明选取具有 21 盒切片的最窄轴，在同一三维截面上比较两个切片次序。三个剩余轴还必须分摊同一张表，不能分别挑选有利的盒数。最后两种分配中，一种违反空轴的奇偶费用约束。

- [同一三维截面](Ternary/ThornCross.lean) · [六个宽度分支的汇合](Ternary/ThornAnswer.lean) · [实际盒族到枚举的归约](Ternary/ThornMap.lean)
- [秩与总标记数](Ternary/ThornResult.lean) · [完整支撑定理](Ternary/ThornSupport.lean)。Lean 内核直接检查所有枚举及中间表，不依赖 Python。

## 共享三轴支撑：九维提高到 498（[附录 CD](paper/spruce.tex)）

五维精确双覆盖只要满足 $(x_0,x_1,x_2)=(0,3,8)$，便有 **$x_3\ge16$**，不限制总盒数。$x_k$ 表示恰有 $k$ 个双元素侧的盒数。排除 $x_3=14$ 时，五个切片方向合用十个三轴支撑计数。每两个低费用方向确定其中九项，总和确定最后一项。全部候选都迫使某个实际切片中的秩二计数既为零又为正。

- [双向切片计数](Ternary/SpruceCarrier.lean) · [冲突证明](Ternary/SpruceSignals.lean) · [内核穷举与主定理](Ternary/SpruceRun.lean)
- 五维不等式 $14m+13x_0+10x_1+6x_2+2x_3\ge698$ 推出 [七至十六维新下界](Ternary/SpruceLift.lean)。本节的九维结果差 14；任一坐标只要有不超过 18 盒的奇偶修复，就能推出该覆盖至少有 512 盒，见 [修复定理](Ternary/SpruceFix.lean)。
- Lean 不依赖 Python。[复核脚本](scripts/recheck.py) 另用十元组枚举：通过行和下界的 68,479 张表中，26 张通过局部筛选，全部触发跨切片冲突。

## 多轴同时预留与五维秩约束（[附录 CC](paper/rowan.tex)）

没有点盒时，若秩一盒至多 5 个，可以先把任选轴集内部的秩二盒全数预留，再给集合外每个没有秩一盒的轴分配 2 个单位；秩一盒至多 7 个时可分配 1 个单位。这个定理不限制维数。奇偶版还允许任意多个秩一盒数为 2 的方向。

五维 41 盒覆盖中，双元素侧总数至多 **127**，达到 127 只可能具有秩向量 $(0,3,14,5,14,5)$；附录 CE 已排除此候选，并证明恰为 125。若 $x_0=0$，则 $x_1=5$ 或 $7$ 时分别有 $x_2\ge11$ 或 $6$。另得到 $13x_0+10x_1+6x_2+2x_3\ge124$，以及五维任意盒数 $m$ 的不等式 $192m+181x_0+122x_1+68x_2+24x_3\ge9310$。

Lean：[集合预留](Ternary/RowanRent.lean) · [奇偶估计](Ternary/RowanShape.lean) · [九个候选](Ternary/RowanNine.lean) · [第二条价格](Ternary/RowanSharp.lean)。

## 五维最优覆盖必有四维最优切片（[附录 CB](paper/quill.tex)）

任取一个含 41 个盒子的五维双覆盖，15 个固定字母切片中，至少一个恰好有 21 个盒子。因此某个有序轴对 $(i,j)$ 满足 $b_j+p_{ij}\ge9$。在 $x_0=0,\ x_1=3$ 的情形下，秩二盒数进一步满足 **$x_2\ge14$**。

证明先由两条价格推出总双元素侧数至多 128。若所有切片都至少有 22 个盒子，就有一个方向的三个切片同时取 22。把三张支撑表放回同一个五维覆盖后，另外四个方向没有相容的补全。核验包括所有排列的归约和增量枚举的完备性，不把 Python 输出当作 Lean 输入。另对任意奇数维证明了未互选箭头的奇偶约束和加强的列上界。

Lean：[切片定理](Ternary/QuillResult.lean) · [枚举完备性](Ternary/QuillWalk.lean) · [奇数维补偿](Ternary/QuillReserve.lean)。

## 任意维无条件下界：渐近系数 19（[附录 CA](paper/pine.tex)）

[主定理](Ternary/PineBound.lean) 给出 $\liminf_{d\to\infty} d f(d)/2^d\ge19$，对 $d\ge6$ 严格改进附录 AV 的未取整公式。此处的 19 是相对于 $2^d/d$ 而非 $2^d$ 的系数。

- [反向方形](Ternary/PinePanel.lean)：固定目标窗口和实际盒子，能共同承担满方形的轴对组成无四团图，按有序对计算至多 $2t^2/3$。
- [横向奇偶约束](Ternary/PineLines.lean)：空父窗口的三个子窗口不能都沿同一横向轴满足奇数条边的空父条件。宽线轻端的额外费用因此能转移到重端未用的双元素侧。
- [十四个平方项](Ternary/PineTest.lean) 与 [统一估价](Ternary/PinePeak.lean) 合并这两项约束。Lean 内核枚举全部 4096 种三维立方体边标记，并证明 [任意维包络](Ternary/PineEnvelope.lean)。无需 Python 或数值优化器。

## 八个活跃轴：不再限制总维数（[附录 BZ](paper/oak.tex)）

**任意维数**的精确双覆盖，只要活跃轴的总数至多八个，就有 $m>2^d$。当 $d\ge8$ 时还有 $m\ge259\cdot2^{d-8}$。这里的活跃轴指双元素侧投影在某个点处重数为奇数的轴，**并非**每个强连通分量有八轴。

- 四维只给前四个秩定价，不限全双元素侧盒子的个数。59 个短缺秩型经正序和投票筛选后需检查 6680 张支撑表，其中 78 张通过各轴的总量检验，全部不满足三子切片的共同支撑要求。
- 六维至多 75 盒会迫使前四秩为 $(0,3,10,17)$。五个非中心轴无法全部两两配对，第二秩至少为 11，产生矛盾。这条奇数修正适用于任意维数的模 4 覆盖。
- 六至九维模 4 下界提高到 **76、140、259、482**。对九维精确双覆盖，任一坐标的奇偶修复都满足 $m+|R|\ge529$。有一个至多 17 盒的修复就足以达到 512，但并未证明总能找到这样的修复。本节的九维下界为 **496**（已被附录 CD 改进）。

Lean：[共同支撑](Ternary/OakJoin.lean) · [奇数修正](Ternary/OakMatch.lean) · [四维定价](Ternary/OakTariff.lean) · [六维排除](Ternary/OakSix.lean) · [整数提升](Ternary/OakLift.lean) · [任意维定理](Ternary/OakActive.lean)。

## 两种切法必须在共同平面上相符（[附录 BY](paper/nettle.tex)）

四维模 4 覆盖满足 $613x_0+566x_1+472x_2+414x_3+368x_4\ge9786$，其中 $x_k$ 是恰有 $k$ 个双元素侧的盒数。在可能低于这一价格的 22 盒情形，单独检验每个方向后还剩两张候选表。一个方向上的三个截面必须同时取等；在共同的二维平面上交换切片顺序，另一方向的费用合计至少为 18，而原表只给出 15。

五至八维模 4 下界提高至 **41、75、138、255**，所以五维模 4 最小值也是 41。对精确双覆盖，若**全图至多八个活跃轴**，则直到十六维仍有 $m>2^d$。九维每一轴的奇偶修复均满足 $m+|R|\ge527$，存在一个至多 15 盒的修复就足以达到 512。本节的九维下界为 496。

Lean：[双向约束](Ternary/NettleVotes.lean) · [共同平面](Ternary/NettleCross.lean) · [排除](Ternary/NettleTransverse.lean) · [四维定价](Ternary/NettleBill.lean) · [提升与修复](Ternary/NettleLift.lean)。

## 放宽到模 4 后，四维最优覆盖仍然刚性（[附录 BX](paper/mallow.tex)）

假设每个点被覆盖的次数为 $2\bmod4$，允许出现 6、10 等高重数。**三维 11 盒、四维 21 盒仍然只能是精确双覆盖**，所以四维最优解仍恰有 14 个等价类。证明不预设总体积取等：若有超额，每个方向都必须有一个非精确切片。四维只剩 15 种候选秩分布，同一张支撑表不可能同时通过四个方向的检验。

由此得到四维模 4 定价 $9m+x_1\ge198$，五至八维模 4 下界为 **40、73、135、250**。对精确双覆盖，若**全图至多八个活跃轴**，则九、十、十一维至少有 **524、1036、2054** 盒，均超过 $2^d$。本节的九维下界为 496；存在一个至多 12 盒的奇偶修复就足以达到 512。

Lean：[模 4 切片](Ternary/MallowMass.lean) · [四维刚性](Ternary/MallowExact.lean) · [提升与修复](Ternary/MallowLift.lean)。

## 排除全部七种例外，突破旧定价上限（[附录 BW](paper/larch.tex)）

五维的两种剩余分布都必须有一个方向切出三个 22 盒截面。对 12 种低阶表分别选取**第一个**这样的方向，同时保留前面各方向的严格不等式，重建并联合检查同一张五维支撑计数表。这排除了最后两种分布，因此对任意五维精确双覆盖都有

$128m + 181x_0 + 122x_1 + 68x_2 + 24x_3 \ge 6622.$

六维下界从 76 提至 **77**；将五维费用不等式和六维下界同时保留，七维下界提高到 143，再加入低阶稀疏约束，八维和九维分别提高到 **266、496**（九维旧界为 489）。因此九维每个方向的奇偶修复满足 $m+|R|\ge523$，只要有一个方向能用至多 11 盒修复，就达到 512。十维至多八个活跃轴时至少 1033 盒。

Lean：[联合检验](Ternary/LarchOrder.lean) · [排除与下界](Ternary/LarchClose.lean) · [逐层证书](Ternary/LarchLift.lean) · [修复](Ternary/LarchTail.lean)。

## 五维联合重建（[附录 BV](paper/cedar.tex)）

五维 41 盒二重覆盖没有点盒且恰有三个单轴盒时，二阶盒数至少为 10。这里的阶数指双元素侧的个数，和混合覆盖中的普通盒数是不同参数。选定一个 22、22、22 切片组后，四维支撑表和四个有界整数就足以重建所有五维支撑计数。若五个方向都是 22、22、23，则十个三阶计数已决定整个表；将五个方向的必要下界逐项取最大值，补足余量后，没有一张表通过全部切片检查。到本附录为止，附录 BS 的五个候选秩分布只剩两种二阶盒数为 10 的情形。

Lean：[联合约束](Ternary/CedarRows.lean) · [重建](Ternary/CedarGate.lean) · [共同下界](Ternary/CedarJoin.lean) · [结论](Ternary/CedarFinish.lean)。

## 任意维匹配稳定性与五维切片（[附录 BU](paper/birch.tex)）

没有点盒，且恰有三个单轴盒时，令 `e = x₂ − 2(d−1)`。至多有 `e` 个单向选择，除至多 `2e` 个非中心轴外，每个非中心轴的二阶计数都集中在唯一的配对边上，且恰为 4。五维且 `x₂ ∈ {8,10}` 时只有 13 种候选低阶表，不断言都能实现。附录 BS 剩余的五种秩分布中，除 (8,14) 的一种均匀余量情形外，必有一个方向的三个切片同时为 22 盒。有非零中心边时，沿中心至少两个切片大于 22 盒。

Lean：[稳定性](Ternary/BirchStability.lean) · [切片](Ternary/BirchFaces.lean) · [13 种候选](Ternary/BirchGraph.lean) · [中心费用](Ternary/BirchCentre.lean)。

## 四维 22 盒的完整支撑分类（[附录 BT](paper/aster.tex)）

**恰有 23 种双元素侧支撑计数表、10 种秩分布**。支撑表按坐标置换分类，不是说盒族本身只有 23 个等价类。附录 BQ 的 33 种候选中，2 种违反空白轴对的费用约束，另 8 种会迫使同一二维平面上同一个计数既为正又为零。对剩下的 23 种，Lean 逐一检查了实际的 22 盒见证、全部 81 个点的覆盖次数和 16 项支撑计数。

Lean：[公共平面判据](Ternary/AsterProbe.lean) · [排除清单](Ternary/AsterTrim.lean) · [23 组见证](Ternary/AsterWitness.lean) · [精确分类](Ternary/AsterExact.lean)。

## 跨切片的两列交换（[附录 BS](paper/zinc.tex)）

**五维，不限盒数**：若没有点盒，且恰有三个盒子只有一个双元素侧，则 $3x_2+2x_3\ge52$，其中 $x_k$ 计恰有 $k$ 个双元素侧的盒子。旧估计为 48。若在 48 取等，十五个四维切片必须同时取等。比较相同盒子在两个不同方向上的计数，会迫使两个偶数相等且和为 2。

因此附录 BR 中的 $(10,9)$ 和 $(12,6)$ 均可排除，剩下 $(8,14),(8,16),(8,18),(10,11),(10,13)$ 五种。见 `Zinc.exchange`、`Zinc.no_lock`、`Zinc.rank_gap`、`Zinc.necessary`。

## 六维 76 盒假设下的七种五维切片（[附录 BR](paper/yarrow.tex)）

用 $x_k$ 表示恰有 $k$ 个双元素侧的盒数。所有四维覆盖都满足 $7x_0+6x_1+4x_2\ge46$。若六维有 76 盒覆盖，则 18 个五维切片中至少有一个是 41 盒最优覆盖，并满足 $(x_0,x_1)=(0,3)$，且

- $x_2=8$，$x_3=14,16,18$ 之一；
- $x_2=10$，$x_3=9,11,13$ 之一；
- $x_2=12$，$x_3=6$。

这个结论对实际切片成立，不只是对平均秩分布成立。**若**排除这七种分布，便有 $f(6)\ge77$ 和 $f(9)\ge493$；本附录的条件已在附录 BW 中全部解除。见 `Yarrow.necessary`、`Yarrow.six_if`、`Yarrow.nine_if`。

## 四维最优值多一盒时的支撑限制（[附录 BQ](paper/xylem.tex)）

四维恰好 22 个盒子时，同时检查四个方向的切片，按坐标置换至多剩 **33 种支撑表、12 种秩分布**。这是必要条件清单，并不声称每种都能实现。由此得到 8 条对盒数没有限制的四维不等式，并提升到五维。例如五维最优覆盖中，若 $x_i$ 表示有 $i$ 个双元素侧的盒数，则

$21x_0+42x_1+52x_2+40x_3\ge926.$

这就排除了三个候选前缀 $(0,3,12,4),(0,5,9,5),(0,3,14,1)$。见 `Xylem.near`、`Xylem.histograms`、`Xylem.rates` 和 `Xylem.cone5`。

## 交叉切片：三维十二盒的 13 种支撑表（[附录 BP](paper/wren.tex)）

三维、恰好 12 个盒子时，按坐标置换归类，双元素侧的支撑计数表恰有 **13 种**。这不是说覆盖本身只有 13 个等价类。每种都有 Lean 核验的实际覆盖见证。

单独看九张平面切片仍会误判：计数表 `00223104` 的三组切片都能找到真实平面覆盖，且满足支撑计数的和与上限，但它们无法同时来自一个三维覆盖。关键的任意维限制是：没有点盒时，一个方向上的计数若集中于一个字母，反向计数就不能出现 1。见 `Wren.one_forces_two`、`Wren.row_price`、`Wren.twelve`、`Wren.not_independent`。

## 任意维数的混合覆盖：二十三盒与严格十八盒（[附录 BO](paper/vale.tex)）

在 $n_A+2n_M=2$ 的混合覆盖中，若普通盒数 $|A|\le23$，则 $|A|+|M|\ge 2^d$；若 $1\le |A|\le18$，则 $|A|+|M|\ge 2^d+1$。掩码盒数和坐标维数均不受限制。

关键是把两种不同的取等信息结合起来。第一，真实覆盖中，同一双元素侧类的两个普通盒可以分别借用它们所经过的两张切片，投影后不需要额外的掩码颜色。第二，自由切片若要保留足够大的亏损，就会迫使另外两个切片都没有普通盒且掩码数取到下界。此时这两张切片各自只需一种颜色，使下一层的费用上界反而下降。

Lean：[复用与空切片](Ternary/ValePalette.lean) · [取等条件](Ternary/ValeBalance.lean) · [三种颜色](Ternary/ValeRoll.lean) · [主定理](Ternary/ValeFloor.lean)。

## 任意维数的混合覆盖：二十一盒与严格十六盒（[附录 BN](paper/umbra.tex)）

混合覆盖满足 $n_A+2n_M=2$，记普通盒数 $s=|A|$，掩码盒数 $m=|M|$。不再需要双元素侧类型稀疏：

- $s\le21$ 时有 $s+m\ge 2^d$。
- $1\le s\le16$ 时有 **$s+m\ge 2^d+1$**。十六盒可排除的不仅是亏损一个盒子，还包括恰好取等。

按一条轴上的侧大小把普通盒分成两组。每对跨组盒的共同标记费用至多是原上界的一半。对单元素侧较多的轴，用同一个最小双元素侧类同时限制三个固定切片，并将这一类投影后补到自由切片。由此即使自由切片本身不再是混合覆盖，也能控制它的亏损。

Lean：[跨组计数](Ternary/UmbraCut.lean) · [分段估计](Ternary/UmbraAllowance.lean) · [四个子问题](Ternary/UmbraRoll.lean) · [主结论](Ternary/UmbraFloor.lean)。

## 同一普通盒上的单元素侧频数（[附录 BM](paper/tide.tex)）

不限制维数、普通盒数或双元素侧类型。记 $f_i$ 为第 $i$ 轴的普通单元素侧数，$S_b$ 为普通盒 $b$ 取单元素侧的坐标集合，$R$ 为 $S_b$ 非空的普通盒数，$z$ 为所有坐标都取双元素侧的掩码盒数。对混合覆盖有

$$48(2^d+1-|A|-|M|-z)+9R\le\sum_{b:S_b\ne\varnothing}\frac{1}{|S_b|}\sum_{i\in S_b} f_i.$$

若右端至多 $9R$，则混合覆盖满足 $|A|+|M|\ge2^d$；若没有掩码，则有严格不等式。证明把偶数个星号的窗口所需的费用转给奇数个星号的邻窗，再按两个实际盒子共享的单元素侧位置分摊。Lean 用公分母表达上式，不依赖浮点数。

Lean：[相邻窗口](Ternary/TideFlow.lean) · [共同标记](Ternary/TideJoint.lean) · [分摊](Ternary/TideScale.lean) · [距离约束](Ternary/TidePressure.lean) · [总不等式](Ternary/TideAverage.lean)。

## 投影后的三组掩码（[附录 BL](paper/sail.tex)）

在任意维数，混合覆盖 $n_A+2n_M=2$ 满足以下任一条件，就有 $|A|+|M|\ge2^d$：

- 普通盒至多 **20** 个。
- 普通盒至多 **21** 个，且在有普通单元素侧的每个坐标上，普通盒都缺少至少一种双元素侧。下文称这个条件为“双元素侧类型稀疏”。
- 双元素侧类型稀疏，且没有普通盒在两个各自拥有至少 17 个普通单元素侧的坐标上同时取单元素侧。**此项不限制普通盒总数。**

关键是区分一次自由投影与连续多次自由投影。第一次投影的掩码可以按原来的三个字母分组。每组内互不相交，继续取任意固定切片都不会破坏这个性质。再做自由投影时不假定仍然只有三组。

Lean：[三组掩码](Ternary/SailPalette.lean) · [两次取整](Ternary/SailLimit.lean) · [二十盒定理](Ternary/SailSparse.lean) · [坐标限制](Ternary/SailNetwork.lean) · [不限盒数的定理](Ternary/Sail.lean)。

## 十九盒与切片间的距离约束（[附录 BK](paper/ray.tex)）

在任意维数，若混合覆盖满足 $n_A+2n_M=2$ 且 $|A|\le19$，则 $|A|+|M|\ge2^d$。这是普通盒数的界，不是维数的界。

关键步骤是为全双元素侧的十九盒族同时计算两笔账。若次低位为 1 的窗口数达到 $45\cdot 2^d/2$，按盒对距离求和，至少有 7 个坐标发生变化；把同一批盒对限制到各个切片再计数，却至多有 6 个这样的坐标。对一般混合覆盖，三个固定切片的联合上界还会迫使单元素侧全部同色，因而能把点重数条件传给自由切片。

Lean：[盒对距离](Ternary/RaySlack.lean) · [固定切片](Ternary/RayFaces.lean) · [坐标数矛盾](Ternary/RayOdd.lean) · [四路归纳](Ternary/RayLift.lean) · [同色结论](Ternary/RaySplit.lean) · [十九盒定理](Ternary/Ray.lean)。

## 不限盒数的距离估计与十八盒定理（[附录 BJ](paper/quartz.tex)）

任意维数的混合覆盖 $n_A+2n_M=2$ 满足

$$|A|\le18\quad\Longrightarrow\quad |A|+|M|\ge 2^D.$$

- **统一估计。** 只要普通盒列表在每个点的重数为偶数，令 $s=|A|$，$Q=2^{k+1}$，$k$ 为任意非负整数。标记窗口与半迹奇窗口的并集满足 $6Q\Omega(A)\le 2^D((k+3)Q-1+s)s$。它不要求所有盒子有共同的双元素侧坐标，也不限制重数上限。
- **整数盈余。** 即使投影后的掩码彼此重叠，只要补齐未计入上述并集的窗口，仍可用全双元素侧盒子的必然相交来争取额外半个单位的费用。沿缺少某种双元素侧的坐标逐层传递，足以排除十八盒亏损。
- **九维。** 若原猜想有九维反例，每轴至少需要 **73 个单元素侧**，比附录 BH 的 61 多 12 个。某轴恰好 73 个时，覆盖总价至少为 508。这没有把九维无条件下界提高到 512。

Lean：[星号线的三个相邻窗口](Ternary/QuartzNetwork.lean) · [任意规模估计](Ternary/QuartzEnergy.lean) · [整数盈余](Ternary/QuartzReserve.lean) · [四路归纳](Ternary/QuartzLift.lean) · [九维限制](Ternary/QuartzAxis.lean) · [十八盒定理](Ternary/Quartz.lean)。

## 十六盒、十七盒反例均已排除（[附录 BI](paper/peakmatch.tex)）

设 $D$ 维混合覆盖逐点满足 $n_A+2n_M=2$，普通盒数为 $s$，掩码数为 $m$。在任意维数下，

$$1\le s\le15\ \Longrightarrow\ s+m\ge2^D+1,\qquad s\le17\ \Longrightarrow\ s+m\ge2^D.$$

这排除了十六个普通盒恰好亏损一个盒子的情形。关键是，任意两个恰用 $2^d$ 个盒子的 $d$ 维分割，都能将实际相交的盒子一一配对。如果某坐标上的两个空普通切片都恰好取等，每个在另一个切片出现的缺字母掩码都要占用一个对应的单元素侧掩码。这与总价亏损、第三个切片不亏损矛盾。再对每个坐标同时使用切片盈余与奇偶估计，即使各普通盒的单元素侧字母不同，也能排除剩余分布。

Lean：[匹配定理](Ternary/PeakMate.lean) · [两个切片](Ternary/PeakFaces.lean) · [不限盒数的盈余估计](Ternary/PeakReserve.lean) · [共同支撑](Ternary/PeakSupport.lean) · [数值筛选](Ternary/PeakTable.lean) · [十七盒定理](Ternary/PeakMatch.lean)。

## 十五盒定理与十六盒单位亏损的必要条件（[附录 BH](paper/opal.tex)）

设 $D$ 维混合覆盖逐点满足 $n_A+2n_M=2$，$s=|A|$ 为普通盒数，$m=|M|$ 为掩码数。无论掩码怎样补全，均有：

$s\le15\ \Longrightarrow\ s+m\ge2^D,\qquad s\le16\ \Longrightarrow\ s+m\ge2^D-1.$

- **十五盒。** 特别排除了 $(D,s,m)=(13,15,8176)$。唯一危险的非纯双元素侧分布有三个单元素侧，三个固定切片各有九个普通盒。要有亏损，三个切片必须同时取等，同一类的四个投影盒还必须没有共同标记。然而其中一个九盒切片取等就强制这四个投影盒全部由双元素侧组成，任意两个在某个点相交。
- **十六盒。** 若普通盒数至多十六的最低维反例出现在 $D\ge15$，则每轴或全是双元素侧，或所有普通盒共用同一个单元素侧。至少有一个这样的共同单元素侧轴，其三个固定切片都恰好花费 $2^{D-1}$，这一轴恰有 $2^{D-1}-18$ 个掩码使用单元素侧。这未排除单位亏损。
- **任意盒数。** 对长度 $l$ 的任意偶重数列表，取 $R_k=17(3/2)^k\ge l$，则 $72\Omega/2^D+3\min(4l,8(R_k-l))\le(88+12k)l$。按侧的类型和字母分别统计奇偶性，并保留同类重复标记造成的损失，得到九维原猜想的反例在**每个坐标上至少有 61 个单元素侧**。若某轴恰有 61 个，盒数只能是 509、510 或 511；该轴的修正项 $\Gamma_i\le1333$。

Lean：[十五盒定理](Ternary/Opal.lean) · [分类奇偶约束](Ternary/OpalResidue.lean) · [支撑交叠](Ternary/OpalCollision.lean) · [等比分段法](Ternary/OpalScale.lean) · [不限盒数的轴估计](Ternary/OpalAxis.lean) · [十六盒亏损上限](Ternary/OpalGap.lean)。

## 十三盒与十四盒的有限判定（[附录 BG](paper/nova.tex)）

**两组混合覆盖都不存在：** 十一维的 13 个普通盒加 2034 个掩码，以及十二维的 14 个普通盒加 4081 个掩码。更一般地，若普通盒列表 $A$ 和掩码列表 $M$ 逐点满足 $n_A+2n_M=2$，则

$$s=|A|\le14\quad\Longrightarrow\quad s+|M|\ge 2^D.$$

- **四个投影联合计费。** 令 $\Omega$ 统计普通盒有奇数交叠或总交叠的第二个二进制位为 1 的窗口，每窗最多计一次。沿一轴分成三个固定字母切片和单元素侧投影，避免为同一单元素侧窗口重复付费。结合父子切片的共同支撑约束，排除变化轴上至少三个单元素侧的情形。恰有两个时可以合并；全部为双元素侧时用偶数星号窗口排除。
- **任意盒数。** 对任意逐点偶重数列表，设长度为 $l$，取 $R_k=10(3/2)^k\ge l$。新界为 $24\Omega/2^D+\min(4l,8(R_k-l))\le(4k+25)l$。应用于单元素侧投影，得到九维原猜想的反例若存在，**每个坐标至少有 60 个单元素侧**。这不等于证明了 $f(9)\ge512$。

Lean：[两组判定与任意维十四盒下界](Ternary/Nova.lean) · [窗口计费](Ternary/NovaCoverBase.lean) · [严格估计](Ternary/NovaRate.lean) · [等比分段递归](Ternary/NovaScale.lean) · [九维必要条件](Ternary/NovaGlobal.lean)。

## 排除十一盒、十二盒反例（[附录 BF](paper/mint.tex)）

**九维中不存在 11 个普通盒与 500 个掩码组成的混合覆盖。** 设普通盒重数加两倍掩码重数逐点等于 2，$s$ 为普通盒数、$m$ 为掩码数、$N=2^D$。现已证明任意维数下

$$s\le12\quad\Longrightarrow\quad s+m\ge N.$$

- **十一盒。** 结合四盒共同标记数与六盒的三个切片，把 $\beta/N$ 的上界从 $25/2$ 降到 $95/8$。代入九维，任何上述覆盖都必须满足 $6144\le\beta\le6080$，矛盾。六盒界 $21/4$ 有取等例。
- **十二盒。** 反例的每个三色轴都只能使用双元素侧。父窗口与子切片联合定价，把上界压至 $207/16<13$。关键是给八盒子问题同时保留三条费用不等式，而非把每个切片的最坏情形相加。
- **十三、十四盒。** 反例都只能恰少一个盒子。排除普通盒数至多十四的所有反例，等价于排除两个混合实例 $(D,s,m)=(11,13,2034),(12,14,4081)$。两者现均由附录 BG 排除。
- **任意盒数。** 对每个逐点偶重数的列表 $L$，若 $|L|\le2^k$，则 $2\beta(L)\le N(k+1)|L|$。在 $D\ge180$ 且 $s+m\le N$ 时，把共同标记数上界 $U_P\le (1+32/2^{\lfloor D/45\rfloor})(s+m)^2$ 的适用范围扩大到 $s\le2^{\lfloor2D/5\rfloor}$。

Lean：[九维判定](Ternary/MintEleven.lean) · [十二盒下界](Ternary/MintTwelve.lean) · [联合递归](Ternary/MintChain.lean) · [十三、十四盒归约](Ternary/Mint.lean) · [不限规模的估计](Ternary/MintEntropy.lean)。

## 十盒下界与十一盒的有限判据（[附录 BE](paper/lime.tex)）

设混合覆盖包含 $s$ 个普通盒和 $m$ 个掩码，逐点满足普通重数加两倍掩码重数等于 2。记 $N=2^D$，$n=s+m$。

**任意维数、任意掩码数，若 $s\le10$，则 $n\ge N$。** 八盒有两条证明。一条从相交图的三角形出发，迫使某一轴全部使用双元素侧，再得到 $54N/2\le3\beta\le53N/2$ 的矛盾。另一条只用逐点偶重数：无三色轴时用正负号消去偶数交量，有三色轴时同时递归三个固定字母切片和单元素侧投影。九盒、十盒的 $\beta/N$ 上界分别是 $39/4,43/4$，均比少一盒所需的门槛低 $1/4$。

**十一盒的全维问题等价于一个有限问题**：九维是否存在恰好 11 个普通盒、500 个掩码的混合覆盖？维数较高的例外必能沿固定字母切片降维，较低的例外可补充分区掩码升维。等价性已经形式化，附录 BF 进一步排除了这一实例。它不是原始九维纯普通盒问题。

若 $n\le N$ 且 $s\le2^{\lfloor2D/17\rfloor}$，所有三坐标前缀同时满足 $U_P-n^2\le32n^2/2^{\lfloor5D/17\rfloor}$。与附录 BD 的稀疏区间相比，误差指数至少提高五倍。还可放宽到 $s\le2^{\lfloor2D/9\rfloor}$，相应指数为 $\lfloor D/45\rfloor$。这些估计尚不能一般性地排除单位缺口。

Lean：[十盒与十一盒判据](Ternary/Lime.lean) · [八盒相交图证明](Ternary/LimeNine.lean) · [偶重递归](Ternary/LimeRate.lean) · [整数证书](Ternary/LimeTable.lean) · [球面计数](Ternary/LimeEnergy.lean)。

## 七盒降维与远距离掩码的共同标记（[附录 BD](paper/kite.tex)）

令 $D$ 为总维数，$s=|A|$ 为普通盒数，$m=|M|$ 为掩码数，$n=s+m$。每个点满足普通盒覆盖次数加上掩码覆盖次数的两倍恰为 2。

**无条件七盒定理：对任意维数，只要 $s\le7$，就有 $n\ge2^D$，掩码数量和形状均不受限。** 关键是把低一维的假设换成当前覆盖的切片价格。若七盒反例存在，就有一个固定字母切片仍是反例，且普通盒数没有增加。反复降维即得矛盾。这里的 7 指普通盒数量，非维数。

**同时控制所有前缀：** 若 $n\le2^D$，令 $j=\lfloor D/17\rfloor\ge3$，则

$$s\le 2^{2j}\quad\Longrightarrow\quad n^2\le U_P\le(1+2048\cdot 2^{-j})n^2.$$

这一估计不要求覆盖最优。证明先以普通盒的实际相交边数控制所有掩码的共同标记次数，再把同一窗口上留下的掩码编码成三元码。对最优覆盖的远距离盒对，按冲突集合分组还可把每组系数降到 $11/12$，共同双元素侧支撑时降到 $3/4$。

若 $D\ge204$、只差一个盒子、保留掩码列表 $W$ 满足 $n\le c|W|$，且 $2U_W>3c^2|W|^2$，则 $s>2^{2j}$。尚不能排除普通盒较多或归一化超额较小的全部单盒亏损情形。

Lean：[任意维七盒定理](Ternary/KiteEight.lean) · [切片条件](Ternary/KiteLocal.lean) · [变化轴数](Ternary/KiteCoreRank.lean) · [远距离冲突](Ternary/KiteFar.lean) · [稀疏上界](Ternary/KiteSparse.lean) · [删除后的判据](Ternary/Kite.lean)。

## 合并、降维与只剩掩码的集中（[附录 BC](paper/jade.tex)）

取 $D=d+3$，$T=2^d$，普通盒数 $s=|A|$，掩码数 $m=|M|$，$n=s+m$。设低一维混合下界成立，$U$ 是三轴前缀对应的有序盒对共同标记数（含对角项）。若 $n<8T$，则对每个满足 $ks\ge8T$、$d\ge13k^2$ 的正整数 $k$，

$$k(U-n^2)\ge 2^{\lfloor d/4\rfloor}T.$$

因此在普通盒数占目标价格固定正比例时，即使只差一个盒子，所需的**加性**超额也比附录 BB 的常数倍 $T$ 多一个指数因子。这不是 $U/n^2$ 的指数下界。

- 先使维数、总价、掩码数依次最小。全维共同标记且只差一轴的盒对构成匹配，端点都是相交的普通盒。两轴上任取三格可做一次降维，同时对每种相同尾盒作最省的三格编码。不同切片可分别合并，节省额直接提高定价门槛。
- 三维混合覆盖只要含普通盒就至少花费 9。逐尾点应用这一严格不等式，得到 $9(U-n^2+g^2)\ge9gT+2\sum_{b\in A}2^{p_b}$，其中 $g=8T-n$，$p_b$ 为尾部双元素侧数。
- 若 $g\ge1$、$8T\le k(s+4g)$，且 $9(U-n^2+g^2)<9gT+2\cdot2^{\lfloor d/4\rfloor}s$，则去掉全部普通盒、所有 $2p_b\le d$ 的窄掩码和至多 $g+\lfloor s/4\rfloor$ 个额外掩码后，剩余 $w\ge g+\lceil s/4\rceil$ 个掩码仍要求 $2U_W\ge (1+1/(256k))^{\lfloor d/(4k+1)\rfloor}w^2$。固定 $k$ 时这是指数集中。尚不能证明远距离盒对必然能合并，也未排除普通盒稀疏的全部情形。

Lean：[选择最低维见证](Ternary/JadeTight.lean) · [匹配](Ternary/JadeDist.lean) · [切片](Ternary/JadeSlice.lean) · [三格降维](Ternary/JadeDiagBank.lean) · [掩码集中](Ternary/Jade.lean) · [稠密情形的全价判据](Ternary/JadeDense.lean)。

## 共同标记数的上界与单盒亏损（[附录 BB](paper/iris.tex)）

设 $D=d+3$，$T=2^d$，混合覆盖价格为 $n$。在三轴前缀 $P$ 上，$U_P=\sum_x q(x)^2$ 是有序盒对共同标记的尾窗数，含对角项。下文省略前缀下标。

- **比较全部前缀。** 对任意盒族，[任意两个前缀](Ternary/IrisEnergy.lean)均满足 $U_P\le8U_{P'}$。在 $D=13j$ 维有价格比从上方趋于一的[真实普通双覆盖](Ternary/IrisBarrier.lean)，每个前缀都满足 $8U_P\ge2^j n^2$。这不是原猜想的反例。若不要求最低维，则排除所有具有此类指数集中且只差一个盒子的反例，与原猜想等价。
- **两类上界。** [实际点覆盖容量](Ternary/IrisPointZero.lean)折算为按双元素侧支撑差异加权的预算，并扣除不能共同标记的有向费用。[冲突集合计数](Ternary/IrisDistBall.lean)给出 $U\le54T\sum_b N_b$，其中 $N_b$ 为与尾盒 $b$ 有共同标记的尾盒所产生的不同单元素异色冲突位置集合数。两者都允许投影重合，不用低维假设。
- **只差一个盒子。** 假设上一维混合下界成立，$n=8T-g$，$g\ge1$。每个前缀都必须有 $U+1\ge n^2+cT$。[第一位奇偶传递](Ternary/IrisGap.lean)给出 $d>0$ 时 $c=2$、$d\ge300$ 时 $c=2.5$；[第二位传递](Ternary/IrisLimit.lean)将 $d\ge10240$ 时的系数提高到 $2.9$，一般有限估计的系数趋于 $3$。附录 BA 对 $g=1$ 的超额要求为 $3d$。
- **删除异常盒仍须集中。** 保留上一维假设。删去全部尾部双元素侧数不超过 $d/2$ 的盒子，再任意删除至多 $g$ 个剩余盒子。若 $d>0$，则剩余数 $w\ge2g$。若 $(8k+4)g\ge8T$，$k$ 为正整数，则[剩余共同标记数](Ternary/IrisTrim.lean)仍满足 $2U_W/w^2\ge(1+1/(256k))^{\lfloor d/(4k+1)\rfloor}$。[联合判据](Ternary/IrisWitness.lean)只用剩余盒对的冲突集合即可检验该条件。

尚未证明每个最低维混合反例必有前缀满足全额补偿条件。

## 任意前缀的短缺量和共同标记（[附录 BA](paper/halo.tex)）

设总维数 $D=d+3$，$T=2^d$，混合覆盖的价格为 $n=|A|+|M|$，目标为 $8T$。任选三个轴作前缀。$q(x)$ 为尾迹为奇数的盒数，普通盒和掩码都计入。

- **任意前缀，不需要低维假设。** 对前缀的 27 条线，各取沿线方向为单元素侧、横向经过该线的普通盒，只保留尾部。$E$ 为这 27 个列表中实际相交的无序尾盒对数之和，$\alpha$ 为普通盒的前缀单元素侧总数。[逐线计价](Ternary/HaloSum.lean)给出 $9\sum_x(7-q(x))_+\le TE$ 及 $81T+2\alpha\le12n+E$。若 $15T+E\le2\alpha$，就达到全价。另一个[逐窗切割判据](Ternary/HaloLift.lean)直接使用原盒的实际交集，允许不同窗口采用不同的二分。
- **固定比例亏损的代价。** 下文假定低一维混合下界成立（最低维反例必满足）。令 $U=\sum_x q(x)^2$，即有序盒对共同标记的窗口总数，包含对角项。[任意正整数 $k$ 的定理](Ternary/HaloScale.lean)：若 $n/(8T)\le1-1/(12k+4)$，则每个前缀都有 $2U/n^2\ge(1+1/(256k))^{\lfloor d/(4k+1)\rfloor}$。特别地，[专用常数](Ternary/HaloExponential.lean)给出：若有一个前缀满足 $4U/n^2<(2001/2000)^{\lfloor d/333\rfloor}$，则严格超过 **99.9%**。该条件尚未普遍证明；固定比例结论也不能排除只差一个盒子的情形。
- **与上轮比较。** 在原来的三个共同双元素轴假设下，[新截断估计](Ternary/HaloClip.lean)的渐近下界由 $159/160$ 提高到 $891/896\approx99.442\%$。去掉共同轴假设后，若 $d\ge65536$ 且逐窗切割的加权净费用满足附录 BA 的预算，则达到 **99.5%**。这些不是任意维数的无条件百分比下界。

## 同一覆盖的窗口兼容性（[附录 AZ](paper/gale.tex)）

设总维数为 $d+3$，$T=2^d$，混合覆盖中普通盒和掩码各按一次计价，总数为 $n$。先假定所有普通盒在选定的三个前缀轴上均为双元素侧，掩码任意。

- **排除极限混合。** 若每窗的 AY 统计量 $(i,a)$ 都满足 $3i+2a=45$，则 $n\ge8T$，不需要低维假设。因此只用 $(7,12)$ 与 $(9,9)$ 的任何比例都不能给出反例。关键是[同一轴上的三个子窗](Ternary/GaleSib.lean)必须同时承接普通盒与掩码的标记。[逐窗证明](Ternary/GaleLocal.lean)及[跨窗结算](Ternary/GaleGlobal.lean)给出含复用次数的全价充分条件 $J\le2TE$。
- **突破 97.5%。** 假设低一维混合下界成立（最低维反例必满足）。[统一界](Ternary/GaleUniform.lean)为 $71n\ge555T$，达到目标的 $555/568\approx97.7113\%$。[体积截断界](Ternary/GaleLimit.lean)在 $d\ge40000$ 时达到 99%，显式下界趋于 99.375%。这是下界的极限，不是实际最优值。
- **任意前缀。** 不再要求普通盒形状一致，令 $D=\sum_x(7-q(x))_+$，其中 $q$ 计全部奇尾迹。保留低一维假设时有[一般协方差界](Ternary/GaleGeneral.lean)。当 $d\ge65536$ 且 $D\le4^d$ 时达到 97.75%；[外部盒费用](Ternary/Gale.lean)给出可直接核对的充分条件。另有按[同色实际相交对](Ternary/GaleLift.lean)计价的独立全价判据。

还不能保证每个最低维混合反例都存在满足全价补偿门槛的前缀。以上比例并非原始 $f(d)$ 的无条件下界。

## 一般外部盒族的联合补全费用（[附录 AY](paper/flare.tex)）

在 $d+3$ 维的混合覆盖 $(A+S,M)$ 中，普通盒子族 $A$ 的前三轴都是双元素侧。外部普通盒 $S$ 和掩码 $M$ 任意。记 $T=2^d$，$n=|A|+|S|+|M|$，$v_b$ 是前三轴体积，$k_b$ 是尾部双元素侧数，$c(S)=\sum_{b\in S}v_b$。

- **逐窗选择。** [两个方向联合定价](Ternary/FlareTurn.lean)，每个尾窗可独立选取三种方向组合中费用最低的一种。在两个选定方向都是双元素侧的掩码不收费。对外部盒可按组使用[同点与相邻点的实际交叠](Ternary/FlareFlux.lean)，不再要求各前缀点的普通盒重数为偶数。另可用[任意同奇偶补全](Ternary/FlareCutLedger.lean)，无需真实划分单覆盖区域。
- **完全消去掩码体积。** 在 27 个前缀点分别统计所有普通尾盒的相交对数，合计为 $e$。令 $F=\sum_{b\in S}(24-3v_b)k_b$。无归纳假设的[联合补偿定理](Ternary/FlareBalance.lean)给出 $384T\le32|A|+48|M|+2e+23c(S)+F$。特别地，若 $S$ 为空，$e\le8|A|$ 即可得到 $n\ge8T$，掩码完全任意。
- **最低维反例。** 若 $S$ 均为点前缀，且其尾部双元素侧数平均不超过一，设 $f$ 为三个前缀侧均为双元素侧的掩码数。只要 $d+2$ 维混合下界成立，就有 [$5n\ge39T+f$](Ternary/Flare.lean)，达到目标的 **97.5%**。若 $|A|+3f\ge3T$ 或 $e\le8|A|+2|S|$，则直接达到目标，无需低维假设。一般前缀的结果见[逐窗合并](Ternary/FlarePool.lean)和[全局求和](Ternary/FlareRates.lean)。
- **方法限制。** 当 $S$ 为空时，仅保留逐窗的两个统计量和切片总预算，所得松弛的最优值恰为 $39/5$。两个[实际可达的窗口](Ternary/FlareLimit.lean)分别给出 $(7,12)$ 和 $(9,9)$。以 $3:2$ 混合是松弛的证据，不是同一覆盖中的反例。

尚未证明对每个假设的最低维反例，都能找到满足某一补偿门槛的三轴前缀和普通子族。

## 活跃数可变的九实例归约与全局费用（[附录 AX](paper/ember.tex)）

混合覆盖满足 $n_{A+S}+2n_M=2$，普通盒和掩码各计一个盒子。在 $d+3$ 维选取普通盒子子族 $A$，要求前三轴均为双元素侧。剩余普通盒 $S$ 和掩码 $M$ 不限。记 $T=2^d$，$c$ 为前三轴体积之和。

- **九实例归约。** 在尾点 $x$ 有 $h(x)\le6$ 个活跃的 $A$ 盒。设 $L=\sum_x(6-h(x))$。若 $d$ 维混合下界成立，则 [九个投影修复后](Ternary/EmberNine.lean) 有 $9T\le |A|+c(S)+c(M)+(4+9\max(d-1,0))L$。另有按空格和普通盒超额分别计费的精确版本。两项局部上界在[同一个四维覆盖](Ternary/EmberWitness.lean)上同时取等。
- **无归纳假设的窗口法。** 设外部普通盒 $b$ 的前三轴体积为 $v_b$，尾部双元素侧数为 $k_b$。令 $Q=\sum_{b\in S}v_b(2+k_b)+2c(M)$，则 [用模四余数计费](Ternary/EmberPatternMain.lean) 得 $2|A|+Q\ge18T$，$Q\ge6T$。特别地，若 $S$ 为空且掩码前三轴均为单点，则 $|A|+|M|\ge9T$，超过目标 $8T$。结论还可[扩展到更宽的前缀](Ternary/EmberPattern.lean)。
- **交叠补偿。** 在每个前缀点可分别使用[盒子计数、交叠图或单覆盖区域的补全费用](Ternary/EmberLedger.lean)。当 $S,M$ 都是点前缀，且每点的 $S$ 重数为零或二时，若 27 个前缀点上 $S$ 的尾盒交叠边数之和不超过 $2|S|+3T$，则[达到原目标](Ternary/EmberJoint.lean)，不需要限制尾部双元素侧的数量。
- **最低维反例。** 在 $d+1$ 维的最低维混合反例中，若比目标少 $g$ 个盒子，按一个坐标上的双元素侧活跃重数 $q$ 统计尾点数 $N_q$，掩码计两次，则 $d\ge1$ 时必须满足 [$2^d+g\le2dN_1+(4d-2)N_2$](Ternary/EmberAxisComplement.lean)。任何混合反例都至少有[七个普通盒](Ternary/EmberLiftSeven.lean)，且 $d$ 维混合反例可转为 [$2^d$ 维普通反例](Ternary/EmberLift.lean)。

尚未证明任意混合覆盖都能选出费用足够低的前缀与子族。上述反例均为假设存在时的必要条件，没有构造出原猜想的反例。

## 支撑估计的最小反例与精确补全（[附录 AW](paper/dawn.tex)）

**被否定的是附录 AV 的辅助估计，不是原猜想。** 设 $C$ 中各点的覆盖次数至多二，单覆盖区域为空或一个盒子，$b(C)$ 是与双覆盖区域相交于奇数个点的窗口数。

- **不可分反例。** 以三个数字表示三轴各自遗漏的字母。取 $C=(112,120,002,021,211)$，根盒 $v=200$。它满足 [AV 的全部必要条件](Ternary/DawnFind.lean)，却有 $b(C)=34>32$。加回根盒后仍有 $42>40$，且漏掉了点 $(2,2,2)$。
- **最小性。** [二维及以下](Ternary/DawnFindSmall.lean)与[任意维至多四盒](Ternary/DawnDimSmall.lean)的所有非空有根族都满足原估计。对不可分族，若加上根盒后有 $w$ 个非恒定坐标，其中 $b_3$ 个坐标的侧向量在二元域上秩为 3，则 [盒数至少为 $1+w+b_3$](Ternary/DawnDimRank.lean)。五盒反例的每个非恒定坐标都必须是[三种侧各出现两次](Ternary/DawnFindFive.lean)。
- **不只是小维异常。** [宽度 $j\ge3$ 的扭转循环](Ternary/DawnOpen.lean)去掉指定根盒前后都违反该估计。对一般有根族，[反复替换盒子](Ternary/DawnAmplify.lean)给出 $d=5s,\ n=8s+1,\ 16b=139s\,2^d$。因此 $b\le(n+K)2^d$ 对任何固定常数 $K$ 都不能普遍成立。这里不主张反复替换后的族仍不可分。
- **回到原猜想。** 把上述五盒各自与任意剩余 $r$ 维的划分相乘，五种划分可不同。允许新增盒子任意跨区时，[精确补全费用](Ternary/DawnSeal.lean)仍是 $2^r+3f(r)$；这种铺满其余坐标的结构不能出现在最低维反例中。
- **混合覆盖归约。** 对所有维数的原猜想[等价于](Ternary/DawnMix.lean)：只要 $n_S+2n_M=2$，便有 $|S|+|M|\ge2^d$。在三轴前缀均为双元素侧、每个尾点恰有六个活跃前缀时，可[投影为九个低维混合覆盖](Ternary/DawnNine.lean)，不需要六个前缀固定。另有[实际交叠图的三角形定价](Ternary/DawnCut.lean)：若图无三角形且平均度至多 6，则原猜想成立。

## 任意维下界、构造与单盒归约（[附录 AV](paper/comet.tex)）

- **无条件下界。** [重新定价](Ternary/CometPeak.lean)和[离散包络](Ternary/CometEnvelope.lean)给出 [comet_bound](Ternary/CometBound.lean)。与附录 J 交叉相乘的差是 $9d+351$，取整前对所有维数都更强。它没有改变九维的最优已证下界。
- **无条件上界与构造的限制。** $k\ge2$、$d\ge2^k$ 时，[改变循环宽度](Ternary/CometBuildUpper.lean)给出 $f(d)\le(1+1/(2k-3))2^d$。反向地，$k\ge1$、$d\le2^k$ 时，从双份划分出发的[任意循环宽度序列](Ternary/CometBuild.lean)都要多于 $(1+1/(2k+1))2^d$ 个盒子。这一下限只适用于该构造族。
- **直接检查实际交叠。** 把原立方体里交叠的盒子出现次数两两连边，设边数为 $e$。无条件有 [$m+e\ge3\cdot2^d$](Ternary/CometIndJoint.lean)。平均度至多 4 就能推出原猜想。另有按[二染色逐窗扣减](Ternary/CometIndRebate.lean)的判据。
- **单盒归约。** 若存在 $m\le2^d$ 的双覆盖，则在同维能找到一个[不可再分的局部盒族](Ternary/CometCore.lean)，各点覆盖次数至多二，恰覆盖一次的区域正好是一个盒子。其每个大小至少二的真子族都不具有这一性质，单覆盖区域也不为空。对任意真子族 $A$，若单覆盖区域能分成 $u<|A|$ 个盒子，则必须有 $e(A)+u>|A|$，而双覆盖区域与之相交于奇数个点的窗口必须多于 $(|A|-u)2^d$ 个。归约可能引入新盒子，附录 AW 证明这些条件可以同时成立。
- **联合奇偶补全。** [任意维的递归判据](Ternary/CometPlaneExact.lean)对纯奇偶表示充要。一个三轴掩码的四个平面分别计价共得 4，联合实现至少要 5 盒。[固定单元素侧的四维补全](Ternary/CometPlaneWitness.lean)最少要 33 盒，旧下界为 32。这不是对 $f(4)=21$ 的修订。

## 轻窗口定价、隐藏矩形与实际盒对（[附录 AU](paper/beacon.tex)）

- **统一界。** 在五轴上限下，排除 250 洞等临界情形后得到 [Lean 定理](Ternary/BeaconTightFinal.lean) $101m>92\cdot2^d$。这里不限制分量个数、跨块箭头和活跃状态。
- **触发线不足时。** 只向轻窗口的普通端点收费，净收益 $(u-t)/4^d$ 达到 $1/19$ 即可推出 $m>2^d$，不再有三个分量的限制。每个实际盒子的奇标记单独计价：若两个参与分量中每盒在每个分量至少有一个单元素侧，门槛进一步降至 $23/440$。见[轻端点](Ternary/BeaconUniform.lean)和[逐盒乘积](Ternary/BeaconRate.lean)。
- **5% 时的两个选择。** 在同一上限下，若净收益达到 $1/20$，下列二者任一足够：(1) 某组三轴上每个 64 窗口区块的加权八循环数平均至少 $24/205$，则 $m>2^d$；(2) 令 $F_b$ 为盒 $b$ 在各分量中双元素侧数超过三的最大正部，若 $5\sum_bF_b\le2m$，则 $m\ge2^d$。见[隐藏矩形](Ternary/BeaconSparseCycles.lean)、[实际盒子超额](Ternary/BeaconMix.lean)与[统一补偿条件](Ternary/BeaconPooled.lean)。没有触发线时，八循环平均数达到 $96/41$ 也足够。
- **任意维、无分量上限。** 每个正窗口的共同标记盒子形成完全图，每个非平凡切割至少有 $N-1$ 条跨边。这给出[顶点与边费用的全局不等式](Ternary/BeaconInventory.lean)和[整数判据](Ternary/BeaconPrice.lean)。另有[自适应切片的七种联合奇偶约束](Ternary/BeaconCutWitness.lean)：一个指定可见盒族的三维补全下界由 12 提高到 16，且可达到。512 种合法平面掩码均有 [Lean 核验的最短矩形分解](Ternary/BeaconSparseTable.lean)。
- **逻辑边界。** 全局计数不等式无条件成立于各自标明的范围，但尚未证明其右端费用总能被盈余抵消。原猜想及完整五轴情形均未解决。

## 多个五轴分量的联合奇偶定价（[附录 AT](paper/aurora.tex)）

- **不要求各块独立。** 在五轴上限下，只数曾出现过金线的不同分量，记个数为 $r$。逐窗记录其中无星号的分量数和这些分量合计的星号数，给所有方向统一定价，未使用的窗口退回相应费用。若 $r\le2$，则 $37748736m>34395347\cdot2^d$；这包括上限成立且 $d\le14$ 的情形。见[联合定价](Ternary/AuroraTable.lean)、[双分量界](Ternary/AuroraRatio.lean)和[任意分量数的统一界](Ternary/AuroraTightFinal.lean)。
- **触发线门槛。** 令 $t$ 为所选触发线数，$u$ 为它们普通替换的并集大小。若 $(u-t)/4^d\ge(11-(538/1024)^r)/190$，则 $m>2^d$。新门槛恰在 $r\le3$ 时低于 $2/35$。这是充分条件，不是对触发线数量的无条件估计。见[奇偶切换](Ternary/AuroraSwitch.lean)。
- **触发不足时。** 由可见单元素侧的颜色奇偶性，逐窗确定必重集合，与普通替换取并集，只收一次费用。另可在任意多条轴上同时限制普通字母。若删去这些轴后每个原分量至多余四轴，则即使原分量超过五轴，也有 $\sum_b2^{p_S(b)}\ge3^{|S|}(2^{d-|S|}+1)$，其中 $p_S(b)$ 是盒 $b$ 在所选轴中的双元素侧数。在五轴上限下，任一轴的单元素侧数 $k_i$ 满足 $459k_i\ge582\cdot2^{d-1}$ 即可推出 $m>2^d$，无需触发线。见[多轴限制](Ternary/AuroraDenseFinal.lean)、[改进门槛](Ternary/AuroraCut.lean)、[联合补偿](Ternary/AuroraJoint.lean)。
- **仍缺的一步。** 尚未证明在多个分量同时参与、触发线不足且单元素侧密度处于中间范围时，可用盈余总能补足费用。

## 触发线密度与低费补偿（[附录 AS](paper/surge.tex)）

- **确有亏损岛，但触发线不够。** 六维 183 盒例子有真实的五轴亏损岛。固定它的 15 个可见尾盒，允许任意着色和不可见补全。在五轴上限下，[全部触发线](Ternary/SurgeOpt.lean)只有 18 条，任意选择都满足 $u=3t$，故 $\max(u-t)=36$，低于所需的 235。该例不满足 $m<2^d$，不是原猜想的反例。
- **不靠触发线也能付清。** 每条线上保留实际付款减去需求的差额 $\Pi_\ell$，它不占用点上退款。上述整族有 [532 条可单独核算的线](Ternary/SurgeExact.lean)，每条至少多付 36，另有 12 的高价补贴。覆盖全部高低费用后至少还剩 **13632**。
- **可见盒少时的判据。** 令 $d=n+1$，$k$ 为首轴用单元素侧的盒数。[不限制分量大小](Ternary/SurgeAny.lean)时，$dk\le2^d$ 已足以推出 $m\ge2^d$。若各分量至多五轴且首轴没有指向其他轴的箭头，[更强的判据](Ternary/SurgeSink.lean)为 $11(n+3)k\le48\cdot2^n$，结论是 $m>2^d$；六维包括任意 $k\le17$ 的此类补全。
- **合并补偿。** [桥臂奇偶性](Ternary/SurgeLowParity.lean)排除两个平滑溢价中心共用同一四度端点；[联合判据](Ternary/SurgeJoint.lean)同时计算 $u-t$、全线差额和低费退款。它不要求触发线族非空，但尚不能保证对所有覆盖成立。
- **统一下界。** [排除 230 洞的紧临界行型](Ternary/SurgeTightSkip.lean)得到[一般五轴界](Ternary/SurgeTightPeak.lean) $214/235$；[奇偶窗口计数](Ternary/SurgePayGrid.lean)给出至多一个五轴分量时的 $353/384$。两条均不假设各分量独立。

## 不同色补全、相邻重窗与全部费用（附录 AR）

- **去掉同色假设。** 固定附录 AQ 的 25 个可见尾盒的多重集。单元素前缀可以任意着色，不可见盒子可以任意补全，只要求得到精确双覆盖。若强连通分量至多五轴，则原来 135 个触发位置中的每一个，都在三个相邻切片中产生至少两个重窗。因此**任意两个**切片合计至少 135 个，三个合计至少 **270** 个。不是说某个指定的切片单独必有 135 个。[完整定理](Ternary/PrismJoint.lean) · [任意着色的实现](Ternary/PrismPaint.lean)
- **付清这类补全的全部费用。** [全局计数](Ternary/PrismSix.lean)给出 $11\sum D'+36H+36W\le36\cdot4^d$，其中 $H$ 为重窗数，$W$ 为高费中心数。在上述六维补全中，总费用最多 12521；切片外重窗提供至少 14580，余量至少 **2059**。不需要再使用重窗超过四的盈余。即使不限制分量大小，[30 个不同尾窗口的证书](Ternary/PrismFree.lean)也能保证这类补全至少有 5 个外部重窗。
- **任意维数的充分条件。** 星号位置上 $N=2$、该方向场为奇数且没有箭头指向其他星号轴时，称该线被触发。取 $t$ 条这样的线，三个普通替换位置的并集大小为 $u$。在五轴上限下，若 $2\cdot4^d+35t\le35u$，则 $m>2^d$；单一方向只需 $35t\ge4^d$。[重叠处理](Ternary/PrismUnion.lean) · [低费桥线补偿](Ternary/PrismLowFinal.lean)
- **附录 AR 的五轴界。** 无需假设触发线密度、颜色或分量独立性，[Lean 已证明](Ternary/PrismTightFinal.lean) $257m>234\cdot2^d$。尚未证明任意覆盖都通过上述补偿判据。详见[论文附录 AR](paper/prism.tex)。

## 五轴切片的零预留反例与相邻切片补偿（附录 AQ）

- **278 是充分条件，不是必有盈余。** [六维构造](Ternary/VaultEnd.lean)有 281 个盒子，五轴分量含全部 20 条内部箭头。一个费用为 24 的规则交叉拥有恰好六个额外盒子，但整条切片的 1024 个窗口都不重，$X=H=0$。这否定的是正的局部保底值，**不是** $f(d)\ge 2^d$。
- **按实际数量收费。** 设 $h$ 是费用超过 18 的中心数，$p$ 是其中费用超过 21 的中心数。预留量 $X=\sum (N-4)_+$ 不重复使用时，$7X\ge7h+p$ 足以清偿这些中心。[平面计数](Ternary/VaultPackPlane.lean)证明同一五轴组、同一外部取值下 $h\le54$，全为规则交叉时 $h\le36$，所以只付高费中心的统一充分门槛为 **62 / 42**。[跨分量结算](Ternary/VaultMultiFinal.lean)还可用归属唯一、未另计费的重窗，每个计入 18，24 个就够。未证明这些资源在任意覆盖中必然存在。
- **对任意补全有效的补偿。** 保留这个例子的 25 个首坐标为单元素侧的盒子，其余盒子任意改换，只要仍是精确双覆盖，[奇偶引理](Ternary/VaultEcho.lean)就强制相邻切片至少 135 个重窗。若分量仍至多五轴，全六维至多 216 个高费中心，付清后还剩至少 2106 费用单位。[具体构造](Ternary/VaultOutside.lean)仅用切片外的 $X$ 就能支付**所有**费用并余至少 4512。两项结算互为替代，不叠加。
- **不依赖补偿判据的改进。** [五轴统一下界](Ternary/VaultTightFinal.lean)由 $152/167$ 提高到 $518/569$。这一证明只需精确双覆盖和强连通分量大小上限，不要求高费中心规则，也不假定分量独立。详见[论文附录 AQ](paper/vault.tex)。

## 六盒联合奇偶约束与普通重窗方法的反例（附录 AP）

- **五轴统一界提高到 $152/167$。** [新证明](Ternary/FoldTightFinal.lean)利用平行线必须成对出现的约束，证明低预算、无多重洞时的整除性质，再结合星号位置与空行投影排除临界配置。无需假设局部锦标赛。
- **四十个奇偶条件同时成立。** 对附录 AN 的正则交叉，只要五个循环都没有附录 AO 的相容面板，每个角都有唯一的全双侧传递盒。其余传递盒数为奇数。[至少六种不同的二元支撑模式各出现奇数次](Ternary/FoldReduce.lean)，无需八角轻或总质量上限。恰有六盒时，[容量谱只有五种](Ternary/FoldBitsShape.lean)，且每一种都有通过 32 个远端普通窗口轻质量检验的投影。
- **普通重窗不足以支付每个正则中心。** [六维 353 盒实例](Ternary/FoldEnd.lean)是最大分量恰有五轴的真实精确双覆盖。一个费用为 24 的正则中心恰有六个次级盒；五个循环都有非宽共同盒，均无相容面板，且各自 27 窗总质量为 16。在该中心，[二至五轴普通重窗的任意常数定价都收不到费用](Ternary/FoldDry.lean)。这反驳的是局部补偿命题，而不是原猜想。
- **加入星号窗口后，实例中的费用可以清偿。** [跨岛定价](Ternary/FoldPayRate.lean)同时处理二、三、四、五轴；若 $|J|\le5$，可采用费率 $(1,30,12,36)$。同一目标的四轴、五轴正则来源数满足 $2g_4+7g_5\le64\lfloor |J|/5\rfloor$。[分组补偿](Ternary/FoldPool.lean)另用预留量 $X(P)=\sum_{y\in P}(N(y)-4)_+$。达到 278 就足以支付至多 243 个位置的全部费用。实例中同一五轴切片的[预留量为 292](Ternary/FoldMass.lean)，付清切片中五轴均为普通字母的位置后至少还剩 300 个费用单位。尚未证明所有高费切片都达到这个门槛。

## 非宽补全与分盒补全的联合约束（附录 AO）

- **五轴统一下界提高到 $536/589$。** [四个投影](Ternary/SpanTightElim.lean)考察同一批空行：极端配置要求至少 8 行，但沿任意一个横轴投影都至多剩 4 行，二者矛盾。由此排除 $(J,b,Z,P)=(0,0,230,192)$，[新下界](Ternary/SpanTightFinal.lean)不要求局部锦标赛条件。
- **八个角不必共用一盒。** 在附录 AN 的正则交叉上，若每个二元角都能用归属于该循环的实际盒子延伸到同一对外部字母，就计一个相容循环。设共有 $s$ 个。[至少 $(s-3)_+$ 个五轴全变重窗](Ternary/SpanCount.lean)仍然成立。两个互补半立方体只要外部字母对齐也能满足条件。
- **五个循环同时缺乏相容延伸时。** 若每个循环的八个普通角都轻且各自 27 窗总质量小于 32，[至少六个不同的实际盒子](Ternary/SpanTwins.lean)在五轴上有单元素侧并在每轴接受至少一个切换字母。这容许非宽共同盒与分盒混用，六个盒子可能包含分盒本身。若五个循环均有非宽共同盒，不必限制 27 窗质量，[至少 18 个不同盒子](Ternary/SpanEnd.lean)在五轴外均标记中心坐标。
- **二、三、五轴重窗共用一个预算。** 给定目标和三轴集，[最多两个正则峰值来源](Ternary/SpanPay.lean)。在 $|J|\le5$（包括五轴受限的九维）时，若一个循环的两个不同补全盒都在三轴上取双元素侧，八角均重且没有同组三轴竞争者，[该中心的 24 单位费用全部抵消](Ternary/SpanPayClaims.lean)。[一般跨岛定价](Ternary/SpanPayJoin.lean)同时限制多块复用。这里尚不能把只补到质量二的新盒支撑算作可支付的盈余。

## 五个循环的联合补全与跨岛补偿（附录 AN）

- **无条件改进五轴上限下的统一下界。** [新证明](Ternary/RingTightFinal.lean)对同一座岛上的不同方向联合计数，得到 $211m>192\cdot2^d$。这一步不假设邻域是锦标赛，也不假设五轴块之间独立。
- **五个循环不能随意补全。** 在附录 AM 的两个邻域条件下，若 $D'(x)>18$，则 $D'(x)=24$，五个循环可按[循环次序](Ternary/RingOrder.lean)排列。若一个实际盒子恰好拒绝该循环的三个中心字母、支撑全部八个二元角，并在这五轴上都取双元素侧，就称该循环有宽共同盒。设这样的循环数为 $w$。[五行判据](Ternary/RingLaw.lean)在指定的 15 个窗口中强制至少 $w-2$ 个重窗；[另一张表](Ternary/RingTable.lean)用 Lean 内核检查 $5^5$ 个编码，证明指定的 22 个五轴全变窗口中[至少有 $w-3$ 个重窗](Ternary/RingCensus.lean)。两个集合重叠，不能把下界相加。
- **分盒补全和单元素侧。** [三轴 27 窗口](Ternary/RingCornersMass.lean)的质量至少为 16。若两个端点由不同的额外盒补全，下界提高到 24；除非两盒在这三轴上各恰有一个单元素侧且位于同一轴，否则至少为 32。若同盒补全却不够宽，至少一条外侧轴改为星号后仍有整组八角的共同支撑。质量不等于可花费的盈余。
- **跨岛使用同一重窗有上限。** 五个循环都有宽共同盒时，[至少两个不同的远端重窗](Ternary/RingPaid.lean)改变了全部五个金线方向。九维中，同一远端重窗最多被 12 个峰值中心使用，故这类中心的费用从 24 降至至多 15。任意维的[多块定价](Ternary/RingBudgetBlocks.lean)按实际使用次数分配，且可联合支付二轴和五轴见证，不能重复支出。若九维五轴受限反例中收费窗口不超过 1024 个，[至少有一个高费中心](Ternary/RingEnd.lean)违反邻域条件或出现上述非宽分支。尚未证明剩余费用一定可以全部抵消。

## 同岛双重失效、实际盒子的交叉与新下界（附录 AM）

- **两条旧判据确实能同时失效。** [五维真实覆盖](Ternary/HubExTotals.lean)有 56 盒。逐一核验 1024 个窗口得到一座 310 窗口的生产岛，250 个窗口直接落在弱线上，中心五条线全为金线（纯受压红线）。两项旧测试均失效，但总质量为 320，即实际还有 10 单位盈余。这不是原猜想的反例。
- **修正跨岛计费。** [按端点重新分配](Ternary/JunctionPrice.lean)正度数为 $(2,4,5)$ 的金线费用，且对基本报价至少 48 的洞每洞只返还一次 12 单位。在该岛上，原超额为 360，新返还至少 480，故[新判据能覆盖旧反例](Ternary/JunctionWitness.lean)。[全局联合不等式](Ternary/JunctionGlobal.lean)允许二次转移跨岛，但尚未证明右侧剩余费用总能抵消。
- **实际盒子约束。** 五条金线相交时，如果十个相邻正窗口的生产线都是星号洞，且沿同一中心盒子翻转两轴所得的角均为轻窗，则五轴间形成[锦标赛](Ternary/HubBoxScore.lean)。除了七个基本盒子，还要有至少三个额外盒子；若新费用超过 18，五条线必须全为 $(3,3,5)$，至少要有[五个额外盒子](Ternary/JunctionCycle.lean)。轻窗条件包括可能在岛外的角，不能省略。
- **统一下界。** [新定价](Ternary/HubTightFive.lean)排除了恰有一个低度正窗口的临界情形，证明强连通分量至多五轴时 $477m>434\cdot2^d$。若[新局部不等式恰好取等](Ternary/HubTightEnd.lean)，同一座岛上至少有 114 个交叉枢纽，且至多 5 个窗口不直接位于弱线上。这不是所有亏损岛都须满足的条件。
- **九维五轴受限情形。** 反例至少需要 1025 个仍有费用的交叉窗口，或存在一个费用超过 18 的五金线交叉。后一种情况若同时满足上述邻域条件，至少需要 12 个不同的实际盒子。这里的局部分析本身没有排除所有九维反例。

## 弱线直接覆盖、交叉窗口与剩余费用（附录 AL）

- **弱区占比不是普遍上界。** 令 $\Omega$ 为含弱线的生产连通片之并。[四维 26 盒精确双覆盖](Ternary/WeakExFace.lean)满足 $|\Omega|/4^4=120/256=15/32>4851/10691$。[递推族](Ternary/WeakExSeries.lean)的强连通分量至多四轴，64 维时占比超过 96.77%，盒数小于 $1.143\cdot2^{64}$。这些例子都多于 $2^d$ 盒，不否定小盒数下的猜想。
- **五轴上限下改用直接关联。** 记 $P=2^d,V=4^d$，$\Gamma\subseteq\Omega$ 只含实际落在弱线上的窗口，$X=\sum_x(N(x)-2)_+$。若 $m\le P$，[逐线计费](Ternary/FrontJoint.lean)强制 $24|\Gamma|>11V+143P(P-m)+88X$。所以只要直接占比至多 $11/24$ 即有 $m>P$。[第二奇秩计费](Ternary/PeakFinal.lean)还把充分的补集预留阈值降至 $3E_R\ge65V$。
- **同一座岛必须同时失守。** [联合定理与见证](Ternary/FrontWitness.lean)把直接占比和多条红线相交产生的超额费用限制在同一座至多 1024 窗口的岛上。九维五轴受限反例至少需要 123201 个直接窗口及 769 个超额交叉窗口。尚未排除这样的岛。
- **不限制分量大小。** [重窗盈余与未用票据](paper/heavysmall.tex)使九维 $m\le512$ 时的剩余槽数满足 $P'+P'_*\ge96(512-m)+302$。若违反猜想且剩余盒对至多 199 对，则 [秩分布](Ternary/HeavySmallSharp.lean)必须以 $(6,0,0,72)$ 开头，$m=511$，恰有 199 对，至少 197 对满额，每一对的双元素侧支撑相同且秩至少为五。[共同补全](Ternary/TautMask.lean)要求每对的全部差异轴在同一窗口得到支撑，不要求各轴用同一补全盒。

## 补集盈余、剩余盒对与一个反例族（附录 AK）

[附录 AK](paper/returns.tex)区分两个问题：是否能保证 $A\ge2B$，以及能否单靠附录 AJ 的预留量 $C=4\cdot 2^d F_3+W$ 支付全部剩余费用 $D$。前者等价于原猜想，后者作为对任意覆盖的要求已被否定。

- **原支付判据并非必要。** 对每个整数 $k\ge0$，在 $d=31+2k$ 维都有[五轴受限的精确双覆盖](Ternary/CylinderTest.lean)，满足 $2^k C<D$，且至少有 $2^{d-5}$ 对不同的[剩余盒对](Ternary/CylinderPairs.lean)。每对在同一窗口的五个方向都有共同补全，每条线上三盒合计至少 15 个双元素侧。盒数是 $269\cdot2^{d-5}>2^d$，所以这**不是原猜想的反例**，也没有排除只针对小覆盖的证明。
- **新的支付来源。** [重窗盈余](Ternary/Cushion.lean) $\mathcal H$ 足以支付整个反例族的 $D$。另有[可以与低秩盈余同时计入的余额](Ternary/ExtraReserve.lean) $\mathcal J$。任意维数都满足 $8B+\max\{C,\mathcal H,4(2^dF_3+G)+\mathcal J\}\le4A+D$。若最大项至少为 $D$ 即可推出原下界，但未证明总是如此。
- **不限制分量大小。** [分层估计](Ternary/RiseGlobal.lean)把九至十二维反例所需的剩余盒对数依次提高到 199、196、195、194，十三维及以上仍为 193。九维若只有 199 对，就必须有 $\mathcal J\le176$。若能用七个补全盒和四对盒子完成[混合分配](Ternary/RiseMix.lean)，也可推出 $m\ge512$。
- **五轴上限下。** [普通行计数](Ternary/GrowFinal.lean)将足够的预留量从 $23\cdot4^d$ 降至 $(9600/443)\cdot4^d$，并给出包含晚秩洞的更强判据。无需直接找出所有亏损岛：[逐线检验](paper/outerpay.tex)后，若含弱线的生产连通片合计占比至多 $4851/10691$，则 [联合估计](Ternary/Fuse.lean)给出 $m>2^d$。九维五轴受限反例至少需要 122045 个弱区窗口、89023 次标记和 348 个复用槽。

## 沿实际盒边抵消联合费用（附录 AJ）

在附录 AI 的记号下，$A-2B=6\cdot2^d(m-2^d)$，所以无条件证明 $A\ge2B$ 就等于解决原猜想。本轮[附录 AJ](paper/rebates.tex)把需要控制的费用缩小到一份新的剩余清单。

- **消去两盒各有四个双元素侧的费用。** 在一条指向星号洞的线上，每个标记盒子都把这笔转移送到同一条盒边的另一端。由[对合抵消](Ternary/CrossReturn.lean)和[第三盒共同支撑](Ternary/CrossRebate.lean)，两盒各有四个双元素侧时，四个方向的返还已经足额。这类盒对再多也不会进入剩余清单。
- **反例需要至少 193 对剩余盒对。** 设 $s=2^d-m>0$。不限制分量大小，费用抵消后仍须有[至少 $48s+145$ 对](Ternary/CrossIndex.lean)不同的实际盒子，每对合计至少九个双元素侧。在恰有四个出方向的剩余窗口，至少一条线上有[三个合计至少十四个双元素侧的实际盒子](Ternary/CrossWitness.lean)，另外两个字母窗口各有至少三个出方向。这里的门槛取代旧清单的 192，不是增加 193。
- **两种跨岛计费可以混用。** [预留量不等式](Ternary/CrossSaving.lean)同时保留低秩交叠和实际盒子的转移。对每个剩余窗口，可以选择登记盒对，也可以分配补全请求。[混合补偿定理](Ternary/CrossHybrid.lean)按全局去重的两份清单收取费用。以九维为例，若能用至多 25 对盒子和至多 6 个补全盒分担全部剩余窗口，[即可推出 $m\ge512$](Ternary/CrossNine.lean)。另一个只统计纯三角线的[九维判据](Ternary/OrbitNine.lean)要求反例至少用到七个不同补全盒。
- **五轴条件的统一下界继续提高。** [冻结星号与分方向等量计数](paper/high.tex)给出 $255m>232\cdot 2^d$。更精确地，若补集的预留量 $E_R=15|R|+2U+2H_R$ 满足 $E_R\ge23\cdot4^d$，则 [Lean 证明](Ternary/HighFinal.lean)给出 $m>2^d$。尚未证明每个覆盖都有足够的补集预留量，或都存在费用足够低的混合分配。

## 同一窗口的联合补全与跨岛收支（附录 AI）

设反例的缺口为 $s=2^d-m>0$。以下两份盒对清单的入选条件不同，可以重叠，**不能相加**。见[附录 AI](paper/collective.tex)。

- **不限制分量大小。** [任意窗口集的收支恒等式](Ternary/FreeCut.lean)同时记录岛间流入、流出和实际盒对费用。[全局计数](Ternary/FreeGlobal.lean)要求反例至少有 $48s+144\ge192$ 对不同的实际盒子。每一对都必须在同一个窗口沿至少四个方向同时有补全，方向可以跨分量。若每一对都在某个相同侧方向上缺少平行记录，门槛升至 384 对。
- **分量至多五轴。** [第二次转移](Ternary/DualBalance.lean)为首个奇秩上恰有两个奇方向的窗口也分配费用。在质量为二的窗口，按新预算统计的[同分量盒对](Ternary/DualInventory.lean)至少有 $48s+14\ge62$ 对，每对至少有三个方向同时有补全。若没有一对通过全部加倍条件，则至少需要 123 对。这里改了补集的预算条件，不能直接把旧清单的 49 换成 62。
- **同一个补全盒不能无限复用。** 对星号洞只有一个生产方向的那类请求，[跨岛合并计费](Ternary/ReuseFanSpread.lean)证明任何分配至少使用 $5s+1$ 个不同的补全盒；若每个盒在每个分量内只负责至多一个方向，则至少使用 $15s+1$ 个。
- **新的五轴统一下界。** [对只经过一条生产线的正窗口加倍预留](paper/roundplus.tex)，[在所有岛上合并](Ternary/RoundPlusFinal.lean)，得到 $277m>252\cdot2^d$，严格强于附录 AH 的系数。跨岛收支等式没有附加条件，但仍需证明全局预留量总能覆盖两倍的盒对费用，才能由此推出原猜想。

## 实际盒子与跨岛补偿（附录 AH）

- **真实亏损岛的外部盈余。** 六维 183 盒实例中，主岛有 408 个窗口，质量 384，亏损 24。将首位星号分别换成三个字母，得到与原岛及彼此不交的三个区域，均在生产线下封闭，但不要求各自连通。每区质量为 $384+2\cdot120=624$，合计盈余 648，恰是亏损的 27 倍。见[有限计算](Ternary/StreamTable.lean)和[补偿等式](Ternary/StreamDonor.lean)。这一步使用该实例的补全结构，并非任意岛的平移都满足同一公式。
- **跨岛支付。** 在每条含洞的奇线上，对实际标记该窗口的双元素侧计费。若较早分量没有付清，剩余额度可沿后续分量支付。对生产线封闭的接收集，单个外部窗口最多将自己预算的 $2/3$ 送入其中。同一笔预算不能重复使用。另一个判据用沿轴平移的实际盒子数来核算，允许不同供款区域在重数上限内重叠。见[切割不等式](Ternary/StreamCut.lean)和[重叠供款](Ternary/StreamLift.lean)。
- **任意维数、无分量大小限制。** 对每个正窗口，取标记它的盒子作顶点。两盒在同一分量中侧不同的轴上，每个双元素侧计 1，合为边价。若对每个分量分别能选连通图，总价不超过 $6(N-1)$，则 $m\ge2^d$。特别地，每对共同标记的盒子边价都不超过 6 即可。另一个充分条件是每个盒子在每个分量中至多有三个双元素侧。见[图判据](Ternary/StreamNetwork.lean)和[逐盒判据](Ternary/StreamSupport.lean)。
- **五轴上限下的必要条件。** 如果少了 $s=2^d-m>0$ 个盒子，就至少有 $48s+1$ 对不同的实际盒子共同支撑计费窗口。每对在同一分量中至少四个方向的侧不同，且其中至少三个方向两侧都是双元素侧；还要在同一窗口有三个不同的补全盒。若不存在全局侧差至多五且有四个补全方向的计费对，则至少需要 97 对。见[去重计数](Ternary/CarrierDistinct.lean)和[共同支撑](paper/carrier.tex)。
- **五轴与外部竞争。** 设有一个五轴分量，其他每个分量都可删去至多两轴使剩余箭头无环。若该五轴分量没有出箭头，或不存在[指定的四盒共同支撑构型](paper/flowgain.tex)，则 $182272m\ge182547\cdot2^d$，并有[任意亏损集与补集的补偿不等式](Ternary/FlowGainJoint.lean)。
- **新的统一下界。** 在每座岛上先用整数约束舍入，再合并各岛，保留补集盈余和薄盒费用，得到[两条不等式](Ternary/RatioGainUnion.lean)，将五轴上限下的统一系数从 $27322/30041$ 提高到 $1601/1760$。见[附录 AH](paper/stream.tex)和[舍入证明](paper/ratiogain.tex)。尚未证明这些盈余必然足以覆盖所有完全双向五轴分量的亏损。

## 三个反馈轴与五方向联合交叉

- **任意维、分量大小不受限的充分条件。** 在每个强连通分量内各删去至多三个轴，如果剩下的箭头都能按某个顺序向前排列，则 $m\ge2^d$。三个中心方向先分配份额，其余方向按顺序选择；两条被选线相交就会迫使出现一条反向箭头。见[证明](paper/crossings.tex)和 [Crossing.feedback_three](Ternary/CrossCenter.lean)。
- **五轴情形的必要条件。** 一个亏损岛必须同时使用五轴。对任意有序对 $(j,k)$，都要有一个正交点，其 $j$ 线的洞在该分量内只沿 $j$ 奇，$k$ 线的洞也仅允许沿这两轴奇。每对交点的权重 $5-t$ 之和至少为岛亏损的三倍，$t$ 是交点处的生产线数。因此，**只要每个五轴分量都缺少哪怕一个方向的直接箭头**，在分量至多五轴的前提下就已证明原下界。见[全部二十条箭头](Ternary/CrossCenterResult.lean)和[有序对合计](Ternary/CrossCenterTotal.lean)。
- **返还交点盈余后的障碍。** 在同一个亏损 $\delta>0$ 的五轴岛中，删去任一方向，把保留线清偿洞成本后的盈余均分给三个正位置，仍至少有 $\lceil9\delta/8\rceil$ 条收款不足的线。每条须在同一分量内与至少三个方向产生至少五次横向接触。见[单线证明](Ternary/CrossRisk.lean)及[总账](Ternary/CrossBudget.lean)。
- **为什么还需要跨岛补偿。** 六维 183 盒实例的主区域是同一座岛，408 个窗口的质量只有 384。五个方向都有真实收款不足的线，五个见证的收款为 $12,28,12,12,28$，应收各为 $108$。这反驳了“每座岛的内部交叉足以消除亏损”，不反驳原猜想。见[连通性与五笔收款](Ternary/ForkPriceMain.lean)和[原受阻线判据的反例](Ternary/ForkExample.lean)。
- **跨切分与统一下界。** 对全部切分的受阻线去重后，限制同一正位置至多两条受阻线时有 $19m\ge18\cdot2^d$，至多三条时有 $13m\ge12\cdot2^d$。无此限制时，联合计数最坏纯线、利用方向奇偶性和跨岛预算得到 $163932\cdot2^d+1001F<180246m$，其中 $F=4C_0+3C_1$。均假设分量至多五轴。见[附录 AG](paper/crossings.tex)、[交点密度](Ternary/ForkMassDense.lean)和[新统一下界](Ternary/ContactGainFinal.lean)。

## 单奇轴洞：覆盖障碍、替代构造和统一下界

- **旧覆盖判据并非自动成立的构造。** 在分量至多五轴时，任意抽象权重可用的打包判据等价于更强的 $32m\ge33\cdot2^d$，因为反向直接取常数权重。若只允许在某个非空外部不活跃时使用、且沿经过洞的奇线不变的权重，则有一个实际反例：六维 183 盒双覆盖中的洞 $(*,*,1,0,0,0)$，甚至不管价格，也不能被任何这类权重触及。这不是原猜想的反例。见[附录 AF.1–2](paper/obstruct.tex) 和 [Obstruct.all_cuts](Ternary/ObstructCuts.lean)。
- **任意维数的可达性检验。** 将沿经过洞的奇线必须同权的窗口归为一类。若该类中每个轴都在某处为奇，就无法用上述切分覆盖；否则可将所有这样的未受阻窗口同时覆盖。特别地，若不存在能沿有向路径到达全部轴的轴，则所有单奇轴洞都可覆盖。这里还没有要求价格达标。
- **去掉局部性后的替代构造。** 从每个五轴分量任选一轴删除，其余分量至多四轴。对保留轴全不活跃的洞，沿最先活跃的删除方向取整条奇线。这些线两两不交，平均质量至少 $3/2$。若 $m<2^d$，则必有一个五轴分量的五个方向都能产生收支不足的线，每条线的三个正位置质量均为二，且至少涉及两个不同箭头目标。见 [Adapt.automatic](Ternary/AdaptCut.lean)、[Adapt.all_five](Ternary/AdaptFork.lean) 和[附录 AF.3](paper/adapt.tex)。
- **不要求打包成功的统一改进。** 四重交叉处的方向必须两两配对，交换两次坐标变化的顺序会产生矛盾，因此最坏的 $(3,4,4)$ 纯线不可能占满一个岛。每个有洞的岛至少留下 10 个未用定价单位；若不足 20 个，每个方向至多有 54 条最坏纯线。由此证明 $10Z\le279E$，进而得 $335020\cdot 2^d+3069F<368390m$，其中 $Z$ 为洞数，$E$ 为未用定价总额，$F=4C_0+3C_1$。见[方向配对](paper/sololine.tex)、[附录 AF.5](paper/single.tex)、[SoloLine.impossible](Ternary/SoloLineEnd.lean) 和 [Toll.reserve_ratio](Ternary/UniformToll.lean)。

## 多轴控制、困难窗口与跨块箭头

- **从一个控制轴推广到两个。** 取没有向外箭头的五个内轴，其余分量的外部宽度至多四。固定外部符号，若每条混合纤维中“外部是否活跃”由至多两个内轴决定（可逐纤维选择），则 $32\cdot2^dm\ge32\cdot4^d+|Y|+6|K|$，因而 $m\ge2^d$。这里 $Y$ 是外部不活跃窗口，$K$ 是完全不活跃的整条纤维之并。证明同时利用 $4\times4$ 网格的行、列及奇偶性。见[附录 AD](paper/control.tex)及 [two_control](Ternary/PairTheorem.lean)。
- **为什么不能直接限制困难窗口比例。** 构造了一个六维、910 个盒子的精确双覆盖，分量大小为五和一，五轴分量是终端。外部活跃当且仅当五个内轴符号都在 $\{0,1\}$ 内。3968 个外部不活跃窗口全部属于旧定义的困难集。故 $77/109$ 是旧方法给潜在反例的必要门槛，不是一般覆盖的上界。这个例子并不满足 $m<2^d$。见 [Wall.obstruction](Ternary/WallExample.lean)。
- **三个或更多控制轴。** 仍在上述外部宽度四的条件下，令 $U$ 是无法由任一对内轴控制的混合纤维中的外部不活跃窗口。则 $352(4^d-2^dm)+11|Y|+66|K|\le43|U|$。这是对新集合 $U$ 的必要条件，不能将分数直接与旧门槛比较。见 [residual](Ternary/PairTheorem.lean)。
- **去掉跨块无箭头假设。** 在分量至多五轴时，按洞的奇轴数及其所属分量计费，得到开头的两个界。保留块活跃状态的局部性，将分量上限放宽到六、每块至多五轴，仍有 $3685m\ge3706\cdot2^d$。不限制分量大小时，若每块至多五轴且附录 AE 定义的异常计数满足 $660E\le13\cdot4^d$，也有 $m\ge2^d$。见[附录 AE](paper/routing.tex)、[RelaxPrice](Ternary/RelaxPrice.lean)、[GateSix](Ternary/GateSix.lean) 和 [LeakPairs](Ternary/LeakPairs.lean)。
- **也不要求块活跃状态局部化的充分条件。** 当分量至多五轴时，可以从不同切分中选取整纤维和满足屏蔽条件的两轴区域。若每个窗口至多被选 $b>0$ 次，且每个仅有一个奇轴的洞恰被选 $b$ 次，则 $32m\ge33\cdot2^d$。不要求覆盖别的洞，也不要求固定分块。仅用这两类区域并不能保证存在这样的选择，见附录 AF。见 [Pack.lone_cover](Ternary/Pack.lean) 和[无分块的必要条件](Ternary/Relax.lean)。

## 五轴与四轴、多个五轴的联合竞争

- **四轴外部定价。** 取任意一组外部轴 $A$，宽度是它与单个强连通分量交集的最大大小。若窗口上至少一个外部场为奇数，就称外部活跃。宽度至多四时，外部活跃窗口的总奇交质量不小于窗口数。宽度五时，只有四种正位置度数三元组能发生亏损。见[附录 AA](paper/competition.tex)、[精确收支](Ternary/OuterLedger.lean)及[亏损分类](Ternary/OuterFive.lean)。
- **五轴终端，外部至多四轴。** 若一个五轴强连通分量没有向外的箭头，且所有其余分量至多四轴，则 $17920m\ge17289\cdot2^d$。固定外部符号，让五个内轴自由变化，得到一条纤维。若每条混合纤维的外部活跃状态只取决于一个内轴（可逐纤维选择），则 $m\ge2^d$。一般情况下，去掉全部不活跃的整条纤维和所有受保护的四维面后，反例必须仍留下超过全部外部不活跃窗口的 $77/109$。见 [Four.sink_four](Ternary/FourTerminal.lean)、[hard_share、one_control](Ternary/HardFaces.lean)。
- **多个五轴块。** 将坐标分块，假定不存在跨块箭头，且只改变块外符号不会改变该块是否活跃。这里不要求每个场都仅由本块决定。若所有强连通分量至多五轴，每块至多七轴，则仍有 $3025m\ge3038\cdot 2^d$。证明在多块同时活跃的区域得到 $605\sum N\ge622\sum 1$，并用分块计数选择一个块，只使用一次全不活跃区域。见[附录 AB](paper/parts.tex)、[交叉计数](Ternary/CrossJoint.lean)和 [BlockTheorem](Ternary/BlockTheorem.lean)。
- **无分块假设。** 在最大分量至多五轴时，附录 AC 的系数 $(142+133120d)/(143+146432d)$对每个固定维数严格大于 $10/11$，不保证取整后每一维都改善。若岛 $K$ 的实际亏损是 $\delta=|K|-\sum_{x\in K}N(x)>0$，则该分量每个轴都至少需要 $\delta$ 个洞，在这些洞上它是本分量唯一的奇场。见[附录 AC](paper/toll.tex)、[fiber_ratio](Ternary/FiberRatio.lean)和 [deletion](Ternary/IslandDelete.lean)。

## 跨岛补偿与三盒计数

- **一次补偿全部亏损。** 令 $N(x)$ 表示与窗口 $x$ 的交集大小为奇数的盒数，$N_D=\sum_{x\in D}N(x)$。若有一个没有出边的五轴强连通分量且其余分量都至多三轴，则 $182272m\ge182547\cdot2^d$，且任意 $N_D\le |D|$ 的窗口集合都满足
  $N_{D^c}-|D^c|\ \ge\ |D|-N_D+\frac{275}{182272}\,4^d.$
  可直接取所有亏损岛的并集。证明用每个物理盒在所有岛上的完整星层分布，总价最多为 $4272\cdot2^d$，不会给每个岛重新发放预算。见[附录 Z](paper/basin.tex)和 [Lean：terminal](Ternary/Basin.lean)。
- **不要求终端时的必要条件。** 若有唯一五轴分量且其余分量至多三轴，那么 $m\le 2^d$ 将迫使至少 $(825\cdot4^d+546816\cdot2^d(2^d-m))/1331200$ 对端点互不重复的冲突窗口。这是窗口匹配，不是坐标图上的匹配。见 [many_exits](Ternary/BasinSpill.lean)。外部宽度三也可由[逐线竞争条件](Ternary/Cascade.lean)代替来证明第一条。
- **最大分量至多五轴。** 记 $C_j$ 为恰有 $j$ 个双元素侧的盒数，$F=4C_0+3C_1\ge8$。对这一整类覆盖，无需额外假设就有 $1200\cdot 2^d+11F<1320m$。若 $m=2^d-k$ 且 $k\ge1$，则在计入预留量后仍亏损的岛的并集内，至少有 $192k+13$ 个不同的、实际产生正缺口的纯三盒组合。因此仅差一个盒也需要 **205** 个。外部净盈余 $U$ 还会使这个门槛提高 $\lfloor16U/(10\cdot 2^d)\rfloor$。见[附录 Y](paper/offset.tex)、[岛并集](Ternary/OffsetUnion.lean)及 [clearing、five_floor](Ternary/OffsetClearing.lean)。

以上不能排除所有五轴分量。例如五轴终端分量之外还有四轴分量时，尚不能保证逐线竞争条件。更一般的多个五轴分量也未全部排除。

## 最新结果和证明边界

$f(d)$ 是用非空真子集的笛卡尔积恰好覆盖 $\{0,1,2\}^d$ 中每个点两次时，所需的最少盒数。按出现次数计，允许重复。

| 维数 $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean 下界 | 3 | 6 | 11 | 21 | 41 | 78 | 146 | [274](Ternary/TanagerStrict.lean) | [514](Ternary/TanagerStrict.lean) | 966 | 1819 | 3433 | 6494 |
| 猜想阈值 $2^d$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 |

十四、十五、十六维的 Lean 下界依次为 **12313、23400、44566**。十七至二十维的下界为 **83923、161284、310460、598833**。

### 新进展：三盒支撑与真实的亏损岛

**若最大强连通分量至多有 6 个坐标，少 $k=2^d-m>0$ 个盒就必须有至少 $192k$ 个不同的合格三盒组合。** 因而在这个分量限制下，合格组合少于 192 个的精确双覆盖满足原猜想。见[附录 W](paper/triples.tex)。

- **三盒约束。** 把奇交侧看成四符号集上的边。重数为 $(0,2,2,2)$ 的线恰由三盒支撑。三盒决定唯一的方向和洞符号；若在 $r$ 个横向坐标上三边完全相同，它们至多支撑 $2^r$ 条这样的线。见 [TripodTrace](Ternary/TripodTrace.lean)。
- **方向计数。** 设 $b_\ell$ 为和选线 $\ell$ 相交的不同选线方向数（含自身），$P,Z$ 分别为正窗口、洞的个数。任意维都有 $10Z\le6P+\sum_\ell b_\ell$。若最大分量至多为 5，反例的一个核心内至少有 6 条选线，其三盒组合在此核心中不能复用。见 [压力不等式](Ternary/TripodPressure.lean)和 [six_rigid](Ternary/Tripod.lean)。
- **合格组合的定义与计数。** 三盒按原列表顺序取值，相同三元组只算一次。要求某一轴的三边成三角形，其他各轴均有公共端点，并且该轴所在分量内至少 5 个轴的三边不全相同。对任意精确双覆盖，令 $H=\{x:N(x)\ge4\}$，$A_H=\sum_H N(x)$，$B_H=\sum_H(p(x)+2)$，其中 $p(x)$ 是所有有效方向数。若合格组合数为 $T$，则
  $192(4^d-2^dm)+96(2A_H-B_H)\le2^dT.$
  当 $B_H\le2A_H$ 时即得 $192k$ 界；最大分量至多 6 时该条件自动成立。见 [全局删点](Ternary/TripodGlobal.lean)与 [weighted_count、scarcity](Ternary/TripodCatalogue.lean)。
- **混合侧反例针对局部方法，不针对原猜想。** [15 盒实例](Ternary/MixedFiber.lean)在 1024 个窗口中有 240 个正窗口、252 个不同三角洞；删 11 个洞仍通过强化筛选器。全部 492 个位置分为三个三角线不跨越的块，不能按指定方式一起落在一个岛中。见 [分离证明](Ternary/RealMixedSplit.lean)。
- **真实精确双覆盖也会局部亏损。** [六维 183 盒构造](Ternary/RealMixed.lean)有一个恰含 5 个坐标的分量。其星切片里有 408 个窗口的闭块，总命中数仅 384。块内至少有一个真实的亏损岛同时通过参数 11 的后缀预算检验；剪枝后有 197 至 407 个窗口、9 至 15 个投影盒。这里没有假设整个闭块连通。$183>2^6$，所以这不构成全局反例，也表明不能靠排除一切局部亏损来证明猜想。见 [realIsland、realCore](Ternary/RealMixedIsland.lean)及[附录 X](paper/mixed.tex)。

### 从亏损岛到五维有限检验

**若每个强连通分量至多有五个坐标，那么反例必须产生一个通过 [Lean 强化筛选器](Ternary/TripodScreen.lean) 的具体盒族和窗口掩码。** 这里的盒子是在窗口上按奇交计数的投影，不是五维精确双覆盖。详见[附录 U](paper/core.tex)和[附录 V](paper/finite.tex)。

- **每个洞只选一条有效线。** 在亏损岛中取仍能完成这种选择、且仍然亏损的最小子集。它恰好亏 1。删除正窗口时同时删去受影响的线的洞，得到每个正窗口的选线度至少为命中次数。结合线和的模四条件及盒子的交叠限制，证明若最大分量至多含 **6** 个坐标，核心内每个窗口的命中次数只能是 0 或 2。见 [FootCore](Ternary/FootCore.lean)、[FootTight](Ternary/FootTight.lean)。
- **任意维的下限。** 若 $P$ 是保留的正窗口数，$m_i$ 是第 $i$ 方向的选线数，则 $2(m_i+m_j)\le P$（$i\ne j$）。按选线最少的方向切开，加入投影碰撞和截面合并约束。Lean 内核验证了 $P\le97$ 的容量表，故亏损核心至少有 **98 个正窗口、99 个洞**。无需限制分量大小。见 [ExtraSize](Ternary/ExtraSize.lean) 和[证明](paper/extra.tex)。
- **五坐标分量的盒子约束。** 若 $h\le5$ 且 $m<2^d$，可取 **197 至 1023 个窗口**，从 $6^5=7776$ 种投影盒中取 **9 至 135 个互异的盒子**。设数量为 $M$，则 $2P+3\le4M(M-1)$ 且 $256M+78\le68P$。每盒在掩码内命中至少 6 个位置，至少一盒命中 11 个或更多。见 [伙伴分类](Ternary/Partner.lean)（至多 8 盒时 $P\le83$）、[有限化](Ternary/TripodScreen.lean)、[交叠计数](Ternary/FootPairs.lean)、[可执行检验与证明](Ternary/FootSearch.lean)。
- **交叉平面。** 每个五轴情形下的亏损岛都有两条相交的强竞争线；所在平面要么有命中次数至少为 4 的位置，要么重排后属于[五种轻表](paper/plane.tex)。重位置未必在岛内。见 [PlaneCutWitness](Ternary/PlaneCutWitness.lean)。
- **全双元素侧特例。** 对五维三元网格，若所有盒子每一侧均含两个字母，且全网格重数只取 0 或 2，则盒数至多为 10，完整坐标线数不超过支撑点数。同一实例有 10 盒、160 条完整线、160 个支撑点，两界同时取等。该实例还存在[线到点的完美匹配](Ternary/FiberPairMatching.lean)，排除了它的任意线子族产生亏损的可能。见 [FiberPair](Ternary/FiberPair.lean)、[等号实例](Ternary/FiberPairExample.lean)和[证明](paper/pair.tex)。

**已穷举的范围：** 容量递推的有限分拆、单盒布尔立方体的边数递推等；未遍历所有投影盒族与掩码。筛选器 `Foot.screen B E` 接受的是必要条件，不能把通过检验的输入当成原猜想的反例，也不能把核心内重数限制用到掩码外。`Foot.reduced_range` 证明新范围的必要性；`Foot.screen_not_empty` 已否定旧 `Foot.by_exclusion` 的前提。15 盒实例所有窗口和各方向直线均经内核核验。

### 两种局部结构能否共存？

**可以，而且能在同一条线上共存。** 附录 S 解决的是这个局部问题，尚未证明五坐标分量下的完整猜想。此前独立的“纯星号三角形”和“强竞争交叉”见证已合并。详见[附录 S](paper/bridge.tex)、[附录 T](paper/concentration.tex)及 [Concentration.lean](Ternary/Concentration.lean)。

1. **同线必要性。** 设最大分量大小 $h\le5$。称仅在星号零窗口上出现一个全局奇方向的强竞争线为早强线。对一条纯受压且强交叉的线，记相交的其他有效线数为 $R$，其中早强线数为 $K$。若 $m<2^d$，至少有 $6\cdot2^d(2^d-m)$ 条这样的中心线满足 $K\ge3,\ R+K\ge11$。其中每条都有至少两个不同横向坐标，在实际交点上见证双向影响。证明：[Bridge](Ternary/Bridge.lean)、[BridgeDeep](Ternary/BridgeDeep.lean)、[BridgeLetters](Ternary/BridgeLetters.lean)。
2. **局部不相容命题的反例。** [Wheel](Ternary/Wheel.lean) 和 [WheelLines](Ternary/WheelLines.lean) 构造五维的 269 盒精确双覆盖。先用省略字母串 $22222,11111$ 和 $01122$ 的五个循环移位指定七个全双侧盒，再逐点补足。经过原点的五条线均同时满足这些条件和星号对齐，线上四处有效度为 $(1,5,3,3)$。这反驳了单纯的局部不相容命题，**不是**原猜想的反例。
3. **交叉平面。** [Corner](Ternary/Corner.lean) 证明四条纯线交叉时，未用字母角和双星角的 $N$ 值之差只能是 0 或 4。[CornerLight](Ternary/CornerLight.lean) 证明在一条纯行与两条指定的混合零位强列相交、且所有 $N\le2$ 的条件下，整个 $4\times4$ 平面被唯一确定，还必须有额外的星号奇方向。
4. **集中在一个有限区域。** [Island](Ternary/Island.lean) 在任意维数中证明，若 $m<2^d$，必有一个由有效线连通的窗口区域 $U$，满足 $\sum_{C\in U}N(C)<|U|$，且所有可变坐标属于同一个强连通分量。若 $h\le5$，[IslandBudget](Ternary/IslandBudget.lean) 进一步给出 $|U|\le1024$，且区域内必须有至少 $6+2S_U$ 条受压且强交叉的线，$S_U$ 为其中有效度至多 1 的正窗口数。这里的线未必都是纯线；区域也未必是独立的五维双覆盖。
5. **任意分量大小的新界。** 若 $h\le s$，令 $k=\lfloor(2s+1)/3\rfloor,\ b=6k+2-2s$。由 [ContactMoment](Ternary/ContactMoment.lean) 和 [MomentBound](Ternary/MomentBound.lean)，有 $(b+k(k+1))m\ge2b\cdot2^d$。当 $s$ 除以 3 余 0 或 2 时严格优于附录 L 的系数，特别是 $s=6$ 时由 $9/11$ 提升到 $14/17$。

### 任意维：反例必须同时满足什么？

[Obstructions.lean](Ternary/Obstructions.lean) 把下列条件合并为一个定理 `Ternary.obstructions`。这里把固定一个字母或取全部三个字母得到的乘积称为窗口，$m$ 是盒数，$N(C)$ 是与窗口 $C$ 恰好相交于一点的盒数。$N(C)=0$ 不表示该窗口未被覆盖。

1. **坐标间必须有足够强的相互影响（[附录 L](paper/active.tex)）。** 对每个坐标 $i$，取在该处使用双元素侧的所有盒子，删去该坐标。令 $G_i(C)$ 是这些投影在余下窗口内的覆盖次数之和模二。若沿某条 $G_i=1$ 的 $i$ 方向窗口线改变第 $i$ 个选择能改变 $G_j$，则连边 $i\to j$。设最大强连通分量大小为 $h$，则 [ActivePairRank](Ternary/ActivePairRank.lean) 证明 $(h+5)m\ge9\cdot2^d$。反例不仅要求 $h\ge5$，还须在同一条线上出现高于三倍当前并列数的新增反馈坐标。若全局只有至多四个 $G_i$ 不恒为零且 $d\ge3$，则 [ActiveStrict](Ternary/ActiveStrict.lean) 给出更强的 $32m\ge33\cdot2^d$。
2. **所有分配方案都必须高度重叠（[附录 M](paper/dispatch.tex)）。** 记 $Z$ 为 $N=0$ 的窗口数。每个这样的窗口将 $M$ 个单位分给经过它且 $G_i=1$ 的各方向线，每条线把分到的数量分别送给其余三个窗口。若接收量的平方和不超过 $9M^2 Z$，则 [Dispatch](Ternary/Dispatch.lean) 证明 $m\ge2^d$。这只限制总体重叠，不限制单个窗口收到多少。
3. **每个参照词都必须多次命中某个盒子的单元素侧（[附录 N](paper/root.tex)）。** 若有一个词与每个盒子的单元素侧至多吻合一处，则 [Root](Ternary/Root.lean) 给出 $m>2^d$。
4. **必须有指数多种二元模式（[附录 O](paper/diversity.tex)）。** 在任意 $s$ 个坐标各选一个窗口符号，逐坐标记录盒子与它的交集大小是否为一。若 $m\le 2^d$，则不同记录数 $r$ 满足 $r(d+1)^{257}\ge(31/25)^s$。选取所有坐标并一律使用全字母窗口，就得到双元素侧支撑的补集。[Diversity](Ternary/Diversity.lean) 另用四次幂版本证明 $d\ge1024$ 时 $r>(23/20)^d$，不要求线性空间或最小距离条件。

上述条件尚未被证明互相矛盾。仅有等号 $m=2^d$ 时，并不要求满足全部反例条件。

### 从五坐标分量到相交的竞争线

以下讨论的对象是给定的精确双覆盖，不能把符合附加条件的盒数下界直接当作全部覆盖的下界。[Feedback.lean](Ternary/Feedback.lean) 的 `Ternary.Active.feedback` 在前述条件上增加了以下限制；九维版本为 `Ternary.Active.nine_feedback`。

在每个窗口中，把 $G_i=1$ 的坐标按分量排序，先按祖先数，再以分量中的最小坐标打破平局。只看最靠前的分量，保留经过该窗口且线上存在零窗口的方向，称为有效方向，数目记为 $T$。零窗口指 $N=0$。若 $i$ 是某个零窗口唯一的有效方向，且沿这条线有至少三个原本 $G_j=0$ 的不同方向变为有效，就称 $i$ 是**枢纽**。

- **分量大小至多 5（[附录 P](paper/feedback.tex)）。** 设 $P,Z$ 分别为正窗口和零窗口数，$J$ 为 $T\ge2$ 的零窗口数。[PressureFive](Ternary/PressureFive.lean) 证明 $5Z+4J\le6P$，从而 $11m\ge10\cdot2^d$。若 $m<2^d$，则超过四分之三的零窗口只有一个有效方向。[ActiveStar](Ternary/ActiveStar.lean) 还迫使一条线上仅有一个方向在零窗口处为奇，该处为星号，另外三处 $N=2$，三处 $T$ 排序后只能是 $(3,3,4),(3,3,5),(3,4,4),(2,4,5)$ 之一。[ActiveCore](Ternary/ActiveCore.lean) 的三盒结论另需横线的零窗口均在星号处。
- **同一分量必须有多个枢纽（[附录 Q](paper/contacts.tex)）。** [FeedbackCore](Ternary/FeedbackCore.lean) 证明两种充分条件：最大分量至多 5，每个五坐标分量至多两个枢纽；或最大分量至多 7，每个大小为 5 至 7 的分量至多一个枢纽。任一条件都推出 $m\ge2^d$。[LineEnergy](Ternary/LineEnergy.lean) 和 [WeightedRivals](Ternary/WeightedRivals.lean) 给出的加权检验不预设分量大小。
- **不能把这些竞争分散到互不相交的线上。** 有效线若在其零窗口处 $T=1$ 且与至少五条其他有效线相交，称为强竞争线。最大分量至多 5 时，[Crossing](Ternary/Crossing.lean) 证明反例必须有一条强竞争线与 $R=7$ 或 $8$ 条其他有效线相交。其中也属强竞争线的条数 $H$ 满足 $2R+H\ge19$，分别至少为 5 或 3。这里按线计数，同一方向可出现两次。附录 Q 的证明本身没有给出同线见证；附录 S 已经补上这一步。
- **活跃坐标总数与投影修复（[附录 R](paper/modular.tex)）。** 活跃指 $G_i$ 不恒为零。[ActiveFive](Ternary/ActiveFive.lean) 证明活跃坐标至多 7 时 $m>2^d$，其中至多 5 个且 $d\ge5$ 时有 $32m\ge39\cdot2^d$。[OakLift](Ternary/OakLift.lean) 将八维模四下界从 255 提至 259；结合 [OakActive](Ternary/OakActive.lean)，活跃坐标至多 8 时，任意维数都严格超过 $2^d$。这里限制的是全图活跃坐标总数，不是最大分量大小。
- **九维。** 对任一坐标 $i$，若八维盒子列表 $R$ 的逐点覆盖次数与该方向的双元素侧投影逐点同奇偶，结合 [Repair](Ternary/Repair.lean) 和 [新下界](Ternary/LinnetRepair.lean) 得 $m+|R|\ge535$。反例的每个坐标都需要至少 24 个盒子修复；若 $m=504$ 则每个坐标至少需要 31 个。

这些同时成立的必要条件还没有导出一般矛盾。上述结果不改变无条件的九维下界。

### 为什么逐个切片检查还不够

把一个盒子取两个字母的坐标集合叫作它的支撑。记 $x_k$ 为支撑恰有 $k$ 个坐标的盒子数，$z_{ik}$ 为其中支撑含坐标 $i$ 的盒子数。

1. **九维的新不等式（[附录 I](paper/joint.tex)）。** [JointSlack](Ternary/JointSlack.lean) 证明 $285x_0+148x_1+230x_2+24x_3\ge2898$。附录 E 的整个定价系统在同一个左端上至多给出 2732。若前三项为 $(0,11,0)$，则 $x_3\ge54$，排除了旧检验向量的 46。
2. **即使 27 个八维切片都通过也不够。** [JointModel](Ternary/JointModel.lean) 给出另一份 489 盒的整数计数表，逐片满足指定的分层、投影与边际计数检验。[ModelGap](Ternary/ModelGap.lean) 证明其八个非中心坐标必须两两配对，每对至少需要五个支撑避开中心的三阶盒。四对需要 20 个，而表中只有 16 个。[NeighbourPrice](Ternary/NeighbourPrice.lean) 进一步证明在该表的低阶条件下，单个非中心坐标就需要 $z_{i3}\ge13$，而表中只有 11。这些论证只排除了该表；附录 BW 进一步排除了所有大小为 489 的覆盖。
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
| $f(d)\ge57\cdot2^d/(3d+44)$ | [pine_bound](Ternary/PineBound.lean) |
| $f(d)\ge576\cdot2^d/(31d+441)$ | [comet_bound](Ternary/CometBound.lean) |
| 前八维严格下界，九维达到门槛，十至十三维下界 | [CanaryThreshold](Ternary/CanaryThreshold.lean)、[CanaryLift](Ternary/CanaryLift.lean)、 [through_eight_verified](Ternary/Verified.lean)、[step_nine、step_ten](Ternary/StepNine.lean)、[projected_eleven 至 projected_thirteen](Ternary/ProjectedBounds.lean) |

上极限至多为 1 并不推出每一维的比值都至少为 1。即便每个固定宽度骨架的极限系数都大于 1，允许宽度随维数增长，仍可把上界系数逼近 1。

## 复现

在安装了 elan 的环境中进入项目根目录。主项目固定为 Lean 4.37.1，只使用随 Lean 提供的标准库，不需要 Mathlib。

```sh
lake build
lake env lean Check.lean
```

以上两条命令即可完成主项目的证明核验。`Check.lean` 检查 24810 个声明的公理依赖。20332 个使用 `propext`、`Classical.choice` 和 `Quot.sound`，1117 个仅用 `propext` 和 `Quot.sound`，476 个仅用 `propext` 和 `Classical.choice`，1920 个仅用 `propext`，31 个仅用 `Quot.sound`，934 个不依赖任何公理。另有明确的类型检查，包括联合计数、单坐标阈值和统一下界。

若内存不足以一次导入整个库，可以在项目根目录改用 `lake build +Ternary:deps` 和 `python scripts/check_shards.py`。这会构建所有导入模块，并让 Lean 分批执行 `Check.lean` 中的示例和所有公理检查；输出按原顺序汇总。它不测试总入口能否在单进程中载入，CI 仍走常规命令。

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

[Appendix CRF](paper/ranunculusfinale.tex) uses [the strict ordinary-cover conclusion](Ternary/RanunculusFinaleFinale.lean) to establish [the matching criterion](Ternary/RanunculusFinaleEdge.lean).

[Appendix CRE](paper/ranunculusclassify.tex) uses [the base count on each safe panel](Ternary/RanunculusClassifyClassify.lean) to establish [the mixed-cover criterion](Ternary/RanunculusClassifyAggregate.lean).

[Appendix CRD](paper/ranunculuspath.tex) uses [the short-panel obstruction](Ternary/RanunculusPathPath.lean) to establish [the vanishing arrival charge](Ternary/RanunculusPathNoEntry.lean).

[Appendix CRC](paper/ranunculusbase.tex) uses [the unit reserve](Ternary/RanunculusBaseBase.lean) to establish [a positive contribution to the total](Ternary/RanunculusBasePure.lean).

[Appendix CRB](paper/ranunculuslocate.tex) uses [a positive term of a sum](Ternary/RanunculusLocateLocate.lean) to establish [the panel through the origin](Ternary/RanunculusLocateZero.lean).

[Appendix CRA](paper/ranunculusfree.tex) uses [the all-zero word](Ternary/RanunculusFreeFree.lean) to establish [the two possible scalar values](Ternary/RanunculusFreeScalar.lean).

[Appendix CQZ](paper/ranunculusconstant.tex) uses [the local signed differences](Ternary/RanunculusConstantConstant.lean) to establish [the exact global balance](Ternary/RanunculusConstantBalance.lean).

[Appendix CQY](paper/ranunculusaggregate.tex) uses [the local positive count](Ternary/RanunculusAggregateAggregate.lean) to establish [the exact tiling count](Ternary/RanunculusAggregateTiling.lean).

[Appendix CQX](paper/ranunculustoll.tex) uses [the base contribution](Ternary/RanunculusTollToll.lean) to establish [the two required switches](Ternary/RanunculusTollSwitch.lean).

[Appendix CQW](paper/ranunculuscost.tex) uses [the strict unit-ceiling bound](Ternary/RanunculusCostCost.lean) to establish [the one-unit deficit limit](Ternary/RanunculusCostShort.lean).

[Appendix CQV](paper/ranunculusflow.tex) uses [the two retained axes](Ternary/RanunculusFlowFlow.lean) to establish [the obstruction on a short panel](Ternary/RanunculusFlowTrigger.lean).

[Appendix CQU](paper/ranunculuscorner.tex) uses [the zero-axis equation](Ternary/RanunculusCornerCorner.lean) to establish [reduction to an exact line](Ternary/RanunculusCornerLine.lean).

[Appendix CQT](paper/ranunculusbound.tex) uses [the minimum weight on the square](Ternary/RanunculusBoundBound.lean) to establish [the joint obstruction](Ternary/RanunculusBoundLine.lean).

[Appendix CQS](paper/ranunculusforced.tex) uses [deletion with repetitions](Ternary/RanunculusForcedForced.lean) to establish [the minimum weight in a two-positive line](Ternary/RanunculusForcedCover.lean).

[Appendix CQR](paper/ranunculusprice.tex) uses [the threshold of two marked negatives](Ternary/RanunculusPricePrice.lean) to establish [the five-positive unit bound](Ternary/RanunculusPriceFive.lean).

[Appendix CQQ](paper/ranunculuspair.tex) uses [vanishing of the two singleton counts](Ternary/RanunculusPairPair.lean) to establish [the two-positive fibres](Ternary/RanunculusPairMiss.lean).

[Appendix CQP](paper/ranunculusnarrow.tex) uses [the cost of three positives](Ternary/RanunculusNarrowNarrow.lean) to establish [the shared three-negative obstruction](Ternary/RanunculusNarrowNegative.lean).

[Appendix CQO](paper/ranunculussum.tex) uses [a joint cap on positive singleton sides](Ternary/RanunculusSumSum.lean) to establish [the crossed demand](Ternary/RanunculusSumJoint.lean).

[Appendix CQN](paper/ranunculusrows.tex) uses [the two-positive demand per row](Ternary/RanunculusRowsRows.lean) to establish [the three complementary demands per row](Ternary/RanunculusRowsTurns.lean).

[Appendix CQM](paper/ranunculusdata.tex) uses [the row representation](Ternary/RanunculusDataData.lean) to establish [the transposed column representation](Ternary/RanunculusDataBoth.lean).

[Appendix CQL](paper/ranunculusconvert.tex) uses [the common negative budget](Ternary/RanunculusConvertConvert.lean) to establish [the row-price formula](Ternary/RanunculusConvertSum.lean).

[Appendix CQK](paper/ranunculussingle.tex) uses [the marked negative terms](Ternary/RanunculusSingleSingle.lean) to establish [one joint price for both directions](Ternary/RanunculusSingleJoint.lean).

[Appendix CQJ](paper/ranunculusbill.tex) uses [physical restriction of a signed fee](Ternary/RanunculusBillBill.lean) to establish [the bill summed across rows](Ternary/RanunculusBillBillSum.lean).

[Appendix CQI](paper/ranunculusloss.tex) uses [the one-sided ceiling](Ternary/RanunculusLossLoss.lean) to establish [the six-incidence demand](Ternary/RanunculusLossLight.lean).

[Appendix CQH](paper/ranunculuscapacity.tex) uses [the complementary incidence identity](Ternary/RanunculusCapacityCapacity.lean) to establish [a signed three-unit price](Ternary/RanunculusCapacityThree.lean).

[Appendix CQG](paper/ranunculusspread.tex) uses [the three physical demands](Ternary/RanunculusSpreadSpread.lean) to establish [a two-term lower bound](Ternary/RanunculusSpreadTwo.lean).

[Appendix CQF](paper/ranunculussmall.tex) uses [positive singleton counts](Ternary/RanunculusSmallSmall.lean) to establish [the physical incidence identity](Ternary/RanunculusSmallExact.lean).

[Appendix CQE](paper/ranunculusline.tex) uses [strict positivity of a finite sum](Ternary/RanunculusLineLine.lean) to establish [the complementary line equations](Ternary/RanunculusLineDual.lean).

[Appendix CQD](paper/ranunculussigns.tex) uses [the complementary price](Ternary/RanunculusSignsSigns.lean) to establish [the sum over occurrences](Ternary/RanunculusSignsSum.lean).

[Appendix CQC](paper/ranunculusterms.tex) uses [exact multiplication of signs](Ternary/RanunculusTermsTerms.lean) to establish [the three-letter sum rule](Ternary/RanunculusTermsAdd.lean).

[Appendix CQB](paper/ranunculusturn.tex) uses [complementary readings](Ternary/RanunculusTurnTurn.lean) to establish [the two sign counts](Ternary/RanunculusTurnTable.lean).

[Appendix CQA](paper/ranunculusslot.tex) uses [the singleton indicator](Ternary/RanunculusSlotSlot.lean) to establish [the exact physical cost](Ternary/RanunculusSlotLetters.lean).

[Appendix CPZ](paper/quincestrict.tex) uses [the full thin-reference bound](Ternary/QuinceStrictExcess.lean) to establish [the strict linear-denominator margin](Ternary/QuinceStrictStrict.lean).

[Appendix CPY](paper/quincefinal.tex) uses [the full necessary inequality](Ternary/QuinceFinalObstacle.lean) to establish [an integer gap for any potential counterexample](Ternary/QuinceFinalLimit.lean).

[Appendix CPX](paper/quinceinterval.tex) uses [a one-sided incidence comparison](Ternary/QuinceIntervalWindow.lean) to establish [a tolerance for a positive squared imbalance](Ternary/QuinceIntervalBounds.lean).

[Appendix CPW](paper/quinceorder.tex) uses [the full quadratic identity](Ternary/QuinceOrderIdentity.lean) to establish [the signed test for an admissible cover](Ternary/QuinceOrderCenter.lean).

[Appendix CPV](paper/quincelimit.tex) uses [the sign of the sum of correlations](Ternary/QuinceLimitSign.lean) to establish [the quantitative surplus criterion](Ternary/QuinceLimitConvert.lean).

[Appendix CPU](paper/quincegram.tex) uses [the sum of rowwise inequalities](Ternary/QuinceGramEstimate.lean) to establish [the exact quadratic comparison through width three](Ternary/QuinceGramIdentity.lean).

[Appendix CPT](paper/quincequadratic.tex) uses [the extra mixed class](Ternary/QuinceQuadraticMixed.lean) to establish [a shared one-sided estimate](Ternary/QuinceQuadraticPoint.lean).

[Appendix CPS](paper/quincetriple.tex) uses [the four possible sizes](Ternary/QuinceTripleTable.lean) to establish [the signed-square identity on one occurrence](Ternary/QuinceTripleRow.lean).

[Appendix CPR](paper/quincevalues.tex) uses [the strengthened half-reserve](Ternary/QuinceValuesReserve.lean) to establish [the general weighted comparison](Ternary/QuinceValuesWhole.lean).

[Appendix CPQ](paper/quincemixed.tex) uses [summation over all terminal voters](Ternary/QuinceMixedSum.lean) to establish [a forced penalty of twice the dimension squared](Ternary/QuinceMixedLoss.lean).

[Appendix CPP](paper/quincegap.tex) uses [distance from the center](Ternary/QuinceGapLarge.lean) to establish [a lower bound per terminal voter](Ternary/QuinceGapPay.lean).

[Appendix CPO](paper/quincedefect.tex) uses [the full pair count](Ternary/QuinceDefectAll.lean) to establish [the restriction on a terminal voter](Ternary/QuinceDefectOne.lean).

[Appendix CPN](paper/quinceeven.tex) uses [vanishing of both accounts](Ternary/QuinceEvenThin.lean) to establish [the exact high-weight surplus](Ternary/QuinceEvenParity.lean).

[Appendix CPM](paper/quinceexchange.tex) uses [one-sided transfer with slack](Ternary/QuinceExchangeTransfer.lean) to establish [a quantitative surplus at balance](Ternary/QuinceExchangeExcess.lean).

[Appendix CPL](paper/quincedebt.tex) uses [strict positivity of the pure imbalance](Ternary/QuinceDebtShort.lean) to establish [its dimension-dependent minimum](Ternary/QuinceDebtDeficit.lean).

[Appendix CPK](paper/quincesupply.tex) uses [positivity at every reference](Ternary/QuinceSupplyPositive.lean) to establish [a lower bound on the half-reserve](Ternary/QuinceSupplyNarrow.lean).

[Appendix CPJ](paper/quinceslack.tex) uses [the retained quadratic penalty](Ternary/QuinceSlackBudget.lean) to establish [the full comparison including mixed credits](Ternary/QuinceSlackDemand.lean).

[Appendix CPI](paper/quincewide.tex) uses [the thin case](Ternary/QuinceWideThin.lean) to establish [the precise support of positive premiums](Ternary/QuinceWideCases.lean).

[Appendix CPH](paper/quincebalance.tex) uses [the doubled accounting identity](Ternary/QuinceBalanceTwice.lean) to establish [the exact surplus and parity formula](Ternary/QuinceBalanceIdentity.lean).

[Appendix CPG](paper/quincecounts.tex) uses [the single-occurrence account](Ternary/QuinceCountsItem.lean) to establish [the two list totals](Ternary/QuinceCountsLedger.lean).

[Appendix CPF](paper/quinceinclude.tex) uses [the pure-mask premium](Ternary/QuinceIncludeRate.lean) to establish [one credit for each mixed mask](Ternary/QuinceIncludeFlag.lean).

[Appendix CPE](paper/quincepair.tex) uses [both weights on a single occurrence](Ternary/QuincePairGross.lean) to establish [the three joint prices](Ternary/QuincePairKinds.lean).

[Appendix CPD](paper/quincecopies.tex) uses [the high-side multiplier](Ternary/QuinceCopiesSide.lean) to establish [the reversed trace formula](Ternary/QuinceCopiesProduct.lean).

[Appendix CPC](paper/quincemissing.tex) uses [the low multiplier](Ternary/QuinceMissingSide.lean) to establish [the explicit low trace formula](Ternary/QuinceMissingProduct.lean).

[Appendix CPB](paper/quinceweight.tex) uses [the number of pair matches](Ternary/QuinceWeightMatch.lean) to establish [a bound on the combined mask size](Ternary/QuinceWeightSize.lean).

[Appendix CPA](paper/quincetrace.tex) uses [the incidence exchange](Ternary/QuinceTraceExchange.lean) to establish [the total low trace size](Ternary/QuinceTraceExact.lean).

[Appendix COZ](paper/quincecount.tex) uses [the product on one occurrence](Ternary/QuinceCountProduct.lean) to establish [the pointwise ordinary count](Ternary/QuinceCountTally.lean).

[Appendix COY](paper/quinceordinary.tex) uses [a vertex incidence](Ternary/QuinceOrdinaryPart.lean) to establish [the recursive trace size](Ternary/QuinceOrdinaryUnion.lean).

[Appendix COX](paper/quincevertex.tex) uses [the ordinary vertex map](Ternary/QuinceVertexPoint.lean) to establish [the number of alternatives on a side](Ternary/QuinceVertexWeight.lean).

[Appendix COW](paper/pulsatillareserve.tex) uses [the necessary expense in a small cover](Ternary/PulsatillaReserveObstruction.lean) to establish [a quantitative surplus without clashes](Ternary/PulsatillaReserveSurplus.lean).

[Appendix COV](paper/pulsatillaprice.tex) uses [the full lower bound on high occurrences](Ternary/PulsatillaPriceRaw.lean) to establish [a simpler count with a width parameter](Ternary/PulsatillaPriceCount.lean).

[Appendix COU](paper/pulsatillalifted.tex) uses [a cap restricted to high occurrences](Ternary/PulsatillaLiftedCap.lean) to establish [the comparison with the ordinary reserve](Ternary/PulsatillaLiftedCompare.lean).

[Appendix COT](paper/pulsatillascore.tex) uses [a quadratic denominator](Ternary/PulsatillaScoreGlobal.lean) to establish [a linear denominator valid for every reference](Ternary/PulsatillaScoreUniform.lean).

[Appendix COS](paper/pulsatillacredit.tex) uses [the exact sum of the remainders](Ternary/PulsatillaCreditAdd.lean) to establish [a simultaneous reserve and concentration bound](Ternary/PulsatillaCreditMoment.lean).

[Appendix COR](paper/pulsatillagap.tex) uses [the zero set of the penalty](Ternary/PulsatillaGapSplit.lean) to establish [a lower bound using only the width](Ternary/PulsatillaGapWidth.lean).

[Appendix COQ](paper/pulsatillaoffset.tex) uses [completion of one square](Ternary/PulsatillaOffsetCoefficient.lean) to establish [the exact price including unused capacity](Ternary/PulsatillaOffsetOffset.lean).

[Appendix COP](paper/pulsatillaupper.tex) uses [the unsigned square identity](Ternary/PulsatillaUpperGap.lean) to establish [the zero-distance case](Ternary/PulsatillaUpperClose.lean).

[Appendix COO](paper/pulsatillatally.tex) uses [the sum of doubled tolls](Ternary/PulsatillaTallyTable.lean) to establish [the tilted directed incidence inequality](Ternary/PulsatillaTallyWeighted.lean).

[Appendix CON](paper/pulsatillaarea.tex) uses [exchange of two finite sums](Ternary/PulsatillaAreaSwap.lean) to establish [a uniform lower bound for the toll](Ternary/PulsatillaAreaFloor.lean).

[Appendix COM](paper/pulsatillatilt.tex) uses [the general expanded first moment](Ternary/PulsatillaTiltIdentity.lean) to establish [the doubled toll at offset two](Ternary/PulsatillaTiltExact.lean).

[Appendix COL](paper/pulsatillarisk.tex) uses [the local exceptional increment](Ternary/PulsatillaRiskOne.lean) to establish [the updated count of pairs](Ternary/PulsatillaRiskPair.lean).

[Appendix COK](paper/pulsatillahits.tex) uses [the scalar contribution of a side](Ternary/PulsatillaHitsStep.lean) to establish [the unexpanded first moment](Ternary/PulsatillaHitsToll.lean).

[Appendix COJ](paper/pulsatillaseat.tex) uses [the direct toll recursion](Ternary/PulsatillaSeatInside.lean) to establish [the extra term for an expanded face](Ternary/PulsatillaSeatOuter.lean).

[Appendix COI](paper/pulsatillabalance.tex) uses [insertion of the head bit](Ternary/PulsatillaBalanceGrow.lean) to establish [a common coefficient outside the sum](Ternary/PulsatillaBalanceScale.lean).

[Appendix COH](paper/pulsatillastrict.tex) uses [the product formula for upper weight](Ternary/PulsatillaStrictHigh.lean) to establish [its precise vanishing criterion](Ternary/PulsatillaStrictZero.lean).

[Appendix COG](paper/pulsatillabase.tex) uses [the individual obstruction](Ternary/PulsatillaBaseLocal.lean) to establish [equivalence with the upper-mask condition](Ternary/PulsatillaBaseBoundary.lean).

[Appendix COF](paper/pulsatillamatch.tex) uses [the fixed singleton positions](Ternary/PulsatillaMatchFuel.lean) to establish [the dimension identity for the linear price](Ternary/PulsatillaMatchRoom.lean).

[Appendix COE](paper/pulsatillacut.tex) uses [additivity of the toll](Ternary/PulsatillaCutSum.lean) to establish [the offset on its upper face](Ternary/PulsatillaCutSplit.lean).

[Appendix COD](paper/pulsatillaquery.tex) uses [one new query bit](Ternary/PulsatillaQueryWeight.lean) to establish [the sum over every subset](Ternary/PulsatillaQueryAverage.lean).

[Appendix COC](paper/pulsatilladirection.tex) uses [the direct parity sum](Ternary/PulsatillaDirectionRemainder.lean) to establish [evenness before expansion](Ternary/PulsatillaDirectionDirection.lean).

[Appendix COB](paper/pulsatillachoose.tex) uses [the filter of eligible voters](Ternary/PulsatillaChooseCast.lean) to establish [two actual witnesses for every subset](Ternary/PulsatillaChooseChoose.lean).

[Appendix COA](paper/pulsatillatoken.tex) uses [the inner face](Ternary/PulsatillaTokenClean.lean) to establish [the directed radius-one face expansion](Ternary/PulsatillaTokenRadius.lean).

[Appendix CNZ](paper/pulsatillafuse.tex) uses [the selected pair count](Ternary/PulsatillaFuseEdges.lean) to establish [identification of all exceptional positions](Ternary/PulsatillaFuseForm.lean).

[Appendix CNY](paper/pulsatillalift.tex) uses [the side-by-side criterion](Ternary/PulsatillaLiftCell.lean) to establish [the product eligibility test](Ternary/PulsatillaLiftVector.lean).

[Appendix CNX](paper/pulsatillamark.tex) uses [the sum of both fares](Ternary/PulsatillaMarkSum.lean) to establish [two units of demand without signs](Ternary/PulsatillaMarkTwo.lean).

[Appendix CNW](paper/pulsatillamap.tex) uses [both parities recorded in one bit](Ternary/PulsatillaMapParity.lean) to establish [the exact sum of the two distances](Ternary/PulsatillaMapMap.lean).

[Appendix CNV](paper/pulsatillaintro.tex) uses [the direct counter](Ternary/PulsatillaIntroState.lean) to establish [unit capacity of the second counter](Ternary/PulsatillaIntroBound.lean).

[Appendix CNU](paper/pulsatillatwin.tex) uses [agreement of the two parities](Ternary/PulsatillaTwinEven.lean) to establish [the paired distance transition](Ternary/PulsatillaTwinPayment.lean).

[Appendix CNT](paper/pulsatillasmall.tex) uses [two disjoint flags](Ternary/PulsatillaSmallRule.lean) to establish [the three transition types](Ternary/PulsatillaSmallEntries.lean).

[Appendix CNS](paper/pulsatillagauge.tex) uses [subadditivity on the list](Ternary/PulsatillaGaugeSum.lean) to establish [a separate lower bound in each orientation](Ternary/PulsatillaGaugeDemand.lean).

[Appendix CNR](paper/pulsatillaodd.tex) uses [cyclic distance](Ternary/PulsatillaOddFare.lean) to establish [its odd, even and vanishing multipliers](Ternary/PulsatillaOddLaws.lean).

[Appendix CNQ](paper/pulsatillaexact.tex) uses [a constant table](Ternary/PulsatillaExactConstant.lean) to establish [the residue of the exact tally](Ternary/PulsatillaExactTally.lean).

[Appendix CNP](paper/pulsatillaproduct.tex) uses [the product of actual side readings](Ternary/PulsatillaProductBox.lean) to establish [the sum over a list with multiplicity](Ternary/PulsatillaProductList.lean).

[Appendix CNO](paper/pulsatillascalar.tex) uses [one scalar rule](Ternary/PulsatillaScalarSide.lean) to establish [homogeneity of the product probe](Ternary/PulsatillaScalarCube.lean).

[Appendix CNN](paper/pulsatillafold.tex) uses [linearity of a line](Ternary/PulsatillaFoldLine.lean) to establish [additivity on the entire grid](Ternary/PulsatillaFoldGrid.lean).

[Appendix CNM](paper/pulsatillatotal.tex) uses [unselected membership](Ternary/PulsatillaTotalRead.lean) to establish [opposite readings of a selected pair](Ternary/PulsatillaTotalAcross.lean).

[Appendix CNL](paper/pulsatillasignal.tex) uses [two cyclic orientations](Ternary/PulsatillaSignalLetter.lean) to establish [the common residue of the letter sums](Ternary/PulsatillaSignalMass.lean).

[Appendix CNK](paper/primulamain.tex) uses [the zero-saving range](Ternary/PrimulaMainBeyond.lean) to establish [the exact minimum at every depth](Ternary/PrimulaMainExact.lean).

[Appendix CNJ](paper/primulaequality.tex) uses [sharpness without a universal test](Ternary/PrimulaEqualitySecond.lean) to establish [sharpness in the unrestricted synchronized case](Ternary/PrimulaEqualityFirst.lean).

[Appendix CNI](paper/primulafree.tex) uses [the universal singleton bill](Ternary/PrimulaFreeTest.lean) to establish [the absence of universal coordinates](Ternary/PrimulaFreeFree.lean).

[Appendix CNH](paper/primulabottom.tex) uses [the zero-dimensional count](Ternary/PrimulaBottomZero.lean) to establish [the unrestricted synchronized optimum](Ternary/PrimulaBottomBottom.lean).

[Appendix CNG](paper/primulaforced.tex) uses [the impossibility of a hole](Ternary/PrimulaForcedLimit.lean) to establish [a full-cost realization](Ternary/PrimulaForcedAttain.lean).

[Appendix CNF](paper/primulaoptimum.tex) uses [attainment at prescribed depth](Ternary/PrimulaOptimumExist.lean) to establish [optimality among all synchronized competitors](Ternary/PrimulaOptimumOptimum.lean).

[Appendix CNE](paper/primulaconstruct.tex) uses [the combined size](Ternary/PrimulaConstructSize.lean) to establish [equality in the power estimate](Ternary/PrimulaConstructEquality.lean).

[Appendix CND](paper/primulacost.tex) uses [the padded first-class saving](Ternary/PrimulaCostFirst.lean) to establish [the exact middle size of the other class](Ternary/PrimulaCostSecond.lean).

[Appendix CNC](paper/primulaformula.tex) uses [the two padded classes](Ternary/PrimulaFormulaBuild.lean) to establish [their exact first missed depth](Ternary/PrimulaFormulaReadout.lean).

[Appendix CNB](paper/primulapad.tex) uses [a depth-preserving lift](Ternary/PrimulaPadWitness.lean) to establish [the padded hole at exact depth](Ternary/PrimulaPadHole.lean).

[Appendix CNA](paper/primulataller.tex) uses [coverage below the core depth](Ternary/PrimulaTallerLow.lean) to establish [coverage after adding free letters](Ternary/PrimulaTallerPreserve.lean).

[Appendix CMZ](paper/primulaguard.tex) uses [preservation of the two side relations](Ternary/PrimulaGuardKeep.lean) to establish [preservation of exact coverage](Ternary/PrimulaGuardExact.lean).

[Appendix CMY](paper/primulaadd.tex) uses [the padded list](Ternary/PrimulaAddPad.lean) to establish [its multiplicative cost](Ternary/PrimulaAddCost.lean).

[Appendix CMX](paper/primulacore.tex) uses [the punctured tally](Ternary/PrimulaCoreProfile.lean) to establish [the synchronized core double cover](Ternary/PrimulaCoreCover.lean).

[Appendix CMW](paper/primulahole.tex) uses [the punctured wall recursion](Ternary/PrimulaHolePuncture.lean) to establish [its exact one-box saving](Ternary/PrimulaHoleCost.lean).

[Appendix CMV](paper/primulastock.tex) uses [the construction by wall cuts](Ternary/PrimulaStockFull.lean) to establish [the size and point tally of the partition](Ternary/PrimulaStockComplete.lean).

[Appendix CMU](paper/primularemove.tex) uses [the wall cut](Ternary/PrimulaRemoveAgree.lean) to establish [the ordinary cut on the other class](Ternary/PrimulaRemoveSeparate.lean).

[Appendix CMT](paper/primulacut.tex) uses [the complementary prefix lists](Ternary/PrimulaCutSplit.lean) to establish [preservation of the tail tally](Ternary/PrimulaCutCount.lean).

[Appendix CMS](paper/primularing.tex) uses [the off-corner evaluation](Ternary/PrimulaRingOutside.lean) to establish [the exceptional top tally](Ternary/PrimulaRingTop.lean).

[Appendix CMR](paper/primulacircuit.tex) uses [the twisted boundary term](Ternary/PrimulaCircuitOdd.lean) to establish [the opposite correction for ordinary closure](Ternary/PrimulaCircuitEven.lean).

[Appendix CMQ](paper/primulapaths.tex) uses [closing with both starts](Ternary/PrimulaPathsClose.lean) to establish [the cyclic list size](Ternary/PrimulaPathsNumber.lean).

[Appendix CMP](paper/primulasingle.tex) uses [the comparison with the two parity lists](Ternary/PrimulaSingleCount.lean) to establish [uniqueness at a fixed terminal state](Ternary/PrimulaSingleSplit.lean).

[Appendix CMO](paper/primulasolid.tex) uses [the number of prescribed walks](Ternary/PrimulaSolidLengths.lean) to establish [the two-branch tally formula](Ternary/PrimulaSolidStep.lean).

[Appendix CMN](paper/primulawords.tex) uses [the parity walk recursion](Ternary/PrimulaWordsPaths.lean) to establish [membership of every walk in the second class](Ternary/PrimulaWordsClan.lean).

[Appendix CMM](paper/primulacorners.tex) uses [the corner tally](Ternary/PrimulaCornersCorner.lean) to establish [the top and lower depth evaluations](Ternary/PrimulaCornersDepth.lean).

[Appendix CML](paper/primulalists.tex) uses [the synchronization rule](Ternary/PrimulaListsSync.lean) to establish [the two alphabets of the construction](Ternary/PrimulaListsBits.lean).

[Appendix CMK](paper/primulaside.tex) uses [closure under concatenation](Ternary/PrimulaSideClan.lean) to establish [closure under prefixing](Ternary/PrimulaSideLift.lean).

[Appendix CMJ](paper/primulacolour.tex) uses [the side relation on a box](Ternary/PrimulaColourRow.lean) to establish [the same relation in the coordinate table](Ternary/PrimulaColourRead.lean).

[Appendix CMI](paper/primroseedge.tex) uses [the complete readout](Ternary/PrimroseEdgeFull.lean) to establish [pointwise rigidity at maximum delay](Ternary/PrimroseEdgeEdge.lean).

[Appendix CMH](paper/primrosephysical.tex) uses [the balanced lower face](Ternary/PrimrosePhysicalFace.lean) to establish [a depth-controlled physical witness](Ternary/PrimrosePhysicalDepth.lean).

[Appendix CMG](paper/primrosepositive.tex) uses [the unit tally interpretation](Ternary/PrimrosePositiveOnes.lean) to establish [strict balance on the witness](Ternary/PrimrosePositiveStrict.lean).

[Appendix CMF](paper/primrosehole.tex) uses [the equivalence with shallow coverage](Ternary/PrimroseHoleCriterion.lean) to establish [the geometric exponential estimate](Ternary/PrimroseHolePrice.lean).

[Appendix CME](paper/primrosedepth.tex) uses [the depth of an uncovered point](Ternary/PrimroseDepthObstruction.lean) to establish [realizing a given doubled selection](Ternary/PrimroseDepthWitness.lean).

[Appendix CMD](paper/primroseequate.tex) uses [the identification of the second tally](Ternary/PrimroseEquateIdentify.lean) to establish [the missed-point criterion](Ternary/PrimroseEquateZero.lean).

[Appendix CMC](paper/primrosepoint.tex) uses [the joint readout of one word](Ternary/PrimrosePointLink.lean) to establish [the pointwise bill identity](Ternary/PrimrosePointFormula.lean).

[Appendix CMB](paper/primroseskip.tex) uses [the ordinary branch](Ternary/PrimroseSkipOrdinary.lean) to establish [the full one-trit step](Ternary/PrimroseSkipHead.lean).

[Appendix CMA](paper/primrosetrace.tex) uses [the empty identity](Ternary/PrimroseTraceEmpty.lean) to establish [the alternative ordinary filter](Ternary/PrimroseTraceOther.lean).

[Appendix CLZ](paper/primroseselect.tex) uses [the readout inclusion](Ternary/PrimroseSelectSublist.lean) to establish [realization of every sublist](Ternary/PrimroseSelectOnto.lean).

[Appendix CLY](paper/primroseindex.tex) uses [the count of distinguished trits](Ternary/PrimroseIndexHeight.lean) to establish [the length of the test selection](Ternary/PrimroseIndexIndex.lean).

[Appendix CLX](paper/primroseread.tex) uses [the coordinate gates](Ternary/PrimroseReadGates.lean) to establish [the tally of the surviving labels](Ternary/PrimroseReadTally.lean).

[Appendix CLW](paper/primroselevel.tex) uses [the one-box limit](Ternary/PrimroseLevelLast.lean) to establish [the full strict profile at equality](Ternary/PrimroseLevelShape.lean).

[Appendix CLV](paper/primroseactual.tex) uses [universal acceptance below seven quarters](Ternary/PrimroseActualSingle.lean) to establish [forced coincident fair tests below fifteen eighths](Ternary/PrimroseActualPair.lean).

[Appendix CLU](paper/primrosegap.tex) uses [an actual parity sublist](Ternary/PrimroseGapInverse.lean) to establish [the strict inverse threshold](Ternary/PrimroseGapShort.lean).

[Appendix CLT](paper/primrosecover.tex) uses [the exponential box bound](Ternary/PrimroseCoverGeneral.lean) to establish [the seven-quarters bound without a universal test](Ternary/PrimroseCoverNoSingle.lean).

[Appendix CLS](paper/primroseblock.tex) uses [a compulsory doubling](Ternary/PrimroseBlockCenter.lean) to establish [a quantitatively short parity witness](Ternary/PrimroseBlockWitness.lean).

[Appendix CLR](paper/primrosetotal.tex) uses [the two exterior counts](Ternary/PrimroseTotalOutside.lean) to establish [the combined section bound](Ternary/PrimroseTotalTotal.lean).

[Appendix CLQ](paper/primrosepartial.tex) uses [the delayed cost of the first class](Ternary/PrimrosePartialMiddle.lean) to establish [the full cost without doubling](Ternary/PrimrosePartialPlain.lean).

[Appendix CLP](paper/primrosecancel.tex) uses [cancelling the area with a charge](Ternary/PrimroseCancelTax.lean) to establish [the no-excess cancellation](Ternary/PrimroseCancelQuiet.lean).

[Appendix CLO](paper/primroseguard.tex) uses [the safety of a middle section](Ternary/PrimroseGuardSafe.lean) to establish [the bound on its special bills](Ternary/PrimroseGuardTransfer.lean).

[Appendix CLN](paper/primrosetight.tex) uses [the one-parity evaluation](Ternary/PrimroseTightInteger.lean) to establish [the exact unweighted excess](Ternary/PrimroseTightTotal.lean).

[Appendix CLM](paper/primroseceiling.tex) uses [the undoubled integer ceiling](Ternary/PrimroseCeilingInteger.lean) to establish [the uniform ceiling](Ternary/PrimroseCeilingTotal.lean).

[Appendix CLL](paper/primrosebound.tex) uses [the integral product inequality](Ternary/PrimroseBoundInteger.lean) to establish [an exponential bound for the cube total](Ternary/PrimroseBoundTotal.lean).

[Appendix CLK](paper/primroseweight.tex) uses [factoring the scaled power](Ternary/PrimroseWeightFactor.lean) to establish [the simultaneous conversion of both sides](Ternary/PrimroseWeightBoth.lean).

[Appendix CLJ](paper/primrosecube.tex) uses [the skipped coefficient](Ternary/PrimroseCubeStep.lean) to establish [the exact scaling of the product](Ternary/PrimroseCubeConvert.lean).

[Appendix CLI](paper/primrosehalf.tex) uses [the include or skip recurrence](Ternary/PrimroseHalfSum.lean) to establish [the equal-weight specialization](Ternary/PrimroseHalfHalf.lean).

[Appendix CLH](paper/primrosepowers.tex) uses [normalizing the charges](Ternary/PrimrosePowersRatio.lean) to establish [the denominator identity](Ternary/PrimrosePowersRaised.lean).

[Appendix CLG](paper/proteamain.tex) uses [the exponential bound](Ternary/ProteaMainPower.lean) to establish [the one-pivot identity](Ternary/ProteaMainSharp.lean).

[Appendix CLF](paper/proteaall.tex) uses [the unrestricted cap inequality](Ternary/ProteaAllCap.lean) to establish [the no-doubling case](Ternary/ProteaAllZero.lean).

[Appendix CLE](paper/proteafinal.tex) uses [the two-branch recurrence](Ternary/ProteaFinalBranch.lean) to establish [preservation of a common cap](Ternary/ProteaFinalBudget.lean).

[Appendix CLD](paper/proteatriple.tex) uses [the bound on every classified family](Ternary/ProteaTripleBoth.lean) to establish [the given delay](Ternary/ProteaTripleReturn.lean).

[Appendix CLC](paper/proteacouple.tex) uses [the three-record bound](Ternary/ProteaCoupleThreeArms.lean) to establish [the two exceptions in original order](Ternary/ProteaCouplePermutation.lean).

[Appendix CLB](paper/proteabound.tex) uses [the three constraints in a common model](Ternary/ProteaBoundThree.lean) to establish [the complete signed payment](Ternary/ProteaBoundPayment.lean).

[Appendix CLA](paper/proteasimple.tex) uses [the leading pair data](Ternary/ProteaSimpleCollect.lean) to establish [the complete pair bound](Ternary/ProteaSimpleSingleEdge.lean).

[Appendix CKZ](paper/proteaband.tex) uses [one edge payment](Ternary/ProteaBandPair.lean) to establish [payment for all three edges](Ternary/ProteaBandCycle.lean).

[Appendix CKY](paper/proteablank.tex) uses [nonnegative prices](Ternary/ProteaBlankTop.lean) to establish [a safe common contraction](Ternary/ProteaBlankFactor.lean).

[Appendix CKX](paper/proteathree.tex) uses [the two-record shift](Ternary/ProteaThreeShift.lean) to establish [the full triangle expansion](Ternary/ProteaThreeExpansion.lean).

[Appendix CKW](paper/proteapair.tex) uses [one leading record](Ternary/ProteaPairSingle.lean) to establish [the two-record formula](Ternary/ProteaPairExpansion.lean).

[Appendix CKV](paper/proteatriangle.tex) uses [the actual exclusive-or arm](Ternary/ProteaTriangleXor.lean) to establish [the last symmetric price](Ternary/ProteaTriangleTriple.lean).

[Appendix CKU](paper/proteapaired.tex) uses [the last blank factor](Ternary/ProteaPairedBase.lean) to establish [one additional record](Ternary/ProteaPairedOpen.lean).

[Appendix CKT](paper/proteacompare.tex) uses [the numerical inequality](Ternary/ProteaCompareNumbers.lean) to establish [the actual crossing charge](Ternary/ProteaCompareActual.lean).

[Appendix CKS](paper/proteasquare.tex) uses [two upper bounds](Ternary/ProteaSquareLimit.lean) to establish [the product comparison](Ternary/ProteaSquareJoint.lean).

[Appendix CKR](paper/proteamean.tex) uses [the mean comparison](Ternary/ProteaMeanCompare.lean) to establish [the common pair ceiling](Ternary/ProteaMeanCeiling.lean).

[Appendix CKQ](paper/proteacross.tex) uses [the symmetric price range](Ternary/ProteaCrossPrice.lean) to establish [a common lower product](Ternary/ProteaCrossSquare.lean).

[Appendix CKP](paper/proteastar.tex) uses [the two fan cases](Ternary/ProteaStarBound.lean) to establish [the original product bound](Ternary/ProteaStarVolume.lean).

[Appendix CKO](paper/proteaoriented.tex) uses [the common row sum](Ternary/ProteaOrientedMove.lean) to establish [transfer back to the old order](Ternary/ProteaOrientedTransfer.lean).

[Appendix CKN](paper/proteashift.tex) uses [the first central contribution](Ternary/ProteaShiftFirst.lean) to establish [the full central estimate](Ternary/ProteaShiftSecond.lean).

[Appendix CKM](paper/protealate.tex) uses [the disjoint product bound](Ternary/ProteaLateBound.lean) to establish [the actual payment hypotheses](Ternary/ProteaLateActual.lean).

[Appendix CKL](paper/proteaone.tex) uses [the oriented price](Ternary/ProteaOneOriented.lean) to establish [the unused power](Ternary/ProteaOneUnused.lean).

[Appendix CKK](paper/protealimit.tex) uses [the sign of the suffix](Ternary/ProteaLimitSignControl.lean) to establish [the one-deficit product estimate](Ternary/ProteaLimitBound.lean).

[Appendix CKJ](paper/protearise.tex) uses [the unpaid case](Ternary/ProteaRiseOther.lean) to establish [the two alternatives](Ternary/ProteaRiseBoth.lean).

[Appendix CKI](paper/proteacenter.tex) uses [positivity under full payment](Ternary/ProteaCenterPositive.lean) to establish [the upper estimate with a paid factor](Ternary/ProteaCenterFirst.lean).

[Appendix CKH](paper/proteasplit.tex) uses [the central product identity](Ternary/ProteaSplitProduct.lean) to establish [the common size budget](Ternary/ProteaSplitActive.lean).

[Appendix CKG](paper/proteafree.tex) uses [splitting integer exponents](Ternary/ProteaFreeIndices.lean) to establish [the two-term rearrangement](Ternary/ProteaFreeIdentity.lean).

[Appendix CKF](paper/proteaformula.tex) uses [the leading shift](Ternary/ProteaFormulaParents.lean) to establish [the containing centre](Ternary/ProteaFormulaCenter.lean).

[Appendix CKE](paper/proteacover.tex) uses [the disjoint evaluation](Ternary/ProteaCoverUnshifted.lean) to establish [the shifted evaluation](Ternary/ProteaCoverShifted.lean).

[Appendix CKD](paper/proteadifference.tex) uses [the signed product identity](Ternary/ProteaDifferenceSigned.lean) to establish [its full-mark specialization](Ternary/ProteaDifferenceTotal.lean).

[Appendix CKC](paper/proteainside.tex) uses [the total size bound](Ternary/ProteaInsideSize.lean) to establish [a division-free factorization](Ternary/ProteaInsidePowers.lean).

[Appendix CKB](paper/proteasum.tex) uses [containment after deletion](Ternary/ProteaSumCover.lean) to establish [the exact remaining length](Ternary/ProteaSumLength.lean).

[Appendix CKA](paper/proteaaway.tex) uses [a disjoint mark](Ternary/ProteaAwayOutside.lean) to establish [the unmarked identity](Ternary/ProteaAwayUnmarked.lean).

[Appendix CJZ](paper/proteaalone.tex) uses [preservation of avoidance](Ternary/ProteaAloneClear.lean) to establish [the exterior factorization](Ternary/ProteaAloneFactor.lean).

[Appendix CJY](paper/proteaexpand.tex) uses [basis sublists](Ternary/ProteaExpandFree.lean) to establish [disjointness in the suffix](Ternary/ProteaExpandTail.lean).

[Appendix CJX](paper/proteaproduct.tex) uses [the first contraction](Ternary/ProteaProductEarly.lean) to establish [the blank-arm contraction](Ternary/ProteaProductBlank.lean).

[Appendix CJW](paper/proteacharges.tex) uses [the two finite products](Ternary/ProteaChargesLists.lean) to establish [their leading factors](Ternary/ProteaChargesSingle.lean).

[Appendix CJV](paper/proteapowers.tex) uses [unit interval products](Ternary/ProteaPowersUnit.lean) to establish [decreasing powers](Ternary/ProteaPowersDecrease.lean).

[Appendix CJU](paper/poppyblank.tex) uses [the common blank multiplier](Ternary/PoppyBlankAll.lean) to establish [the pure exterior case](Ternary/PoppyBlankPure.lean).

[Appendix CJT](paper/poppytwist.tex) uses [the empty-list price](Ternary/PoppyTwistPrice.lean) to establish [the empty-arm multiplier](Ternary/PoppyTwistWidth.lean).

[Appendix CJS](paper/poppyshift.tex) uses [the shifted expression](Ternary/PoppyShiftShift.lean) to establish [a single recurrence after restoring the pivot](Ternary/PoppyShiftRecurrence.lean).

[Appendix CJR](paper/poppysplit.tex) uses [the membership change](Ternary/PoppySplitToggle.lean) to establish [commutation with complement](Ternary/PoppySplitOpposite.lean).

[Appendix CJQ](paper/poppyvalue.tex) uses [relative complementation](Ternary/PoppyValueInside.lean) to establish [the size identity](Ternary/PoppyValueOutside.lean).

[Appendix CJP](paper/poppypivot.tex) uses [the exact product identity](Ternary/PoppyPivotCombine.lean) to establish [the original test order](Ternary/PoppyPivotRealized.lean).

[Appendix CJO](paper/poppypoint.tex) uses [the pointwise pivot factor](Ternary/PoppyPointFactor.lean) to establish [the sum with the pivot restored](Ternary/PoppyPointLinear.lean).

[Appendix CJN](paper/poppysolve.tex) uses [the unmarked sum](Ternary/PoppySolveUnmarked.lean) to establish [the fully marked inner sum](Ternary/PoppySolveInner.lean).

[Appendix CJM](paper/poppyaverage.tex) uses [induction over actual records](Ternary/PoppyAverageInduction.lean) to establish [empty exterior specialization](Ternary/PoppyAverageEmpty.lean).

[Appendix CJL](paper/poppystep.tex) uses [the two admissible children](Ternary/PoppyStepTails.lean) to establish [the restored mass](Ternary/PoppyStepRestore.lean).

[Appendix CJK](paper/poppynext.tex) uses [the inner recursion](Ternary/PoppyNextValue.lean) to establish [factoring the common exterior weight](Ternary/PoppyNextCost.lean).

[Appendix CJJ](paper/poppybill.tex) uses [the change at a single row](Ternary/PoppyBillChange.lean) to establish [the coupled recurrence](Ternary/PoppyBillSum.lean).

[Appendix CJI](paper/poppymix.tex) uses [the unpivoted sum](Ternary/PoppyMixTable.lean) to establish [inserting one more factor](Ternary/PoppyMixEnter.lean).

[Appendix CJH](paper/poppycharacter.tex) uses [the negative character](Ternary/PoppyCharacterNegative.lean) to establish [toggling both masks](Ternary/PoppyCharacterMasks.lean).

[Appendix CJG](paper/poppyindex.tex) uses [the exact length increase](Ternary/PoppyIndexLength.lean) to establish [the width exponent](Ternary/PoppyIndexCharge.lean).

[Appendix CJF](paper/poppydrop.tex) uses [heredity of the model](Ternary/PoppyDropTail.lean) to establish [avoidance after a toggle](Ternary/PoppyDropLegs.lean).

[Appendix CJE](paper/poppyfair.tex) uses [the unmarked product](Ternary/PoppyFairZero.lean) to establish [the two-block moment](Ternary/PoppyFairParts.lean).

[Appendix CJD](paper/poppyrule.tex) uses [the empty product](Ternary/PoppyRuleBase.lean) to establish [the general free-basis formula](Ternary/PoppyRuleInduct.lean).

[Appendix CJC](paper/poppyturn.tex) uses [skipping a free bit](Ternary/PoppyTurnSkip.lean) to establish [marking that free bit](Ternary/PoppyTurnMark.lean).

[Appendix CJB](paper/poppyhalf.tex) uses [addition at equal mass](Ternary/PoppyHalfPlus.lean) to establish [subtraction at equal mass](Ternary/PoppyHalfMinus.lean).

[Appendix CJA](paper/poppyfork.tex) uses [the signed leading step](Ternary/PoppyForkRaw.lean) to establish [the unsigned leading step](Ternary/PoppyForkOpen.lean).

[Appendix CIZ](paper/poppypart.tex) uses [exact equal halves](Ternary/PoppyPartEqual.lean) to establish [the cast mass identity](Ternary/PoppyPartAdd.lean).

[Appendix CIY](paper/poppysample.tex) uses [the answer partition](Ternary/PoppySampleSplit.lean) to establish [extraction on each part](Ternary/PoppySamplePull.lean).

[Appendix CIX](paper/poppyproduct.tex) uses [concatenation of products](Ternary/PoppyProductProduct.lean) to establish [order invariance](Ternary/PoppyProductOrder.lean).

[Appendix CIW](paper/poppysign.tex) uses [the sign of one bit](Ternary/PoppySignBit.lean) to establish [two character product identities](Ternary/PoppySignLink.lean).

[Appendix CIV](paper/petuniageneral.tex) uses [the crossing width limits](Ternary/PetuniaGeneralCross.lean) to establish [classification with simultaneous prices](Ternary/PetuniaGeneralFull.lean).

[Appendix CIU](paper/petuniastar.tex) uses [the linear family bound](Ternary/PetuniaStarLinear.lean) to establish [the oriented fan bound](Ternary/PetuniaStarOriented.lean).

[Appendix CIT](paper/petuniacut.tex) uses [the nested cost](Ternary/PetuniaCutCost.lean) to establish [the complemented centre test](Ternary/PetuniaCutCenter.lean).

[Appendix CIS](paper/petuniafree.tex) uses [the combined disjoint cost](Ternary/PetuniaFreeDisjoint.lean) to establish [at most one unpaid position in a pair](Ternary/PetuniaFreeHeavy.lean).

[Appendix CIR](paper/petuniamain.tex) uses [the two circuit prices](Ternary/PetuniaMainTwo.lean) to establish [compatibility on every pair](Ternary/PetuniaMainJoint.lean).

[Appendix CIQ](paper/petuniamirror.tex) uses [the pointwise inclusion test](Ternary/PetuniaMirrorBits.lean) to establish [the nested distance identity](Ternary/PetuniaMirrorNested.lean).

[Appendix CIP](paper/petuniasides.tex) uses [complementary counts](Ternary/PetuniaSidesCounting.lean) to establish [exact addition of leg sizes](Ternary/PetuniaSidesDisjoint.lean).

[Appendix CIO](paper/petuniashared.tex) uses [the second positive witness](Ternary/PetuniaSharedWitness.lean) to establish [simultaneous circuit inequalities](Ternary/PetuniaSharedRelations.lean).

[Appendix CIN](paper/petuniaflips.tex) uses [retention of equal bits](Ternary/PetuniaFlipsTwo.lean) to establish [the simultaneous positive outputs](Ternary/PetuniaFlipsRead.lean).

[Appendix CIM](paper/petuniaedge.tex) uses [omitting a common bit](Ternary/PetuniaEdgeMembership.lean) to establish [the direct witness](Ternary/PetuniaEdgeWitness.lean).

[Appendix CIL](paper/petuniabound.tex) uses [selecting both positional lists](Ternary/PetuniaBoundSelections.lean) to establish [the common lower threshold](Ternary/PetuniaBoundSupport.lean).

[Appendix CIK](paper/petuniacycle.tex) uses [the direct parity equation](Ternary/PetuniaCycleDirect.lean) to establish [the pivot-complemented equation](Ternary/PetuniaCycleReverse.lean).

[Appendix CIJ](paper/petuniasign.tex) uses [symmetric-difference parities](Ternary/PetuniaSignDifference.lean) to establish [the output comparison](Ternary/PetuniaSignDecode.lean).

[Appendix CII](paper/petuniaangle.tex) uses [mask addition](Ternary/PetuniaAngleBinary.lean) to establish [the complement rule](Ternary/PetuniaAngleEqual.lean).

[Appendix CIH](paper/petuniarecord.tex) uses [fairness on short positive selections](Ternary/PetuniaRecordShort.lean) to establish [the supported relation bound](Ternary/PetuniaRecordLower.lean).

[Appendix CIG](paper/petuniaglobal.tex) uses [residual permutations](Ternary/PetuniaGlobalReorder.lean) to establish [a statement on every positional pair](Ternary/PetuniaGlobalPairs.lean).

[Appendix CIF](paper/petuniaalternatives.tex) uses [the combinatorial classification](Ternary/PetuniaAlternativesForms.lean) to establish [the actual shortest-doubling model](Ternary/PetuniaAlternativesActual.lean).

[Appendix CIE](paper/petuniatriple.tex) uses [crossing of all three pairs](Ternary/PetuniaTripleArcs.lean) to establish [the exceptional alternatives](Ternary/PetuniaTripleShape.lean).

[Appendix CID](paper/petunialock.tex) uses [the symmetric difference](Ternary/PetuniaLockPattern.lean) to establish [vanishing after the third arm](Ternary/PetuniaLockRemaining.lean).

[Appendix CIC](paper/petuniaswitch.tex) uses [agreement across opposite wings](Ternary/PetuniaSwitchAcross.lean) to establish [complete propagation](Ternary/PetuniaSwitchBoth.lean).

[Appendix CIB](paper/petuniacenter.tex) uses [the two containment tests](Ternary/PetuniaCenterChoice.lean) to establish [a fan or a crossing](Ternary/PetuniaCenterStar.lean).

[Appendix CIA](paper/petuniaapart.tex) uses [the nested pair](Ternary/PetuniaApartNest.lean) to establish [the central-arm description](Ternary/PetuniaApartPieces.lean).

[Appendix CHZ](paper/petuniaresidue.tex) uses [the one-per-row test](Ternary/PetuniaResidueSingle.lean) to establish [disjointness of the remainder](Ternary/PetuniaResidueFree.lean).

[Appendix CHY](paper/petuniapairing.tex) uses [support on one-sided rows](Ternary/PetuniaPairingEither.lean) to establish [the remaining capacity](Ternary/PetuniaPairingPressure.lean).

[Appendix CHX](paper/petuniabase.tex) uses [equality on the remaining columns](Ternary/PetuniaBaseBridge.lean) to establish [vanishing off the union](Ternary/PetuniaBaseExternal.lean).

[Appendix CHW](paper/petuniacontext.tex) uses [permuting a thin table](Ternary/PetuniaContextPermute.lean) to establish [exhaustion at the intersection](Ternary/PetuniaContextJoint.lean).

[Appendix CHV](paper/petuniapair.tex) uses [the meeting criterion](Ternary/PetuniaPairRelations.lean) to establish [a positional pair at the front](Ternary/PetuniaPairExtract.lean).

[Appendix CHU](paper/petuniathin.tex) uses [the extended radius](Ternary/PetuniaThinRadius.lean) to establish [the extended diameter](Ternary/PetuniaThinDiameter.lean).

[Appendix CHT](paper/peonyoverall.tex) uses [the quadratic separation budget](Ternary/PeonyOverallPrice.lean) to establish [the full signed model](Ternary/PeonyOverallModel.lean).

[Appendix CHS](paper/peonydouble.tex) uses [the two-price sum](Ternary/PeonyDoubleValues.lean) to establish [the ordered cut size](Ternary/PeonyDoubleCut.lean).

[Appendix CHR](paper/peonythree.tex) uses [the off-diagonal row bound](Ternary/PeonyThreeNear.lean) to establish [exchange of finite sums](Ternary/PeonyThreeSwaps.lean).

[Appendix CHQ](paper/peonytwo.tex) uses [the exact mask filter](Ternary/PeonyTwoSize.lean) to establish [two total length bounds](Ternary/PeonyTwoLoad.lean).

[Appendix CHP](paper/peonyrate.tex) uses [additive list accounting](Ternary/PeonyRateSum.lean) to establish [exchange of incidence sums](Ternary/PeonyRateExchange.lean).

[Appendix CHO](paper/peonybills.tex) uses [an unrestricted bit bound](Ternary/PeonyBillsAll.lean) to establish [pairwise disjoint legs](Ternary/PeonyBillsPair.lean).

[Appendix CHN](paper/peonysale.tex) uses [the separating sublist](Ternary/PeonySaleSeparate.lean) to establish [a diameter of at most two](Ternary/PeonySaleDistance.lean).

[Appendix CHM](paper/peonylock.tex) uses [the exclusive-or response](Ternary/PeonyLockDouble.lean) to establish [an unchanged positive pivot](Ternary/PeonyLockSame.lean).

[Appendix CHL](paper/peonycode.tex) uses [the exterior degree bound](Ternary/PeonyCodeOne.lean) to establish [the interior degree bound](Ternary/PeonyCodeTwo.lean).

[Appendix CHK](paper/peonyheld.tex) uses [the pivot response](Ternary/PeonyHeldPivot.lean) to establish [the interior incidence list](Ternary/PeonyHeldArm.lean).

[Appendix CHJ](paper/peonyright.tex) uses [the full mask response](Ternary/PeonyRightMask.lean) to establish [the exterior incidence list](Ternary/PeonyRightLeg.lean).

[Appendix CHI](paper/peonygatepost.tex) uses [the two disjoint basis parts](Ternary/PeonyGatepostParts.lean) to establish [the concatenated membership bit](Ternary/PeonyGatepostJoin.lean).

[Appendix CHH](paper/peonyturn.tex) uses [one failure bound](Ternary/PeonyTurnAvoid.lean) to establish [the two-name bound](Ternary/PeonyTurnTwo.lean).

[Appendix CHG](paper/peonyflip.tex) uses [one parity toggle](Ternary/PeonyFlipEven.lean) to establish [two possibly equal toggles](Ternary/PeonyFlipToggle.lean).

[Appendix CHF](paper/peonywings.tex) uses [distinctness on the free basis](Ternary/PeonyWingsIndependent.lean) to establish [membership and single-bit tests](Ternary/PeonyWingsFlip.lean).

[Appendix CHE](paper/peonycap.tex) uses [the zero-failure word](Ternary/PeonyCapTruth.lean) to establish [the common negative sign](Ternary/PeonyCapNegative.lean).

[Appendix CHD](paper/peonytop.tex) uses [the ceiling on a positive row](Ternary/PeonyTopCeiling.lean) to establish [the residual budget](Ternary/PeonyTopBalance.lean).

[Appendix CHC](paper/peonyrecovery.tex) uses [the common fibre mass](Ternary/PeonyRecoveryMeasure.lean) to establish [the capacity inequality](Ternary/PeonyRecoveryPay.lean).

[Appendix CHB](paper/peonydata.tex) uses [the positive sublist](Ternary/PeonyDataAnswers.lean) to establish [a full basis cell in its intersection](Ternary/PeonyDataContains.lean).

[Appendix CHA](paper/peonydecode.tex) uses [one conjunction](Ternary/PeonyDecodeKeep.lean) to establish [monotonicity of filtered size](Ternary/PeonyDecodeLength.lean).

[Appendix CGZ](paper/peonysplit.tex) uses [parity agreement](Ternary/PeonySplitParity.lean) to establish [agreement at every output](Ternary/PeonySplitSame.lean).

[Appendix CGY](paper/peonymaximal.tex) uses [positional records](Ternary/PeonyMaximalLift.lean) to establish [one signed model of the original sample](Ternary/PeonyMaximalReady.lean).

[Appendix CGX](paper/peonyextend.tex) uses [signed decoding](Ternary/PeonyExtendList.lean) to establish [splitting the failure parity](Ternary/PeonyExtendCode.lean).

[Appendix CGW](paper/peonyfeed.tex) uses [completion of the free block](Ternary/PeonyFeedComplete.lean) to establish [integrality of every one-test extension](Ternary/PeonyFeedAdd.lean).

[Appendix CGV](paper/peonyrest.tex) uses [one legal step](Ternary/PeonyRestHalt.lean) to establish [termination with no further free test](Ternary/PeonyRestExtend.lean).

[Appendix CGU](paper/peonychoose.tex) uses [extracting one occurrence](Ternary/PeonyChoosePick.lean) to establish [an enlarged free block](Ternary/PeonyChooseTake.lean).

[Appendix CGT](paper/peonyorigin.tex) uses [the initial move](Ternary/PeonyOriginStart.lean) to establish [a fair prefix with a fixed pivot](Ternary/PeonyOriginBegin.lean).

[Appendix CGS](paper/peonyroot.tex) uses [descent in the length of a doubling](Ternary/PeonyRootShortest.lean) to establish [the pivot equation](Ternary/PeonyRootPivot.lean).

[Appendix CGR](paper/peonygate.tex) uses [a surviving row](Ternary/PeonyGateWitness.lean) to establish [strict fairness below the endpoint](Ternary/PeonyGateSmaller.lean).

[Appendix CGQ](paper/peonysafe.tex) uses [permutation invariance](Ternary/PeonySafePermute.lean) to establish [three possible normalized prices](Ternary/PeonySafeClasses.lean).

[Appendix CGP](paper/peonyread.tex) uses [fair and integral rearrangements](Ternary/PeonyReadFairness.lean) to establish [the hereditary capped hypotheses](Ternary/PeonyReadStructure.lean).

[Appendix CGO](paper/peonytransport.tex) uses [commuting filters](Ternary/PeonyTransportIntersection.lean) to establish [a price-preserving lift](Ternary/PeonyTransportPrice.lean).

[Appendix CGN](paper/peonyorder.tex) uses [one adjacent swap](Ternary/PeonyOrderSwap.lean) to establish [transport of selected occurrences](Ternary/PeonyOrderPerm.lean).

[Appendix CGM](paper/orchidactual.tex) uses [actual reordered box occurrences](Ternary/OrchidActualGeneral.lean) to establish [the first-two-axes form](Ternary/OrchidActualTail.lean).

[Appendix CGL](paper/orchidbound.tex) uses [the common-sample inequality](Ternary/OrchidBoundFinal.lean) to establish [permutation of the free coordinates](Ternary/OrchidBoundReorder.lean).

[Appendix CGK](paper/orchidcase.tex) uses [the remaining three-row case](Ternary/OrchidCaseThree.lean) to establish [elimination of the sample size](Ternary/OrchidCaseBoard.lean).

[Appendix CGJ](paper/orchidratio.tex) uses [the sample-size lower bound](Ternary/OrchidRatioSurplus.lean) to establish [the margin before reordering](Ternary/OrchidRatioFull.lean).

[Appendix CGI](paper/orchidbill.tex) uses [summing the line bills](Ternary/OrchidBillSix.lean) to establish [the weighted bound for both classes](Ternary/OrchidBillSheet.lean).

[Appendix CGH](paper/orchidcounts.tex) uses [off-diagonal demand](Ternary/OrchidCountsRim.lean) to establish [six charges from one reserve](Ternary/OrchidCountsLosses.lean).

[Appendix CGG](paper/orchidalignment.tex) uses [the horizontal charge](Ternary/OrchidAlignmentRow.lean) to establish [its vertical counterpart](Ternary/OrchidAlignmentColumn.lean).

[Appendix CGF](paper/orchidcensus.tex) uses [diagonal scaling](Ternary/OrchidCensusDiagonal.lean) to establish [the six unit sections](Ternary/OrchidCensusUnit.lean).

[Appendix CGE](paper/orchidunite.tex) uses [the diagonal profile](Ternary/OrchidUnitePattern.lean) to establish [alignment of every full triple](Ternary/OrchidUniteAlign.lean).

[Appendix CGD](paper/orchidsmall.tex) uses [the third rectangle](Ternary/OrchidSmallThird.lean) to establish [distinct omissions in both coordinates](Ternary/OrchidSmallOrder.lean).

[Appendix CGC](paper/orchidthin.tex) uses [three individual hits](Ternary/OrchidThinWitness.lean) to establish [fullness under a rotation](Ternary/OrchidThinTurn.lean).

[Appendix CGB](paper/orchidlight.tex) uses [the cost at a missing site](Ternary/OrchidLightEmpty.lean) to establish [the five-unit sum](Ternary/OrchidLightHole.lean).

[Appendix CGA](paper/orchidtop.tex) uses [the number sampled](Ternary/OrchidTopSample.lean) to establish [the four-or-more branch](Ternary/OrchidTopLarge.lean).

[Appendix CFZ](paper/orchidsites.tex) uses [nine sites at level two](Ternary/OrchidSitesHigh.lean) to establish [the alternative light site](Ternary/OrchidSitesChoice.lean).

[Appendix CFY](paper/orchidshape.tex) uses [reordering the singleton](Ternary/OrchidShapeSingle.lean) to establish [a common margin up to two](Ternary/OrchidShapeSmall.lean).

[Appendix CFX](paper/orchidempty.tex) uses [the empty sample](Ternary/OrchidEmptyNone.lean) to establish [the singleton cross estimate](Ternary/OrchidEmptyArms.lean).

[Appendix CFW](paper/orchidtwo.tex) uses [distinct omissions](Ternary/OrchidTwoDistinct.lean) to establish [the two-rectangle alternative](Ternary/OrchidTwoAll.lean).

[Appendix CFV](paper/orchidsplit.tex) uses [a three-site sum](Ternary/OrchidSplitSum.lean) to establish [the empty-line estimate](Ternary/OrchidSplitClear.lean).

[Appendix CFU](paper/orchidborder.tex) uses [both missing endpoints](Ternary/OrchidBorderLocal.lean) to establish [a single diagonal charge for six lines](Ternary/OrchidBorderGlobal.lean).

[Appendix CFT](paper/orchidcorners.tex) uses [the unavoidable diagonal](Ternary/OrchidCornersLocal.lean) to establish [the off-diagonal budget](Ternary/OrchidCornersGlobal.lean).

[Appendix CFS](paper/orchidpairs.tex) uses [a weighted rectangle](Ternary/OrchidPairsLocal.lean) to establish [a four-unit list bound](Ternary/OrchidPairsGlobal.lean).

[Appendix CFR](paper/orchidcount.tex) uses [the cross exclusion](Ternary/OrchidCountLocal.lean) to establish [the two-hit cross budget](Ternary/OrchidCountGlobal.lean).

[Appendix CFQ](paper/orchidvolume.tex) uses [the product of two arities](Ternary/OrchidVolumeLocal.lean) to establish [the plane volume bound](Ternary/OrchidVolumeGlobal.lean).

[Appendix CFP](paper/orchidcentre.tex) uses [prescribing the first letters](Ternary/OrchidCentreOrder.lean) to establish [the empty and light site rules](Ternary/OrchidCentreTest.lean).

[Appendix CFO](paper/orchidextent.tex) uses [retaining a missing letter](Ternary/OrchidExtentTurn.lean) to establish [reindexing the entire plane](Ternary/OrchidExtentMove.lean).

[Appendix CFN](paper/orchidsupport.tex) uses [one missed letter on each axis](Ternary/OrchidSupportOmit.lean) to establish [inheritance by sublists](Ternary/OrchidSupportBound.lean).

[Appendix CFM](paper/orchidframe.tex) uses [the two coordinate caps](Ternary/OrchidFrameTrim.lean) to establish [the counting form on the plane](Ternary/OrchidFrameBoard.lean).

[Appendix CFL](paper/orchidentry.tex) uses [all nine sections](Ternary/OrchidEntryGrid.lean) to establish [a common exterior word](Ternary/OrchidEntryWord.lean).

[Appendix CFK](paper/orchidlift.tex) uses [commuting the restrictions](Ternary/OrchidLiftPull.lean) to establish [a common sample for all predicates](Ternary/OrchidLiftCommon.lean).

[Appendix CFJ](paper/orchidscreen.tex) uses [equality of the two counts](Ternary/OrchidScreenBalance.lean) to establish [the cheaper ordinary branch](Ternary/OrchidScreenHalf.lean).

[Appendix CFI](paper/orchidmass.tex) uses [the exact common charge](Ternary/OrchidMassLine.lean) to establish [the free line criterion](Ternary/OrchidMassClean.lean).

[Appendix CFH](paper/orchidmoney.tex) uses [summation before restriction](Ternary/OrchidMoneyAdd.lean) to establish [a shared allowance from a third section](Ternary/OrchidMoneyBind.lean).

[Appendix CFG](paper/orchidlines.tex) uses [an occurrence-level bill](Ternary/OrchidLinesBills.lean) to establish [the tested line inequality](Ternary/OrchidLinesStep.lean).

[Appendix CFF](paper/orchidcost.tex) uses [the actual test allowance](Ternary/OrchidCostLower.lean) to establish [the improved zero-charge branch](Ternary/OrchidCostPay.lean).

[Appendix CFE](paper/orchidtest.tex) uses [a common test](Ternary/OrchidTestNeed.lean) to establish [the symmetric budget threshold](Ternary/OrchidTestSymmetric.lean).

[Appendix CFD](paper/orchidwitness.tex) uses [the two-position delay](Ternary/OrchidWitnessHeavy.lean) to establish [a forced test and the general ceiling](Ternary/OrchidWitnessRoof.lean).

[Appendix CFC](paper/orchidunit.tex) uses [excluding silent tests](Ternary/OrchidUnitLess.lean) to establish [the half-size threshold](Ternary/OrchidUnitMany.lean).

[Appendix CFB](paper/orchidsilence.tex) uses [counting a specified position](Ternary/OrchidSilenceCount.lean) to establish [the zero layer from a silent test](Ternary/OrchidSilenceLayer.lean).

[Appendix CFA](paper/oleariabonus.tex) uses [a lower bound depending on the delay](Ternary/OleariaBonusGeneral.lean) to establish [the five-thirds result with no universal test](Ternary/OleariaBonusNoUniversal.lean).

[Appendix CEZ](paper/oleariamain.tex) uses [the length bound for the actual list](Ternary/OleariaMainSize.lean) to establish [the attaining three-pair cover](Ternary/OleariaMainSharp.lean).

[Appendix CEY](paper/oleariafloor.tex) uses [the middle-case zero reserve](Ternary/OleariaFloorMiddle.lean) to establish [the three-halves lower bound](Ternary/OleariaFloorFloor.lean).

[Appendix CEX](paper/oleariacover.tex) uses [vanishing of all second-class bills](Ternary/OleariaCoverAbsent.lean) to establish [the full price of two partitions](Ternary/OleariaCoverTwice.lean).

[Appendix CEW](paper/oleariavolume.tex) uses [cancellation of the binary scale](Ternary/OleariaVolumeCancel.lean) to establish [the lower price for the first class](Ternary/OleariaVolumeDelay.lean).

[Appendix CEV](paper/oleariasum.tex) uses [the fixed complement of the moment](Ternary/OleariaSumUnit.lean) to establish [the double-cover specialization](Ternary/OleariaSumArea.lean).

[Appendix CEU](paper/oleariacut.tex) uses [weighted contributions of three slices](Ternary/OleariaCutThree.lean) to establish [the combined first and second terms](Ternary/OleariaCutCost.lean).

[Appendix CET](paper/oleariatrace.tex) uses [the branch using the third test](Ternary/OleariaTraceBreak.lean) to establish [the two complementary ordinary branches](Ternary/OleariaTraceJoin.lean).

[Appendix CES](paper/oleariaclasses.tex) uses [the three allowable positive bills](Ternary/OleariaClassesLayer.lean) to establish [the gap with binary-size unit](Ternary/OleariaClassesJump.lean).

[Appendix CER](paper/oleariasource.tex) uses [the opposite third answer](Ternary/OleariaSourceAnswers.lean) to establish [the partition of the first class](Ternary/OleariaSourceDivide.lean).

[Appendix CEQ](paper/oleariascope.tex) uses [properness of the actual table](Ternary/OleariaScopeBlock.lean) to establish [the same condition below a section](Ternary/OleariaScopeTail.lean).

[Appendix CEP](paper/oleariarate.tex) uses [the strict singleton bound](Ternary/OleariaRateSingleton.lean) to establish [a delay of at least two](Ternary/OleariaRateTwo.lean).

[Appendix CEO](paper/oleariaempty.tex) uses [the first possible trigger](Ternary/OleariaEmptyInitial.lean) to establish [the mean-one bound](Ternary/OleariaEmptyAverage.lean).

[Appendix CEN](paper/oleariameasure.tex) uses [the empty upper layer case](Ternary/OleariaMeasureLight.lean) to establish [the criterion on positive counts](Ternary/OleariaMeasureRight.lean).

[Appendix CEM](paper/oleariabalance.tex) uses [the scaled moment inequality](Ternary/OleariaBalanceRule.lean) to establish [the statement at unit scale](Ternary/OleariaBalanceSimple.lean).

[Appendix CEL](paper/olearialedger.tex) uses [scaling the count reserve](Ternary/OleariaLedgerScale.lean) to establish [elimination of the upper layer](Ternary/OleariaLedgerMerge.lean).

[Appendix CEK](paper/olearialocal.tex) uses [an upper estimate at each site](Ternary/OleariaLocalPoint.lean) to establish [the sum of positive bills](Ternary/OleariaLocalSum.lean).

[Appendix CEJ](paper/oleariazero.tex) uses [a separate term for empty intersections](Ternary/OleariaZeroReserve.lean) to establish [the automatic unit delay](Ternary/OleariaZeroDelay.lean).

[Appendix CEI](paper/oleariatop.tex) uses [pointwise disjointness](Ternary/OleariaTopDisjoint.lean) to establish [the three population bound](Ternary/OleariaTopPopulation.lean).

[Appendix CEH](paper/olearialayer.tex) uses [the combined cost of all doubled cells](Ternary/OleariaLayerCost.lean) to establish [the frequency comparison](Ternary/OleariaLayerRule.lean).

[Appendix CEG](paper/oleariashare.tex) uses [restriction of both hypotheses](Ternary/OleariaShareCount.lean) to establish [the cost at a doubled selection](Ternary/OleariaSharePins.lean).

[Appendix CEF](paper/oleariaflux.tex) uses [a bound with any initial unused group](Ternary/OleariaFluxInduction.lean) to establish [the full incoming pin estimate](Ternary/OleariaFluxBound.lean).

[Appendix CEE](paper/oleariaspend.tex) uses [the empty selection budget](Ternary/OleariaSpendBase.lean) to establish [a split of the full sum](Ternary/OleariaSpendSplit.lean).

[Appendix CED](paper/oleariatrack.tex) uses [the two-part charge](Ternary/OleariaTrackLedger.lean) to establish [its exact two-branch identity](Ternary/OleariaTrackStep.lean).

[Appendix CEC](paper/oleariacross.tex) uses [equality at the two endpoints](Ternary/OleariaCrossEdge.lean) to establish [transport of the remaining charges](Ternary/OleariaCrossRoute.lean).

[Appendix CEB](paper/oleariain.tex) uses [the pins at doubled cells](Ternary/OleariaInReceive.lean) to establish [the incoming charge of the new bit](Ternary/OleariaInTake.lean).

[Appendix CEA](paper/oleariaout.tex) uses [the unit-layer indicator](Ternary/OleariaOutCount.lean) to establish [the new outgoing contribution](Ternary/OleariaOutHold.lean).

[Appendix CDZ](paper/oleariacube.tex) uses [combining sums over one cube](Ternary/OleariaCubeAdd.lean) to establish [common factors and constant functions](Ternary/OleariaCubePay.lean).

[Appendix CDY](paper/oleariaface.tex) uses [the two selection branches](Ternary/OleariaFaceAll.lean) to establish [comparison over the entire cube](Ternary/OleariaFaceCompare.lean).

[Appendix CDX](paper/oleariaremaining.tex) uses [a zero tail when the first is held](Ternary/OleariaRemainingNone.lean) to establish [the outgoing budget of one](Ternary/OleariaRemainingOne.lean).

[Appendix CDW](paper/oleariaunique.tex) uses [the factor four from two forced positions](Ternary/OleariaUniqueConflict.lean) to establish [exclusivity at unit weight](Ternary/OleariaUniqueExclusive.lean).

[Appendix CDV](paper/oleariaskip.tex) uses [moving rather than forgetting a skipped position](Ternary/OleariaSkipMove.lean) to establish [the unused held count](Ternary/OleariaSkipUnused.lean).

[Appendix CDU](paper/oleariaextend.tex) uses [the positive branch at twice the scale](Ternary/OleariaExtendFilter.lean) to establish [dropping available tests](Ternary/OleariaExtendLeave.lean).

[Appendix CDT](paper/olearialimit.tex) uses [the simultaneous ceiling](Ternary/OleariaLimitRoof.lean) to establish [initialization at an empty second group](Ternary/OleariaLimitBase.lean).

[Appendix CDS](paper/oleariashift.tex) uses [successive restriction by groups](Ternary/OleariaShiftJoin.lean) to establish [moving one test across a group](Ternary/OleariaShiftReturn.lean).

[Appendix CDR](paper/oleariatrigger.tex) uses [a shortest doubled sublist](Ternary/OleariaTriggerShortest.lean) to establish [the delay as a pin lower bound](Ternary/OleariaTriggerMinimum.lean).

[Appendix CDQ](paper/oleariafull.tex) uses [preservation of a peak on the branch](Ternary/OleariaFullPass.lean) to establish [pinning at every position](Ternary/OleariaFullAll.lean).

[Appendix CDP](paper/oleariadelete.tex) uses [no loss in the tail count](Ternary/OleariaDeleteLower.lean) to establish [a forced first position](Ternary/OleariaDeleteFirst.lean).

[Appendix CDO](paper/oleariaminimal.tex) uses [the updated scale on a selected branch](Ternary/OleariaMinimalScale.lean) to establish [the tail estimate at a peak](Ternary/OleariaMinimalTop.lean).

[Appendix CDN](paper/oleariaincrease.tex) uses [monotone extension of the pin count](Ternary/OleariaIncreaseMonotone.lean) to establish [a lower bound from a pinned sublist](Ternary/OleariaIncreaseWitness.lean).

[Appendix CDM](paper/oleariaretain.tex) uses [monotonicity under thinning](Ternary/OleariaRetainSample.lean) to establish [preservation on adding a test](Ternary/OleariaRetainTail.lean).

[Appendix CDL](paper/oleariapins.tex) uses [doubling at a held position](Ternary/OleariaPinsForce.lean) to establish [the recursive pin count](Ternary/OleariaPinsTotal.lean).

[Appendix CDK](paper/oleariahold.tex) uses [a Boolean test on all survivors](Ternary/OleariaHoldGate.lean) to establish [monotonicity of the held bit](Ternary/OleariaHoldMono.lean).

[Appendix CDJ](paper/oleariafilter.tex) uses [enlarging the conjunction](Ternary/OleariaFilterInside.lean) to establish [retention after deleting rows](Ternary/OleariaFilterRow.lean).

[Appendix CDI](paper/nerinesignal.tex) uses [the affine distribution on actual boxes](Ternary/NerineSignalAffine.lean) to establish [all its coordinate projections](Ternary/NerineSignalAll.lean).

[Appendix CDH](paper/nerineexact.tex) uses [the actual split of the occurrences](Ternary/NerineExactActual.lean) to establish [three possible class sizes](Ternary/NerineExactSizes.lean).

[Appendix CDG](paper/nerineescort.tex) uses [matching all occurrences](Ternary/NerineEscortMatch.lean) to establish [transfer of the exact multiplicity](Ternary/NerineEscortLevel.lean).

[Appendix CDF](paper/nerinetransfer.tex) uses [the table of genuine side tests](Ternary/NerineTransferRead.lean) to establish [recovery of incidence numbers](Ternary/NerineTransferFaithful.lean).

[Appendix CDE](paper/nerineconsequence.tex) uses [uniformity of all projected fibres](Ternary/NerineConsequenceThree.lean) to establish [the single affine support and its weights](Ternary/NerineConsequenceAffine.lean).

[Appendix CDD](paper/nerineextent.tex) uses [the power-of-two restriction](Ternary/NerineExtentProjection.lean) to establish [the complementary first cell](Ternary/NerineExtentLarge.lean).

[Appendix CDC](paper/nerinetrace.tex) uses [the empty selection](Ternary/NerineTraceCounts.lean) to establish [integrality at the intermediate size](Ternary/NerineTraceCentred.lean).

[Appendix CDB](paper/nerineprice.tex) uses [a test list independent of the rows](Ternary/NerinePriceWitness.lean) to establish [the complementary integer values](Ternary/NerinePriceValue.lean).

[Appendix CDA](paper/nerinejoin.tex) uses [the skip step with a common cell](Ternary/NerineJoinSkip.lean) to establish [the step selecting a third letter](Ternary/NerineJoinTake.lean).

[Appendix CCZ](paper/nerinewide.tex) uses [additivity across the cut](Ternary/NerineWideSum.lean) to establish [the third-letter list in order](Ternary/NerineWideSymbol.lean).

[Appendix CCY](paper/nerinetwo.tex) uses [the identical first lists](Ternary/NerineTwoSame.lean) to establish [complementary second lists](Ternary/NerineTwoOpposite.lean).

[Appendix CCX](paper/nerinerail.tex) uses [separation of the rows](Ternary/NerineRailSplit.lean) to establish [the same assumptions on sections](Ternary/NerineRailStep.lean).

[Appendix CCW](paper/nerineconverse.tex) uses [the power-of-two quotient](Ternary/NerineConversePower.lean) to establish [the converse to the projection criterion](Ternary/NerineConverseIntegral.lean).

[Appendix CCV](paper/nerinedimension.tex) uses [the two occupied bit classes](Ternary/NerineDimensionTwo.lean) to establish [the only possible nonzero fractions](Ternary/NerineDimensionFactor.lean).

[Appendix CCU](paper/nerinecommon.tex) uses [equal sizes on all projections](Ternary/NerineCommonEqual.lean) to establish [inheritance by a positive section](Ternary/NerineCommonRestrict.lean).

[Appendix CCT](paper/nerinefibre.tex) uses [the common fibre size](Ternary/NerineFibreSize.lean) to establish [one exponent for all actual rows](Ternary/NerineFibreCount.lean).

[Appendix CCS](paper/nerinestable.tex) uses [realization of the fourth word](Ternary/NerineStableFourth.lean) to establish [ternary closure of the support](Ternary/NerineStableClosed.lean).

[Appendix CCR](paper/nerinerealize.tex) uses [agreement on frame coordinates](Ternary/NerineRealizeSame.lean) to establish [exact equality of the two fibres](Ternary/NerineRealizeExact.lean).

[Appendix CCQ](paper/nerinecells.tex) uses [the cell at an observed word](Ternary/NerineCellsOccurrence.lean) to establish [its single-filter expression](Ternary/NerineCellsFilter.lean).

[Appendix CCP](paper/nerinebasis.tex) uses [the redundant-test step](Ternary/NerineBasisRedundant.lean) to establish [existence of a fair frame](Ternary/NerineBasisExist.lean).

[Appendix CCO](paper/nerineextract.tex) uses [a detecting sublist](Ternary/NerineExtractBasis.lean) to establish [adjoining a fair test](Ternary/NerineExtractAdjoin.lean).

[Appendix CCN](paper/nerineforced.tex) uses [a signed parity representation](Ternary/NerineForcedDecode.lean) to establish [recovery of the added fourth bit](Ternary/NerineForcedExtend.lean).

[Appendix CCM](paper/nerinecouple.tex) uses [coordinatewise ternary addition](Ternary/NerineCoupleTest.lean) to establish [compatibility with the parity indicator](Ternary/NerineCoupleParity.lean).

[Appendix CCL](paper/nerinerelation.tex) uses [the extreme on each branch](Ternary/NerineRelationRead.lean) to establish [the deterministic parity relation](Ternary/NerineRelationLaw.lean).

[Appendix CCK](paper/nerinebias.tex) uses [strict balance after reversal](Ternary/NerineBiasFlip.lean) to establish [the normalized extreme on either branch](Ternary/NerineBiasPass.lean).

[Appendix CCJ](paper/nerineparity.tex) uses [even parity of misses](Ternary/NerineParityCode.lean) to establish [the single-test case](Ternary/NerineParityOne.lean).

[Appendix CCI](paper/nerineextreme.tex) uses [the extreme values of a first failure](Ternary/NerineExtremeRange.lean) to establish [their exchange under reversal](Ternary/NerineExtremeOpposite.lean).

[Appendix CCH](paper/nerinefirst.tex) uses [nonemptiness of a failure](Ternary/NerineFirstNonempty.lean) to establish [involvement of the added test](Ternary/NerineFirstHead.lean).

[Appendix CCG](paper/nerinefault.tex) uses [an unequal marginal](Ternary/NerineFaultWitness.lean) to establish [a shortest failure](Ternary/NerineFaultMinimal.lean).

[Appendix CCF](paper/nerinesupport.tex) uses [the proper sublist condition](Ternary/NerineSupportProper.lean) to establish [fairness of the entire trailing list](Ternary/NerineSupportTail.lean).

[Appendix CCE](paper/nerineuniform.tex) uses [the common cell count](Ternary/NerineUniformMass.lean) to establish [realization of arbitrary prescribed answers](Ternary/NerineUniformRealized.lean).

[Appendix CCD](paper/nerinepaths.tex) uses [the answer indicators](Ternary/NerinePathsFibre.lean) to establish [membership in the joint cell](Ternary/NerinePathsMembers.lean).

[Appendix CCC](paper/nerinesplit.tex) uses [selection by equality](Ternary/NerineSplitChoose.lean) to establish [both conditioned balance statements](Ternary/NerineSplitBoth.lean).

[Appendix CCB](paper/nerinechild.tex) uses [the first marginal](Ternary/NerineChildHalf.lean) to establish [all the remaining marginals on that half](Ternary/NerineChildRemain.lean).

[Appendix CCA](paper/nerinebalance.tex) uses [positive marginal equalities](Ternary/NerineBalanceLevel.lean) to establish [balance after a first-bit reversal](Ternary/NerineBalanceSign.lean).

[Appendix CBZ](paper/nerinesift.tex) uses [the divisibility requirement](Ternary/NerineSiftIntegral.lean) to establish [inheritance under complementation](Ternary/NerineSiftInherit.lean).

[Appendix CBY](paper/nerinebudget.tex) uses [the power of two multiplier](Ternary/NerineBudgetNormalize.lean) to establish [the two-answer identity](Ternary/NerineBudgetHalves.lean).

[Appendix CBX](paper/nerineregion.tex) uses [commuting filters](Ternary/NerineRegionCommute.lean) to establish [the complementary intersection count](Ternary/NerineRegionDivide.lean).

[Appendix CBW](paper/nerineevent.tex) uses [successive restriction](Ternary/NerineEventRead.lean) to establish [membership in the positive cell](Ternary/NerineEventMembership.lean).

[Appendix CBV](paper/nemesialength.tex) uses [the three-halves inequality](Ternary/NemesiaLengthPrice.lean) to establish [the extra bit required by a short cover](Ternary/NemesiaLengthCounterexample.lean).

[Appendix CBU](paper/nemesiadimension.tex) uses [the minimum number of bits](Ternary/NemesiaDimensionMinimum.lean) to establish [rigidity at the minimum](Ternary/NemesiaDimensionRigidity.lean).

[Appendix CBT](paper/nemesiacopies.tex) uses [exhaustion of binary labels](Ternary/NemesiaCopiesAll.lean) to establish [distinct labels for repeated occurrences](Ternary/NemesiaCopiesInjective.lean).

[Appendix CBS](paper/nemesiacopy.tex) uses [injectivity of prefixing](Ternary/NemesiaCopyEmbedding.lean) to establish [distinctness of the whole list](Ternary/NemesiaCopyDistinct.lean).

[Appendix CBR](paper/nemesiacube.tex) uses [the action on a single block](Ternary/NemesiaCubeMaps.lean) to establish [the permutation of the full binary cube](Ternary/NemesiaCubeClosed.lean).

[Appendix CBQ](paper/nemesiabinary.tex) uses [the binary enumeration](Ternary/NemesiaBinaryVertices.lean) to establish [the coordinatewise translation](Ternary/NemesiaBinaryTranslation.lean).

[Appendix CBP](paper/nemesiarealize.tex) uses [the necessary parameter count](Ternary/NemesiaRealizeLabelled.lean) to establish [the two cover lengths](Ternary/NemesiaRealizeTransfer.lean).

[Appendix CBO](paper/nemesiamatch.tex) uses [invariance under reordering boxes](Ternary/NemesiaMatchPermute.lean) to establish [the model for the original list](Ternary/NemesiaMatchModel.lean).

[Appendix CBN](paper/nemesiapoint.tex) uses [the filtered double cover](Ternary/NemesiaPointTrace.lean) to establish [level two on the used table](Ternary/NemesiaPointExact.lean).

[Appendix CBM](paper/nemesiaword.tex) uses [propriety of the matching table](Ternary/NemesiaWordGood.lean) to establish [the filtered trit identity](Ternary/NemesiaWordTrit.lean).

[Appendix CBL](paper/nemesiaencode.tex) uses [matching on sublists](Ternary/NemesiaEncodeShorten.lean) to establish [the side-size check](Ternary/NemesiaEncodeSide.lean).

[Appendix CBK](paper/nemesialabel.tex) uses [the matching relation](Ternary/NemesiaLabelLink.lean) to establish [equality of the two dimensions](Ternary/NemesiaLabelWidth.lean).

[Appendix CBJ](paper/nemesiaexit.tex) uses [the exact two sizes](Ternary/NemesiaExitClassify.lean) to establish [the strict lower bound](Ternary/NemesiaExitStrict.lean).

[Appendix CBI](paper/nemesiaremainder.tex) uses [the reduced label allowance](Ternary/NemesiaRemainderDecrease.lean) to establish [the induction on a failed column](Ternary/NemesiaRemainderInduct.lean).

[Appendix CBH](paper/nemesiaforce.tex) uses [the summed trit prices](Ternary/NemesiaForceSum.lean) to establish [equality in both alternatives](Ternary/NemesiaForceAlternatives.lean).

[Appendix CBG](paper/nemesiamatching.tex) uses [the ambient pair cap](Ternary/NemesiaMatchingSymmetric.lean) to establish [the bound on used incidences](Ternary/NemesiaMatchingTruncate.lean).

[Appendix CBF](paper/nemesiascar.tex) uses [the absence of singleton readings](Ternary/NemesiaScarDeficit.lean) to establish [the pair-only conclusion](Ternary/NemesiaScarPair.lean).

[Appendix CBE](paper/nemesiapayment.tex) uses [monotonicity of the profile counts](Ternary/NemesiaPaymentMonotone.lean) to establish [the upper bound on used labels](Ternary/NemesiaPaymentCost.lean).

[Appendix CBD](paper/nemesiacolour.tex) uses [the cost of a constant reading](Ternary/NemesiaColourQuarter.lean) to establish [the symmetry between the forbidden profiles](Ternary/NemesiaColourFlip.lean).

[Appendix CBC](paper/nemesiaface.tex) uses [the two constant readings](Ternary/NemesiaFaceEndpoints.lean) to establish [their combined count](Ternary/NemesiaFaceCount.lean).

[Appendix CBB](paper/nemesiauniform.tex) uses [a unit-cover price](Ternary/NemesiaUniformUnit.lean) to establish [the sum over omissions](Ternary/NemesiaUniformThree.lean).

[Appendix CBA](paper/nemesiasplit.tex) uses [double counting in the pair column](Ternary/NemesiaSplitDouble.lean) to establish [the exact class multiplicity](Ternary/NemesiaSplitOmit.lean).

[Appendix CAZ](paper/nemesiaproject.tex) uses [the four-list count](Ternary/NemesiaProjectPrices.lean) to establish [the odd-cover lower bound](Ternary/NemesiaProjectBound.lean).

[Appendix CAY](paper/nemesiaparity.tex) uses [the parity of the singleton count](Ternary/NemesiaParityOdd.lean) to establish [the odd projection](Ternary/NemesiaParityTail.lean).

[Appendix CAX](paper/nemesiapair.tex) uses [the histogram identities](Ternary/NemesiaPairHistogram.lean) to establish [the proper-list payment](Ternary/NemesiaPairWork.lean).

[Appendix CAW](paper/nemesiaaverage.tex) uses [the incidence sum](Ternary/NemesiaAverageSum.lean) to establish [the four bins of the size histogram](Ternary/NemesiaAverageRead.lean).

[Appendix CAV](paper/nemesiaspan.tex) uses [the minimum parameter count](Ternary/NemesiaSpanFloor.lean) to establish [the equality case of that count](Ternary/NemesiaSpanExact.lean).

[Appendix CAU](paper/nemesiastage.tex) uses [the model conditions](Ternary/NemesiaStageData.lean) to establish [halving and closure under sections](Ternary/NemesiaStageSlice.lean).

[Appendix CAT](paper/nemesiahalves.tex) uses [a common fibre of two affine tests](Ternary/NemesiaHalvesQuarter.lean) to establish [the constant-profile bound](Ternary/NemesiaHalvesTriad.lean).

[Appendix CAS](paper/nemesiarestrict.tex) uses [the half-size bound](Ternary/NemesiaRestrictEither.lean) to establish [the agreement test](Ternary/NemesiaRestrictPreserve.lean).

[Appendix CAR](paper/nemesiatest.tex) uses [the complementary counts](Ternary/NemesiaTestSplit.lean) to establish [exact balance by translation](Ternary/NemesiaTestBalanced.lean).

[Appendix CAQ](paper/nemesiashift.tex) uses [transport of filtered counts](Ternary/NemesiaShiftTransport.lean) to establish [translation within a fibre](Ternary/NemesiaShiftInvariant.lean).

[Appendix CAP](paper/nemesialayer.tex) uses [the restricted equations](Ternary/NemesiaLayerLayer.lean) to establish [their closure under binary sums](Ternary/NemesiaLayerXor.lean).

[Appendix CAO](paper/nemesiachange.tex) uses [the translation law](Ternary/NemesiaChangeSpace.lean) to establish [its inheritance as an equation](Ternary/NemesiaChangeBits.lean).

[Appendix CAN](paper/nemesiaproper.tex) uses [variation in the ambient list](Ternary/NemesiaProperNonconstant.lean) to establish [variation after a rotation](Ternary/NemesiaProperRotate.lean).

[Appendix CAM](paper/nemesiadelete.tex) uses [the necessarily nonempty slices](Ternary/NemesiaDeleteNeeded.lean) to establish [a rejection witness for every trit](Ternary/NemesiaDeleteMiss.lean).

[Appendix CAL](paper/nemesiaresidue.tex) uses [the failure of a whole column](Ternary/NemesiaResidueSilent.lean) to establish [exhaustion of a live ambient table](Ternary/NemesiaResidueExhaust.lean).

[Appendix CAK](paper/nemesiascope.tex) uses [invariance under parameter permutations](Ternary/NemesiaScopeLists.lean) to establish [subtraction at equal level](Ternary/NemesiaScopeAppend.lean).

[Appendix CAJ](paper/nemesiaexchange.tex) uses [commutation of the filters](Ternary/NemesiaExchangeFilters.lean) to establish [invariance under column permutations](Ternary/NemesiaExchangeOrders.lean).

[Appendix CAI](paper/nemesiasupport.tex) uses [heredity on sublists](Ternary/NemesiaSupportMonotone.lean) to establish [propriety of the restricted table](Ternary/NemesiaSupportSection.lean).

[Appendix CAH](paper/nemesiatrace.tex) uses [the recursive word test](Ternary/NemesiaTraceLevel.lean) to establish [positivity of the parameter count](Ternary/NemesiaTracePositive.lean).

[Appendix CAG](paper/nemesiacolumn.tex) uses [the three readings of one column](Ternary/NemesiaColumnProfile.lean) to establish [existence of an accepted trit](Ternary/NemesiaColumnLive.lean).

[Appendix CAF](paper/magnoliadepth.tex) uses [a single disjoint interval](Ternary/MagnoliaDepthStage.lean) to establish [the simultaneous level estimate](Ternary/MagnoliaDepthSimultaneous.lean).

[Appendix CAE](paper/magnoliaindex.tex) uses [growth of the budget](Ternary/MagnoliaIndexLadder.lean) to establish [the ordering of its iterates](Ternary/MagnoliaIndexOrder.lean).

[Appendix CAD](paper/magnoliatail.tex) uses [the general threshold](Ternary/MagnoliaTailCommon.lean) to establish [the cheaper dyadic special case](Ternary/MagnoliaTailDyadic.lean).

[Appendix CAC](paper/magnoliageneral.tex) uses [the narrowed range](Ternary/MagnoliaGeneralCapture.lean) to establish [a common even frequency bound](Ternary/MagnoliaGeneralSelect.lean).

[Appendix CAB](paper/magnoliasmall.tex) uses [cancellation of the positive coefficient](Ternary/MagnoliaSmallCancel.lean) to establish [a maximizing index](Ternary/MagnoliaSmallWitness.lean).

[Appendix CAA](paper/magnoliamaximum.tex) uses [elimination of the length charge](Ternary/MagnoliaMaximumEliminate.lean) to establish [the reserve inequality at the true maximum](Ternary/MagnoliaMaximumPeak.lean).

[Appendix BZZ](paper/magnoliabounds.tex) uses [the census inequality](Ternary/MagnoliaBoundsBill.lean) to establish [the capped bill](Ternary/MagnoliaBoundsBounded.lean).

[Appendix BZY](paper/magnoliacompact.tex) uses [the small-level reserve](Ternary/MagnoliaCompactBalance.lean) to establish [the pointwise payment](Ternary/MagnoliaCompactWindow.lean).

[Appendix BZX](paper/magnoliarounding.tex) uses [the reverse list of even counts](Ternary/MagnoliaRoundingReverse.lean) to establish [the exact matching index](Ternary/MagnoliaRoundingLocate.lean).

[Appendix BZW](paper/magnoliainterval.tex) uses [interchange with the census](Ternary/MagnoliaIntervalInterchange.lean) to establish [the uniform price bound](Ternary/MagnoliaIntervalTotal.lean).

[Appendix BZV](paper/magnoliadensities.tex) uses [the triangular recursion](Ternary/MagnoliaDensitiesTriangle.lean) to establish [the individual payment](Ternary/MagnoliaDensitiesAt.lean).

[Appendix BZU](paper/magnoliatrunk.tex) uses [the odd threshold](Ternary/MagnoliaTrunkEdges.lean) to establish [the usable width](Ternary/MagnoliaTrunkWidth.lean).

[Appendix BZT](paper/magnoliaspread.tex) uses [vanishing under a cap](Ternary/MagnoliaSpreadWhole.lean) to establish [existence of a window exceeding it](Ternary/MagnoliaSpreadMaximum.lean).

[Appendix BZS](paper/magnoliacover.tex) uses [the arbitrary-cap payment](Ternary/MagnoliaCoverArbitrary.lean) to establish [its volume formulation](Ternary/MagnoliaCoverVolume.lean).

[Appendix BZR](paper/magnoliabudget.tex) uses [the explicit budget](Ternary/MagnoliaBudgetBudget.lean) to establish [the rounded comparison](Ternary/MagnoliaBudgetRound.lean).

[Appendix BZQ](paper/magnoliapayment.tex) uses [dyadic location](Ternary/MagnoliaPaymentFloor.lean) to establish [a strict crossing within a factor of two](Ternary/MagnoliaPaymentRound.lean).

[Appendix BZP](paper/magnoliaticket.tex) uses [the indicator comparison](Ternary/MagnoliaTicketThreshold.lean) to establish [the strict-tail bound](Ternary/MagnoliaTicketCount.lean).

[Appendix BZO](paper/magnoliasetup.tex) uses [the rule-dependent sufficient conditions](Ternary/MagnoliaSetupCost.lean) to establish [the dyadic estimate](Ternary/MagnoliaSetupExact.lean).

[Appendix BZN](paper/magnoliastructure.tex) uses [absorption of the fixed cost](Ternary/MagnoliaStructureAbsorption.lean) to establish [elimination of the common factor](Ternary/MagnoliaStructureElimination.lean).

[Appendix BZM](paper/magnoliamajorant.tex) uses [monotonicity in depth](Ternary/MagnoliaMajorantOrder.lean) to establish [monotonicity in the base](Ternary/MagnoliaMajorantBase.lean).

[Appendix BZL](paper/magnoliatotal.tex) uses [the order of one binary schedule](Ternary/MagnoliaTotalUniform.lean) to establish [a simultaneous bound for its two charges](Ternary/MagnoliaTotalBoth.lean).

[Appendix BZK](paper/magnoliamerge.tex) uses [the exact power identity](Ternary/MagnoliaMergeIdentity.lean) to establish [the squared bound](Ternary/MagnoliaMergePower.lean).

[Appendix BZJ](paper/magnoliasquare.tex) uses [a quadratic majorant](Ternary/MagnoliaSquareAbsorb.lean) to establish [the normalized cost estimate](Ternary/MagnoliaSquareCompare.lean).

[Appendix BZI](paper/magnolialedger.tex) uses [the row exponent](Ternary/MagnoliaLedgerWeight.lean) to establish [an estimate in terms of the threshold](Ternary/MagnoliaLedgerEstimate.lean).

[Appendix BZH](paper/magnoliainvoice.tex) uses [the product estimate](Ternary/MagnoliaInvoiceMultiply.lean) to establish [both sufficient inequalities](Ternary/MagnoliaInvoiceCollect.lean).

[Appendix BZG](paper/magnoliashare.tex) uses [the common multiplier estimate](Ternary/MagnoliaShareBoth.lean) to establish [a compatible rule cost](Ternary/MagnoliaShareScale.lean).

[Appendix BZF](paper/magnoliapairs.tex) uses [the collision cost](Ternary/MagnoliaPairsFee.lean) to establish [the parallel tail estimate](Ternary/MagnoliaPairsTail.lean).

[Appendix BZE](paper/magnoliafee.tex) uses [the polynomial estimate](Ternary/MagnoliaFeePolynomial.lean) to establish [the exponential estimate](Ternary/MagnoliaFeeExponential.lean).

[Appendix BZD](paper/magnoliatariff.tex) uses [the row charge](Ternary/MagnoliaTariffOrder.lean) to establish [a compatible alphabet charge](Ternary/MagnoliaTariffPalette.lean).

[Appendix BZC](paper/magnoliaweights.tex) uses [the binary switch weight](Ternary/MagnoliaWeightsHeight.lean) to establish [a common-base bound](Ternary/MagnoliaWeightsBase.lean).

[Appendix BZB](paper/magnoliaheight.tex) uses [the common base](Ternary/MagnoliaHeightBase.lean) to establish [the product rule](Ternary/MagnoliaHeightPower.lean).

[Appendix BZA](paper/magnoliasize.tex) uses [the binary rank bound](Ternary/MagnoliaSizeBinary.lean) to establish [the overhead estimates](Ternary/MagnoliaSizeRank.lean).

[Appendix BYZ](paper/lantanatrace.tex) uses [the six-mark bound](Ternary/LantanaTraceSix.lean) to establish [the fourteen-mark counterpart](Ternary/LantanaTraceFourteen.lean).

[Appendix BYY](paper/lantanaeight.tex) uses [the improved eight-mark budget](Ternary/LantanaEightAll.lean) to establish [the interpolating inequality of order 4356](Ternary/LantanaEightTail.lean).

[Appendix BYX](paper/lantanafour.tex) uses [the unconditional sixteen-mark inequality](Ternary/LantanaFourAll.lean) to establish [the intermediate-scale corollary](Ternary/LantanaFourTail.lean).

[Appendix BYW](paper/lantanaadjust.tex) uses [symbolic substitution in the uniform bound](Ternary/LantanaAdjustUniform.lean) to establish [substitution at an intermediate scale](Ternary/LantanaAdjustScale.lean).

[Appendix BYV](paper/lantanaabsolute.tex) uses [the explicit three-row rule](Ternary/LantanaAbsoluteThree.lean) to establish [the four-row coefficient certificate](Ternary/LantanaAbsoluteFour.lean).

[Appendix BYU](paper/lantanaroots.tex) uses [the symbolic coefficient certificate](Ternary/LantanaRootsCoefficient.lean) to establish [the switch powers and weights](Ternary/LantanaRootsOrders.lean).

[Appendix BYT](paper/lantanaorder.tex) uses [the two-width surplus](Ternary/LantanaOrderThree.lean) to establish [the three-width surplus](Ternary/LantanaOrderFour.lean).

[Appendix BYS](paper/lantanatrigger.tex) uses [the zero-allowance first step](Ternary/LantanaTriggerFirst.lean) to establish [the terminal width check](Ternary/LantanaTriggerCheck.lean).

[Appendix BYR](paper/lantanadigits.tex) uses [the family ledger](Ternary/LantanaDigitsLedger.lean) to establish [the initial exact coefficient](Ternary/LantanaDigitsInitial.lean).

[Appendix BYQ](paper/lantanaclose.tex) uses [the split exponent](Ternary/LantanaCloseWidth.lean) to establish [one exact coefficient update](Ternary/LantanaCloseCost.lean).

[Appendix BYP](paper/lantanasquare.tex) uses [the regular all-depth rule](Ternary/LantanaSquareRule.lean) to establish [its shortened variant](Ternary/LantanaSquareShort.lean).

[Appendix BYO](paper/lantanaselector.tex) uses [monotonicity of a rule](Ternary/LantanaSelectorLarger.lean) to establish [a degree-only coefficient](Ternary/LantanaSelectorBounded.lean).

[Appendix BYN](paper/lantanashapes.tex) uses [the family coefficient estimate](Ternary/LantanaShapesAll.lean) to establish [the single-label bound](Ternary/LantanaShapesStart.lean).

[Appendix BYM](paper/lantanatiming.tex) uses [combination of the two palette powers](Ternary/LantanaTimingMerge.lean) to establish [a one-step coefficient estimate](Ternary/LantanaTimingStep.lean).

[Appendix BYL](paper/lantanabalance.tex) uses [sum versus product of legal degrees](Ternary/LantanaBalanceProduct.lean) to establish [the quadratic exponent estimate](Ternary/LantanaBalanceSquare.lean).

[Appendix BYK](paper/lantanavalues.tex) uses [the minimum degree](Ternary/LantanaValuesMinimum.lean) to establish [the elementary pair-factor estimate](Ternary/LantanaValuesPair.lean).

[Appendix BYJ](paper/lantanasignal.tex) uses [the normalized binary degree](Ternary/LantanaSignalSignal.lean) to establish [the bound after shortening](Ternary/LantanaSignalDegree.lean).

[Appendix BYI](paper/lantanawhole.tex) uses [the squaring inequality](Ternary/LantanaWholePotential.lean) to establish [the iterated bound](Ternary/LantanaWholeBound.lean).

[Appendix BYH](paper/lantanachain.tex) uses [the reduced exponent](Ternary/LantanaChainDegree.lean) to establish [a shorter rule at every higher depth](Ternary/LantanaChainBinary.lean).

[Appendix BYG](paper/lantanaease.tex) uses [the zero-allowance threshold](Ternary/LantanaEaseThreshold.lean) to establish [the shorter leading width](Ternary/LantanaEaseShort.lean).

[Appendix BYF](paper/lantanacoupon.tex) uses [the degree of the regular schedule](Ternary/LantanaCouponPower.lean) to establish [its binary rule](Ternary/LantanaCouponAdmit.lean).

[Appendix BYE](paper/lantanaratio.tex) uses [the positive threshold recursion](Ternary/LantanaRatioSize.lean) to establish [admissibility of the regular schedule](Ternary/LantanaRatioSchedule.lean).

[Appendix BYD](paper/lantanadesign.tex) uses [the terminal threshold](Ternary/LantanaDesignGate.lean) to establish [the threshold after prepending a row](Ternary/LantanaDesignPrepend.lean).

[Appendix BYC](paper/lantanaalgebra.tex) uses [the odd pair factor](Ternary/LantanaAlgebraOdd.lean) to establish [propagation of a strict surplus](Ternary/LantanaAlgebraSurplus.lean).

[Appendix BYB](paper/lantanaladder.tex) uses [binary rule extraction](Ternary/LantanaLadderBinary.lean) to establish [the unconditional schedule budget](Ternary/LantanaLadderCover.lean).

[Appendix BYA](paper/lantanalift.tex) uses [the one-label initial allowance](Ternary/LantanaLiftSeed.lean) to establish [the schedule supersaturation theorem](Ternary/LantanaLiftSupersaturation.lean).

[Appendix BXZ](paper/lantanatransition.tex) uses [one row restoration](Ternary/LantanaTransitionRow.lean) to establish [the full family bound](Ternary/LantanaTransitionIteration.lean).

[Appendix BXY](paper/lantanapoint.tex) uses [the shortened schedule test](Ternary/LantanaPointPrepare.lean) to establish [the pointwise estimate with its table loss](Ternary/LantanaPointLift.lean).

[Appendix BXX](paper/lantanafinal.tex) uses [the family invariant](Ternary/LantanaFinalEstimate.lean) to establish [the empty schedule case](Ternary/LantanaFinalLast.lean).

[Appendix BXW](paper/lantanabound.tex) uses [the admissibility recursion](Ternary/LantanaBoundWidths.lean) to establish [positivity of both costs](Ternary/LantanaBoundPowers.lean).

[Appendix BXV](paper/lantanafamily.tex) uses [the independent-pair identity](Ternary/LantanaFamilySquare.lean) to establish [the one-row estimate](Ternary/LantanaFamilyPayment.lean).

[Appendix BXU](paper/lantanaseat.tex) uses [automatic success at every last index](Ternary/LantanaSeatEnd.lean) to establish [one unit from a strict surplus](Ternary/LantanaSeatForce.lean).

[Appendix BXT](paper/lantanasplit.tex) uses [the affine score update](Ternary/LantanaSplitUpdate.lean) to establish [a common relation for all tail arrays](Ternary/LantanaSplitInstance.lean).

[Appendix BXS](paper/lantanaexchange.tex) uses [the individual signature budgets](Ternary/LantanaExchangePositions.lean) to establish [the aggregate pair budget](Ternary/LantanaExchangePairs.lean).

[Appendix BXR](paper/lantanawalk.tex) uses [the induced payoff](Ternary/LantanaWalkReceipt.lean) to establish [the exact sampled total](Ternary/LantanaWalkTotal.lean).

[Appendix BXQ](paper/lantanafaces.tex) uses [closure under a binary row](Ternary/LantanaFacesRow.lean) to establish [the allowance at every completion](Ternary/LantanaFacesAllowance.lean).

[Appendix BXP](paper/lantanagrid.tex) uses [the indexed score](Ternary/LantanaGridScore.lean) to establish [its product expansion](Ternary/LantanaGridProduct.lean).

[Appendix BXO](paper/lantanarecord.tex) uses [simultaneous table selection](Ternary/LantanaRecordCut.lean) to establish [the original palette on all suffixes](Ternary/LantanaRecordSuffix.lean).

[Appendix BXN](paper/lantanapack.tex) uses [the stacked colour vector](Ternary/LantanaPackVector.lean) to establish [projection of a fixed table](Ternary/LantanaPackIndex.lean).

[Appendix BXM](paper/lantanabudget.tex) uses [the length of the flattened tail](Ternary/LantanaBudgetWide.lean) to establish [the unit head bound by row count](Ternary/LantanaBudgetHeads.lean).

[Appendix BXL](paper/lantanarepresentatives.tex) uses [the excess on a vector-aligned list](Ternary/LantanaRepresentativesWhole.lean) to establish [the sharper filtered bound](Ternary/LantanaRepresentativesUnit.lean).

[Appendix BXK](paper/lantanaprune.tex) uses [one representative per colour](Ternary/LantanaPruneSelect.lean) to establish [a unit charge for each deletion](Ternary/LantanaPruneSize.lean).

[Appendix BXJ](paper/kolkwitziafixed.tex) uses [the normalized six-coordinate inequality](Ternary/KolkwitziaFixedAmount.lean) to establish [a required number of high windows](Ternary/KolkwitziaFixedDemand.lean).

[Appendix BXI](paper/kolkwitziaindex.tex) uses [the full-scale eight-mark estimate](Ternary/KolkwitziaIndexRelative.lean) to establish [the six-mark corollary](Ternary/KolkwitziaIndexSix.lean).

[Appendix BXH](paper/kolkwitziatailwind.tex) uses [the unconditional eight-mark budget](Ternary/KolkwitziaTailwindAll.lean) to establish [the variable-scale length estimate](Ternary/KolkwitziaTailwindThin.lean).

[Appendix BXG](paper/kolkwitziademand.tex) uses [the six-coordinate budget constants](Ternary/KolkwitziaDemandTerms.lean) to establish [the explicit residual inequality](Ternary/KolkwitziaDemandRaw.lean).

[Appendix BXF](paper/kolkwitziasupply.tex) uses [exponential cancellation with a free prefactor](Ternary/KolkwitziaSupplyRemove.lean) to establish [interpolation for the actual length](Ternary/KolkwitziaSupplyIntermediate.lean).

[Appendix BXE](paper/kolkwitziaarray.tex) uses [the budget at an intermediate scale](Ternary/KolkwitziaArrayScale.lean) to establish [division without rounding](Ternary/KolkwitziaArrayDivide.lean).

[Appendix BXD](paper/kolkwitziaforce.tex) uses [the marked mass estimate](Ternary/KolkwitziaForceMass.lean) to establish [the high-window count in length units](Ternary/KolkwitziaForceLength.lean).

[Appendix BXC](paper/kolkwitziaready.tex) uses [normalization of the length cap](Ternary/KolkwitziaReadyNormalize.lean) to establish [the inverse-scale array budget](Ternary/KolkwitziaReadyBase.lean).

[Appendix BXB](paper/kolkwitziatower.tex) uses [vanishing of the high-window count](Ternary/KolkwitziaTowerEmpty.lean) to establish [the zero-tail bound](Ternary/KolkwitziaTowerCap.lean).

[Appendix BXA](paper/kolkwitziarank.tex) uses [division by the marked mass](Ternary/KolkwitziaRankDivide.lean) to establish [an inequality for the actual length](Ternary/KolkwitziaRankExact.lean).

[Appendix BWZ](paper/kolkwitziacube.tex) uses [the positive rule reserve](Ternary/KolkwitziaCubeReserve.lean) to establish [the uniform transfer](Ternary/KolkwitziaCubeUniform.lean).

[Appendix BWY](paper/kolkwitziagrowth.tex) uses [the supported ticket moment](Ternary/KolkwitziaGrowthSupport.lean) to establish [the shortfall power inequality](Ternary/KolkwitziaGrowthGap.lean).

[Appendix BWX](paper/kolkwitziaamount.tex) uses [the rule at each window](Ternary/KolkwitziaAmountVolume.lean) to establish [the actual array payment](Ternary/KolkwitziaAmountPayment.lean).

[Appendix BWW](paper/kolkwitziaexponent.tex) uses [the binary width conditions](Ternary/KolkwitziaExponentBinary.lean) to establish [the improved moment order](Ternary/KolkwitziaExponentGain.lean).

[Appendix BWV](paper/kolkwitziablend.tex) uses [the definition of a binary rule](Ternary/KolkwitziaBlendRule.lean) to establish [the earlier recursion as a rule](Ternary/KolkwitziaBlendClassic.lean).

[Appendix BWU](paper/kolkwitziavolume.tex) uses [the palette power formula](Ternary/KolkwitziaVolumeTable.lean) to establish [the exact binary coefficient](Ternary/KolkwitziaVolumeExact.lean).

[Appendix BWT](paper/kolkwitziaproportion.tex) uses [the three-row estimate](Ternary/KolkwitziaProportionThree.lean) to establish [the positive coefficient certificate](Ternary/KolkwitziaProportionPositive.lean).

[Appendix BWS](paper/kolkwitziauniform.tex) uses [the two-row estimate](Ternary/KolkwitziaUniformTwo.lean) to establish [the leading table cost](Ternary/KolkwitziaUniformPrefix.lean).

[Appendix BWR](paper/kolkwitziacash.tex) uses [the general row lift](Ternary/KolkwitziaCashLift.lean) to establish [its input at the last pair](Ternary/KolkwitziaCashLast.lean).

[Appendix BWQ](paper/kolkwitziadual.tex) uses [the fibre moment](Ternary/KolkwitziaDualAverage.lean) to establish [cancellation of the sampled word](Ternary/KolkwitziaDualCancel.lean).

[Appendix BWP](paper/kolkwitziapaid.tex) uses [the first-row expansion](Ternary/KolkwitziaPaidFirst.lean) to establish [the exact forward sampling factor](Ternary/KolkwitziaPaidCount.lean).

[Appendix BWO](paper/kolkwitziatail.tex) uses [the last-row square estimate](Ternary/KolkwitziaTailPoint.lean) to establish [the unrestricted row representation](Ternary/KolkwitziaTailRow.lean).

[Appendix BWN](paper/kolkwitziapair.tex) uses [the strict signature threshold](Ternary/KolkwitziaPairSurplus.lean) to establish [a charge for shared collisions](Ternary/KolkwitziaPairShared.lean).

[Appendix BWM](paper/kolkwitziacharge.tex) uses [projection of a shared table](Ternary/KolkwitziaChargeProject.lean) to establish [one middle pair for every head](Ternary/KolkwitziaChargeEach.lean).

[Appendix BWL](paper/kolkwitziabound.tex) uses [the four-entry bound](Ternary/KolkwitziaBoundPairs.lean) to establish [the sum over middle pairs](Ternary/KolkwitziaBoundMiddle.lean).

[Appendix BWK](paper/kolkwitziasum.tex) uses [the filtered signature collision](Ternary/KolkwitziaSumShort.lean) to establish [the cap with a pair payment](Ternary/KolkwitziaSumCap.lean).

[Appendix BWJ](paper/kolkwitziaselect.tex) uses [inheritance of fixed tables](Ternary/KolkwitziaSelectFixed.lean) to establish [alignment of the selected vector](Ternary/KolkwitziaSelectBundle.lean).

[Appendix BWI](paper/kolkwitziasubset.tex) uses [filter lengths and sums](Ternary/KolkwitziaSubsetFilter.lean) to establish [monotonicity of pair charges](Ternary/KolkwitziaSubsetForward.lean).

[Appendix BWH](paper/kolkwitziabridge.tex) uses [forward-pair exchange](Ternary/KolkwitziaBridgeExchange.lean) to establish [the affine pair estimate](Ternary/KolkwitziaBridgeCount.lean).

[Appendix BWG](paper/kolkwitzialayer.tex) uses [the single-head collision estimate](Ternary/KolkwitziaLayerSingle.lean) to establish [its sum over leading positions](Ternary/KolkwitziaLayerHeads.lean).

[Appendix BWF](paper/kolkwitziarecord.tex) uses [restricted monotonicity and addition](Ternary/KolkwitziaRecordRestrict.lean) to establish [exchange and removal of restrictions](Ternary/KolkwitziaRecordWhole.lean).

[Appendix BWE](paper/kolkwitziaentry.tex) uses [reconstruction from a matching record](Ternary/KolkwitziaEntryMatch.lean) to establish [a paid middle pair](Ternary/KolkwitziaEntryPay.lean).

[Appendix BWD](paper/kolkwitziawinner.tex) uses [the common fibre count](Ternary/KolkwitziaWinnerSupport.lean) to establish [agreement along the last row](Ternary/KolkwitziaWinnerAgreement.lean).

[Appendix BWC](paper/kolkwitziacommon.tex) uses [the last-row path description](Ternary/KolkwitziaCommonPaths.lean) to establish [automatic off-path agreement](Ternary/KolkwitziaCommonOmission.lean).

[Appendix BWB](paper/kolkwitziaequal.tex) uses [restricted pair sums](Ternary/KolkwitziaEqualPairs.lean) to establish [a collision bound on eligible letters](Ternary/KolkwitziaEqualShared.lean).

[Appendix BWA](paper/kolkwitziasquare.tex) uses [the second moment inequality](Ternary/KolkwitziaSquareMean.lean) to establish [weighted colour collisions](Ternary/KolkwitziaSquareColour.lean).

[Appendix BVZ](paper/kolkwitziascore.tex) uses [the weighted bucket identity](Ternary/KolkwitziaScoreBucket.lean) to establish [the mass and square formulas](Ternary/KolkwitziaScoreProfile.lean).

[Appendix BVY](paper/kolkwitziapalette.tex) uses [a repetition-free palette](Ternary/KolkwitziaPaletteDistill.lean) to establish [the point selection identity](Ternary/KolkwitziaPalettePoint.lean).

[Appendix BVX](paper/kolkwitzialookup.tex) uses [the trace word](Ternary/KolkwitziaLookupTable.lean) to establish [entrywise agreement](Ternary/KolkwitziaLookupApply.lean).

[Appendix BVW](paper/kolkwitziaarrows.tex) uses [the ordered position list](Ternary/KolkwitziaArrowsList.lean) to establish [coverage of distinct values](Ternary/KolkwitziaArrowsValues.lean).

[Appendix BVV](paper/jasmineglobal.tex) uses [the sparse-tail frequency estimate](Ternary/JasmineGlobalFrequency.lean) to establish [its bounded-multiplicity consequence](Ternary/JasmineGlobalCapped.lean).

[Appendix BVU](paper/jasminetransfer.tex) uses [simultaneous integral parameter choice](Ternary/JasmineTransferChoose.lean) to establish [the normalized strict tolerance](Ternary/JasmineTransferTranslate.lean).

[Appendix BVT](paper/jasminemargin.tex) uses [the rounding reserve](Ternary/JasmineMarginReserve.lean) to establish [both price constraints](Ternary/JasmineMarginMargin.lean).

[Appendix BVS](paper/jasminerounding.tex) uses [the integer division bounds](Ternary/JasmineRoundingCeiling.lean) to establish [a common tilt scale](Ternary/JasmineRoundingWidth.lean).

[Appendix BVR](paper/jasminedensity.tex) uses [the dyadic threshold test](Ternary/JasmineDensityCap.lean) to establish [the zero-tail corollary](Ternary/JasmineDensityLight.lean).

[Appendix BVQ](paper/jasmineexponent.tex) uses [the one-threshold implication](Ternary/JasmineExponentSparse.lean) to establish [the explicit dyadic scale](Ternary/JasmineExponentDyadic.lean).

[Appendix BVP](paper/jasminesparse.tex) uses [absorption of both drift costs](Ternary/JasmineSparsePayment.lean) to establish [cancellation of the positive fee](Ternary/JasmineSparseCancel.lean).

[Appendix BVO](paper/jasminedense.tex) uses [the two-threshold tail theorem](Ternary/JasmineDenseJoint.lean) to establish [its integer root consequence](Ternary/JasmineDenseRead.lean).

[Appendix BVN](paper/jasminejoint.tex) uses [detection of an ordered-pair defect](Ternary/JasmineJointFailure.lean) to establish [the union estimate on sites](Ternary/JasmineJointUnion.lean).

[Appendix BVM](paper/jasminebound.tex) uses [the disjoint-axis bound](Ternary/JasmineBoundLimit.lean) to establish [a common reverse price](Ternary/JasmineBoundRows.lean).

[Appendix BVL](paper/jasminelaw.tex) uses [the positive-gap test](Ternary/JasmineLawExcess.lean) to establish [the disjoint partition of violations](Ternary/JasmineLawPartition.lean).

[Appendix BVK](paper/jasminelower.tex) uses [addition of the row estimates](Ternary/JasmineLowerAdd.lean) to establish [a single joint tail law](Ternary/JasmineLowerMixed.lean).

[Appendix BVJ](paper/jasminereach.tex) uses [a joint estimate on one owner list](Ternary/JasmineReachSplit.lean) to establish [the two-threshold sum](Ternary/JasmineReachSum.lean).

[Appendix BVI](paper/jasminesurface.tex) uses [disjoint occurrence counting](Ternary/JasmineSurfaceDisjoint.lean) to establish [a second, higher cutoff](Ternary/JasmineSurfaceTwo.lean).

[Appendix BVH](paper/jasminelift.tex) uses [the directed amplification estimate](Ternary/JasmineLiftDirected.lean) to establish [the linear threshold version](Ternary/JasmineLiftThreshold.lean).

[Appendix BVG](paper/jasmineraise.tex) uses [the zero-tail test](Ternary/JasmineRaiseWeight.lean) to establish [domination of the high-degree count](Ternary/JasmineRaiseDominance.lean).

[Appendix BVF](paper/jasminenext.tex) uses [a strict degree bound](Ternary/JasmineNextStrict.lean) to establish [a cutoff on the total number of marks](Ternary/JasmineNextCount.lean).

[Appendix BVE](paper/jasminebudget.tex) uses [one incident out-neighbour](Ternary/JasmineBudgetIncident.lean) to establish [the count of covered sites](Ternary/JasmineBudgetWindows.lean).

[Appendix BVD](paper/jasmineproduct.tex) uses [monotonicity of the two counts](Ternary/JasmineProductCompare.lean) to establish [a linear root test](Ternary/JasmineProductRead.lean).

[Appendix BVC](paper/jasminegrowth.tex) uses [the row-sensitive tail law](Ternary/JasmineGrowthCollection.lean) to establish [the dimension-only version](Ternary/JasmineGrowthDimension.lean).

[Appendix BVB](paper/jasminetotal.tex) uses [the observed-degree recurrence](Ternary/JasmineTotalActual.lean) to establish [a uniform reserve](Ternary/JasmineTotalRegular.lean).

[Appendix BVA](paper/jasminecollect.tex) uses [the actual budget bound](Ternary/JasmineCollectBudget.lean) to establish [the sum over oriented rows](Ternary/JasmineCollectCollect.lean).

[Appendix BUZ](paper/jasminequota.tex) uses [the observed increment](Ternary/JasmineQuotaRow.lean) to establish [its anchored representation](Ternary/JasmineQuotaCollection.lean).

[Appendix BUY](paper/jasminerelease.tex) uses [growth of the truncated amount](Ternary/JasmineReleaseFlow.lean) to establish [the endpoint tail comparison](Ternary/JasmineReleaseTail.lean).

[Appendix BUX](paper/jasminepay.tex) uses [the one-step power estimate](Ternary/JasminePayPower.lean) to establish [lossless integer iteration](Ternary/JasminePayInduct.lean).

[Appendix BUW](paper/jasminedrift.tex) uses [the reserve inequality](Ternary/JasmineDriftPotential.lean) to establish [the exact increment](Ternary/JasmineDriftStep.lean).

[Appendix BUV](paper/jasminecut.tex) uses [algebraic fee cancellation](Ternary/JasmineCutCombine.lean) to establish [the single-anchor recurrence](Ternary/JasmineCutRatio.lean).

[Appendix BUU](paper/jasmineprice.tex) uses [a difference of capped counts](Ternary/JasminePriceCap.lean) to establish [the accompanying payment bound](Ternary/JasminePriceSum.lean).

[Appendix BUT](paper/jasminesignal.tex) uses [the cap increment](Ternary/JasmineSignalEdge.lean) to establish [the two-case comparison](Ternary/JasmineSignalLocal.lean).

[Appendix BUS](paper/jasmineshift.tex) uses [the constant surcharge](Ternary/JasmineShiftAdditive.lean) to establish [its truncated version](Ternary/JasmineShiftCapped.lean).

[Appendix BUR](paper/jasminescale.tex) uses [the unscaled drift comparison](Ternary/JasmineScaleSummed.lean) to establish [the localized switching estimate](Ternary/JasmineScaleLocalized.lean).

[Appendix BUQ](paper/jasminetail.tex) uses [the endpoint ceiling](Ternary/JasmineTailDegree.lean) to establish [the localized drift inequality](Ternary/JasmineTailDrift.lean).

[Appendix BUP](paper/jasmineescape.tex) uses [the orientation bound](Ternary/JasmineEscapeSingle.lean) to establish [a dimension-only choice](Ternary/JasmineEscapeWindow.lean).

[Appendix BUO](paper/jasminetilt.tex) uses [clearing the singleton factor](Ternary/JasmineTiltClearing.lean) to establish [the normalization cancellation](Ternary/JasmineTiltCancel.lean).

[Appendix BUN](paper/jasminechance.tex) uses [a one-site inequality](Ternary/JasmineChanceDeviation.lean) to establish [its sum on the marked cube](Ternary/JasmineChanceSum.lean).

[Appendix BUM](paper/jasminewalk.tex) uses [the exact score sum](Ternary/JasmineWalkMass.lean) to establish [the cleared exponential moment](Ternary/JasmineWalkExact.lean).

[Appendix BUL](paper/jasminecensus.tex) uses [the complementary degrees](Ternary/JasmineCensusBranches.lean) to establish [the sum of the endpoint scores](Ternary/JasmineCensusFace.lean).

[Appendix BUK](paper/jasminecoin.tex) uses [a two-branch payment](Ternary/JasmineCoinPayment.lean) to establish [the gain on one-sided deviations](Ternary/JasmineCoinExchange.lean).

[Appendix BUJ](paper/jasminepower.tex) uses [the normalization inequality](Ternary/JasminePowerRaise.lean) to establish [the gain on displaced blocks](Ternary/JasminePowerForward.lean).

[Appendix BUI](paper/jasmineblock.tex) uses [one-block control](Ternary/JasmineBlockUnit.lean) to establish [a bound including incomplete blocks](Ternary/JasmineBlockSerial.lean).

[Appendix BUH](paper/jasminebase.tex) uses [the doubling estimate](Ternary/JasmineBaseDouble.lean) to establish [the normalization costs](Ternary/JasmineBaseBudget.lean).

[Appendix BUG](paper/jasmineseed.tex) uses [the lower power estimate](Ternary/JasmineSeedGain.lean) to establish [the matching upper estimate](Ternary/JasmineSeedCost.lean).

[Appendix BUF](paper/iberispair.tex) uses [the simultaneous comparison](Ternary/IberisPairSimultaneous.lean) to establish [a common square-root resolution](Ternary/IberisPairRoot.lean).

[Appendix BUE](paper/iberislimit.tex) uses [the cost of adding the same scale](Ternary/IberisLimitCompare.lean) to establish [simultaneous comparability](Ternary/IberisLimitUniform.lean).

[Appendix BUD](paper/iberismeasure.tex) uses [the symmetric exception estimate](Ternary/IberisMeasureAll.lean) to establish [the quantile form](Ternary/IberisMeasureScale.lean).

[Appendix BUC](paper/iberisaxis.tex) uses [the symmetric displacement](Ternary/IberisAxisDistance.lean) to establish [a comparison without rank order](Ternary/IberisAxisUnordered.lean).

[Appendix BUB](paper/iberiscompare.tex) uses [the scaled quadratic bound](Ternary/IberisCompareQuadratic.lean) to establish [one exceptional set](Ternary/IberisCompareCombined.lean).

[Appendix BUA](paper/iberisdistortion.tex) uses [the common radius condition](Ternary/IberisDistortionRadius.lean) to establish [a quadratic tail for all pairs](Ternary/IberisDistortionCost.lean).

[Appendix BTZ](paper/iberiscount.tex) uses [one witness payment](Ternary/IberisCountPayment.lean) to establish [the second-moment bound](Ternary/IberisCountVariance.lean).

[Appendix BTY](paper/iberisenergy.tex) uses [the exchanged mark census](Ternary/IberisEnergySum.lean) to establish [the exact total energy](Ternary/IberisEnergyTotal.lean).

[Appendix BTX](paper/iberisdrift.tex) uses [the deviation of one reading](Ternary/IberisDriftImbalance.lean) to establish [a bound on the difference of two ranks](Ternary/IberisDriftTwo.lean).

[Appendix BTW](paper/iberisstars.tex) uses [the endpoint indicators](Ternary/IberisStarsReading.lean) to establish [the common star reading](Ternary/IberisStarsRank.lean).

[Appendix BTV](paper/iberisguard.tex) uses [both binding inequalities](Ternary/IberisGuardPair.lean) to establish [the uniform two-sign statement](Ternary/IberisGuardTogether.lean).

[Appendix BTU](paper/iberissigns.tex) uses [the union event](Ternary/IberisSignsEither.lean) to establish [its reciprocal tail](Ternary/IberisSignsTail.lean).

[Appendix BTT](paper/iberisregular.tex) uses [the binding positive order](Ternary/IberisRegularForward.lean) to establish [the binding negative order](Ternary/IberisRegularBackward.lean).

[Appendix BTS](paper/iberissimple.tex) uses [the finite multiplier](Ternary/IberisSimpleFinite.lean) to establish [a clean reciprocal tail](Ternary/IberisSimpleClean.lean).

[Appendix BTR](paper/iberisjoint.tex) uses [two end tests](Ternary/IberisJointOrder.lean) to establish [a graph of eligible neighbours](Ternary/IberisJointSelect.lean).

[Appendix BTQ](paper/iberiswhole.tex) uses [the graph charge with variable losses](Ternary/IberisWholeGraph.lean) to establish [the dimension-only specialization](Ternary/IberisWholeUniform.lean).

[Appendix BTP](paper/iberistrust.tex) uses [the normalized anchor charge](Ternary/IberisTrustAnchor.lean) to establish [a graph budget with separate signs](Ternary/IberisTrustBudget.lean).

[Appendix BTO](paper/iberisledger.tex) uses [the dimension bound on each loss](Ternary/IberisLedgerDimension.lean) to establish [an order-free degree inequality](Ternary/IberisLedgerReturn.lean).

[Appendix BTN](paper/iberiscarry.tex) uses [the free first level](Ternary/IberisCarryInitial.lean) to establish [one budget through every level](Ternary/IberisCarryThrough.lean).

[Appendix BTM](paper/iberisinterest.tex) uses [the price cut on the two loss directions](Ternary/IberisInterestSignal.lean) to establish [one common drift term](Ternary/IberisInterestDrift.lean).

[Appendix BTL](paper/iberisbudget.tex) uses [the whole-list update on an anchor](Ternary/IberisBudgetWhole.lean) to establish [the retained counterpart](Ternary/IberisBudgetRetained.lean).

[Appendix BTK](paper/iberissort.tex) uses [the local sorted update](Ternary/IberisSortFilter.lean) to establish [recovery of the original degrees](Ternary/IberisSortEnd.lean).

[Appendix BTJ](paper/iberisselect.tex) uses [the two price sums](Ternary/IberisSelectCost.lean) to establish [the integrated floor](Ternary/IberisSelectFloor.lean).

[Appendix BTI](paper/iberisanchor.tex) uses [the two degrees](Ternary/IberisAnchorDegrees.lean) to establish [the anchor quota](Ternary/IberisAnchorCeiling.lean).

[Appendix BTH](paper/iberisaccount.tex) uses [the investment of the previous bound](Ternary/IberisAccountIncrement.lean) to establish [the all-price inequality](Ternary/IberisAccountSweep.lean).

[Appendix BTG](paper/iberisrolling.tex) uses [the price potential](Ternary/IberisRollingSavings.lean) to establish [the bound with actual quota use](Ternary/IberisRollingPay.lean).

[Appendix BTF](paper/iberisamount.tex) uses [the summed floor](Ternary/IberisAmountLinear.lean) to establish [a simultaneous cutoff inequality](Ternary/IberisAmountCurve.lean).

[Appendix BTE](paper/iberisquota.tex) uses [the whole-list saving](Ternary/IberisQuotaDrop.lean) to establish [the two coupled updates](Ternary/IberisQuotaQuota.lean).

[Appendix BTD](paper/iberisprefix.tex) uses [a flat prefix cost](Ternary/IberisPrefixFlat.lean) to establish [the exact change on appending](Ternary/IberisPrefixAppend.lean).

[Appendix BTC](paper/iberisfinal.tex) uses [one increment per occurrence](Ternary/IberisFinalCons.lean) to establish [full length at the last price](Ternary/IberisFinalLength.lean).

[Appendix BTB](paper/iberisweave.tex) uses [commuting filters](Ternary/IberisWeaveCommute.lean) to establish [a common order after selection](Ternary/IberisWeaveSublist.lean).

[Appendix BTA](paper/iberisorder.tex) uses [a stable list of price layers](Ternary/IberisOrderSlices.lean) to establish [the cumulative membership criterion](Ternary/IberisOrderMembership.lean).

[Appendix BSZ](paper/hyacinthbalance.tex) uses [the dyadic bound](Ternary/HyacinthBalanceDyadic.lean) to establish [the diagonal displacement](Ternary/HyacinthBalanceLimit.lean).

[Appendix BSY](paper/hyacinthlimit.tex) uses [the integer roundoff estimate](Ternary/HyacinthLimitWidth.lean) to establish [the explicit linear scale](Ternary/HyacinthLimitSquare.lean).

[Appendix BSX](paper/hyacinthratio.tex) uses [the exact tariff criterion](Ternary/HyacinthRatioExact.lean) to establish [a one-unit roundoff allowance](Ternary/HyacinthRatioCeiling.lean).

[Appendix BSW](paper/hyacinthgeometry.tex) uses [the scaled exponential residue](Ternary/HyacinthGeometryNoise.lean) to establish [the linear displacement price](Ternary/HyacinthGeometrySurface.lean).

[Appendix BSV](paper/hyacinthseparation.tex) uses [one union of two events](Ternary/HyacinthSeparationUnion.lean) to establish [the finite bound with both factors](Ternary/HyacinthSeparationFinite.lean).

[Appendix BSU](paper/hyacinthlocal.tex) uses [the strict price from the crossing](Ternary/HyacinthLocalHigh.lean) to establish [a graph edge at each regular failure](Ternary/HyacinthLocalChoice.lean).

[Appendix BST](paper/hyacinthsuppress.tex) uses [the uniform symmetric estimate](Ternary/HyacinthSuppressConflict.lean) to establish [reduction to the stricter orientation](Ternary/HyacinthSuppressOrder.lean).

[Appendix BSS](paper/hyacinthunion.tex) uses [the conjunction of two tests](Ternary/HyacinthUnionDouble.lean) to establish [a loopless graph with valid rows](Ternary/HyacinthUnionLaw.lean).

[Appendix BSR](paper/hyacinthsieve.tex) uses [the uniform row budget](Ternary/HyacinthSieveConstant.lean) to establish [the finite multiplier](Ternary/HyacinthSieveArbitrary.lean).

[Appendix BSQ](paper/hyacinthprice.tex) uses [the combined cap envelope](Ternary/HyacinthPriceCombine.lean) to establish [a union bound with individual fees](Ternary/HyacinthPriceSpend.lean).

[Appendix BSP](paper/hyacinthcharter.tex) uses [one directional fence](Ternary/HyacinthCharterFence.lean) to establish [an individual row budget](Ternary/HyacinthCharterBudget.lean).

[Appendix BSO](paper/hyacinthselective.tex) uses [the capped floor](Ternary/HyacinthSelectiveFloor.lean) to establish [the selected-row inequality](Ternary/HyacinthSelectiveSelected.lean).

[Appendix BSN](paper/hyacinthsampling.tex) uses [the commuting filters](Ternary/HyacinthSamplingUnfold.lean) to establish [the anchor expansion](Ternary/HyacinthSamplingSwap.lean).

[Appendix BSM](paper/hyacinthreceipt.tex) uses [the finite transform](Ternary/HyacinthReceiptTransform.lean) to establish [the size-free consequence](Ternary/HyacinthReceiptUnweighted.lean).

[Appendix BSL](paper/hyacinthincident.tex) uses [local edge payment](Ternary/HyacinthIncidentEvent.lean) to establish [the census inequality](Ternary/HyacinthIncidentWindows.lean).

[Appendix BSK](paper/hyacinthvertex.tex) uses [the window profile](Ternary/HyacinthVertexObserved.lean) to establish [linearity of the full census](Ternary/HyacinthVertexLinear.lean).

[Appendix BSJ](paper/hyacinthpopulation.tex) uses [fixed-degree partial sums](Ternary/HyacinthPopulationPortion.lean) to establish [one full unit per graph with an edge](Ternary/HyacinthPopulationFull.lean).

[Appendix BSI](paper/hyacinthparticipants.tex) uses [the missing anchor](Ternary/HyacinthParticipantsMissing.lean) to establish [the equal-share lower bound](Ternary/HyacinthParticipantsPay.lean).

[Appendix BSH](paper/hyacinthneighbour.tex) uses [the reverse edge](Ternary/HyacinthNeighbourReverse.lean) to establish [row preservation](Ternary/HyacinthNeighbourDelete.lean).

[Appendix BSG](paper/hyacinthrow.tex) uses [a filtered row](Ternary/HyacinthRowGraph.lean) to establish [the positive-degree test](Ternary/HyacinthRowDegree.lean).

[Appendix BSF](paper/hyacinthledger.tex) uses [the equality recurrence](Ternary/HyacinthLedgerSaturated.lean) to establish [a sharp finite profile](Ternary/HyacinthLedgerOptimal.lean).

[Appendix BSE](paper/hyacinthaverage.tex) uses [an explicit integer profile](Ternary/HyacinthAveragePrice.lean) to establish [simultaneous saturation](Ternary/HyacinthAverageEquality.lean).

[Appendix BSD](paper/hyacinthintegral.tex) uses [simultaneous cap induction](Ternary/HyacinthIntegralEvery.lean) to establish [the finite reciprocal bound](Ternary/HyacinthIntegralFinal.lean).

[Appendix BSC](paper/hyacinthprofile.tex) uses [linearity at zero](Ternary/HyacinthProfileSum.lean) to establish [exchange after aggregation](Ternary/HyacinthProfileExchange.lean).

[Appendix BSB](paper/hyacinthidentity.tex) uses [the quadratic potential](Ternary/HyacinthIdentityBound.lean) to establish [one cap increment](Ternary/HyacinthIdentityStep.lean).

[Appendix BSA](paper/hyacinthshell.tex) uses [the boundary payment](Ternary/HyacinthShellBoundary.lean) to establish [the occurrence identity](Ternary/HyacinthShellEach.lean).

[Appendix BRZ](paper/hyacinthatom.tex) uses [simultaneous cutoff tests](Ternary/HyacinthAtomCutoff.lean) to establish [the sole moving degree](Ternary/HyacinthAtomJump.lean).

[Appendix BRY](paper/hyacinthscale.tex) uses [an integer common denominator](Ternary/HyacinthScaleCommon.lean) to establish [an exact positive ticket](Ternary/HyacinthScaleRecover.lean).

[Appendix BRX](paper/gentiantailwind.tex) uses [the simultaneous separation property](Ternary/GentianTailwindSimultaneous.lean) to establish [the explicit fourth-root range](Ternary/GentianTailwindSurface.lean).

[Appendix BRW](paper/gentianloss.tex) uses [the auxiliary-scale constraint](Ternary/GentianLossWindow.lean) to establish [a parameter-free rim estimate](Ternary/GentianLossFree.lean).

[Appendix BRV](paper/gentianflex.tex) uses [the full rim estimate](Ternary/GentianFlexScale.lean) to establish [an elementary integer scale](Ternary/GentianFlexRoot.lean).

[Appendix BRU](paper/gentianthreshold.tex) uses [the directed rim condition](Ternary/GentianThresholdRim.lean) to establish [absorption of the transition loss](Ternary/GentianThresholdBridge.lean).

[Appendix BRT](paper/gentiancouple.tex) uses [the pair-side deficit criterion](Ternary/GentianCoupleLicense.lean) to establish [the uniform exceptional mass](Ternary/GentianCoupleGeneral.lean).

[Appendix BRS](paper/gentiantilt.tex) uses [a quadratic exponent](Ternary/GentianTiltPower.lean) to establish [the combined price ceiling](Ternary/GentianTiltPrice.lean).

[Appendix BRR](paper/gentianexcess.tex) uses [the quota at twice the scale](Ternary/GentianExcessFunding.lean) to establish [absorption of the exponential error](Ternary/GentianExcessBudget.lean).

[Appendix BRQ](paper/gentianrange.tex) uses [the exponential bill](Ternary/GentianRangeFirst.lean) to establish [the combined finite estimate](Ternary/GentianRangeSecond.lean).

[Appendix BRP](paper/gentiantest.tex) uses [a threshold on pair data alone](Ternary/GentianTestTest.lean) to establish [the tilt-or-switch alternative](Ternary/GentianTestAlternative.lean).

[Appendix BRO](paper/gentianclash.tex) uses [identification of both signals](Ternary/GentianClashConflict.lean) to establish [a single price for their union](Ternary/GentianClashParallel.lean).

[Appendix BRN](paper/gentiancover.tex) uses [the list inequality](Ternary/GentianCoverUnrestricted.lean) to establish [the dimension-only bound](Ternary/GentianCoverUniform.lean).

[Appendix BRM](paper/gentianvolume.tex) uses [union subadditivity](Ternary/GentianVolumeWindow.lean) to establish [aggregation of the single-site bill](Ternary/GentianVolumeCount.lean).

[Appendix BRL](paper/gentiansignal.tex) uses [the two threshold cases](Ternary/GentianSignalThreshold.lean) to establish [a multiplicity-independent pointwise charge](Ternary/GentianSignalUnit.lean).

[Appendix BRK](paper/gentianmarks.tex) uses [a positive-loss pair](Ternary/GentianMarksWitness.lean) to establish [the corresponding low-count payment](Ternary/GentianMarksPayment.lean).

[Appendix BRJ](paper/gentianscope.tex) uses [summation over an anchor list](Ternary/GentianScopeTogether.lean) to establish [the full occurrence budget](Ternary/GentianScopeAll.lean).

[Appendix BRI](paper/gentianselect.tex) uses [the marked list length](Ternary/GentianSelectMarks.lean) to establish [the total occurrence mass](Ternary/GentianSelectTotal.lean).

[Appendix BRH](paper/gentiancost.tex) uses [the budget for the filtered list](Ternary/GentianCostBill.lean) to establish [visibility up to one extra mark](Ternary/GentianCostOwner.lean).

[Appendix BRG](paper/gentianfilter.tex) uses [the fixed eligibility predicate](Ternary/GentianFilterEligible.lean) to establish [the strict bound after filtering](Ternary/GentianFilterSwap.lean).

[Appendix BRF](paper/gentianbalance.tex) uses [the zero diagonal](Ternary/GentianBalanceDiagonal.lean) to establish [the saved anchor place](Ternary/GentianBalanceStrict.lean).

[Appendix BRE](paper/gentianceiling.tex) uses [drift absorption](Ternary/GentianCeilingJoint.lean) to establish [the single-anchor quota inequality](Ternary/GentianCeilingUniform.lean).

[Appendix BRD](paper/gentiandrift.tex) uses [the integrated quadratic bound](Ternary/GentianDriftSum.lean) to establish [the square-root drift bound](Ternary/GentianDriftEstimate.lean).

[Appendix BRC](paper/gentiansquare.tex) uses [the centered product inequality](Ternary/GentianSquareProduct.lean) to establish [the pointwise drift bound](Ternary/GentianSquareLocal.lean).

[Appendix BRB](paper/gentianvariance.tex) uses [the singleton count](Ternary/GentianVarianceNumber.lean) to establish [the exact signed-degree variance](Ternary/GentianVarianceExact.lean).

[Appendix BRA](paper/gentianenergy.tex) uses [an unsigned square identity](Ternary/GentianEnergySquare.lean) to establish [cancellation on the paired slices](Ternary/GentianEnergyPairing.lean).

[Appendix BQZ](paper/gentiancombine.tex) uses [the paired degree increments](Ternary/GentianCombineIncrement.lean) to establish [the mean cancellation](Ternary/GentianCombineCancel.lean).

[Appendix BQY](paper/gentianlift.tex) uses [the exact two-sided balance](Ternary/GentianLiftInside.lean) to establish [the reverse-budget estimate](Ternary/GentianLiftBound.lean).

[Appendix BQX](paper/gentianorder.tex) uses [the joint head inequality](Ternary/GentianOrderCrossing.lean) to establish [directed switching for arbitrary partners](Ternary/GentianOrderGlobal.lean).

[Appendix BQW](paper/gentiantail.tex) uses [the outgoing face sum](Ternary/GentianTailForward.lean) to establish [its incoming counterpart](Ternary/GentianTailBackward.lean).

[Appendix BQV](paper/gentiansplit.tex) uses [the outgoing decomposition](Ternary/GentianSplitCharge.lean) to establish [the corresponding incoming decomposition](Ternary/GentianSplitReturn.lean).

[Appendix BQU](paper/gentianhead.tex) uses [the coordinate sums](Ternary/GentianHeadSigns.lean) to establish [the empty-word base case](Ternary/GentianHeadAccounts.lean).

[Appendix BQT](paper/gentianproject.tex) uses [the ordered prefix under mapping](Ternary/GentianProjectPrefix.lean) to establish [additivity of both losses](Ternary/GentianProjectTransfer.lean).

[Appendix BQS](paper/gentianshift.tex) uses [restriction at a symbol](Ternary/GentianShiftRestriction.lean) to establish [ordered equality after marking](Ternary/GentianShiftOwners.lean).

[Appendix BQR](paper/gentianbudget.tex) uses [the one-way debit and payment](Ternary/GentianBudgetPoint.lean) to establish [the full edge estimate](Ternary/GentianBudgetLine.lean).

[Appendix BQQ](paper/gentianedge.tex) uses [the endpoint test](Ternary/GentianEdgeInactive.lean) to establish [cancellation on the opposite list](Ternary/GentianEdgeCancellation.lean).

[Appendix BQP](paper/gentianmeeting.tex) uses [expansion before filtering](Ternary/GentianMeetingSum.lean) to establish [the exact common count](Ternary/GentianMeetingCommon.lean).

[Appendix BQO](paper/gentianchannels.tex) uses [two oriented loss indicators](Ternary/GentianChannelsAxis.lean) to establish [the common-survivor identity](Ternary/GentianChannelsView.lean).

[Appendix BQN](paper/gentiantruncate.tex) uses [prefix survivor monotonicity](Ternary/GentianTruncateResidual.lean) to establish [the local quota inequality](Ternary/GentianTruncateLocal.lean).

[Appendix BQM](paper/gentianledger.tex) uses [the retained length](Ternary/GentianLedgerSizing.lean) to establish [the prefix payment bound](Ternary/GentianLedgerPayment.lean).

[Appendix BQL](paper/gentianweights.tex) uses [linearity of the marked sum](Ternary/GentianWeightsLinear.lean) to establish [the exact integration of constants](Ternary/GentianWeightsMass.lean).

[Appendix BQK](paper/gentianzone.tex) uses [the two endpoints](Ternary/GentianZoneEndpoints.lean) to establish [the disjoint sum over marked faces](Ternary/GentianZoneSplit.lean).

[Appendix BQJ](paper/fuchsiacover.tex) uses [the uniform mark bound](Ternary/FuchsiaCoverOverlap.lean) to establish [the corresponding point estimate](Ternary/FuchsiaCoverTernary.lean).

[Appendix BQI](paper/fuchsiaescape.tex) uses [both strict implications](Ternary/FuchsiaEscapeBoth.lean) to establish [the exact characterization of the good sites](Ternary/FuchsiaEscapeActive.lean).

[Appendix BQH](paper/fuchsiadensity.tex) uses [the union before charging](Ternary/FuchsiaDensityMerge.lean) to establish [a single exceptional set](Ternary/FuchsiaDensityJoint.lean).

[Appendix BQG](paper/fuchsiaconflict.tex) uses [the rank shift on its own](Ternary/FuchsiaConflictProfiles.lean) to establish [a test without an omission distance](Ternary/FuchsiaConflictCross.lean).

[Appendix BQF](paper/fuchsiaradius.tex) uses [the level floor](Ternary/FuchsiaRadiusBand.lean) to establish [the distance test on common marks](Ternary/FuchsiaRadiusForce.lean).

[Appendix BQE](paper/fuchsiasymmetry.tex) uses [the ordered rank saving](Ternary/FuchsiaSymmetrySlope.lean) to establish [a symmetric witness test](Ternary/FuchsiaSymmetryRank.lean).

[Appendix BQD](paper/fuchsiadistance.tex) uses [the integer form of the distance test](Ternary/FuchsiaDistanceWide.lean) to establish [a bound for both possible orders](Ternary/FuchsiaDistanceOwner.lean).

[Appendix BQC](paper/fuchsiatransfer.tex) uses [the physical event test](Ternary/FuchsiaTransferTrit.lean) to establish [the mark event test](Ternary/FuchsiaTransferMark.lean).

[Appendix BQB](paper/fuchsiaphysical.tex) uses [the inverse on the image](Ternary/FuchsiaPhysicalEmbed.lean) to establish [the exact event count](Ternary/FuchsiaPhysicalCount.lean).

[Appendix BQA](paper/fuchsiaexact.tex) uses [the total point budget](Ternary/FuchsiaExactVolume.lean) to establish [the two uniform site bounds](Ternary/FuchsiaExactCensus.lean).

[Appendix BPZ](paper/fuchsiaportal.tex) uses [the physical diagonals](Ternary/FuchsiaPortalPoint.lean) to establish [the mark volume and the point support](Ternary/FuchsiaPortalSum.lean).

[Appendix BPY](paper/fuchsiasample.tex) uses [one ticket per detected site](Ternary/FuchsiaSampleRecord.lean) to establish [a uniform union estimate](Ternary/FuchsiaSampleUniform.lean).

[Appendix BPX](paper/fuchsiathreshold.tex) uses [the ordered tickets](Ternary/FuchsiaThresholdBudget.lean) to establish [a sum over any list of references](Ternary/FuchsiaThresholdPool.lean).

[Appendix BPW](paper/fuchsiaselect.tex) uses [the cost of an arbitrary witness set](Ternary/FuchsiaSelectSites.lean) to establish [an integral two-step version](Ternary/FuchsiaSelectLoss.lean).

[Appendix BPV](paper/fuchsialocal.tex) uses [exchanging the two sums](Ternary/FuchsiaLocalDue.lean) to establish [keeping a single witness](Ternary/FuchsiaLocalSite.lean).

[Appendix BPU](paper/fuchsialedger.tex) uses [the rate-one product budget](Ternary/FuchsiaLedgerCombine.lean) to establish [an integer tail inequality](Ternary/FuchsiaLedgerTail.lean).

[Appendix BPT](paper/fuchsiacount.tex) uses [the total allocation](Ternary/FuchsiaCountMass.lean) to establish [the cost per retained occurrence](Ternary/FuchsiaCountPick.lean).

[Appendix BPS](paper/fuchsiamultiply.tex) uses [the exponential comparison](Ternary/FuchsiaMultiplyPrices.lean) to establish [cancellation at level $j$](Ternary/FuchsiaMultiplyCancel.lean).

[Appendix BPR](paper/fuchsiacost.tex) uses [a one-coordinate payment](Ternary/FuchsiaCostProof.lean) to establish [factorization of the allocation](Ternary/FuchsiaCostRadix.lean).

[Appendix BPQ](paper/fuchsiatable.tex) uses [the two paired rows](Ternary/FuchsiaTableDouble.lean) to establish [the two singleton rows](Ternary/FuchsiaTableSparse.lean).

[Appendix BPP](paper/fuchsiablocks.tex) uses [the paired ratios](Ternary/FuchsiaBlocksPair.lean) to establish [the three singleton prices](Ternary/FuchsiaBlocksSingle.lean).

[Appendix BPO](paper/fuchsiarecord.tex) uses [a lower ratio](Ternary/FuchsiaRecordFit.lean) to establish [composition of the payments](Ternary/FuchsiaRecordCarry.lean).

[Appendix BPN](paper/fuchsiagain.tex) uses [the positive score](Ternary/FuchsiaGainTwo.lean) to establish [the full debit](Ternary/FuchsiaGainBills.lean).

[Appendix BPM](paper/fuchsiaspread.tex) uses [coordinate counts](Ternary/FuchsiaSpreadDifference.lean) to establish [ordering the pair by rank](Ternary/FuchsiaSpreadDirection.lean).

[Appendix BPL](paper/fuchsiaoverlap.tex) uses [erasing all star terms](Ternary/FuchsiaOverlapPoint.lean) to establish [the physical intersection count](Ternary/FuchsiaOverlapSize.lean).

[Appendix BPK](paper/fuchsialetters.tex) uses [the reference sizes](Ternary/FuchsiaLettersSpace.lean) to establish [four directional changes](Ternary/FuchsiaLettersHead.lean).

[Appendix BPJ](paper/fuchsiaproduct.tex) uses [the trit embedding](Ternary/FuchsiaProductOriginal.lean) to establish [factorization of the common count](Ternary/FuchsiaProductMatch.lean).

[Appendix BPI](paper/fuchsiarule.tex) uses [local observation bits](Ternary/FuchsiaRuleView.lean) to establish [the exact mark indicator](Ternary/FuchsiaRuleMark.lean).

[Appendix BPH](paper/fuchsiaadmit.tex) uses [nonnegative side fees](Ternary/FuchsiaAdmitPay.lean) to establish [a common budget for every partner](Ternary/FuchsiaAdmitSupply.lean).

[Appendix BPG](paper/fuchsiarows.tex) uses [the two fee rows](Ternary/FuchsiaRowsSchedule.lean) to establish [unit rate in every coordinate](Ternary/FuchsiaRowsTotal.lean).

[Appendix BPF](paper/fuchsiaprice.tex) uses [the two possible pair labels](Ternary/FuchsiaPriceBank.lean) to establish [the price of narrowing to a singleton](Ternary/FuchsiaPriceGap.lean).

[Appendix BPE](paper/fuchsiastep.tex) uses [a doubling comparison](Ternary/FuchsiaStepGain.lean) to establish [the singleton conflict factor](Ternary/FuchsiaStepCharge.lean).

[Appendix BPD](paper/fuchsiabasis.tex) uses [the dyadic scales](Ternary/FuchsiaBasisSet.lean) to establish [two bounds for the short power](Ternary/FuchsiaBasisFund.lean).

[Appendix BPC](paper/freesiaenvelope.tex) uses [the length-to-mass conversion](Ternary/FreesiaEnvelopeMass.lean) to establish [forced multiplicity counts](Ternary/FreesiaEnvelopeTail.lean).

[Appendix BPB](paper/freesiatailcost.tex) uses [normalization of the price](Ternary/FreesiaTailCostPrice.lean) to establish [isolation of the high-window term](Ternary/FreesiaTailCostIsolate.lean).

[Appendix BPA](paper/freesiagain.tex) uses [the exact third power](Ternary/FreesiaGainValues.lean) to establish [the six-mark result](Ternary/FreesiaGainSix.lean).

[Appendix BOZ](paper/freesiaexact.tex) uses [rescaling to lengths](Ternary/FreesiaExactScale.lean) to establish [the bounded-mark corollary](Ternary/FreesiaExactCap.lean).

[Appendix BOY](paper/freesialimit.tex) uses [the two cases together](Ternary/FreesiaLimitUniform.lean) to establish [the tail coefficient after cancellation](Ternary/FreesiaLimitCut.lean).

[Appendix BOX](paper/freesiaindex.tex) uses [the ample-tail case](Ternary/FreesiaIndexLarge.lean) to establish [the small-tail comparison](Ternary/FreesiaIndexSmall.lean).

[Appendix BOW](paper/freesiabound.tex) uses [positive palette costs](Ternary/FreesiaBoundPositive.lean) to establish [a reserve covering both discarded terms](Ternary/FreesiaBoundReserve.lean).

[Appendix BOV](paper/freesiademand.tex) uses [the residual power estimate](Ternary/FreesiaDemandResidual.lean) to establish [the elementary mass comparison](Ternary/FreesiaDemandSize.lean).

[Appendix BOU](paper/freesiatrim.tex) uses [the supported ticket moment](Ternary/FreesiaTrimCount.lean) to establish [a product rather than twice the product of powers](Ternary/FreesiaTrimPower.lean).

[Appendix BOT](paper/freesiaslice.tex) uses [the residual diameter moment](Ternary/FreesiaSliceShortfall.lean) to establish [transport to ready words](Ternary/FreesiaSliceMove.lean).

[Appendix BOS](paper/freesiagate.tex) uses [one capped charge per high window](Ternary/FreesiaGateClamp.lean) to establish [the global request split](Ternary/FreesiaGateTotal.lean).

[Appendix BOR](paper/freesiaspread.tex) uses [cancellation of the pair factor](Ternary/FreesiaSpreadCancel.lean) to establish [twice the request bound](Ternary/FreesiaSpreadDistance.lean).

[Appendix BOQ](paper/freesiajoint.tex) uses [the active-direction cut](Ternary/FreesiaJointAxis.lean) to establish [one joint diameter bound](Ternary/FreesiaJointWindow.lean).

[Appendix BOP](paper/freesiacut.tex) uses [a nonconstant cut](Ternary/FreesiaCutEdges.lean) to establish [exchange of position and direction sums](Ternary/FreesiaCutSum.lean).

[Appendix BOO](paper/freesiasupply.tex) uses [the binary-array budget](Ternary/FreesiaSupplyTotal.lean) to establish [the ticket moment inequality](Ternary/FreesiaSupplyCompare.lean).

[Appendix BON](paper/freesiainvoice.tex) uses [the repeat, dirt and high-window split](Ternary/FreesiaInvoiceCharge.lean) to establish [its sum over base windows](Ternary/FreesiaInvoiceTally.lean).

[Appendix BOM](paper/freesiawitness.tex) uses [the clean-panel witness](Ternary/FreesiaWitnessForce.lean) to establish [the summed cube inequality](Ternary/FreesiaWitnessVolume.lean).

[Appendix BOL](paper/freesiapaid.tex) uses [the base-letter test](Ternary/FreesiaPaidSeparate.lean) to establish [injection into one marked list](Ternary/FreesiaPaidCommon.lean).

[Appendix BOK](paper/freesiachoose.tex) uses [the ternary decoder](Ternary/FreesiaChooseDecode.lean) to establish [a simultaneous choice on all paths](Ternary/FreesiaChooseSelect.lean).

[Appendix BOJ](paper/freesiasame.tex) uses [one conflict witness per word](Ternary/FreesiaSameRecord.lean) to establish [a shared off-path bit](Ternary/FreesiaSameRead.lean).

[Appendix BOI](paper/freesiabinary.tex) uses [binary encoding of an omission](Ternary/FreesiaBinaryColour.lean) to establish [distinct binary paths](Ternary/FreesiaBinaryWords.lean).

[Appendix BOH](paper/freesiacube.tex) uses [aligned cube supersaturation](Ternary/FreesiaCubeCount.lean) to establish [the first exact exponents](Ternary/FreesiaCubeSmall.lean).

[Appendix BOG](paper/freesiapower.tex) uses [one step with vector colours](Ternary/FreesiaPowerRecursion.lean) to establish [the all-height induction](Ternary/FreesiaPowerBase.lean).

[Appendix BOF](paper/freesiaquotient.tex) uses [cancellation of the word count](Ternary/FreesiaQuotientRow.lean) to establish [cancellation of the tail count](Ternary/FreesiaQuotientTail.lean).

[Appendix BOE](paper/freesiamix.tex) uses [the restricted moment inequality](Ternary/FreesiaMixSupport.lean) to establish [the averaged charge](Ternary/FreesiaMixAverage.lean).

[Appendix BOD](paper/freesiatail.tex) uses [the loss in a power](Ternary/FreesiaTailLift.lean) to establish [a pointwise inductive estimate](Ternary/FreesiaTailApply.lean).

[Appendix BOC](paper/freesiarank.tex) uses [the palette recurrence](Ternary/FreesiaRankWeight.lean) to establish [the lossless last row](Ternary/FreesiaRankDiscount.lean).

[Appendix BOB](paper/freesiacount.tex) uses [the first row sum](Ternary/FreesiaCountFactor.lean) to establish [elimination of the leading word](Ternary/FreesiaCountSum.lean).

[Appendix BOA](paper/freesiamatched.tex) uses [a completion charge](Ternary/FreesiaMatchedPayment.lean) to establish [the bound summed over tails](Ternary/FreesiaMatchedAggregate.lean).

[Appendix BNZ](paper/freesiaattach.tex) uses [the two omission cases](Ternary/FreesiaAttachOff.lean) to establish [restoration of a whole row](Ternary/FreesiaAttachRestore.lean).

[Appendix BNY](paper/freesiatwins.tex) uses [the two possible heads](Ternary/FreesiaTwinsHead.lean) to establish [agreement across heads](Ternary/FreesiaTwinsTail.lean).

[Appendix BNX](paper/freesiarecord.tex) uses [an avoiding path](Ternary/FreesiaRecordDefault.lean) to establish [a short signature](Ternary/FreesiaRecordSignature.lean).

[Appendix BNW](paper/freesiavector.tex) uses [the product palette](Ternary/FreesiaVectorPack.lean) to establish [simultaneous agreement for every head](Ternary/FreesiaVectorUnpack.lean).

[Appendix BNV](paper/freesiatable.tex) uses [the head table](Ternary/FreesiaTableEntries.lean) to establish [one common subrelation](Ternary/FreesiaTableCut.lean).

[Appendix BNU](paper/freesiamajority.tex) uses [the sum over colours](Ternary/FreesiaMajorityBudget.lean) to establish [a largest class](Ternary/FreesiaMajoritySelect.lean).

[Appendix BNT](paper/freesiapaint.tex) uses [vector labels](Ternary/FreesiaPaintPalette.lean) to establish [the omitted-vertex convention](Ternary/FreesiaPaintAligned.lean).

[Appendix BNS](paper/freesiadraw.tex) uses [the leading-entry count](Ternary/FreesiaDrawExtend.lean) to establish [the common-fibre moment](Ternary/FreesiaDrawMoment.lean).

[Appendix BNR](paper/freesiascale.tex) uses [a single marked draw](Ternary/FreesiaScaleFirst.lean) to establish [the exact pair factor](Ternary/FreesiaScaleSecond.lean).

[Appendix BNQ](paper/freesiapairs.tex) uses [a positional pair count](Ternary/FreesiaPairsForward.lean) to establish [the signature test](Ternary/FreesiaPairsPigeonhole.lean).

[Appendix BNP](paper/lobelialimit.tex) uses [explicit finite inequality](Ternary/LobeliaLimitTransfer.lean) to establish [unrestricted rational limit](Ternary/LobeliaLimitBound.lean).

[Appendix BNO](paper/lobeliacomplete.tex) uses [integrated remainder](Ternary/LobeliaCompleteFull.lean) to establish [linear field estimate](Ternary/LobeliaCompleteCertificate.lean).

[Appendix BNN](paper/lobeliacylinder.tex) uses [exact cell ledger](Ternary/LobeliaCylinderLane.lean) to establish [complete pointwise estimate](Ternary/LobeliaCylinderAt.lean).

[Appendix BNM](paper/lobeliamoney.tex) uses [two-mark filter](Ternary/LobeliaMoneyLight.lean) to establish [four-mark filter and common charge](Ternary/LobeliaMoneyFour.lean).

[Appendix BNL](paper/lobeliarebate.tex) uses [centred sum-of-squares identity](Ternary/LobeliaRebateOne.lean) to establish [exact pooled remainder](Ternary/LobeliaRebatePool.lean).

[Appendix BNK](paper/lobeliavariance.tex) uses [coincidence charges](Ternary/LobeliaVarianceCases.lean) to establish [ordered triple sum](Ternary/LobeliaVarianceIntegral.lean).

[Appendix BNJ](paper/lobeliaposition.tex) uses [mass-scaled reserves](Ternary/LobeliaPositionRate.lean) to establish [single-triple budget](Ternary/LobeliaPositionMeter.lean).

[Appendix BNI](paper/lobeliaboundaries.tex) uses [cellwise transport](Ternary/LobeliaBoundariesPay.lean) to establish [three distinct axes](Ternary/LobeliaBoundariesMap.lean).

[Appendix BNH](paper/lobeliaaccept.tex) uses [grouping of the deficient direction](Ternary/LobeliaAcceptOne.lean) to establish [cyclic grid inequality](Ternary/LobeliaAcceptAll.lean).

[Appendix BNG](paper/lobeliasortedall.tex) uses [short-range dispatch](Ternary/LobeliaSortedAllBelow.lean) to establish [recovery from one deficient direction](Ternary/LobeliaSortedAllPick.lean).

[Appendix BNF](paper/lobeliaendgame.tex) uses [balanced endpoint](Ternary/LobeliaEndgameBalanced.lean) to establish [complete exceptional range](Ternary/LobeliaEndgameNine.lean).

[Appendix BNE](paper/lobeliatail.tex) uses [two shortest lengths equal](Ternary/LobeliaTailLevel.lean) to establish [three distinct lengths](Ternary/LobeliaTailUnequal.lean).

[Appendix BND](paper/lobeliapoint.tex) uses [lengths one, three and five](Ternary/LobeliaPointStep.lean) to establish [two four-word sheets](Ternary/LobeliaPointSquare.lean).

[Appendix BNC](paper/lobeliathird.tex) uses [last short case](Ternary/LobeliaThirdEnd.lean) to establish [largest remaining sheet](Ternary/LobeliaThirdExtension.lean).

[Appendix BNB](paper/lobeliapacked.tex) uses [the first two short triples](Ternary/LobeliaPackedThree.lean) to establish [the four-word endpoint](Ternary/LobeliaPackedCorner.lean).

[Appendix BNA](paper/lobeliatwins.tex) uses [mixed lengths](Ternary/LobeliaTwinsMixed.lean) to establish [the two longer endpoints](Ternary/LobeliaTwinsSplit.lean).

[Appendix BMZ](paper/lobeliamiddle.tex) uses [exhaustive residue partition](Ternary/LobeliaMiddleFour.lean) to establish [two singleton sheets](Ternary/LobeliaMiddleSingle.lean).

[Appendix BMY](paper/lobeliashort.tex) uses [zero and one in the middle](Ternary/LobeliaShortZero.lean) to establish [two and three in the middle](Ternary/LobeliaShortPair.lean).

[Appendix BMX](paper/lobeliatest.tex) uses [restoration after sorting](Ternary/LobeliaTestRenaming.lean) to establish [remaining ranges](Ternary/LobeliaTestOrder.lean).

[Appendix BMW](paper/lobeliasorted.tex) uses [transport of the full price](Ternary/LobeliaSortedRelabel.lean) to establish [test of an ordered triple](Ternary/LobeliaSortedAudit.lean).

[Appendix BMV](paper/lobeliacost.tex) uses [extension through each cell](Ternary/LobeliaCostSides.lean) to establish [one-axis bound](Ternary/LobeliaCostCycle.lean).

[Appendix BMU](paper/lobeliaparity.tex) uses [shape and length gates](Ternary/LobeliaParityGate.lean) to establish [sum over three pages](Ternary/LobeliaParitySum.lean).

[Appendix BMT](paper/lobeliafloors.tex) uses [affine page identity](Ternary/LobeliaFloorsAffine.lean) to establish [clipped corner test](Ternary/LobeliaFloorsGrid.lean).

[Appendix BMS](paper/lobeliacells.tex) uses [recovery of the two sheets](Ternary/LobeliaCellsLift.lean) to establish [sixteen kernel checks](Ternary/LobeliaCellsPass.lean).

[Appendix BMR](paper/lobeliapaired.tex) uses [paired-page invariance](Ternary/LobeliaPairedSlots.lean) to establish [shifted table](Ternary/LobeliaPairedTable.lean).

[Appendix BMQ](paper/lobeliabid.tex) uses [shifted entry](Ternary/LobeliaBidSetup.lean) to establish [exact cancellation and large pages](Ternary/LobeliaBidBounds.lean).

[Appendix BMP](paper/lobeliarates.tex) uses [light-cell lookup](Ternary/LobeliaRatesLight.lean) to establish [heavy-cell lookup and cutoff](Ternary/LobeliaRatesHeavy.lean).

[Appendix BMO](paper/lobeliaprofile.tex) uses [offset encoding](Ternary/LobeliaProfileOffset.lean) to establish [uniform reserve bound](Ternary/LobeliaProfileTariff.lean).

[Appendix BMN](paper/asphodelcircuitry.tex) uses [cancellation of the common power](Ternary/AsphodelCircuitryUniform.lean) to establish [the two-thirds exponent](Ternary/AsphodelCircuitryExponent.lean).

[Appendix BMM](paper/asphodelpattern.tex) uses [all live receipts](Ternary/AsphodelPatternBudget.lean) to establish [a cubed deficit estimate](Ternary/AsphodelPatternDeficit.lean).

[Appendix BML](paper/asphodelarray.tex) uses [absorbing the diagonal](Ternary/AsphodelArrayCancel.lean) to establish [the cubic estimate](Ternary/AsphodelArrayCube.lean).

[Appendix BMK](paper/asphodelinterlock.tex) uses [Cauchy on bright windows](Ternary/AsphodelInterlockActive.lean) to establish [the activity cap](Ternary/AsphodelInterlockCap.lean).

[Appendix BMJ](paper/asphodelmatrix.tex) uses [support-sensitive Cauchy on pairs](Ternary/AsphodelMatrixCauchy.lean) to establish [a joint quadratic bound](Ternary/AsphodelMatrixJoint.lean).

[Appendix BMI](paper/asphodelguard.tex) uses [transport in a fixed row](Ternary/AsphodelGuardRow.lean) to establish [the global activity second moment](Ternary/AsphodelGuardSecond.lean).

[Appendix BMH](paper/asphodeldial.tex) uses [an alternative destination](Ternary/AsphodelDialMove.lean) to establish [payment including the diagonal](Ternary/AsphodelDialDiagonal.lean).

[Appendix BMG](paper/asphodellabels.tex) uses [rotation of the three indices](Ternary/AsphodelLabelsRotate.lean) to establish [the local square bound](Ternary/AsphodelLabelsLocal.lean).

[Appendix BMF](paper/asphodelforks.tex) uses [zero active columns](Ternary/AsphodelForksEmpty.lean) to establish [the diagonal-corrected estimate](Ternary/AsphodelForksPair.lean).

[Appendix BME](paper/asphodelbucket.tex) uses [two allowed witnesses](Ternary/AsphodelBucketTwo.lean) to establish [the off-diagonal count](Ternary/AsphodelBucketCodegree.lean).

[Appendix BMD](paper/asphodelchannels.tex) uses [individual widths](Ternary/AsphodelChannelsWidth.lean) to establish [their common support bound](Ternary/AsphodelChannelsTotal.lean).

[Appendix BMC](paper/asphodelpathspair.tex) uses [the fork obstruction](Ternary/AsphodelPathsPairFork.lean) to establish [no three common rows](Ternary/AsphodelPathsPairExcluded.lean).

[Appendix BMB](paper/asphodelclashpair.tex) uses [a three-box intersection](Ternary/AsphodelClashPairParallel.lean) to establish [opposite orientations](Ternary/AsphodelClashPairOpposed.lean).

[Appendix BMA](paper/asphodelcells.tex) uses [selection for a given trit](Ternary/AsphodelCellsChoose.lean) to establish [a common four-axis site](Ternary/AsphodelCellsLand.lean).

[Appendix BLZ](paper/asphodelarch.tex) uses [the ternary pigeonhole facts](Ternary/AsphodelArchRepeat.lean) to establish [two strips with the same omission](Ternary/AsphodelArchDouble.lean).

[Appendix BLY](paper/asphodelslant.tex) uses [the panel with a fixed first column](Ternary/AsphodelSlantFacing.lean) to establish [one of the two orders](Ternary/AsphodelSlantEither.lean).

[Appendix BLX](paper/asphodelcrossing.tex) uses [the first column strip](Ternary/AsphodelCrossingFirst.lean) to establish [the second column strip](Ternary/AsphodelCrossingSecond.lean).

[Appendix BLW](paper/asphodellink.tex) uses [a strip certificate](Ternary/AsphodelLinkStrip.lean) to establish [the strip of the row third](Ternary/AsphodelLinkCore.lean).

[Appendix BLV](paper/asphodelmate.tex) uses [at least one different omission](Ternary/AsphodelMateOrder.lean) to establish [the forced opposite omission](Ternary/AsphodelMateForce.lean).

[Appendix BLU](paper/asphodelkey.tex) uses [the two actual thirds](Ternary/AsphodelKeyReach.lean) to establish [a forbidden triple](Ternary/AsphodelKeyCollision.lean).

[Appendix BLT](paper/asphodelledge.tex) uses [a third shared by both sources](Ternary/AsphodelLedgeRestore.lean) to establish [all active transverse rows](Ternary/AsphodelLedgeCross.lean).

[Appendix BLS](paper/asphodeltrap.tex) uses [exclusion at the centre](Ternary/AsphodelTrapBack.lean) to establish [the four off-centre sites](Ternary/AsphodelTrapRectangle.lean).

[Appendix BLR](paper/asphodelwarp.tex) uses [the two active axes at the source](Ternary/AsphodelWarpCorner.lean) to establish [the returning owners](Ternary/AsphodelWarpMates.lean).

[Appendix BLQ](paper/asphodelthread.tex) uses [an owner surviving the move](Ternary/AsphodelThreadJump.lean) to establish [the common omitted trit](Ternary/AsphodelThreadGap.lean).

[Appendix BLP](paper/asphodelchoice.tex) uses [the return move](Ternary/AsphodelChoiceReturn.lean) to establish [a unique destination](Ternary/AsphodelChoiceChoice.lean).

[Appendix BLO](paper/asphodelremainderpair.tex) uses [an uncoloured arrival](Ternary/AsphodelRemainderPairRise.lean) to establish [the one-source test](Ternary/AsphodelRemainderPairStep.lean).

[Appendix BLN](paper/asphodelplaces.tex) uses [transverse pair sides](Ternary/AsphodelPlacesPair.lean) to establish [admission of the central trit](Ternary/AsphodelPlacesOmit.lean).

[Appendix BLM](paper/asphodelposition.tex) uses [the third-box specification](Ternary/AsphodelPositionThird.lean) to establish [its existence](Ternary/AsphodelPositionExists.lean).

[Appendix BLL](paper/asphodeldirection.tex) uses [different omissions](Ternary/AsphodelDirectionApart.lean) to establish [both orders of the owners](Ternary/AsphodelDirectionPartners.lean).

[Appendix BLK](paper/asphodelletter.tex) uses [live receipts on an active line](Ternary/AsphodelLetterPine.lean) to establish [the converse](Ternary/AsphodelLetterExact.lean).

[Appendix BLJ](paper/asphodelboard.tex) uses [the dark star](Ternary/AsphodelBoardTransverse.lean) to establish [one surviving alternative](Ternary/AsphodelBoardSplit.lean).

[Appendix BLI](paper/asphodeltrit.tex) uses [the activity predicate](Ternary/AsphodelTritRegular.lean) to establish [its two endpoint counts](Ternary/AsphodelTritFaces.lean).

[Appendix BLH](paper/asphodelevenness.tex) uses [the four successive line sums](Ternary/AsphodelEvennessReorder.lean) to establish [the parity transfer](Ternary/AsphodelEvennessTransfer.lean).

[Appendix BLG](paper/asphodelpulse.tex) uses [reset invariance](Ternary/AsphodelPulseOdd.lean) to establish [the two possible residues](Ternary/AsphodelPulseOptions.lean).

[Appendix BLF](paper/asphodelweft.tex) uses [one box on a page](Ternary/AsphodelWeftProduct.lean) to establish [divisibility for the list](Ternary/AsphodelWeftPages.lean).

[Appendix BLE](paper/asphodelloom.tex) uses [one representative per side](Ternary/AsphodelLoomLetter.lean) to establish [the full line count](Ternary/AsphodelLoomCollapse.lean).

[Appendix BLD](paper/asphodelsummed.tex) uses [a fourth-power saving](Ternary/AsphodelSummedGain.lean) to establish [the converse threshold and exact fifth powers](Ternary/AsphodelSummedNecessary.lean).

[Appendix BLC](paper/asphodelabsorb.tex) uses [a fifth-power comparison](Ternary/AsphodelAbsorbPower.lean) to establish [the integer saving criterion](Ternary/AsphodelAbsorbExact.lean).

[Appendix BLB](paper/asphodelcombine.tex) uses [removing the dimension cap](Ternary/AsphodelCombineLarge.lean) to establish [the fourth-power bound](Ternary/AsphodelCombineFourth.lean).

[Appendix BLA](paper/asphodelboundary.tex) uses [initializing the tail](Ternary/AsphodelBoundaryInitial.lean) to establish [the window bound](Ternary/AsphodelBoundaryWindows.lean).

[Appendix BKZ](paper/asphodelcollect.tex) uses [finite descending induction](Ternary/AsphodelCollectDescending.lean) to establish [all original tails](Ternary/AsphodelCollectAll.lean).

[Appendix BKY](paper/asphodelmoment.tex) uses [the numeric contraction](Ternary/AsphodelMomentContract.lean) to establish [one descending step](Ternary/AsphodelMomentStep.lean).

[Appendix BKX](paper/asphodelremainder.tex) uses [a local cubic charge](Ternary/AsphodelRemainderPoint.lean) to establish [comparison between two cutoffs](Ternary/AsphodelRemainderTails.lean).

[Appendix BKW](paper/asphodelmixed.tex) uses [a nonnegative cubic](Ternary/AsphodelMixedSquare.lean) to establish [payment at a threshold](Ternary/AsphodelMixedThreshold.lean).

[Appendix BKV](paper/asphodelsteady.tex) uses [the sum over source letters](Ternary/AsphodelSteadyAll.lean) to establish [linear growth of the third moment](Ternary/AsphodelSteadyThird.lean).

[Appendix BKU](paper/asphodelclean.tex) uses [the scalar inequality](Ternary/AsphodelCleanNumeric.lean) to establish [one source letter](Ternary/AsphodelCleanTrace.lean).

[Appendix BKT](paper/asphodelbill.tex) uses [the ordinary term](Ternary/AsphodelBillOrdinary.lean) to establish [the companion heavy estimate](Ternary/AsphodelBillHeavy.lean).

[Appendix BKS](paper/asphodelsweep.tex) uses [the scale conditions](Ternary/AsphodelSweepDimension.lean) to establish [the price of source pairs](Ternary/AsphodelSweepPairs.lean).

[Appendix BKR](paper/asphodelsource.tex) uses [the full account](Ternary/AsphodelSourceAccount.lean) to establish [the unscaled trace inequality](Ternary/AsphodelSourceTrace.lean).

[Appendix BKQ](paper/asphodeldemand.tex) uses [the two orders and path costs](Ternary/AsphodelDemandPaths.lean) to establish [exact splitting of the bill](Ternary/AsphodelDemandSplit.lean).

[Appendix BKP](paper/asphodelcash.tex) uses [one free column](Ternary/AsphodelCashColumn.lean) to establish [the defect budget](Ternary/AsphodelCashBoth.lean).

[Appendix BKO](paper/asphodeltrade.tex) uses [summation of pair costs](Ternary/AsphodelTradeSelect.lean) to establish [the split budget](Ternary/AsphodelTradeBudget.lean).

[Appendix BKN](paper/asphodelwindow.tex) uses [two degree cutoffs](Ternary/AsphodelWindowCeilings.lean) to establish [the pair term at one window](Ternary/AsphodelWindowPair.lean).

[Appendix BKM](paper/asphodelpull.tex) uses [a row-column exchange](Ternary/AsphodelPullExchange.lean) to establish [the reversed column order](Ternary/AsphodelPullReverse.lean).

[Appendix BKL](paper/asphodelpending.tex) uses [squared widths and marking mass](Ternary/AsphodelPendingMass.lean) to establish [Cauchy on the trace](Ternary/AsphodelPendingCauchy.lean).

[Appendix BKK](paper/asphodelterms.tex) uses [support of a nonzero width](Ternary/AsphodelTermsSupport.lean) to establish [the unrestricted square estimate](Ternary/AsphodelTermsWidth.lean).

[Appendix BKJ](paper/asphodelpoints.tex) uses [a single row assignment](Ternary/AsphodelPointsChoose.lean) to establish [the bill for occupied sites](Ternary/AsphodelPointsCharge.lean).

[Appendix BKI](paper/asphodelzones.tex) uses [a compatible orientation](Ternary/AsphodelZonesOrient.lean) to establish [existence of a label](Ternary/AsphodelZonesFour.lean).

[Appendix BKH](paper/asphodelerror.tex) uses [the same-label identity](Ternary/AsphodelErrorCoincidence.lean) to establish [the four-class estimate](Ternary/AsphodelErrorCauchy.lean).

[Appendix BKG](paper/asphodeldepth.tex) uses [four-term Cauchy](Ternary/AsphodelDepthFour.lean) to establish [label distribution](Ternary/AsphodelDepthMass.lean).

[Appendix BKF](paper/asphodelcount.tex) uses [a zero bill](Ternary/AsphodelCountQuiet.lean) to establish [a same-label collision](Ternary/AsphodelCountClass.lean).

[Appendix BKE](paper/asphodeldock.tex) uses [summing the pickups](Ternary/AsphodelDockSum.lean) to establish [the three-trace estimate](Ternary/AsphodelDockThird.lean).

[Appendix BKD](paper/asphodeltotal.tex) uses [the trace expansion](Ternary/AsphodelTotalExpand.lean) to establish [the fixed-index cost](Ternary/AsphodelTotalAxis.lean).

[Appendix BKC](paper/asphodelflow.tex) uses [the unused factor](Ternary/AsphodelFlowLost.lean) to establish [the cubic source bound](Ternary/AsphodelFlowCubic.lean).

[Appendix BKB](paper/asphodelouter.tex) uses [simultaneous pickup](Ternary/AsphodelOuterSource.lean) to establish [the three possible failures](Ternary/AsphodelOuterCharge.lean).

[Appendix BKA](paper/asphodelaxis.tex) uses [a common destination](Ternary/AsphodelAxisCommon.lean) to establish [the simultaneous entry](Ternary/AsphodelAxisLink.lean).

[Appendix BJZ](paper/asphodelpair.tex) uses [the majority count](Ternary/AsphodelPairMajority.lean) to establish [reconstruction at a gap](Ternary/AsphodelPairRays.lean).

[Appendix BJY](paper/asphodeltrace3.tex) uses [the two classes](Ternary/AsphodelTrace3Bins.lean) to establish [the paired count](Ternary/AsphodelTrace3Count.lean).

[Appendix BJX](paper/asphodelcover.tex) uses [the exact fourth-power endpoint](Ternary/AsphodelCoverSharpScale.lean) to establish [the necessary concentration](Ternary/AsphodelCoverForced.lean).

[Appendix BJW](paper/asphodelsample.tex) uses [the saving parameter](Ternary/AsphodelSampleSample.lean) to establish [the tradeoff for all dimensions](Ternary/AsphodelSampleTradeoff.lean).

[Appendix BJV](paper/asphodelradius.tex) uses [fourth powers](Ternary/AsphodelRadiusPower.lean) to establish [fifth powers](Ternary/AsphodelRadiusRare.lean).

[Appendix BJU](paper/asphodelindex.tex) uses [the full window mass](Ternary/AsphodelIndexGlobal.lean) to establish [the relative lower bound](Ternary/AsphodelIndexRelative.lean).

[Appendix BJT](paper/asphodelside.tex) uses [the initial scale eleven](Ternary/AsphodelSideEleven.lean) to establish [the case beyond the dimension](Ternary/AsphodelSideAbove.lean).

[Appendix BJS](paper/asphodelbudget.tex) uses [the low-degree sites](Ternary/AsphodelBudgetSmall.lean) to establish [all the requests](Ternary/AsphodelBudgetAll.lean).

[Appendix BJR](paper/asphodelprice.tex) uses [finite backward induction](Ternary/AsphodelPriceInduction.lean) to establish [the complete tail bound](Ternary/AsphodelPriceTail.lean).

[Appendix BJQ](paper/asphodellocal.tex) uses [the numerical contraction](Ternary/AsphodelLocalScalar.lean) to establish [the degree-tail descent](Ternary/AsphodelLocalDescent.lean).

[Appendix BJP](paper/asphodelline.tex) uses [the dimension cutoff](Ternary/AsphodelLineFar.lean) to establish [the terminal radius](Ternary/AsphodelLineStop.lean).

[Appendix BJO](paper/asphodelreach.tex) uses [the site inequality](Ternary/AsphodelReachSite.lean) to establish [the two-cutoff comparison](Ternary/AsphodelReachTails.lean).

[Appendix BJN](paper/asphodelvolume.tex) uses [the two-five square](Ternary/AsphodelVolumeSquare.lean) to establish [the threshold estimate](Ternary/AsphodelVolumeScalar.lean).

[Appendix BJM](paper/asphodellayer.tex) uses [coverage of the full degree](Ternary/AsphodelLayerPoint.lean) to establish [the total loss](Ternary/AsphodelLayerGlobal.lean).

[Appendix BJL](paper/asphodelbundle.tex) uses [pointwise coverage of the lost bit](Ternary/AsphodelBundleLost.lean) to establish [bounded reuse](Ternary/AsphodelBundleCharge.lean).

[Appendix BJK](paper/asphodelentry.tex) uses [a high child](Ternary/AsphodelEntryChild.lean) to establish [the rejected-line witness](Ternary/AsphodelEntryToken.lean).

[Appendix BJJ](paper/asphodelgrade.tex) uses [the degree tail](Ternary/AsphodelGradeTall.lean) to establish [the three siblings](Ternary/AsphodelGradeSiblings.lean).

[Appendix BJI](paper/asphodelorder.tex) uses [the numerical envelope](Ternary/AsphodelOrderRate.lean) to establish [the all-scales energy estimate](Ternary/AsphodelOrderEnergy.lean).

[Appendix BJH](paper/asphodelflag.tex) uses [the scaled row term](Ternary/AsphodelFlagRows.lean) to establish [the three-term sum](Ternary/AsphodelFlagSum.lean).

[Appendix BJG](paper/asphodeltickets.tex) uses [the positive radius](Ternary/AsphodelTicketsParent.lean) to establish [the exceptional cost in common units](Ternary/AsphodelTicketsReduce.lean).

[Appendix BJF](paper/asphodelchoose.tex) uses [the row bill](Ternary/AsphodelChooseRow.lean) to establish [the two-path bill](Ternary/AsphodelChoosePath.lean).

[Appendix BJE](paper/asphodelgate.tex) uses [the two base estimates](Ternary/AsphodelGateBase.lean) to establish [the unified ordinary cost](Ternary/AsphodelGatePayment.lean).

[Appendix BJD](paper/asphodelcap.tex) uses [the absorption condition](Ternary/AsphodelCapFit.lean) to establish [the tolerance cap](Ternary/AsphodelCapCap.lean).

[Appendix BJC](paper/asphodelreceipt.tex) uses [the integer scale choices](Ternary/AsphodelReceiptScale.lean) to establish [the two brackets](Ternary/AsphodelReceiptRanges.lean).

[Appendix BJB](paper/asphodellose.tex) uses [integer rounding](Ternary/AsphodelLoseInteger.lean) to establish [the two thresholds](Ternary/AsphodelLoseLevels.lean).

[Appendix BJA](paper/asphodellimit.tex) uses [the basic range](Ternary/AsphodelLimitRoom.lean) to establish [the auxiliary powers](Ternary/AsphodelLimitPowers.lean).

[Appendix BIZ](paper/asphodelshelf.tex) uses [the exceptional envelope](Ternary/AsphodelShelfFees.lean) to establish [the explicit second moment](Ternary/AsphodelShelfEnergy.lean).

[Appendix BIY](paper/asphodelserial.tex) uses [the scalar absorption](Ternary/AsphodelSerialAbsorb.lean) to establish [the selected moment bound](Ternary/AsphodelSerialSelected.lean).

[Appendix BIX](paper/asphodeltriangle.tex) uses [the source square](Ternary/AsphodelTriangleSquare.lean) to establish [the transfer inequality](Ternary/AsphodelTriangleDemand.lean).

[Appendix BIW](paper/asphodelcolors.tex) uses [transport of the pickups](Ternary/AsphodelColorsTransfer.lean) to establish [the ordered-pair charge](Ternary/AsphodelColorsPair.lean).

[Appendix BIV](paper/asphodelbridge.tex) uses [recovering the source](Ternary/AsphodelBridgeRead.lean) to establish [the pickup charge](Ternary/AsphodelBridgePay.lean).

[Appendix BIU](paper/asphodelpin.tex) uses [the letter sum](Ternary/AsphodelPinArrivals.lean) to establish [the common cost bound](Ternary/AsphodelPinExceptions.lean).

[Appendix BIT](paper/asphodelfans.tex) uses [exchanging the cost sums](Ternary/AsphodelFansMass.lean) to establish [one letter of arrivals](Ternary/AsphodelFansLetter.lean).

[Appendix BIS](paper/asphodelshade.tex) uses [support-weighted payment](Ternary/AsphodelShadePoint.lean) to establish [one use of the ceiling](Ternary/AsphodelShadeLower.lean).

[Appendix BIR](paper/asphodelfork.tex) uses [the uncoloured sum](Ternary/AsphodelForkSum.lean) to establish [its support](Ternary/AsphodelForkOnly.lean).

[Appendix BIQ](paper/asphodelreverse.tex) uses [a bridge for each ray](Ternary/AsphodelReverseBridge.lean) to establish [the two-colour domination](Ternary/AsphodelReverseSplit.lean).

[Appendix BIP](paper/asphodelcouple.tex) uses [one colour total](Ternary/AsphodelCoupleSingle.lean) to establish [the two-colour bound](Ternary/AsphodelCoupleDouble.lean).

[Appendix BIO](paper/asphodelcost.tex) uses [the cubic count](Ternary/AsphodelCostBound.lean) to establish [the scalar conversion](Ternary/AsphodelCostTangent.lean).

[Appendix BIN](paper/asphodelhome.tex) uses [coloured entry indicators](Ternary/AsphodelHomeIndicator.lean) to establish [the failed-pair charge](Ternary/AsphodelHomeCube.lean).

[Appendix BIM](paper/asphodelpaths.tex) uses [the exact support product](Ternary/AsphodelPathsValue.lean) to establish [the common triple count](Ternary/AsphodelPathsCount.lean).

[Appendix BIL](paper/asphodelmarks.tex) uses [anchoring one common column](Ternary/AsphodelMarksAnchor.lean) to establish [the width estimate](Ternary/AsphodelMarksWidth.lean).

[Appendix BIK](paper/asphodelopen.tex) uses [the common-owner class](Ternary/AsphodelOpenColor.lean) to establish [the comparison of two common columns](Ternary/AsphodelOpenTest.lean).

[Appendix BIJ](paper/asphodeltrigger.tex) uses [the zero-cost test](Ternary/AsphodelTriggerSafe.lean) to establish [selected support of an entry](Ternary/AsphodelTriggerChosen.lean).

[Appendix BII](paper/asphodelspill.tex) uses [the cost decomposition](Ternary/AsphodelSpillBreak.lean) to establish [the integrated exception estimate](Ternary/AsphodelSpillGlobal.lean).

[Appendix BIH](paper/asphodelorigin.tex) uses [repetition of a pair test](Ternary/AsphodelOriginRepeat.lean) to establish [the ordinary costs](Ternary/AsphodelOriginOrdinary.lean).

[Appendix BIG](paper/asphodellock.tex) uses [the scalar threshold](Ternary/AsphodelLockThreshold.lean) to establish [the aggregate exception count](Ternary/AsphodelLockLarge.lean).

[Appendix BIF](paper/asphodelalignment.tex) uses [the column charge](Ternary/AsphodelAlignmentColumn.lean) to establish [its total](Ternary/AsphodelAlignmentSum.lean).

[Appendix BIE](paper/asphodelbalance.tex) uses [one order](Ternary/AsphodelBalanceSingle.lean) to establish [both paths together](Ternary/AsphodelBalanceDouble.lean).

[Appendix BID](paper/asphodeltransport.tex) uses [the two passes](Ternary/AsphodelTransportTwice.lean) to establish [reordering the free axes](Ternary/AsphodelTransportRotate.lean).

[Appendix BIC](paper/asphodelread.tex) uses [the path to a source](Ternary/AsphodelReadPath.lean) to establish [domination of the localized cost](Ternary/AsphodelReadStrike.lean).

[Appendix BIB](paper/asphodelfixed.tex) uses [a single priced panel](Ternary/AsphodelFixedSingle.lean) to establish [domination at a fixed letter](Ternary/AsphodelFixedLift.lean).

[Appendix BIA](paper/asphodelprofile.tex) uses [commuting replacements](Ternary/AsphodelProfileSwap.lean) to establish [the outer column](Ternary/AsphodelProfileOutside.lean).

[Appendix BHZ](paper/asphodelsameatom.tex) uses [moving the line indicator](Ternary/AsphodelSameAtomShift.lean) to establish [the resampling bound](Ternary/AsphodelSameAtomBudget.lean).

[Appendix BHY](paper/asphodelsignal.tex) uses [a selected receipt](Ternary/AsphodelSignalSource.lean) to establish [the three child identities](Ternary/AsphodelSignalChildren.lean).

[Appendix BHX](paper/asphodeltap.tex) uses [a constant line indicator](Ternary/AsphodelTapExtend.lean) to establish [the parent allowance](Ternary/AsphodelTapTotal.lean).

[Appendix BHW](paper/asphodellow.tex) uses [whole-line selection](Ternary/AsphodelLowSelect.lean) to establish [the pointwise ceiling](Ternary/AsphodelLowCeiling.lean).

[Appendix BHV](paper/asphodelcolumn.tex) uses [the three owner lists](Ternary/AsphodelColumnCentre.lean) to establish [the six pair planes](Ternary/AsphodelColumnSource.lean).

[Appendix BHU](paper/asphodeloffset.tex) uses [the first grid](Ternary/AsphodelOffsetFirst.lean) to establish [the opposite grid](Ternary/AsphodelOffsetSecond.lean).

[Appendix BHT](paper/asphodelclash.tex) uses [the orientation pigeonhole](Ternary/AsphodelClashThree.lean) to establish [the localized inequality](Ternary/AsphodelClashLocalized.lean).

[Appendix BHS](paper/asphodellift.tex) uses [the common-order charge](Ternary/AsphodelLiftBound.lean) to establish [invariance under reversal](Ternary/AsphodelLiftSwap.lean).

[Appendix BHR](paper/asphodelmove.tex) uses [source-preserving orientation](Ternary/AsphodelMoveRetain.lean) to establish [the two-slice cost](Ternary/AsphodelMoveCharge.lean).

[Appendix BHQ](paper/asphodelneighbors.tex) uses [unused letters](Ternary/AsphodelNeighborsAperture.lean) to establish [the conflict between clear slices](Ternary/AsphodelNeighborsConflict.lean).

[Appendix BHP](paper/asphodelstep.tex) uses [the off-diagonal witness](Ternary/AsphodelStepPosition.lean) to establish [containment in a source slice](Ternary/AsphodelStepContainment.lean).

[Appendix BHO](paper/asphodelswing.tex) uses [the outer tests](Ternary/AsphodelSwingExterior.lean) to establish [the even threshold](Ternary/AsphodelSwingChart.lean).

[Appendix BHN](paper/asphodelangle.tex) uses [the four alternatives](Ternary/AsphodelAngleChoice.lean) to establish [the rectangle exclusion](Ternary/AsphodelAngleExclusion.lean).

[Appendix BHM](paper/asphodelreveal.tex) uses [the three-owner contradiction](Ternary/AsphodelRevealClash.lean) to establish [the two diagonal witnesses](Ternary/AsphodelRevealDiagonals.lean).

[Appendix BHL](paper/asphodelmiddle.tex) uses [the retained corner](Ternary/AsphodelMiddleCentre.lean) to establish [partner transport](Ternary/AsphodelMiddleSide.lean).

[Appendix BHK](paper/asphodelthird.tex) uses [interchange of row roles](Ternary/AsphodelThirdReverse.lean) to establish [the exclusion at a shallow corner](Ternary/AsphodelThirdConflict.lean).

[Appendix BHJ](paper/asphodeldonor.tex) uses [the third-letter obstruction](Ternary/AsphodelDonorContradiction.lean) to establish [the paired positions](Ternary/AsphodelDonorTwins.lean).

[Appendix BHI](paper/asphodeltrace.tex) uses [the four supplies](Ternary/AsphodelTraceSupply.lean) to establish [return on the line](Ternary/AsphodelTraceReturn.lean).

[Appendix BHH](paper/asphodelcircuit.tex) uses [paired transfer](Ternary/AsphodelCircuitMove.lean) to establish [the two alternatives](Ternary/AsphodelCircuitEither.lean).

[Appendix BHG](paper/asphodelpassage.tex) uses [row directions](Ternary/AsphodelPassageRow.lean) to establish [disjoint supplies](Ternary/AsphodelPassageDistinct.lean).

[Appendix BHF](paper/asphodelowners.tex) uses [disjoint transfer](Ternary/AsphodelOwnersPour.lean) to establish [a required pair side](Ternary/AsphodelOwnersSplit.lean).

[Appendix BHE](paper/asphodelsquare.tex) uses [the two orders of the changes](Ternary/AsphodelSquareDefinitions.lean) to establish [reading from a fixed source](Ternary/AsphodelSquareMoves.lean).

[Appendix BHD](paper/asphodelsplit.tex) uses [the separate gap tests](Ternary/AsphodelSplitGaps.lean) to establish [the two transverse sites](Ternary/AsphodelSplitRows.lean).

[Appendix BHC](paper/asphodelother.tex) uses [the ray endpoints](Ternary/AsphodelOtherEnds.lean) to establish [the second source owner](Ternary/AsphodelOtherResidual.lean).

[Appendix BHB](paper/asphodelboth.tex) uses [the unused letter](Ternary/AsphodelBothLetters.lean) to establish [the exchange rule](Ternary/AsphodelBothExchange.lean).

[Appendix BHA](paper/asphodelfuse.tex) uses [unordered membership](Ternary/AsphodelFuseOrder.lean) to establish [the third-box exclusion](Ternary/AsphodelFuseThird.lean).

[Appendix BGZ](paper/asphodelwitness.tex) uses [two slots](Ternary/AsphodelWitnessSlots.lean) to establish [distinct omissions](Ternary/AsphodelWitnessTags.lean).

[Appendix BGY](paper/sorrelhashless.tex) uses [selection under a joint budget](Ternary/SorrelHashlessSelect.lean) to establish [the symmetric two-owner theorem](Ternary/SorrelHashlessSymmetric.lean).

[Appendix BGX](paper/sorrelslicebook.tex) uses [smallness at every survivor](Ternary/SorrelSliceBookClear.lean) to establish [separation in every orientation](Ternary/SorrelSliceBookAll.lean).

[Appendix BGW](paper/sorrelwitnesses.tex) uses [the meaning of passing](Ternary/SorrelWitnessesEscape.lean) to establish [exclusion of duplicates](Ternary/SorrelWitnessesDistinct.lean).

[Appendix BGV](paper/sorrelhamming.tex) uses [the narrow history](Ternary/SorrelHammingSmall.lean) to establish [the conditional half-budget](Ternary/SorrelHammingBudget.lean).

[Appendix BGU](paper/sorrelcodebook.tex) uses [duplicating the tests](Ternary/SorrelCodebookPrice.lean) to establish [the common half-budget](Ternary/SorrelCodebookMean.lean).

[Appendix BGT](paper/sorrelcluster.tex) uses [the scaled integer estimate](Ternary/SorrelClusterScale.lean) to establish [a quarter for the heavy tail](Ternary/SorrelClusterQuarter.lean).

[Appendix BGS](paper/sorrelchoose.tex) uses [an odd sample](Ternary/SorrelChooseSample.lean) to establish [a strict majority of survivors](Ternary/SorrelChooseRetention.lean).

[Appendix BGR](paper/sorrelspecimen.tex) uses [the prefix invariant](Ternary/SorrelSpecimenWitness.lean) to establish [a witness containing all other survivors](Ternary/SorrelSpecimenOthers.lean).

[Appendix BGQ](paper/sorrelprescribe.tex) uses [the one-pass filter](Ternary/SorrelPrescribeKeep.lean) to establish [loss and distinctness](Ternary/SorrelPrescribeDelete.lean).

[Appendix BGP](paper/sorrelfacehit.tex) uses [the first conditional bill](Ternary/SorrelFaceHitBill.lean) to establish [the total bill](Ternary/SorrelFaceHitTotal.lean).

[Appendix BGO](paper/sorreltwin.tex) uses [interchange of the two averages](Ternary/SorrelTwinFubini.lean) to establish [a witness of the correct length](Ternary/SorrelTwinChoice.lean).

[Appendix BGN](paper/sorrelseed.tex) uses [the fixed-length average](Ternary/SorrelSeedDraw.lean) to establish [its linearity](Ternary/SorrelSeedLinear.lean).

[Appendix BGM](paper/sorrelcutoff.tex) uses [the profile census bound](Ternary/SorrelCutoffMany.lean) to establish [the additional dark tests](Ternary/SorrelCutoffAvoid.lean).

[Appendix BGL](paper/sorrelmeasure.tex) uses [the positive-profile scan](Ternary/SorrelMeasureCollect.lean) to establish [the resulting shielding list](Ternary/SorrelMeasureCompress.lean).

[Appendix BGK](paper/sorrelhidden.tex) uses [the diagonal test](Ternary/SorrelHiddenBlocks.lean) to establish [the explicit radius bound](Ternary/SorrelHiddenRadius.lean).

[Appendix BGJ](paper/sorreltwinblock.tex) uses [the sentinel and the low bit](Ternary/SorrelTwinBlockZero.lean) to establish [the diagonal identities](Ternary/SorrelTwinBlockMatch.lean).

[Appendix BGI](paper/sorrelbridgeset.tex) uses [the rounded parameters](Ternary/SorrelBridgeSetNumbers.lean) to establish [the two-owner family](Ternary/SorrelBridgeSetEscape.lean).

[Appendix BGH](paper/sorrellargehit.tex) uses [one extension](Ternary/SorrelLargeHitStep.lean) to establish [the entire sequence](Ternary/SorrelLargeHitMany.lean).

[Appendix BGG](paper/sorreltotals.tex) uses [the chronological predicate](Ternary/SorrelTotalsTrail.lean) to establish [distinctness of the points](Ternary/SorrelTotalsSimple.lean).

[Appendix BGF](paper/sorrelpatchword.tex) uses [the concatenation](Ternary/SorrelPatchWordPast.lean) to establish [its multiplicity and support](Ternary/SorrelPatchWordLabels.lean).

[Appendix BGE](paper/sorrelsmallbody.tex) uses [the membership filter](Ternary/SorrelSmallBodyOwn.lean) to establish [the exact multiplicity](Ternary/SorrelSmallBodyTwo.lean).

[Appendix BGD](paper/sorrelallface.tex) uses [the ordered square test](Ternary/SorrelAllFaceAvoid.lean) to establish [exclusion of every old occurrence](Ternary/SorrelAllFaceFresh.lean).

[Appendix BGC](paper/sorrelshiftloss.tex) uses [all ordered pairs](Ternary/SorrelShiftLossPairs.lean) to establish [their budget](Ternary/SorrelShiftLossCapacity.lean).

[Appendix BGB](paper/sorreldemandset.tex) uses [the joint mask](Ternary/SorrelDemandSetMask.lean) to establish [its minimum size](Ternary/SorrelDemandSetWide.lean).

[Appendix BGA](paper/sorrelpacked.tex) uses [a power comparison](Ternary/SorrelPackedGeneral.lean) to establish [two explicit specializations](Ternary/SorrelPackedFractions.lean).

[Appendix BFZ](paper/sorrelmix.tex) uses [the dyadic price](Ternary/SorrelMixThreshold.lean) to establish [the resulting joint choice](Ternary/SorrelMixJoint.lean).

[Appendix BFY](paper/sorrelsafe.tex) uses [the common budget](Ternary/SorrelSafeMidpoint.lean) to establish [the simultaneous point](Ternary/SorrelSafeOwners.lean).

[Appendix BFX](paper/sorrelbroad.tex) uses [the weighted test](Ternary/SorrelBroadUpper.lean) to establish [the direction test](Ternary/SorrelBroadLower.lean).

[Appendix BFW](paper/sorrelrare.tex) uses [the moment estimate](Ternary/SorrelRareUpper.lean) to establish [an initial cutoff](Ternary/SorrelRareCutoff.lean).

[Appendix BFV](paper/sorrelmany.tex) uses [the low-count mean](Ternary/SorrelManyPaid.lean) to establish [the opposite moment](Ternary/SorrelManyEnergy.lean).

[Appendix BFU](paper/sorrelcounted.tex) uses [the physical hit test](Ternary/SorrelCountedBad.lean) to establish [its face representation](Ternary/SorrelCountedLift.lean).

[Appendix BFT](paper/sorrelscreen.tex) uses [relabeling](Ternary/SorrelScreenRelabel.lean) to establish [the two-word average](Ternary/SorrelScreenFubini.lean).

[Appendix BFS](paper/sorreljoint.tex) uses [the cost of one entire section](Ternary/SorrelJointCharge.lean) to establish [a common word protecting all selected sections](Ternary/SorrelJointMany.lean).

[Appendix BFR](paper/sorrelfamily.tex) uses [the full-section estimate](Ternary/SorrelFamilySection.lean) to establish [a bound on just the fixed directions](Ternary/SorrelFamilyInside.lean).

[Appendix BFQ](paper/sorrelpowers.tex) uses [power comparison at exponent forty-one](Ternary/SorrelPowersRatio.lean) to establish [an integer feasibility test](Ternary/SorrelPowersPay.lean).

[Appendix BFP](paper/sorrelrangeend.tex) uses [the cost of a single offending occurrence](Ternary/SorrelRangeEndForce.lean) to establish [a simultaneous conclusion on the entire section](Ternary/SorrelRangeEndCube.lean).

[Appendix BFO](paper/sorrellower.tex) uses [normalization by sampled size](Ternary/SorrelLowerCancel.lean) to establish [a projected exponential moment](Ternary/SorrelLowerProject.lean).

[Appendix BFN](paper/sorrelmajority.tex) uses [the two local weights](Ternary/SorrelMajorityLocal.lean) to establish [a projected occurrence sum](Ternary/SorrelMajorityMean.lean).

[Appendix BFM](paper/sorrelbranch.tex) uses [the mixed plan](Ternary/SorrelBranchDesign.lean) to establish [its product of local costs](Ternary/SorrelBranchRate.lean).

[Appendix BFL](paper/sorrelforce.tex) uses [the projected size](Ternary/SorrelForceExtent.lean) to establish [the exact passing probability](Ternary/SorrelForceAveraging.lean).

[Appendix BFK](paper/sorrelrank.tex) uses [the two complementary sets of coordinates](Ternary/SorrelRankDirections.lean) to establish [the necessary membership tests](Ternary/SorrelRankHit.lean).

[Appendix BFJ](paper/sorrelextend.tex) uses [the individual budget](Ternary/SorrelExtendCheap.lean) to establish [the exponential family size](Ternary/SorrelExtendFamily.lean).

[Appendix BFI](paper/sorrelsparse.tex) uses [the price of one face](Ternary/SorrelSparseToll.lean) to establish [joint avoidance with a common underlying word](Ternary/SorrelSparseSimultaneous.lean).

[Appendix BFH](paper/sorrelcore.tex) uses [a point below threshold](Ternary/SorrelCorePick.lean) to establish [exclusion of every low occurrence](Ternary/SorrelCoreSafe.lean).

[Appendix BFG](paper/sorrelextreme.tex) uses [the sparse owner observable](Ternary/SorrelExtremeLow.lean) to establish [its expectation](Ternary/SorrelExtremeAverage.lean).

[Appendix BFF](paper/sorrelvisual.tex) uses [the common filling map](Ternary/SorrelVisualPatch.lean) to establish [the exact face average](Ternary/SorrelVisualMeasure.lean).

[Appendix BFE](paper/sorrelprofile.tex) uses [positive normalized averaging](Ternary/SorrelProfilePositive.lean) to establish [interchange with a finite list](Ternary/SorrelProfileLinear.lean).

[Appendix BFD](paper/sorrelslice.tex) uses [the denominator-free inequality](Ternary/SorrelSliceIntegral.lean) to establish [strictly fewer low incidences than points](Ternary/SorrelSliceLight.lean).

[Appendix BFC](paper/sorrelvolume.tex) uses [the truncated volume sum](Ternary/SorrelVolumeCount.lean) to establish [an incidence tail estimate](Ternary/SorrelVolumePrice.lean).

[Appendix BFB](paper/sorrelfloor.tex) uses [normalization at one half](Ternary/SorrelFloorMoment.lean) to establish [the low-count indicator](Ternary/SorrelFloorTruncate.lean).

[Appendix BFA](paper/sorrelopener.tex) uses [a halving block](Ternary/SorrelOpenerHalving.lean) to establish [the full integer discount](Ternary/SorrelOpenerPower.lean).

[Appendix BEZ](paper/sorreldimension.tex) uses [the explicit one-axis coefficient](Ternary/SorrelDimensionExactly.lean) to establish [the corrected face moment](Ternary/SorrelDimensionCorrection.lean).

[Appendix BEY](paper/sorreluniversal.tex) uses [the first two recursion equations](Ternary/SorrelUniversalRecurrence.lean) to establish [the closed contribution](Ternary/SorrelUniversalConstant.lean).

[Appendix BEX](paper/sorrelgeneral.tex) uses [identification of the face moment](Ternary/SorrelGeneralIdentify.lean) to establish [the tilted incidence inequality](Ternary/SorrelGeneralMoment.lean).

[Appendix BEW](paper/sorrelunion.tex) uses [face volume and singleton count](Ternary/SorrelUnionVolume.lean) to establish [the monomial of each occurrence](Ternary/SorrelUnionEvaluate.lean).

[Appendix BEV](paper/sorrelaccumulate.tex) uses [the tilted four-symbol weights](Ternary/SorrelAccumulatePlan.lean) to establish [the common product scale](Ternary/SorrelAccumulatePrice.lean).

[Appendix BEU](paper/sorrelcontrol.tex) uses [the exceptional coefficient](Ternary/SorrelControlException.lean) to establish [a second bound without a global loss](Ternary/SorrelControlExact.lean).

[Appendix BET](paper/sorrelconstant.tex) uses [the aggregate across actual boxes](Ternary/SorrelConstantSum.lean) to establish [a single product bound for heterogeneous fees](Ternary/SorrelConstantTensor.lean).

[Appendix BES](paper/sorreltotal.tex) uses [the two side prices](Ternary/SorrelTotalWeights.lean) to establish [the actual box contribution](Ternary/SorrelTotalLoad.lean).

[Appendix BER](paper/sorrelscale.tex) uses [the local factor](Ternary/SorrelScaleRate.lean) to establish [the full weighted generating function](Ternary/SorrelScaleExpand.lean).

[Appendix BEQ](paper/sorrelgate.tex) uses [linearity of the iterated functional](Ternary/SorrelGateLinear.lean) to establish [exchange with an occurrence sum](Ternary/SorrelGateExchange.lean).

[Appendix BEP](paper/sorrelband.tex) uses [a four-term positive functional](Ternary/SorrelBandLocal.lean) to establish [iteration over the axes](Ternary/SorrelBandIntegrate.lean).

[Appendix BEO](paper/sorrelupper.tex) uses [two finite estimates for each face](Ternary/SorrelUpperFace.lean) to establish [the indicator formulation on the original list](Ternary/SorrelUpperSum.lean).

[Appendix BEN](paper/sorrelcount.tex) uses [the indexed selection](Ternary/SorrelCountLabels.lean) to establish [separation on the selected positions](Ternary/SorrelCountSeparation.lean).

[Appendix BEM](paper/sorrelerror.tex) uses [the face predicate](Ternary/SorrelErrorFaces.lean) to establish [an explicit map on missing-letter words](Ternary/SorrelErrorTest.lean).

[Appendix BEL](paper/sorreltail.tex) uses [the exponential bound beyond one axis](Ternary/SorrelTailExponential.lean) to establish [an exception only at one axis](Ternary/SorrelTailPrice.lean).

[Appendix BEK](paper/sorrelbalance.tex) uses [the comparison at eight blocks](Ternary/SorrelBalanceFirst.lean) to establish [a bound through the last partial block](Ternary/SorrelBalanceRemainder.lean).

[Appendix BEJ](paper/sorrelstep.tex) uses [a one-sided power estimate](Ternary/SorrelStepLeak.lean) to establish [the range through eight blocks](Ternary/SorrelStepBudget.lean).

[Appendix BEI](paper/sorrelradius.tex) uses [the restriction induction](Ternary/SorrelRadiusInduction.lean) to establish [a uniform fractional gap](Ternary/SorrelRadiusRatio.lean).

[Appendix BEH](paper/sorrelsharp.tex) uses [the three deletions](Ternary/SorrelSharpRestriction.lean) to establish [integer rounding at length two](Ternary/SorrelSharpRounding.lean).

[Appendix BEG](paper/sorrelenvelope.tex) uses [the common-map formulation](Ternary/SorrelEnvelopePhysical.lean) to establish [the thin-family specialization](Ternary/SorrelEnvelopeThin.lean).

[Appendix BEF](paper/sorrelsignals.tex) uses [the short-length comparison](Ternary/SorrelSignalsShort.lean) to establish [the all-length estimate](Ternary/SorrelSignalsExponential.lean).

[Appendix BEE](paper/sorrelproductsum.tex) uses [the cubic comparison on the actual list](Ternary/SorrelProductSumMass.lean) to establish [strict exclusion throughout the block interval](Ternary/SorrelProductSumStrict.lean).

[Appendix BED](paper/sorrelrangesum.tex) uses [strictness of the cubic comparison](Ternary/SorrelRangeSumCubic.lean) to establish [exclusion at the proposed threshold](Ternary/SorrelRangeSumImpossible.lean).

[Appendix BEC](paper/sorrelinsert.tex) uses [a cubic lower term](Ternary/SorrelInsertSubtract.lean) to establish [elimination of the common positive scale](Ternary/SorrelInsertIsolate.lean).

[Appendix BEB](paper/sorrelwindow.tex) uses [a positive margin after tilting](Ternary/SorrelWindowReserve.lean) to establish [the diagonal subtraction threshold](Ternary/SorrelWindowStart.lean).

[Appendix BEA](paper/sorrelblock.tex) uses [the tilted row mean](Ternary/SorrelBlockRate.lean) to establish [the squared scale estimate](Ternary/SorrelBlockMean.lean).

[Appendix BDZ](paper/sorrellayout.tex) uses [the ordinary box count](Ternary/SorrelLayoutCrude.lean) to establish [a uniform bound for the constant coefficient](Ternary/SorrelLayoutCeiling.lean).

[Appendix BDY](paper/sorrelroot.tex) uses [the two diagonal payments](Ternary/SorrelRootDiagonal.lean) to establish [the joint estimate retaining the list size](Ternary/SorrelRootTogether.lean).

[Appendix BDX](paper/sorrelclip.tex) uses [exact cancellation against the denominator](Ternary/SorrelClipCancel.lean) to establish [the signed band bill](Ternary/SorrelClipCharge.lean).

[Appendix BDW](paper/sorrelshifted.tex) uses [the reserve from the rational tilt](Ternary/SorrelShiftedReserve.lean) to establish [coverage of the amplification](Ternary/SorrelShiftedPascal.lean).

[Appendix BDV](paper/sorrelgap.tex) uses [the paid inverse term](Ternary/SorrelGapFirst.lean) to establish [the paid forward term](Ternary/SorrelGapSecond.lean).

[Appendix BDU](paper/sorrelleverage.tex) uses [an inverse distance sum](Ternary/SorrelLeverageInverse.lean) to establish [the corresponding forward sum](Ternary/SorrelLeverageForward.lean).

[Appendix BDT](paper/sorrelstone.tex) uses [the slow growth of the inverse term](Ternary/SorrelStoneSmall.lean) to establish [absorption of the forward term](Ternary/SorrelStoneLarge.lean).

[Appendix BDS](paper/sorrelsmooth.tex) uses [the inverse-radius estimate](Ternary/SorrelSmoothLeft.lean) to establish [the forward-radius estimate](Ternary/SorrelSmoothRight.lean).

[Appendix BDR](paper/sorrelpolynomial.tex) uses [two square identities](Ternary/SorrelPolynomialIdentity.lean) to establish [eligibility for the upper distance estimate](Ternary/SorrelPolynomialRegime.lean).

[Appendix BDQ](paper/sorrelshift.tex) uses [admissibility on the interval](Ternary/SorrelShiftAdmissible.lean) to establish [simultaneous control for every required index](Ternary/SorrelShiftInterval.lean).

[Appendix BDP](paper/sorrelfilter.tex) uses [the endpoint secants](Ternary/SorrelFilterSlopes.lean) to establish [payment of the cubic factor](Ternary/SorrelFilterPrice.lean).

[Appendix BDO](paper/sorrelflat.tex) uses [the amplified base](Ternary/SorrelFlatStep.lean) to establish [both band endpoints](Ternary/SorrelFlatInterval.lean).

[Appendix BDN](paper/sorrelcost.tex) uses [one full-length power](Ternary/SorrelCostRoot.lean) to establish [a bound for shorter powers](Ternary/SorrelCostShort.lean).

[Appendix BDM](paper/sorrelbounds.tex) uses [two Bernoulli estimates](Ternary/SorrelBoundsBernoulli.lean) to establish [the block power bound](Ternary/SorrelBoundsBlock.lean).

[Appendix BDL](paper/sorreldecay.tex) uses [the filter on the actual arrays](Ternary/SorrelDecayTrap.lean) to establish [a necessary pair-mass inequality](Ternary/SorrelDecayBudget.lean).

[Appendix BDK](paper/sorrelmetrics.tex) uses [one admissible evaluation](Ternary/SorrelMetricsEvaluation.lean) to establish [the uniform band for a separated family](Ternary/SorrelMetricsInterval.lean).

[Appendix BDJ](paper/sorrelsupply.tex) uses [the scalar comparison](Ternary/SorrelSupplyAbsorb.lean) to establish [a uniform error after rescaling](Ternary/SorrelSupplyPrice.lean).

[Appendix BDI](paper/sorrelcombined.tex) uses [a difference of filtered arrays](Ternary/SorrelCombinedDifference.lean) to establish [an empty-coefficient bound](Ternary/SorrelCombinedTrap.lean).

[Appendix BDH](paper/sorrelreduction.tex) uses [summed moment costs](Ternary/SorrelReductionMoments.lean) to establish [a two-evaluation bill](Ternary/SorrelReductionBill.lean).

[Appendix BDG](paper/sorrelvalue.tex) uses [the two separate tails](Ternary/SorrelValueTails.lean) to establish [the sum majorant](Ternary/SorrelValueBoth.lean).

[Appendix BDF](paper/sorreldemand.tex) uses [power and inverse identities](Ternary/SorrelDemandPowers.lean) to establish [two evaluations of the generating polynomial](Ternary/SorrelDemandEvaluation.lean).

[Appendix BDE](paper/sorrelorigin.tex) uses [the geometric evaluation points](Ternary/SorrelOriginWeight.lean) to establish [retention of the constant coefficient](Ternary/SorrelOriginRetain.lean).

[Appendix BDD](paper/sorreltransfer.tex) uses [the invariant triangular region](Ternary/SorrelTransferBand.lean) to establish [a signed filter bound](Ternary/SorrelTransferLift.lean).

[Appendix BDC](paper/sorrelprice.tex) uses [the boundary moments](Ternary/SorrelPriceRejected.lean) to establish [the signed three-term recurrence](Ternary/SorrelPriceStep.lean).

[Appendix BDB](paper/sorrelseparate.tex) uses [the outer polynomial inequality](Ternary/SorrelSeparatePeak.lean) to establish [the extended tail estimate](Ternary/SorrelSeparateRight.lean).

[Appendix BDA](paper/sorrelsigned.tex) uses [the binary parabola](Ternary/SorrelSignedPeak.lean) to establish [the inner tail estimate](Ternary/SorrelSignedLeft.lean).

[Appendix BCZ](paper/sorrelsample.tex) uses [retention near zero](Ternary/SorrelSampleOrigin.lean) to establish [a majorant from the midpoint onward](Ternary/SorrelSampleEnvelope.lean).

[Appendix BCY](paper/sorrelrestriction.tex) uses [a pointwise ceiling](Ternary/SorrelRestrictionCeiling.lean) to establish [a geometric estimate of the rejected part](Ternary/SorrelRestrictionRemainder.lean).

[Appendix BCX](paper/sorrelrange.tex) uses [the two recurrences](Ternary/SorrelRangePascal.lean) to establish [positivity on the extended domain](Ternary/SorrelRangePositive.lean).

[Appendix BCW](paper/sorrelcolumn.tex) uses [monotonicity and even powers](Ternary/SorrelColumnMonotone.lean) to establish [inverse estimates](Ternary/SorrelColumnInverse.lean).

[Appendix BCV](paper/sorrelidentity.tex) uses [the signed product bound](Ternary/SorrelIdentityControl.lean) to establish [the resulting polynomial comparison](Ternary/SorrelIdentityTransfer.lean).

[Appendix BCU](paper/sorrelfactor.tex) uses [a separating-axis zero](Ternary/SorrelFactorZero.lean) to establish [equality of the two total masses](Ternary/SorrelFactorMass.lean).

[Appendix BCT](paper/sorrelsquare.tex) uses [transport through the triple sum](Ternary/SorrelSquareTransport.lean) to establish [a polynomial identity at every parameter](Ternary/SorrelSquareGap.lean).

[Appendix BCS](paper/sorrelgram.tex) uses [the removed row diagonal](Ternary/SorrelGramMain.lean) to establish [the coefficient-level triple identity](Ternary/SorrelGramOff.lean).

[Appendix BCR](paper/sorreldiagonal.tex) uses [the kernel for equal endpoints](Ternary/SorrelDiagonalKernel.lean) to establish [the diagonal estimate](Ternary/SorrelDiagonalEstimate.lean).

[Appendix BCQ](paper/sorreloutput.tex) uses [two nonnegative coefficient arrays](Ternary/SorrelOutputPolynomials.lean) to establish [a lower bound at zero](Ternary/SorrelOutputFloor.lean).

[Appendix BCP](paper/sorrelgenerator.tex) uses [local marked rows](Ternary/SorrelGeneratorScores.lean) to establish [the triple product generating function](Ternary/SorrelGeneratorExpansion.lean).

[Appendix BCO](paper/sorrelcorner.tex) uses [Boolean subset enumeration](Ternary/SorrelCornerMasks.lean) to establish [linear polynomial evaluation](Ternary/SorrelCornerLinear.lean).

[Appendix BCN](paper/sorrelframe.tex) uses [the empty initial block](Ternary/SorrelFrameTransfer.lean) to establish [a uniform signed transfer estimate](Ternary/SorrelFrameTests.lean).

[Appendix BCM](paper/sorrelthin.tex) uses [the exact scalar recurrence](Ternary/SorrelThinCombination.lean) to establish [the bound on every intermediate state](Ternary/SorrelThinInduction.lean).

[Appendix BCL](paper/sorrelrim.tex) uses [the two endpoint products](Ternary/SorrelRimHybrid.lean) to establish [the mixed-product recurrences](Ternary/SorrelRimRecurrences.lean).

[Appendix BCK](paper/sorrelanchor.tex) uses [the exact four-channel decomposition](Ternary/SorrelAnchorDecompose.lean) to establish [a one-step bound](Ternary/SorrelAnchorPrice.lean).

[Appendix BCJ](paper/sorrelcube.tex) uses [the restricted price](Ternary/SorrelCubeRestricted.lean) to establish [a full-list estimate](Ternary/SorrelCubeActive.lean).

[Appendix BCI](paper/sorrelfiber.tex) uses [the coefficient sum](Ternary/SorrelFiberFees.lean) to establish [separability of all three terms](Ternary/SorrelFiberTests.lean).

[Appendix BCH](paper/sorrelcontrast.tex) uses [opposite signs on the surviving letters](Ternary/SorrelContrastBinary.lean) to establish [a three-term expansion](Ternary/SorrelContrastFlat.lean).

[Appendix BCG](paper/sorrellift.tex) uses [the local cyclic sign](Ternary/SorrelLiftLocal.lean) to establish [the exact residual price](Ternary/SorrelLiftSplit.lean).

[Appendix BCF](paper/sorrelwitness.tex) uses [the free-coordinate product](Ternary/SorrelWitnessFree.lean) to establish [its signed cost](Ternary/SorrelWitnessGrowth.lean).

[Appendix BCE](paper/sorreltests.tex) uses [arbitrary separated tests](Ternary/SorrelTestsLinear.lean) to establish [absorption of bounded factors](Ternary/SorrelTestsFilter.lean).

[Appendix BCD](paper/sorreltruncate.tex) uses [one filter on all three variables](Ternary/SorrelTruncateRestrict.lean) to establish [survivor separation](Ternary/SorrelTruncateSeparate.lean).

[Appendix BCC](paper/sorreltravel.tex) uses [a linear triple sum](Ternary/SorrelTravelForm.lean) to establish [both orders of summation](Ternary/SorrelTravelExpansion.lean).

[Appendix BCB](paper/sorrelline.tex) uses [both integer quotas](Ternary/SorrelLineThreshold.lean) to establish [a common-face obstruction for actual double covers](Ternary/SorrelLineCover.lean).

[Appendix BCA](paper/sorrelmask.tex) uses [the two filtered sublists](Ternary/SorrelMaskClasses.lean) to establish [exact integer sign counts](Ternary/SorrelMaskIdentity.lean).

[Appendix BBZ](paper/sorrelsigns.tex) uses [strict positive averaging](Ternary/SorrelSignsStrict.lean) to establish [a witness for each bounded test](Ternary/SorrelSignsWitness.lean).

[Appendix BBY](paper/sorrelsieve.tex) uses [three explicit multiplicative margins](Ternary/SorrelSieveThreshold.lean) to establish [a relative sum estimate](Ternary/SorrelSieveBalance.lean).

[Appendix BBX](paper/sorrelabsolute.tex) uses [the rational density scale](Ternary/SorrelAbsoluteRates.lean) to establish [a longer-radius lower bound for the half kernel](Ternary/SorrelAbsoluteBridge.lean).

[Appendix BBW](paper/sorrelcancel.tex) uses [orientations chosen after the vertex weights](Ternary/SorrelCancelOrientation.lean) to establish [a total absolute imbalance](Ternary/SorrelCancelCost.lean).

[Appendix BBV](paper/sorreltriple.tex) uses [actual cover tallies](Ternary/SorrelTripleOwners.lean) to establish [a pullback criterion for pair tests](Ternary/SorrelTriplePull.lean).

[Appendix BBU](paper/sorrelscatter.tex) uses [the distinct-index split](Ternary/SorrelScatterSplit.lean) to establish [an explicit signed triple bound](Ternary/SorrelScatterCancellation.lean).

[Appendix BBT](paper/sorrelweight.tex) uses [the half-distance charge](Ternary/SorrelWeightRefund.lean) to establish [a uniform correction estimate](Ternary/SorrelWeightRate.lean).

[Appendix BBS](paper/sorrelholder.tex) uses [deletion by index](Ternary/SorrelHolderDelete.lean) to establish [the exact two-end correction](Ternary/SorrelHolderErase.lean).

[Appendix BBR](paper/sorreldenominator.tex) uses [comparison at the fourth power](Ternary/SorrelDenominatorPowers.lean) to establish [an inclusive signed estimate](Ternary/SorrelDenominatorInclusive.lean).

[Appendix BBQ](paper/sorrelprojection.tex) uses [positive domination](Ternary/SorrelProjectionDomination.lean) to establish [the combined fourth-power bound](Ternary/SorrelProjectionHolder.lean).

[Appendix BBP](paper/sorrelaxis.tex) uses [rational interpolation constants](Ternary/SorrelAxisConstants.lean) to establish [a cubic majorant with bounded fourth moment](Ternary/SorrelAxisPrice.lean).

[Appendix BBO](paper/sorreltilt.tex) uses [the signed row factorization](Ternary/SorrelTiltFull.lean) to establish [a bound uniform over edge weights](Ternary/SorrelTiltOuter.lean).

[Appendix BBN](paper/sorreluniform.tex) uses [the sign-independent fourth power](Ternary/SorrelUniformMagnitude.lean) to establish [the dimension-only bound](Ternary/SorrelUniformNorm.lean).

[Appendix BBM](paper/sorreldistance.tex) uses [the full energy floor](Ternary/SorrelDistanceLower.lean) to establish [an off-diagonal distance bound](Ternary/SorrelDistanceExtremes.lean).

[Appendix BBL](paper/sorrelmatch.tex) uses [centred products](Ternary/SorrelMatchGap.lean) to establish [a nonnegative variance](Ternary/SorrelMatchVariance.lean).

[Appendix BBK](paper/sorrelstretch.tex) uses [the tensor inner product](Ternary/SorrelStretchLift.lean) to establish [its exact mean values](Ternary/SorrelStretchMean.lean).

[Appendix BBJ](paper/sorrelrestrict.tex) uses [nonnegative local weights](Ternary/SorrelRestrictMass.lean) to establish [the mean-vector identities](Ternary/SorrelRestrictMeans.lean).

[Appendix BBI](paper/sorrelcap.tex) uses [the radius-one test](Ternary/SorrelCapLength.lean) to establish [the half-distance budget](Ternary/SorrelCapEnergy.lean).

[Appendix BBH](paper/sorrelradial.tex) uses [two payers per exclusion pattern](Ternary/SorrelRadialColumn.lean) to establish [a pointwise radial bound](Ternary/SorrelRadialEstimate.lean).

[Appendix BBG](paper/sorrelpanel.tex) uses [prices depending on the centre](Ternary/SorrelPanelWeights.lean) to establish [a panel with at most two payers](Ternary/SorrelPanelPanel.lean).

[Appendix BBF](paper/sorrelfourthbound.tex) uses [a single nonzero payer](Ternary/SorrelFourthBoundSingle.lean) to establish [a bound for any two surviving occurrences](Ternary/SorrelFourthBoundDouble.lean).

[Appendix BBE](paper/sorrelshape.tex) uses [the two ticket expansions](Ternary/SorrelShapeCosts.lean) to establish [the short-range bound](Ternary/SorrelShapePairs.lean).

[Appendix BBD](paper/sorrelcensus.tex) uses [uniqueness within a chamber](Ternary/SorrelCensusUnique.lean) to establish [its two-order price bound](Ternary/SorrelCensusBill.lean).

[Appendix BBC](paper/sorrelchamber.tex) uses [local equality and exclusion prices](Ternary/SorrelChamberPrices.lean) to establish [a common-pair constraint](Ternary/SorrelChamberLock.lean).

[Appendix BBB](paper/sorrelcollision.tex) uses [ordered products of setting weights](Ternary/SorrelCollisionProducts.lean) to establish [simultaneous local support](Ternary/SorrelCollisionMeeting.lean).

[Appendix BBA](paper/sorrelfourth.tex) uses [the fourth moment on the entire grid](Ternary/SorrelFourthMoment.lean) to establish [the sampled estimate](Ternary/SorrelFourthSamples.lean).

[Appendix BAZ](paper/sorrelcollapse.tex) uses [exact cardinalities](Ternary/SorrelCollapseSizes.lean) to establish [a quadratic energy bound](Ternary/SorrelCollapseControl.lean).

[Appendix BAY](paper/sorrelecho.tex) uses [the expanded Gram sum](Ternary/SorrelEchoGram.lean) to establish [the two-term row bound](Ternary/SorrelEchoCharge.lean).

[Appendix BAX](paper/sorrelwalsh.tex) uses [the constant diagonal](Ternary/SorrelWalshPieces.lean) to establish [the off-diagonal decomposition](Ternary/SorrelWalshDecompose.lean).

[Appendix BAW](paper/sorrelphase.tex) uses [pair characters](Ternary/SorrelPhaseCharacters.lean) to establish [the exact dot product](Ternary/SorrelPhaseDot.lean).

[Appendix BAV](paper/sorrelgradient.tex) uses [four orthogonal columns](Ternary/SorrelGradientOrthogonal.lean) to establish [the triple sign identity](Ternary/SorrelGradientSigns.lean).

[Appendix BAU](paper/sorreldoubleton.tex) uses [enumeration of target words](Ternary/SorrelDoubletonAlphabet.lean) to establish [an integration bound with factor two](Ternary/SorrelDoubletonIntegral.lean).

[Appendix BAT](paper/sorrelpairs.tex) uses [local signatures](Ternary/SorrelPairsColumn.lean) to establish [uniqueness up to reversal](Ternary/SorrelPairsSidon.lean).

[Appendix BAS](paper/sorreltags.tex) uses [separation of occurrences](Ternary/SorrelTagsCondition.lean) to establish [the multiplicity criterion](Ternary/SorrelTagsPhysical.lean).

[Appendix BAR](paper/sorrelrows.tex) uses [single ordered-pair markers](Ternary/SorrelRowsUnordered.lean) to establish [the two-order charge](Ternary/SorrelRowsCharge.lean).

[Appendix BAQ](paper/sorrelseries.tex) uses [factored correlations](Ternary/SorrelSeriesTest.lean) to establish [radial kernel identities](Ternary/SorrelSeriesRadial.lean).

[Appendix BAP](paper/sorrelproduct.tex) uses [product identities](Ternary/SorrelProductFactors.lean) to establish [expansion over all settings](Ternary/SorrelProductSettings.lean).

[Appendix BAO](paper/sorrelaverage.tex) uses [the finite Cauchy inequality](Ternary/SorrelAverageCauchy.lean) to establish [a rational fourth-moment interpolation](Ternary/SorrelAverageQuartic.lean).

[Appendix BAN](paper/sorrelexchange.tex) uses [exchange of finite sums](Ternary/SorrelExchangePosition.lean) to establish [the ordered off-diagonal split](Ternary/SorrelExchangeEdges.lean).

[Appendix BAM](paper/sorrelsum.tex) uses [rational list sums](Ternary/SorrelSumLinear.lean) to establish [coefficient recovery](Ternary/SorrelSumPrice.lean).

[Appendix BAL](paper/sorrelscalar.tex) uses [two-sided intervals](Ternary/SorrelScalarSigned.lean) to establish [fourth-power tests](Ternary/SorrelScalarFourth.lean).

[Appendix BAK](paper/sorrelorder.tex) uses [ordered products](Ternary/SorrelOrderBounds.lean) to establish [natural-power comparisons](Ternary/SorrelOrderPowers.lean).

[Appendix BAJ](paper/nardamplify.tex) computes [the new exponent](Ternary/NardAmplifyBound.lean) and [realizes the bound by actual lists](Ternary/NardAmplifyCovers.lean).

[Appendix BAI](paper/nardresult.tex) iterates [the five-step schedule](Ternary/NardResultSchedule.lean) to obtain [mixed covers at every height](Ternary/NardResultMixed.lean).

[Appendix BAH](paper/nardratio.tex) sets [the height sequence](Ternary/NardRatioRoof.lean) and [sums the scale-dependent exponents](Ternary/NardRatioPrice.lean).

[Appendix BAG](paper/nardwindow.tex) covers [the intervening heights](Ternary/NardWindowExtend.lean) before [repeating one scale](Ternary/NardWindowCopies.lean).

[Appendix BAF](paper/nardflag.tex) derives [a fixed-slope dimension test](Ternary/NardFlagAxes.lean) for [attachment to an existing supply](Ternary/NardFlagStep.lean).

[Appendix BAE](paper/nardsteps.tex) sets [the scale parameters](Ternary/NardStepsScale.lean) and [bounds the signal alphabet](Ternary/NardStepsSignal.lean).

[Appendix BAD](paper/nardcache.tex) proves [a strict majority](Ternary/NardCacheMajority.lean) for [gates in polynomial dimension](Ternary/NardCacheGate.lean).

[Appendix BAC](paper/nardsquare.tex) handles [one short and one complete block](Ternary/NardSquareShift.lean) to [cover all heights](Ternary/NardSquareReach.lean).

[Appendix BAB](paper/nardaccount.tex) uses [the unit floor](Ternary/NardAccountInitial.lean) and [prepends a completed block](Ternary/NardAccountJoint.lean).

[Appendix BAA](paper/nardsaved.tex) bounds [the reserved interval](Ternary/NardSavedBill.lean) and [the loss and signal drift](Ternary/NardSavedDrift.lean).

[Appendix AZZ](paper/nardoracle.tex) turns [coarse counts into actual counts](Ternary/NardOracleExact.lean) and [closes a block](Ternary/NardOracleBudget.lean).

[Appendix AZY](paper/nardscore.tex) proves [the within-block recurrence](Ternary/NardScoreSteps.lean) and [a final reliability amplification](Ternary/NardScoreRepeat.lean).

[Appendix AZX](paper/nardrow.tex) starts [a fresh local block](Ternary/NardRowStart.lean) and [doubles arity with fixed multipliers](Ternary/NardRowGrowth.lean).

[Appendix AZW](paper/nardchain.tex) iterates [independent copies](Ternary/NardChainCopies.lean) and [specializes to eight attempts](Ternary/NardChainMajority.lean).

[Appendix AZV](paper/nardbias.tex) packages [simultaneous numerical bounds](Ternary/NardBiasBudget.lean) and [adds one fork](Ternary/NardBiasBranch.lean).

[Appendix AZU](paper/nardturn.tex) tracks [the exact coarse miss exponent](Ternary/NardTurnProbability.lean) and [the effect of eight trials](Ternary/NardTurnEight.lean).

[Appendix AZT](paper/nardtop.tex) records [a conditional failure allowance](Ternary/NardTopQuota.lean) and [its exact update under retry](Ternary/NardTopPreserve.lean).

[Appendix AZS](paper/nardchoose.tex) computes [each selected row](Ternary/NardChooseRows.lean) to find [the same factor for the live count](Ternary/NardChooseShared.lean).

[Appendix AZR](paper/nardband.tex) counts [actual forks and coarse failures](Ternary/NardBandMiss.lean) and [factors the accepted count](Ternary/NardBandFactor.lean).

[Appendix AZQ](paper/nardpair.tex) relates [actual and coarse counts](Ternary/NardPairBounds.lean) and [counts both child tests](Ternary/NardPairSquare.lean).

[Appendix AZP](paper/nardcopy.tex) assigns [the coarse head flag](Ternary/NardCopyFlag.lean) and [lifts both kinds of moves](Ternary/NardCopyLevel.lean).

[Appendix AZO](paper/nardrange.tex) tracks [the delayed part](Ternary/NardRangeWest.lean) and [doubles just the local interval](Ternary/NardRangeMerge.lean).

[Appendix AZN](paper/nardguess.tex) rules out [mixed collisions](Ternary/NardGuessDisjoint.lean) to [decode the chosen trial](Ternary/NardGuessDecode.lean).

[Appendix AZM](paper/nardshift.tex) separates [the two kinds of delay](Ternary/NardShiftTiming.lean) without losing [source recovery](Ternary/NardShiftRecover.lean).

[Appendix AZL](paper/nardcoarse.tex) introduces [coarse eligibility](Ternary/NardCoarseLayer.lean) and [reserves a timing interval](Ternary/NardCoarseStart.lean) for the next block.

[Appendix AZK](paper/hemlockmaps.tex) combines [the profile charge](Ternary/HemlockMapsCharge.lean) with [avoidance of extra tests](Ternary/HemlockMapsRobust.lean).

[Appendix AZJ](paper/hemlockteller.tex) counts [represented profiles](Ternary/HemlockTellerCount.lean) to [lower-bound the bright dimension](Ternary/HemlockTellerBound.lean).

[Appendix AZI](paper/hemlockdense.tex) uses [triangular concatenation](Ternary/HemlockDenseCore.lean) to [charge simultaneous readings](Ternary/HemlockDenseIncrement.lean).

[Appendix AZH](paper/hemlockdawn.tex) defines [nested mask spaces](Ternary/HemlockDawnTop.lean) and [initializes their dimension](Ternary/HemlockDawnLayer.lean).

[Appendix AZG](paper/hemlocknight.tex) factors [box readings](Ternary/HemlockNightTable.lean) and [finds an attained mask bound](Ternary/HemlockNightBound.lean).

[Appendix AZF](paper/hemlockwidth.tex) encodes [the singleton set](Ternary/HemlockWidthProfile.lean) and [a matching window](Ternary/HemlockWidthMask.lean).

[Appendix AZE](paper/hemlocksignal.tex) combines [disjoint layers of witnesses](Ternary/HemlockSignalStar.lean) into [an additive bound](Ternary/HemlockSignalBonus.lean).

[Appendix AZD](paper/hemlockfare.tex) lifts [independent readings](Ternary/HemlockFareGrid.lean) to give [a physical floor](Ternary/HemlockFarePrice.lean).

[Appendix AZC](paper/hemlockconnect.tex) shows that [reading a physical table produces a cycle](Ternary/HemlockConnectRead.lean) and [visibility gives its support condition](Ternary/HemlockConnectBright.lean).

[Appendix AZB](paper/hemlocksigned.tex) proves [self-adjointness](Ternary/HemlockSignedAdjoint.lean) and [identifies the bright space](Ternary/HemlockSignedThreshold.lean).

[Appendix AZA](paper/hemlockorth.tex) expands [the uniform differential](Ternary/HemlockOrthUniform.lean) in [a paired row recurrence](Ternary/HemlockOrthHeads.lean).

[Appendix AYZ](paper/hemlockabsorb.tex) splits [the enumeration](Ternary/HemlockAbsorbSum.lean) and [the scalar product](Ternary/HemlockAbsorbSplit.lean) into four rows.

[Appendix AYY](paper/hemlockregion.tex) transforms [the exact balance](Ternary/HemlockRegionCompare.lean) into [a gate-independent comparison](Ternary/HemlockRegionTie.lean).

[Appendix AYX](paper/hemlockvisual.tex) identifies [cycles off a bright superset](Ternary/HemlockVisualDual.lean) with boundaries and computes [their exact dimension](Ternary/HemlockVisualBalance.lean).

[Appendix AYW](paper/hemlockbridge.tex) compares [the two restricted spaces](Ternary/HemlockBridgeRestriction.lean) to find [the boundary dimension](Ternary/HemlockBridgeImage.lean).

[Appendix AYV](paper/hemlockspan.tex) defines [inputs and outputs](Ternary/HemlockSpanLinear.lean) and [their coupled dimension changes](Ternary/HemlockSpanJoint.lean).

[Appendix AYU](paper/hemlockbeam.tex) proves [the exact local dimension identity](Ternary/HemlockBeamCount.lean) and [the determining-set specialization](Ternary/HemlockBeamFull.lean).

[Appendix AYT](paper/hemlockseal.tex) shows [no new relations at a fresh observation](Ternary/HemlockSealOld.lean) and [a unit jump at a redundant one](Ternary/HemlockSealNew.lean).

[Appendix AYS](paper/hemlockclock.tex) checks [fresh readings](Ternary/HemlockClockTest.lean) against [old combinations](Ternary/HemlockClockExisting.lean).

[Appendix AYR](paper/hemlockleaf.tex) eliminates [one coordinate](Ternary/HemlockLeafCheck.lean) in [a support-constrained representation](Ternary/HemlockLeafSpan.lean).

[Appendix AYQ](paper/hemlockwing.tex) builds [the relation space](Ternary/HemlockWingCode.lean) with [the support rules](Ternary/HemlockWingSupport.lean).

[Appendix AYP](paper/hemlockflow.tex) forms [the window pairing](Ternary/HemlockFlowPair.lean) and [its singleton evaluations](Ternary/HemlockFlowSites.lean).

[Appendix AYO](paper/hemlocklight.tex) bounds [the loss from above](Ternary/HemlockLightCut.lean) and [attains it on every active test](Ternary/HemlockLightStrict.lean).

[Appendix AYN](paper/hemlockdegree.tex) checks [the ambient basis](Ternary/HemlockDegreeArena.lean) and [the cycle and test spaces](Ternary/HemlockDegreeChannels.lean).

[Appendix AYM](paper/hemlockcount.tex) fixes [a basis convention](Ternary/HemlockCountBasis.lean) and [its comparison rules](Ternary/HemlockCountCompare.lean).

[Appendix AYL](paper/hemlocklower.tex) forces [the surplus-sensitive dimension](Ternary/HemlockLowerForce.lean) and gives [a sufficient test for the original bound](Ternary/HemlockLowerTest.lean).

[Appendix AYK](paper/hemlockloose.tex) extracts [a triangular family](Ternary/HemlockLooseReserve.lean) and [identifies its space with deep boundaries](Ternary/HemlockLooseLift.lean).

[Appendix AYJ](paper/hemlocktheta.tex) counts [the heavy surplus](Ternary/HemlockThetaCost.lean) and [the exact cost of bright observations](Ternary/HemlockThetaBudget.lean).

[Appendix AYI](paper/hemlockproject.tex) evaluates [physical readings](Ternary/HemlockProjectPoint.lean) and obtains [deep primitives for dark cycles](Ternary/HemlockProjectMarks.lean).

[Appendix AYH](paper/hemlockfixed.tex) determines [the cycle dimension](Ternary/HemlockFixedOptimal.lean) and [keeps independent readings after deletions](Ternary/HemlockFixedTrim.lean).

[Appendix AYG](paper/hemlockpress.tex) constructs [triangular witnesses](Ternary/HemlockPressFree.lean) and proves [uniqueness of interpolation](Ternary/HemlockPressUnique.lean).

[Appendix AYF](paper/hemlockcolors.tex) counts [the common pivots](Ternary/HemlockColorsCount.lean) and [interpolates them](Ternary/HemlockColorsExtend.lean).

[Appendix AYE](paper/hemlockstart.tex) separates [different leading letters](Ternary/HemlockStartDistinct.lean) in [the common pivot list](Ternary/HemlockStartPivots.lean).

[Appendix AYD](paper/hemlocklifted.tex) constructs [a primitive](Ternary/HemlockLiftedBuild.lean) and proves [exactness with star depth](Ternary/HemlockLiftedPrimitive.lean).

[Appendix AYC](paper/hemlockturn.tex) introduces [star depth](Ternary/HemlockTurnDepth.lean) and [the one-level gain](Ternary/HemlockTurnRaise.lean).

[Appendix AYB](paper/hemlockpeak.tex) tests [zero output](Ternary/HemlockPeakEmpty.lean) and gives [the recursive cycle decomposition](Ternary/HemlockPeakClosed.lean).

[Appendix AYA](paper/hemlockring.tex) reads [the free channel](Ternary/HemlockRingFirst.lean) and [the two tail channels](Ternary/HemlockRingAction.lean).

[Appendix AXZ](paper/hemlocksplit.tex) constructs [four-channel synthesis](Ternary/HemlockSplitForm.lean) and proves [uniqueness](Ternary/HemlockSplitRecover.lean).

[Appendix AXY](paper/hemlockedge.tex) commutes [head and tail](Ternary/HemlockEdgeSwap.lean) to prove [the square-zero identity](Ternary/HemlockEdgeSquare.lean).

[Appendix AXX](paper/hemlocktrack.tex) implements [the window operator](Ternary/HemlockTrackWindow.lean) and [its binary linearity](Ternary/HemlockTrackAdd.lean).

[Appendix AXW](paper/hemlockgraph.tex) defines [the normalized gate](Ternary/HemlockGraphGate.lean) and proves [local linearity and cancellation](Ternary/HemlockGraphLinear.lean).

[Appendix AXV](paper/hemlockbound.tex) equates [balanced three-color lines and nullity two or more](Ternary/HemlockBoundThreshold.lean) and proves [the all-mask criterion](Ternary/HemlockBoundCuts.lean).

[Appendix AXU](paper/hemlockbudget.tex) finds [two sites on a three-color line](Ternary/HemlockBudgetRead.lean) and [certifies rank two](Ternary/HemlockBudgetRank.lean).

[Appendix AXT](paper/hemlockpayment.tex) balances [the selected colors](Ternary/HemlockPaymentParity.lean) and forces [a three-color witness](Ternary/HemlockPaymentWitness.lean).

[Appendix AXS](paper/hemlockcode.tex) defines [the three labels](Ternary/HemlockCodeColors.lean) and [detects a rainbow by one parity](Ternary/HemlockCodeDetect.lean).

[Appendix AXR](paper/hemlockshadow.tex) extracts [two independent survivors](Ternary/HemlockShadowTwo.lean) with [non-even intersection](Ternary/HemlockShadowBroken.lean).

[Appendix AXQ](paper/hemlockforce.tex) identifies [an optimizing mask](Ternary/HemlockForceOptimal.lean) and bounds [the invisible dimension](Ternary/HemlockForceCost.lean).

[Appendix AXP](paper/hemlockknot.tex) uses [all ambient words](Ternary/HemlockKnotAll.lean) to bound [the incidence rank](Ternary/HemlockKnotCap.lean).

[Appendix AXO](paper/hemlocktrial.tex) transfers [shortened-space equality](Ternary/HemlockTrialEqual.lean) to [a one-test saving](Ternary/HemlockTrialAllowance.lean).

[Appendix AXN](paper/hemlockoracle.tex) filters [the testing list](Ternary/HemlockOracleFilter.lean) and deletes [a redundant equation](Ternary/HemlockOracleSave.lean).

[Appendix AXM](paper/hemlockscale.tex) relates [the incidence tests](Ternary/HemlockScaleList.lean) to [prepending an occurrence](Ternary/HemlockScaleAppend.lean).

[Appendix AXL](paper/hemlockkern.tex) builds [the span of box indicators](Ternary/HemlockKernCode.lean) and [its observation rank](Ternary/HemlockKernSpace.lean).

[Appendix AXK](paper/hemlockalign.tex) balances [masked nullity](Ternary/HemlockAlignBalance.lean) and [both attained extrema](Ternary/HemlockAlignMinmax.lean).

[Appendix AXJ](paper/hemlockweighted.tex) bounds [every masked test](Ternary/HemlockWeightedBound.lean) and proves [the exact equivalence](Ternary/HemlockWeightedCriterion.lean).

[Appendix AXI](paper/hemlocklinear.tex) proves [one-bit loss](Ternary/HemlockLinearLoss.lean) and [eliminates a testing direction](Ternary/HemlockLinearPivot.lean).

[Appendix AXH](paper/hemlockpair.tex) defines [a masked kernel](Ternary/HemlockPairKernel.lean) and realizes [the required nullity](Ternary/HemlockPairNullity.lean).

[Appendix AXG](paper/hemlockread.tex) tests [a masked product](Ternary/HemlockReadProduct.lean) by [triangular elimination](Ternary/HemlockReadTest.lean).

[Appendix AXF](paper/hemlockbounds.tex) proves [the common-list criterion](Ternary/HemlockBoundsSharp.lean) and [attainment of the matching bound](Ternary/HemlockBoundsOptimum.lean).

[Appendix AXE](paper/hemlockprune.tex) constructs [an order-preserving pruning](Ternary/HemlockPruneThin.lean) that [retains both independences](Ternary/HemlockPruneCommon.lean).

[Appendix AXD](paper/hemlockmeasure.tex) joins [two triangular lists](Ternary/HemlockMeasurePatch.lean) to count [the exact dimension drop](Ternary/HemlockMeasureSize.lean).

[Appendix AXC](paper/hemlockmatch.tex) bounds [the cost of erasing the list](Ternary/HemlockMatchCost.lean) and gives [the equivalence](Ternary/HemlockMatchEquivalence.lean).

[Appendix AXB](paper/hemlockstep.tex) proves [preservation under contraction](Ternary/HemlockStepContract.lean) and [finite extraction](Ternary/HemlockStepExtract.lean).

[Appendix AXA](paper/hemlockcross.tex) uses [the strict increase](Ternary/HemlockCrossPay.lean) to [choose one pivot simultaneously](Ternary/HemlockCrossSelect.lean).

[Appendix AWZ](paper/hemlocktight.tex) proves [uncrossing with equality](Ternary/HemlockTightUncross.lean) and [the zero intersection rank rule](Ternary/HemlockTightLeast.lean).

[Appendix AWY](paper/hemlocklift.tex) tracks [the rank shift](Ternary/HemlockLiftShift.lean) and [restores the contracted coordinate](Ternary/HemlockLiftReturn.lean).

[Appendix AWX](paper/hemlockresidue.tex) prices [one point](Ternary/HemlockResidueCost.lean) and identifies [the joint zero conditions](Ternary/HemlockResidueCut.lean).

[Appendix AWW](paper/hemlockpoint.tex) combines [outside measurements](Ternary/HemlockPointFree.lean) with [a basis on the region](Ternary/HemlockPointRead.lean).

[Appendix AWV](paper/hemlockrate.tex) defines [the two counts](Ternary/HemlockRateBalance.lean) and proves [submodularity and detection](Ternary/HemlockRateSubmodular.lean).

[Appendix AWU](paper/citrineleaf.tex) proves [the explicit exponent](Ternary/CitrineLeafExponent.lean) for [witness lists in all dimensions](Ternary/CitrineLeafCovers.lean).

[Appendix AWT](paper/citrineweight.tex) chooses [one height by interpolation](Ternary/CitrineWeightLocate.lean) and [bounds the excess for every dimension under the cap](Ternary/CitrineWeightPrice.lean).

[Appendix AWS](paper/citrinelift.tex) bounds [the dimension bill](Ternary/CitrineLiftCapital.lean) and [raises the target at every scale](Ternary/CitrineLiftAdvance.lean).

[Appendix AWR](paper/citrinefull.tex) gets [one budget for an entire range](Ternary/CitrineFullRoof.lean) and [prices every mixed family it requires](Ternary/CitrineFullCost.lean).

[Appendix AWQ](paper/citrinestart.tex) batches [a fixed exponent increment](Ternary/CitrineStartBatch.lean) into [a schedule of increasing arities](Ternary/CitrineStartInduction.lean).

[Appendix AWP](paper/citrineread.tex) checks [the arity threshold](Ternary/CitrineReadAdmissible.lean) and [reaches every intervening exponent](Ternary/CitrineReadInterval.lean).

[Appendix AWO](paper/citrinecarry.tex) introduces [a global scale](Ternary/CitrineCarryScale.lean) and [charges the gate to the preceding gain](Ternary/CitrineCarryPrice.lean).

[Appendix AWN](paper/citrinewalk.tex) constructs [an actual enlargement](Ternary/CitrineWalkExtend.lean) at [the prescribed binary gain](Ternary/CitrineWalkBinary.lean).

[Appendix AWM](paper/citrinemixed.tex) controls [the height cost](Ternary/CitrineMixedHeight.lean) together with [the dimension and signal range](Ternary/CitrineMixedBudget.lean).

[Appendix AWL](paper/citrinebranch.tex) budgets [the two readings and width](Ternary/CitrineBranchRate.lean) and [extracts simultaneous mixed-cover inequalities](Ternary/CitrineBranchYield.lean).

[Appendix AWK](paper/citrineenter.tex) uses [two short residues](Ternary/CitrineEnterDigits.lean) to obtain [a reserve-disjoint colouring](Ternary/CitrineEnterColors.lean).

[Appendix AWJ](paper/citrinejoint.tex) proves [the composition rule](Ternary/CitrineJointFold.lean) with [the dimension and mean of the same family](Ternary/CitrineJointMean.lean).

[Appendix AWI](paper/citrineprefix.tex) initializes [the height and address](Ternary/CitrinePrefixSeed.lean) without [a key-sized alphabet](Ternary/CitrinePrefixStart.lean).

[Appendix AWH](paper/citrinepack.tex) combines [the three recovery cases](Ternary/CitrinePackRead.lean) into [the next queue state](Ternary/CitrinePackAdd.lean).

[Appendix AWG](paper/citrinesplit.tex) recovers [the old origin and child height](Ternary/CitrineSplitDigits.lean) before [decoding both active children](Ternary/CitrineSplitMoving.lean).

[Appendix AWF](paper/citrinefill.tex) excludes [a mixed collision](Ternary/CitrineFillSeparate.lean) and [cancels unchanged children](Ternary/CitrineFillFixed.lean).

[Appendix AWE](paper/citrinecenter.tex) distinguishes [an idle or changing child](Ternary/CitrineCenterTwo.lean) and [carries all traces forward](Ternary/CitrineCenterAll.lean).

[Appendix AWD](paper/citrineexpand.tex) places [the new address](Ternary/CitrineExpandRegion.lean) strictly outside [every old interval at the same signal](Ternary/CitrineExpandPast.lean).

[Appendix AWC](paper/citrineadmit.tex) forces [an idle child](Ternary/CitrineAdmitLocal.lean) for [a pending slot](Ternary/CitrineAdmitPending.lean).

[Appendix AWB](paper/citrineguide.tex) defines [the queue invariant](Ternary/CitrineGuideGuide.lean) and [its terminal form](Ternary/CitrineGuideFull.lean).

[Appendix AWA](paper/citrinetrace.tex) derives [the mixed product bounds](Ternary/CitrineTraceBounds.lean) and [the final strict height test](Ternary/CitrineTraceGap.lean).

[Appendix AVZ](paper/citrineroom.tex) records [one child in the trace](Ternary/CitrineRoomTrack.lean) and [synchronizes the total height](Ternary/CitrineRoomLevel.lean).

[Appendix AVY](paper/citrineboost.tex) obtains [a padded child law](Ternary/CitrineBoostRule.lean) from [the unit base](Ternary/CitrineBoostUnit.lean) by iteration with the subsequent composition.

[Appendix AVX](paper/citrinetall.tex) creates [room by raising the height](Ternary/CitrineTallPad.lean) and [preserves synchronization](Ternary/CitrineTallSync.lean).

[Appendix AVW](paper/citrinerange.tex) introduces [a three-increment rule](Ternary/CitrineRangeRule.lean) with [a finite address range](Ternary/CitrineRangeBounds.lean).

[Appendix AVV](paper/myrrhbloom.tex) packages [both readings into one gate](Ternary/MyrrhBloomGate.lean) with [an explicit exponential arity and polynomial signal alphabet](Ternary/MyrrhBloomHalf.lean).

[Appendix AVU](paper/myrrhsize.tex) handles [stationary versus moving rows](Ternary/MyrrhSizeShort.lean) and [the joint address and slot rules](Ternary/MyrrhSizeRecovery.lean).

[Appendix AVT](paper/myrrhfraction.tex) proves [the mean slot estimate](Ternary/MyrrhFractionMean.lean) and [the increment test outside the anchor](Ternary/MyrrhFractionMoves.lean).

[Appendix AVS](paper/myrrhtotals.tex) obtains [a strict live majority](Ternary/MyrrhTotalsMajority.lean) and [the full sound row family](Ternary/MyrrhTotalsOutputs.lean).

[Appendix AVR](paper/myrrhmix.tex) propagates [width and failure numerators](Ternary/MyrrhMixParameters.lean) in [one simultaneous construction](Ternary/MyrrhMixHeight.lean).

[Appendix AVQ](paper/myrrhread.tex) charges [the two-child loss](Ternary/MyrrhReadSquare.lean) and [the extra stack failure](Ternary/MyrrhReadLoss.lean).

[Appendix AVP](paper/myrrhprefix.tex) establishes [the exact geometric identity](Ternary/MyrrhPrefixIdentity.lean) and [constructs the entire stack](Ternary/MyrrhPrefixExistence.lean).

[Appendix AVO](paper/myrrhtraceback.tex) counts [replicated rows in both directions](Ternary/MyrrhTracebackSize.lean) and [evaluates the exact recurrence](Ternary/MyrrhTracebackRecurrence.lean).

[Appendix AVN](paper/myrrhshelf.tex) counts [live keys](Ternary/MyrrhShelfCount.lean) and [live ordered pairs](Ternary/MyrrhShelfPair.lean).

[Appendix AVM](paper/myrrhchain.tex) applies [the top-bit rule](Ternary/MyrrhChainBit.lean) to [the product of one candidate and its suffix](Ternary/MyrrhChainStep.lean).

[Appendix AVL](paper/myrrhcrowned.tex) proves [joint decoding for the new stack](Ternary/MyrrhCrownedRecovery.lean) with [a one-step larger band](Ternary/MyrrhCrownedPrepend.lean).

[Appendix AVK](paper/myrrhstack.tex) specifies [the signal gap](Ternary/MyrrhStackVacant.lean) and [excludes opposite selections](Ternary/MyrrhStackMixed.lean).

[Appendix AVJ](paper/myrrhcake.tex) defines [priority without a fallback](Ternary/MyrrhCakeRows.lean) and [recovers equal-side choices](Ternary/MyrrhCakeEqual.lean).

[Appendix AVI](paper/myrrhwidth.tex) adds [product counters](Ternary/MyrrhWidthJoint.lean) while preserving [all ranges and projections](Ternary/MyrrhWidthRanges.lean).

[Appendix AVH](paper/myrrhguess.tex) records [the two signal bands](Ternary/MyrrhGuessSpan.lean) and [the conditional doubling theorem](Ternary/MyrrhGuessLaw.lean).

[Appendix AVG](paper/myrrhcode.tex) combines [all pairs of moves](Ternary/MyrrhCodeMerge.lean) under [the exact activation rule](Ternary/MyrrhCodeGate.lean).

[Appendix AVF](paper/myrrhtrace.tex) rules out [opposite arms with either clue](Ternary/MyrrhTraceSplit.lean) and [recovers the source in a common arm](Ternary/MyrrhTraceMirror.lean).

[Appendix AVE](paper/myrrhflow.tex) computes [both child increments](Ternary/MyrrhFlowChild.lean) and [the full bounds at double arity](Ternary/MyrrhFlowBand.lean).

[Appendix AVD](paper/myrrhsignal.tex) specifies [the alternative decoding channels](Ternary/MyrrhSignalLaw.lean) and [the head counters](Ternary/MyrrhSignalDial.lean).

[Appendix AVC](paper/myrrharms.tex) projects [a slot of the tensor](Ternary/MyrrhArmsPair.lean) and [forces its half when a child changes](Ternary/MyrrhArmsChoice.lean).

[Appendix AVB](paper/myrrhcrown.tex) uses [two disjoint copies with a trit label](Ternary/MyrrhCrownLabel.lean) to construct [the full two-child packet](Ternary/MyrrhCrownTree.lean).

[Appendix AVA](paper/myrrhmates.tex) distinguishes [a singleton move](Ternary/MyrrhMatesRead.lean) from [the two arms](Ternary/MyrrhMatesRange.lean) at a specified index.

[Appendix AUZ](paper/myrrhseal.tex) keeps [a common anchor](Ternary/MyrrhSealAnchors.lean) in [twice as many slots](Ternary/MyrrhSealCombine.lean).

[Appendix AUY](paper/myrrhtilt.tex) adds [two lifted trades](Ternary/MyrrhTiltCount.lean) to make [one trade on actual keys](Ternary/MyrrhTiltUnion.lean).

[Appendix AUX](paper/myrrhatlas.tex) supplies [the extractable region](Ternary/MyrrhAtlasLocal.lean) for [each new slot](Ternary/MyrrhAtlasChart.lean).

[Appendix AUW](paper/myrrhbase.tex) uses [complementary sides](Ternary/MyrrhBaseExchange.lean) to [rechart a zone](Ternary/MyrrhBaseTurn.lean) at no extra cost.

[Appendix AUV](paper/myrrhcolor.tex) allows [key-dependent labels](Ternary/MyrrhColorHead.lean) and proves [the rotated pair identity](Ternary/MyrrhColorRotation.lean).

[Appendix AUU](paper/myrrhplace.tex) transports [the anchored rows](Ternary/MyrrhPlacePush.lean) and [reflects their addresses](Ternary/MyrrhPlaceReflect.lean).

[Appendix AUT](paper/myrrhseed.tex) uses [anchored rows](Ternary/MyrrhSeedPacket.lean) to supply [sound entries](Ternary/MyrrhSeedRoutes.lean).

[Appendix AUS](paper/twinstarlower.tex) locates [one simultaneous obstruction in the original problem](Ternary/TwinstarLowerLocate.lean) and [characterizes failure of a full representative basis](Ternary/TwinstarLowerCriterion.lean).

[Appendix AUR](paper/twinstarblocker.tex) finds [a surviving dark window](Ternary/TwinstarBlockerEscape.lean) unless the [local blocker rank is large](Ternary/TwinstarBlockerRank.lean).

[Appendix AUQ](paper/twinstarmajority.tex) forces [strict local dark majority](Ternary/TwinstarMajorityDark.lean) and [joint price and rank payment after erasure](Ternary/TwinstarMajorityErase.lean).

[Appendix AUP](paper/twinstarassign.tex) keeps [the touching list intact](Ternary/TwinstarAssignPreserve.lean) and [distinguishes any separable pair](Ternary/TwinstarAssignSeparate.lean).

[Appendix AUO](paper/twinstarrankone.tex) bounds [patch rank by predicting observations](Ternary/TwinstarRankOnePredict.lean), with [a one-reading consequence](Ternary/TwinstarRankOneShield.lean).

[Appendix AUN](paper/twinstarcriterion.tex) combines [two erasures](Ternary/TwinstarCriterionAbsorb.lean) into a [rank budget valid for every later patch](Ternary/TwinstarCriterionZeroCost.lean).

[Appendix AUM](paper/twinstarboundary.tex) recovers [a full assignment from all erased prices](Ternary/TwinstarBoundarySuffice.lean), characterizing [the holes needed in every linear direction](Ternary/TwinstarBoundaryEquivalent.lean).

[Appendix AUL](paper/twinstarzone.tex) filters [the assignment after erasure](Ternary/TwinstarZoneErase.lean) and [pays for the projected problem](Ternary/TwinstarZoneFinance.lean).

[Appendix AUK](paper/twinstarface.tex) uses [one point of a line-even support](Ternary/TwinstarFacePoint.lean) to compute [its supported dimension](Ternary/TwinstarFaceDimension.lean).

[Appendix AUJ](paper/twinstarmerge.tex) selects [an independent projected basis](Ternary/TwinstarMergeIndependent.lean) with [exactly the prescribed residual space](Ternary/TwinstarMergeEquivalent.lean).

[Appendix AUI](paper/twinstarpairing.tex) obtains [the exact dimension difference](Ternary/TwinstarPairingAdd.lean) and [the residual cut test](Ternary/TwinstarPairingCut.lean).

[Appendix AUH](paper/twinstarsplit.tex) proves [independence of the joined list](Ternary/TwinstarSplitIndependent.lean) and [determination on the union](Ternary/TwinstarSplitTotal.lean).

[Appendix AUG](paper/twinstarimage.tex) relates [projection off a hidden set](Ternary/TwinstarImageDelete.lean) to [support in a union](Ternary/TwinstarImageRestrict.lean).

[Appendix AUF](paper/twinstarkernel.tex) uses [all suppliers for the kernel](Ternary/TwinstarKernelSuppliers.lean) and [separates in every active linear direction](Ternary/TwinstarKernelSeparate.lean).

[Appendix AUE](paper/twinstarcutoff.tex) computes [the kernel dimension exactly](Ternary/TwinstarCutoffComplete.lean) and [pays every constrained cut](Ternary/TwinstarCutoffPay.lean).

[Appendix AUD](paper/twinstartrim.tex) preserves the bit [while zeroing the readings](Ternary/TwinstarTrimAdjust.lean), proving [a strict decrease](Ternary/TwinstarTrimStrict.lean).

[Appendix AUC](paper/twinstaroracle.tex) defines [kernels of arbitrary linear readings](Ternary/TwinstarOracleCheck.lean) and [detects nonzero inputs](Ternary/TwinstarOraclePoint.lean).

[Appendix AUB](paper/twinstarlattice.tex) extends [selection by a common contact](Ternary/TwinstarLatticeSupply.lean) to a [cut characterization for constrained codes](Ternary/TwinstarLatticeTest.lean).

[Appendix AUA](paper/twinstardual.tex) intersects [bad cuts of the shorter list](Ternary/TwinstarDualIntersect.lean) and chooses [a common point](Ternary/TwinstarDualLeast.lean).

[Appendix ATZ](paper/twinstarextend.tex) proves [submodularity for the contact price](Ternary/TwinstarExtendPrice.lean) and the [obligatory contact](Ternary/TwinstarExtendFee.lean).

[Appendix ATY](paper/twinstarregion.tex) combines [observations outside a region](Ternary/TwinstarRegionMeasure.lean) with a basis on that region for [supermodularity](Ternary/TwinstarRegionUnion.lean).

[Appendix ATX](paper/twinstarfield.tex) gives the [two comparison bounds](Ternary/TwinstarFieldBounds.lean) and the [subcode inequality](Ternary/TwinstarFieldRestriction.lean).

[Appendix ATW](paper/twinstarcode.tex) uses [shortening by zero extension](Ternary/TwinstarCodeSpace.lean) to [count independent readings for a binary code](Ternary/TwinstarCodeDimension.lean).

[Appendix ATV](paper/twinstarspread.tex) shows that [any root pays the regions omitting it](Ternary/TwinstarSpreadPass.lean), giving an [if and only if test](Ternary/TwinstarSpreadTest.lean).

[Appendix ATU](paper/twinstargraph.tex) assigns [all occurrences without omission](Ternary/TwinstarGraphSuppliers.lean) using [one prescribed root](Ternary/TwinstarGraphRooted.lean).

[Appendix ATT](paper/twinstarpath.tex) identifies the [kernel of one observation](Ternary/TwinstarPathReduction.lean) and [restores that observation](Ternary/TwinstarPathExtend.lean).

[Appendix ATS](paper/twinstaredge.tex) proves [unit deficit](Ternary/TwinstarEdgeUnit.lean) and [persistence of the entire list](Ternary/TwinstarEdgeContacts.lean).

[Appendix ATR](paper/twinstarrobust.tex) compares [nested lists](Ternary/TwinstarRobustKeep.lean) and bounds the [number of lost contacts](Ternary/TwinstarRobustGap.lean).

[Appendix ATQ](paper/twinstarmissing.tex) uses [strict point deletion](Ternary/TwinstarMissingRemove.lean) to isolate a [minimal failed cut](Ternary/TwinstarMissingMinimal.lean).

[Appendix ATP](paper/twinstargate.tex) allows [payment by the actual exterior fractions](Ternary/TwinstarGatePaid.lean) and [locates both failures on one subregion](Ternary/TwinstarGateShort.lean).

[Appendix ATO](paper/twinstarcut.tex) forces [a closed obstruction](Ternary/TwinstarCutFailure.lean) and [characterizes every failure of single-deletion resilience](Ternary/TwinstarCutEquivalence.lean).

[Appendix ATN](paper/twinstartwins.tex) uses [connectivity on the actual point set](Ternary/TwinstarTwinsBoundary.lean) to give [one arbitrary deletion on every proper safe region](Ternary/TwinstarTwinsRobust.lean).

[Appendix ATM](paper/twinstarlift.tex) defines [the reserve for two bases](Ternary/TwinstarLiftSlack.lean) and exhibits [a worst deletion whenever it fails](Ternary/TwinstarLiftWorst.lean).

[Appendix ATL](paper/twinstardirect.tex) constructs [disjoint bases on safe regions](Ternary/TwinstarDirectSafe.lean) and [applies them to both kinds of defects](Ternary/TwinstarDirectVisible.lean).

[Appendix ATK](paper/twinstarpart.tex) extracts [the disjoint bases](Ternary/TwinstarPartTwins.lean) and proves [the converse and lifted equivalence](Ternary/TwinstarPartTest.lean).

[Appendix ATJ](paper/twinstarlabel.tex) extends [a single supported field](Ternary/TwinstarLabelExtension.lean) to show [separate recovery on each side](Ternary/TwinstarLabelRestriction.lean).

[Appendix ATI](paper/twinstartest.tex) tracks [the projected representatives](Ternary/TwinstarTestIndex.lean) under [a genuine occurrence partition](Ternary/TwinstarTestPartition.lean).

[Appendix ATH](paper/twinstarpair.tex) matches [all kept lists under lifting](Ternary/TwinstarPairKept.lean) and [selects one lifted transversal](Ternary/TwinstarPairBill.lean).

[Appendix ATG](paper/twinstarraise.tex) adds [a pair side](Ternary/TwinstarRaiseBox.lean) and [recovers the exact shadow test](Ternary/TwinstarRaiseContact.lean).

[Appendix ATF](paper/twinstarlayer.tex) constructs [the two-layer shadow](Ternary/TwinstarLayerCylinder.lean) and [bounds the lifted dimension](Ternary/TwinstarLayerDimensions.lean).

[Appendix ATE](paper/skylitport.tex) forces [every mark of the kept list](Ternary/SkylitPortExact.lean) and gives [an exact characterization of tightness](Ternary/SkylitPortConverse.lean).

[Appendix ATD](paper/skylitprice.tex) preserves [the count on enclosed windows](Ternary/SkylitPriceKeep.lean) while [charging the full list of marks](Ternary/SkylitPriceTotal.lean).

[Appendix ATC](paper/skylitcount.tex) localizes [a single enclosed mark](Ternary/SkylitCountAt.lean) and [a monotone equality case](Ternary/SkylitCountTight.lean).

[Appendix ATB](paper/skylitrate.tex) retains [the residual exterior cost](Ternary/SkylitRateExterior.lean) to force [entire dark windows off each small-rank region](Ternary/SkylitRateEscape.lean).

[Appendix ATA](paper/skylitmeasure.tex) adds [the loss before rounding](Ternary/SkylitMeasureSharp.lean) and [records the strict and tight cases](Ternary/SkylitMeasureStrict.lean).

[Appendix ASZ](paper/skylitbound.tex) reserves [the exterior fractions](Ternary/SkylitBoundReserve.lean) and characterizes [strict loss by a crossing occurrence](Ternary/SkylitBoundCut.lean).

[Appendix ASY](paper/skylitscale.tex) counts [dark windows only where enclosed](Ternary/SkylitScaleDark.lean) and [preserves the actual support price](Ternary/SkylitScaleResidual.lean).

[Appendix ASX](paper/skylitside.tex) interchanges [the sums over windows and occurrences](Ternary/SkylitSideExchange.lean) to prove [a weighted local estimate](Ternary/SkylitSideDemand.lean).

[Appendix ASW](paper/skylitbudget.tex) controls [the extra starred branch](Ternary/SkylitBudgetBranches.lean) to get [the actual point-share bound](Ternary/SkylitBudgetAnchor.lean).

[Appendix ASV](paper/skylitslots.tex) sums [marks subject to enclosure](Ternary/SkylitSlotsRows.lean) and [separates the fixed branches](Ternary/SkylitSlotsFixed.lean).

[Appendix ASU](paper/skylitanchor.tex) proves [the exact reciprocal-volume normalization](Ternary/SkylitAnchorUnit.lean) and [charges every omitted point](Ternary/SkylitAnchorLoss.lean).

[Appendix AST](paper/skylitmass.tex) weights [each point of an occurrence equally](Ternary/SkylitMassWeight.lean) and [evaluates the head-section sum](Ternary/SkylitMassSplit.lean).

[Appendix ASS](paper/skylitpoint.tex) uses [the ternary grid for actual volumes](Ternary/SkylitPointCount.lean) and [splits those volumes by a region](Ternary/SkylitPointPositive.lean).

[Appendix ASR](paper/skylitdark.tex) passes [from visibility to safety](Ternary/SkylitDarkOne.lean) and [charges the enclosed windows](Ternary/SkylitDarkCharge.lean).

[Appendix ASQ](paper/skylitinside.tex) identifies [the recursive count on the original list](Ternary/SkylitInsideLists.lean) and [establishes the summation rules](Ternary/SkylitInsideLinear.lean).

[Appendix ASP](paper/skylitsum.tex) describes [the point set of a window](Ternary/SkylitSumCube.lean) and proves [the enclosure test](Ternary/SkylitSumTest.lean).

[Appendix ASO](paper/skylitregion.tex) counts [contained windows recursively](Ternary/SkylitRegionVolume.lean) and bounds [how many windows meet an arbitrary region](Ternary/SkylitRegionLower.lean).

[Appendix ASN](paper/skylitcore.tex) takes [the intersection of the sections](Ternary/SkylitCoreCommon.lean) and [dualizes the joint rank bounds](Ternary/SkylitCoreDimension.lean).

[Appendix ASM](paper/terndelete.tex) prices [both types of errors after free perturbations](Ternary/TernDeleteCost.lean) and [gives the simultaneous threshold](Ternary/TernDeleteThreshold.lean).

[Appendix ASL](paper/ternunion.tex) extends [the empty-region estimate](Ternary/TernUnionAllowance.lean) to [the full repair inequality](Ternary/TernUnionRanks.lean).

[Appendix ASK](paper/ternedge.tex) allows [arbitrary doubled boxes](Ternary/TernEdgeMask.lean) to [pay for another binary correction](Ternary/TernEdgeAllow.lean).

[Appendix ASJ](paper/ternsign.tex) combines [a defect with any line-even perturbation](Ternary/TernSignPerturb.lean) and [forces a rank cost on the remaining errors](Ternary/TernSignObstruction.lean).

[Appendix ASI](paper/terneven.tex) defines [both defect patterns](Ternary/TernEvenDisagree.lean) and [checks their actual incidence tests](Ternary/TernEvenOwners.lean).

[Appendix ASH](paper/ternodd.tex) recognizes [negative incidences](Ternary/TernOddNegative.lean) and [extracts owner agreement](Ternary/TernOddSum.lean).

[Appendix ASG](paper/terntrace.tex) checks [line parity after restriction](Ternary/TernTraceLines.lean) and [visibility of all line-even fields](Ternary/TernTracePhysical.lean).

[Appendix ASF](paper/ternlabel.tex) uses [closure of the probes](Ternary/TernLabelAdd.lean) to allow [all occurrence switches](Ternary/TernLabelSwitch.lean).

[Appendix ASE](paper/terncross.tex) handles [an empty probe](Ternary/TernCrossSmall.lean) and prices [an arbitrary exception region](Ternary/TernCrossRepair.lean).

[Appendix ASD](paper/terndrift.tex) turns [the two weights into dimension bounds](Ternary/TernDriftBound.lean) and takes [the sharper correction](Ternary/TernDriftCombine.lean).

[Appendix ASC](paper/terntest.tex) identifies [the all-pair terms](Ternary/TernTestPair.lean) and [computes their opposite corrections](Ternary/TernTestBooks.lean).

[Appendix ASB](paper/ternwire.tex) separates [the rows by star parity](Ternary/TernWireRows.lean) before [summing occurrence costs](Ternary/TernWireBudget.lean).

[Appendix ASA](paper/ternmeasure.tex) relates [the parity of the mark count](Ternary/TernMeasureCount.lean) to [the two-mark tariff](Ternary/TernMeasurePay.lean).

[Appendix ARZ](paper/ternshift.tex) forms [the signed half sum](Ternary/TernShiftSum.lean) and proves [its support is visible](Ternary/TernShiftRegion.lean).

[Appendix ARY](paper/ternflux.tex) factors [a single window sum](Ternary/TernFluxFactor.lean) to prove [vanishing modulo four off the marks](Ternary/TernFluxSilence.lean).

[Appendix ARX](paper/ternwave.tex) chooses [an orientation on each side](Ternary/TernWaveSides.lean) and [multiplies the signed indicators](Ternary/TernWaveBox.lean).

[Appendix ARW](paper/ternphase.tex) checks [addition at half the modulus](Ternary/TernPhaseBit.lean) and [commutation with a window read](Ternary/TernPhaseWindow.lean).

[Appendix ARV](paper/ternvolt.tex) defines [integer window sums](Ternary/TernVoltIntegral.lean) and proves [the two linearity identities](Ternary/TernVoltLinear.lean).

[Appendix ARU](paper/sereinlink.tex) passes from [triangles in every class](Ternary/SereinLinkClasses.lean) to [the uniform pressure obstruction in one light class](Ternary/SereinLinkPressure.lean).

[Appendix ART](paper/sereintrap.tex) checks [eleven factors by integer arithmetic](Ternary/SereinTrapUniform.lean) and [removes the denominators](Ternary/SereinTrapFraction.lean).

[Appendix ARS](paper/sereingood.tex) bounds [the next factor](Ternary/SereinGoodStep.lean) and [propagates a discounted product estimate](Ternary/SereinGoodTail.lean).

[Appendix ARR](paper/sereincombo.tex) transfers [the frame score to a table](Ternary/SereinComboScore.lean) and [guarantees the same good lines in every class](Ternary/SereinComboBook.lean).

[Appendix ARQ](paper/sereindelta.tex) converts [balanced periods](Ternary/SereinDeltaBalanced.lean) into [unit counts in the projected table](Ternary/SereinDeltaThin.lean).

[Appendix ARP](paper/sereinsmall.tex) proves [the exchange of two summands](Ternary/SereinSmallSwap.lean) and [finds an actual period for every surviving combination](Ternary/SereinSmallPeriod.lean).

[Appendix ARO](paper/sereindrop.tex) checks [deletion of a column](Ternary/SereinDropDelete.lean) and [identifies every projected bit with a label difference](Ternary/SereinDropDifference.lean).

[Appendix ARN](paper/sereintable.tex) defines [the two label words](Ternary/SereinTableLabel.lean) and [realizes the successive frames by actual columns](Ternary/SereinTableRealize.lean).

[Appendix ARM](paper/sereinchoice.tex) constructs [the projection on each line](Ternary/SereinChoiceTest.lean) and [applies the product theorem to the entire family](Ternary/SereinChoiceFrame.lean).

[Appendix ARL](paper/sereinremove.tex) relates [deletion and zero insertion](Ternary/SereinRemovePad.lean) by [adjointness of the two operations](Ternary/SereinRemoveAdjoint.lean).

[Appendix ARK](paper/sereinspread.tex) uses [a preimage translation](Ternary/SereinSpreadEqual.lean) to [compute the kernel size of a surjective test](Ternary/SereinSpreadFibres.lean).

[Appendix ARJ](paper/sereinpair.tex) defines [three local readings](Ternary/SereinPairStripe.lean) and [constructs a detecting partner with zero reading](Ternary/SereinPairPartner.lean).

[Appendix ARI](paper/sereinorth.tex) starts with [the empty frame](Ternary/SereinOrthStart.lean) and [iterates the simultaneous test bound](Ternary/SereinOrthProduct.lean).

[Appendix ARH](paper/sereinclean.tex) defines [a single joint score](Ternary/SereinCleanTests.lean) and [selects the next row by averaging](Ternary/SereinCleanNext.lean).

[Appendix ARG](paper/sereincounted.tex) restricts [averaging to the admissible rows](Ternary/SereinCountedPick.lean) and [bounds survival for each test](Ternary/SereinCountedLine.lean).

[Appendix ARF](paper/sereinbalance.tex) introduces [the normalized prices](Ternary/SereinBalanceScale.lean) and [proves both counts at the common scale](Ternary/SereinBalanceCounts.lean).

[Appendix ARE](paper/sereinaverage.tex) extends [an independent frame by one row](Ternary/SereinAverageAdjoin.lean) while [preserving isotropy and the surviving tests](Ternary/SereinAveragePreserve.lean).

[Appendix ARD](paper/sereincount.tex) counts [independent extensions](Ternary/SereinCountRows.lean) and [extensions preserving a good test](Ternary/SereinCountRetain.lean).

[Appendix ARC](paper/sereindual.tex) computes [point masses](Ternary/SereinDualPoint.lean) and [counts the two images without repetitions](Ternary/SereinDualImage.lean).

[Appendix ARB](paper/sereintail.tex) uses [a partner in the kernel](Ternary/SereinTailProbe.lean) to [count all projected collisions](Ternary/SereinTailCollisions.lean).

[Appendix ARA](paper/sereinentry.tex) takes [an isotropic frame](Ternary/SereinEntryFrame.lean) and [counts its allowed orthogonal space](Ternary/SereinEntryPrice.lean).

[Appendix AQZ](paper/sereinslice.tex) compares [a single functional](Ternary/SereinSliceRows.lean) with [its weighted common kernel count](Ternary/SereinSliceKernel.lean).

[Appendix AQY](paper/sereinangle.tex) proves [weighted bit cancellation](Ternary/SereinAngleFlip.lean) and [a two-way counting identity](Ternary/SereinAngleDouble.lean).

[Appendix AQX](paper/sereinform.tex) constructs [an alternating pairing](Ternary/SereinFormBinary.lean) with [detection and translation rules](Ternary/SereinFormTranslations.lean).

[Appendix AQW](paper/sereinword.tex) defines [binary row tests](Ternary/SereinWordInner.lean) and proves [separation by one bit](Ternary/SereinWordDetect.lean).

[Appendix AQV](paper/ibisgoal.tex) forces [a unique all-pair box at positive equality](Ternary/IbisGoalUnique.lean) and [characterizes representative bases in a double cover](Ternary/IbisGoalDouble.lean).

[Appendix AQU](paper/ibisgain.tex) computes [the all-pair deletion margin](Ternary/IbisGainMargin.lean) and [isolates the one-occurrence exception](Ternary/IbisGainUnit.lean).

[Appendix AQT](paper/ibisbalance.tex) constructs [a worst deletion](Ternary/IbisBalanceRemoval.lean) and [proves necessity as well as sufficiency](Ternary/IbisBalanceWorst.lean).

[Appendix AQS](paper/ibislevel.tex) establishes [a simultaneous reserve](Ternary/IbisLevelSlack.lean) and [allows deletions at arbitrary positions](Ternary/IbisLevelDelete.lean).

[Appendix AQR](paper/ibistotal.tex) proves [unavoidability for every all-pair box](Ternary/IbisTotalUniversal.lean) and [a strict joint saving](Ternary/IbisTotalPrice.lean).

[Appendix AQQ](paper/ibismixture.tex) rounds [the support budget](Ternary/IbisMixtureBudget.lean) and [saves at least one reading when omitted boxes overlap](Ternary/IbisMixtureSupplement.lean).

[Appendix AQP](paper/ibiscontract.tex) tracks [permutations and concatenation](Ternary/IbisContractAppend.lean) and [prices an omitted list together](Ternary/IbisContractCharge.lean).

[Appendix AQO](paper/ibissupport.tex) locates [all the representatives inside the support](Ternary/IbisSupportInside.lean) and [constructs their basis for every odd region](Ternary/IbisSupportTransversal.lean).

[Appendix AQN](paper/ibissum.tex) computes [the exact contact fee](Ternary/IbisSumMeeting.lean) and [preserves odd coverage under restriction](Ternary/IbisSumRestriction.lean).

[Appendix AQM](paper/ibispoint.tex) passes [from cuts to supports](Ternary/IbisPointDual.lean) and [proves the exact basis criterion](Ternary/IbisPointBasis.lean).

[Appendix AQL](paper/ibissharp.tex) relates [determination to full rank](Ternary/IbisSharpDetermine.lean) and [thins choices without reusing occurrences](Ternary/IbisSharpThin.lean).

[Appendix AQK](paper/ibisequal.tex) bounds [each choice by every cut](Ternary/IbisEqualUpper.lean) and [attains equality with a minimizing cut](Ternary/IbisEqualMinimax.lean).

[Appendix AQJ](paper/ibiscases.tex) gives [the one-occurrence decision](Ternary/IbisCasesOne.lean) and [inductively constructs a choice](Ternary/IbisCasesChoices.lean).

[Appendix AQI](paper/ibiscriterion.tex) shows [deficient cuts are closed under union](Ternary/IbisCriterionGate.lean) and [chooses a common escape point](Ternary/IbisCriterionAvoid.lean).

[Appendix AQH](paper/ibismasks.tex) prices [occurrences outside a cut](Ternary/IbisMasksPrice.lean) and [proves submodularity](Ternary/IbisMasksUncross.lean).

[Appendix AQG](paper/ibistilt.tex) develops [the set operations](Ternary/IbisTiltCuts.lean) and [rank uncrossing](Ternary/IbisTiltSubmodular.lean).

[Appendix AQF](paper/ibispartition.tex) proves [window rigidity](Ternary/IbisPartitionMarks.lean) and [the resulting partition property](Ternary/IbisPartitionPoint.lean).

[Appendix AQE](paper/ibiscylinder.tex) counts [simultaneous marks exactly](Ternary/IbisCylinderEntry.lean) and [excludes cancellation at equality](Ternary/IbisCylinderSeparation.lean).

[Appendix AQD](paper/ibisprojection.tex) proves [the dimension bound](Ternary/IbisProjectionBound.lean) and [necessary conditions for equality](Ternary/IbisProjectionEquality.lean).

[Appendix AQC](paper/ibiswhole.tex) connects [odd coverage](Ternary/IbisWholeParity.lean) to [two list prices](Ternary/IbisWholeCost.lean).

[Appendix AQB](paper/ibisexterior.tex) computes [the total cost](Ternary/IbisExteriorTotal.lean) and [characterizes the split](Ternary/IbisExteriorEqual.lean).

[Appendix AQA](paper/ibisspan.tex) determines [the parity projection](Ternary/IbisSpanShape.lean) and [the two transitions](Ternary/IbisSpanWeights.lean).

[Appendix APZ](paper/ibisbound.tex) introduces [Boolean box indicators](Ternary/IbisBoundBoxes.lean) and [splits them into slices](Ternary/IbisBoundBranch.lean).

[Appendix APY](paper/ibisstrict.tex) duals [the two star-parity estimates](Ternary/IbisStrictLower.lean) and [obtains a strict integer obstruction](Ternary/IbisStrictIntegral.lean).

[Appendix APX](paper/ibisfour.tex) identifies [independence over a complementary basis](Ternary/IbisFourCodimension.lean) and [exhibits a supported basis](Ternary/IbisFourExtrema.lean).

[Appendix APW](paper/ibisproper.tex) closes [the even induction](Ternary/IbisProperStep.lean) and [proves three rank bounds for arbitrary regions](Ternary/IbisProperEstimates.lean).

[Appendix APV](paper/ibislayers.tex) allows [only one full layer below full rank](Ternary/IbisLayersOne.lean) and [uses the union budget on the odd term](Ternary/IbisLayersEven.lean).

[Appendix APU](paper/ibisjoint.tex) settles [the ordinary cases](Ternary/IbisJointOrdinary.lean) and [pays for the exceptional even contribution in the odd sum](Ternary/IbisJointOdd.lean).

[Appendix APT](paper/ibislimit.tex) records [the two target inequalities](Ternary/IbisLimitPrices.lean) and [scales the available gains](Ternary/IbisLimitScale.lean).

[Appendix APS](paper/ibisminimum.tex) bounds [both minimum weights](Ternary/IbisMinimumNonempty.lean) and [saves a unit off the whole cube](Ternary/IbisMinimumProper.lean).

[Appendix APR](paper/ibisnonzero.tex) finds [a nonempty ordinary slice](Ternary/IbisNonzeroLive.lean) and [splits according to a second one](Ternary/IbisNonzeroBranches.lean).

[Appendix APQ](paper/ibiscomplement.tex) partitions [the window totals](Ternary/IbisComplementPartition.lean) and [reserves one unit in the odd ceiling](Ternary/IbisComplementCeiling.lean).

[Appendix APP](paper/ibisparity.tex) compares [individual parity bits](Ternary/IbisParityOdd.lean) and [sums over either class separately](Ternary/IbisParitySum.lean).

[Appendix APO](paper/ibiscount.tex) checks [distinct windows](Ternary/IbisCountUnique.lean) and [recovers the recursive weights](Ternary/IbisCountWeights.lean).

[Appendix APN](paper/ibiswindow.tex) enumerates [the four possible window heads](Ternary/IbisWindowEnumerate.lean) and [sums their exact charges](Ternary/IbisWindowCharge.lean).

[Appendix APM](paper/ibissettle.tex) reads [individual ternary windows](Ternary/IbisSettleWindows.lean) and [moves a star to the projected data](Ternary/IbisSettleRead.lean).

[Appendix APL](paper/ibiswide.tex) uses [the four-branch weight recurrence](Ternary/IbisWideWeights.lean) and [evaluates both endpoints](Ternary/IbisWideStep.lean).

[Appendix APK](paper/ibisslice.tex) tracks [complementary slices](Ternary/IbisSliceBoolean.lean) and [the effect on the parity projection](Ternary/IbisSliceTrace.lean).

[Appendix APJ](paper/ibisrange.tex) forces [every pair union to span](Ternary/IbisRangeComplete.lean) and [gains one unit at a full parity projection](Ternary/IbisRangeStrict.lean).

[Appendix API](paper/ibisthree.tex) defines [the actual and parity projections](Ternary/IbisThreeLayers.lean) and [controls their ranks with all three slices](Ternary/IbisThreeCombined.lean).

[Appendix APH](paper/ibislift.tex) chooses [a layer where each point occurs](Ternary/IbisLiftAssign.lean) and [prices a slice together with the other union](Ternary/IbisLiftPrice.lean).

[Appendix APG](paper/ibishead.tex) allows [a different head on each query](Ternary/IbisHeadVary.lean) and [retains independent witnesses on a fixed layer](Ternary/IbisHeadFree.lean).

[Appendix APF](paper/ibiscarry.tex) commutes [tail restriction with coordinate updates](Ternary/IbisCarrySplit.lean) and [lifts a field to two layers](Ternary/IbisCarryField.lean).

[Appendix APE](paper/ibisunion.tex) glues [two lists at their common tail](Ternary/IbisUnionGlue.lean) and [proves the three-set rank inequality](Ternary/IbisUnionRank.lean).

[Appendix APD](paper/ibisaugment.tex) extends [any fixed free tail](Ternary/IbisAugmentGreedy.lean) to [a basis of a union](Ternary/IbisAugmentBasis.lean).

[Appendix APC](paper/ibisorder.tex) compares [the two sets with their union](Ternary/IbisOrderCover.lean) and [rules out simultaneous rank loss in a cover](Ternary/IbisOrderIntersection.lean).

[Appendix APB](paper/ibisprice.tex) compares rank with [independent and determining lists](Ternary/IbisPriceBounds.lean) and [detects rank loss by a field](Ternary/IbisPriceWhole.lean).

[Appendix APA](paper/ibisregion.tex) allows [arbitrary binary regions](Ternary/IbisRegionReadings.lean) and [defines rank by basis size](Ternary/IbisRegionBasis.lean).

[Appendix AOZ](paper/tracemarginal.tex) relates [two residual ranks to common missed points](Ternary/TraceMarginalIntersection.lean) and [forces a full rank in the absence of gaps](Ternary/TraceMarginalTogether.lean).

[Appendix AOY](paper/traceexchange.tex) prices [a compressed list of joint contacts](Ternary/TraceExchangePrice.lean) and [imposes both directional inequalities](Ternary/TraceExchangeSymmetry.lean).

[Appendix AOX](paper/tracetwin.tex) tracks [two pairs of owners at once](Ternary/TraceTwinJoint.lean) and [lower bounds every sealed row](Ternary/TraceTwinRows.lean).

[Appendix AOW](paper/traceoracle.tex) bounds [each column by two](Ternary/TraceOracleCap.lean) and [retains unused capacity](Ternary/TraceOracleRefund.lean).

[Appendix AOV](paper/traceplane.tex) counts [rows of actual incidences](Ternary/TracePlaneRows.lean) and [inserts a column at a time](Ternary/TracePlaneCount.lean).

[Appendix AOU](paper/tracejoin.tex) permits [one representative per physical contact](Ternary/TraceJoinRead.lean) and [counts only represented pairs](Ternary/TraceJoinFace.lean).

[Appendix AOT](paper/traceresidual.tex) bounds [every forest over the exterior](Ternary/TraceResidualBase.lean) and [attains the bound on every test box](Ternary/TraceResidualTree.lean).

[Appendix AOS](paper/tracedrop.tex) preserves [all connectivity relations](Ternary/TraceDropClasses.lean) and [counts the rank gain](Ternary/TraceDropCount.lean).

[Appendix AOR](paper/tracegrowth.tex) relates [forests to relative fields](Ternary/TraceGrowthRelation.lean) and [prunes the supplied list](Ternary/TraceGrowthSelection.lean).

[Appendix AOQ](paper/tracejoint.tex) characterizes [totality by connectivity](Ternary/TraceJointConnection.lean) and [forces connectivity on each test box](Ternary/TraceJointGrid.lean).

[Appendix AOP](paper/traceadded.tex) counts [the independent completing sites](Ternary/TraceAddedDimension.lean) and [evaluates the rank of every enlarged region](Ternary/TraceAddedExtrema.lean).

[Appendix AOO](paper/tracechart.tex) completes [all relative data](Ternary/TraceChartFinish.lean) by [a star of independent contacts](Ternary/TraceChartIndependent.lean).

[Appendix AON](paper/traceclass.tex) selects [the nonroot representatives](Ternary/TraceClassSelect.lean) and [propagates their values](Ternary/TraceClassChart.lean).

[Appendix AOM](paper/tracerooted.tex) selects [a free determining sample](Ternary/TraceRootedPrune.lean) and [compares lengths under local implication](Ternary/TraceRootedSize.lean).

[Appendix AOL](paper/traceforest.tex) converts [determination into a nullspace test](Ternary/TraceForestReadings.lean) and [identifies exactly the free extensions](Ternary/TraceForestIndependence.lean).

[Appendix AOK](paper/tracereach.tex) tests [a fresh observation](Ternary/TraceReachFresh.lean) and [defines forests by successive joins](Ternary/TraceReachJoin.lean).

[Appendix AOJ](paper/tracemarker.tex) constructs [a separating component bit](Ternary/TraceMarkerBit.lean) and [proves both directions of the path test](Ternary/TraceMarkerCriterion.lean).

[Appendix AOI](paper/tracepathway.tex) describes [the relative nullspace](Ternary/TracePathwaySpace.lean) and [marks a single component](Ternary/TracePathwayMark.lean).

[Appendix AOH](paper/tracegraph.tex) builds [the observation graph](Ternary/TraceGraphEdges.lean) and [identifies the null conditions on its labels](Ternary/TraceGraphLabels.lean).

[Appendix AOG](paper/tracerank.tex) derives [an exact budget for residual observations](Ternary/TraceRankBudget.lean) and [transfers it to unrestricted original covers](Ternary/TraceRankOriginal.lean).

[Appendix AOF](paper/tracevolume.tex) defines [a residual measurement number](Ternary/TraceVolumeRegion.lean) and [evaluates it in the completed cover](Ternary/TraceVolumeExact.lean).

[Appendix AOE](paper/tracestar.tex) separates [the list without deletion](Ternary/TraceStarSplit.lean) and [assigns an index to each occurrence](Ternary/TraceStarEnumerate.lean).

[Appendix AOD](paper/tracebind.tex) deduces [the thinness hypothesis](Ternary/TraceBindIndex.lean) and [identifies the actual residual support](Ternary/TraceBindRest.lean).

[Appendix AOC](paper/traceslot.tex) counts [individual owners with their indices](Ternary/TraceSlotOwners.lean) and [uses the two-entry bound](Ternary/TraceSlotTwo.lean).

[Appendix AOB](paper/tracepoint.tex) converts [function coordinates to words](Ternary/TracePointWords.lean) and [matches actual hit values](Ternary/TracePointHit.lean).

[Appendix AOA](paper/traceresult.tex) uses [an extra observation as a strict witness](Ternary/TraceResultStrict.lean) to [recover the sealed union](Ternary/TraceResultHull.lean).

[Appendix ANZ](paper/traceboard.tex) compares [two unrelated index sets](Ternary/TraceBoardNested.lean) and [obtains a support invariant](Ternary/TraceBoardTariff.lean).

[Appendix ANY](paper/tracespace.tex) attains [the exact exterior count](Ternary/TraceSpaceRank.lean) and [both measurement extrema simultaneously](Ternary/TraceSpaceMinimum.lean).

[Appendix ANX](paper/tracelink.tex) prices [every scheme reading the exterior](Ternary/TraceLinkNeed.lean) against [every independent exterior list](Ternary/TraceLinkSupply.lean).

[Appendix ANW](paper/tracecount.tex) counts [the erased key](Ternary/TraceCountCardCount.lean) and [separates out the empty case](Ternary/TraceCountBoundary.lean).

[Appendix ANV](paper/tracecases.tex) exhibits [a separate pivot at each site](Ternary/TraceCasesSeparation.lean) and [keeps all original witnesses valid](Ternary/TraceCasesFree.lean).

[Appendix ANU](paper/traceweights.tex) zeros [every rooted coefficient](Ternary/TraceWeightsLabels.lean) and [completes any exterior scheme](Ternary/TraceWeightsTotal.lean).

[Appendix ANT](paper/tracebasis.tex) filters [the nonroot sealed indices](Ternary/TraceBasisKeys.lean) and [assigns an actual measuring point to each](Ternary/TraceBasisSites.lean).

[Appendix ANS](paper/tracespan.tex) establishes [the ambient measurement count](Ternary/TraceSpanBounds.lean) and [selects free exterior readings](Ternary/TraceSpanOutside.lean).

[Appendix ANR](paper/tracecode.tex) reduces [the number of third letters](Ternary/TraceCodeLower.lean) to [recover the entire field](Ternary/TraceCodeRecover.lean).

[Appendix ANQ](paper/traceedge.tex) uses [a single pair box](Ternary/TraceEdgeIsolate.lean) to [isolate each binary measurement](Ternary/TraceEdgeFree.lean).

[Appendix ANP](paper/tracering.tex) identifies [the binary points](Ternary/TraceRingBinary.lean) and [retains a full enumeration for selection](Ternary/TraceRingFull.lean).

[Appendix ANO](paper/traceshell.tex) builds [the binary seed](Ternary/TraceShellGrow.lean) and [checks distinctness after each extension](Ternary/TraceShellDistinct.lean).

[Appendix ANN](paper/tracelone.tex) uses [backward selection](Ternary/TraceLonePrune.lean) to [shorten a total collection](Ternary/TraceLoneOrder.lean).

[Appendix ANM](paper/tracefield.tex) bounds [the loss at one point](Ternary/TraceFieldLoss.lean) and [compares any two certificates](Ternary/TraceFieldComparison.lean).

[Appendix ANL](paper/tracelist.tex) introduces [triangular witnesses](Ternary/TraceListSignals.lean) and [adjusts them under restriction](Ternary/TraceListRestrict.lean).

[Appendix ANK](paper/traceeven.tex) normalizes [the distinguished root](Ternary/TraceEvenAnchor.lean) and [gives mutually inverse binary coordinates](Ternary/TraceEvenBasis.lean).

[Appendix ANJ](paper/tracecut.tex) proves [uniqueness in the presence of a single point](Ternary/TraceCutUnique.lean) and [the other case up to complementation](Ternary/TraceCutTwins.lean).

[Appendix ANI](paper/tracelabel.tex) characterizes [allowed weights](Ternary/TraceLabelAllowed.lean) and [the space generated by sealed boxes](Ternary/TraceLabelSpan.lean).

[Appendix ANH](paper/tracetriangle.tex) intersects [two putative nonzero errors](Ternary/TraceTriangleDichotomy.lean) to give [one global representation](Ternary/TraceTriangleRepresent.lean).

[Appendix ANG](paper/tracebreak.tex) uses [complementary weights](Ternary/TraceBreakOpposite.lean) to obtain [two disjoint error sets](Ternary/TraceBreakErrors.lean).

[Appendix ANF](paper/tracechord.tex) checks [both index orders](Ternary/TraceChordTwo.lean) to [evaluate the sum at every multiplicity](Ternary/TraceChordCases.lean).

[Appendix ANE](paper/tracedefect.tex) forms [a weighted sum](Ternary/TraceDefectSum.lean) and [evaluates the first two cases](Ternary/TraceDefectOne.lean).

[Appendix AND](paper/tracesplit.tex) checks [one all-pair box](Ternary/TraceSplitCells.lean) and [closure under addition](Ternary/TraceSplitParity.lean).

[Appendix ANC](paper/traceface.tex) reads [a rooted cut](Ternary/TraceFaceRoot.lean) on double points and [zero on single points](Ternary/TraceFaceSingle.lean).

[Appendix ANB](paper/tracegate.tex) rotates [a true edge into place](Ternary/TraceGateRotate.lean) and [proves the law on every triangle](Ternary/TraceGateTriangle.lean).

[Appendix ANA](paper/tracemove.tex) cancels [three internal edges](Ternary/TraceMoveJoin.lean) to [handle a marked triangle](Ternary/TraceMoveActive.lean).

[Appendix AMZ](paper/tracetest.tex) constructs [the neighboring occurrence](Ternary/TraceTestPatch.lean) and [reads the three edge values](Ternary/TraceTestRim.lean).

[Appendix AMY](paper/traceside.tex) uses [entry at a neighbor](Ternary/TraceSideEntry.lean) to [find a joint third occurrence](Ternary/TraceSideThird.lean).

[Appendix AMX](paper/traceseal.tex) counts [three-letter coordinates](Ternary/TraceSealMeasure.lean) and [decreases both new measures](Ternary/TraceSealShrink.lean).

[Appendix AMW](paper/tracepath.tex) proves [constancy on the whole intersection](Ternary/TracePathFaces.lean) and [defines the symmetric edge labels](Ternary/TracePathLinks.lean).

[Appendix AMV](paper/tracepair.tex) finds [an empty position](Ternary/TracePairEmpty.lean) and [compares two values on the same line](Ternary/TracePairSwitch.lean).

[Appendix AMU](paper/traceband.tex) imposes [the multiplicity cap](Ternary/TraceBandThin.lean) and [forces an omission on entry](Ternary/TraceBandThird.lean).

[Appendix AMT](paper/tracecross.tex) chooses [one letter at a time](Ternary/TraceCrossChoice.lean) to [minimize the conflicts with a third word](Ternary/TraceCrossPoint.lean).

[Appendix AMS](paper/tracemeet.tex) combines [an intersection in one coordinate](Ternary/TraceMeetLetters.lean) with [minimum distance](Ternary/TraceMeetIntersection.lean).

[Appendix AMR](paper/traceturn.tex) uses [strict inclusion of index sets](Ternary/TraceTurnCounting.lean) to [reduce Hamming distance](Ternary/TraceTurnDistance.lean).

[Appendix AMQ](paper/traceline.tex) introduces [indexed ternary points](Ternary/TraceLinePoints.lean) and [line-even functions](Ternary/TraceLineParity.lean).

[Appendix AMP](paper/deltabook.tex) proves [all subunit powers](Ternary/DeltaBookPowers.lean) with [actual covers in every dimension](Ternary/DeltaBookCovers.lean).

[Appendix AMO](paper/deltapatch.tex) chooses [an explicit height](Ternary/DeltaPatchHeight.lean) to guarantee [the integer power separation](Ternary/DeltaPatchGap.lean).

[Appendix AMN](paper/deltascore.tex) builds [a room retaining every output](Ternary/DeltaScoreRoom.lean) and [applies the power criterion](Ternary/DeltaScoreRate.lean).

[Appendix AMM](paper/deltagraft.tex) turns [one row into the next](Ternary/DeltaGraftUniform.lean) and [iterates from dimension zero](Ternary/DeltaGraftInduct.lean).

[Appendix AML](paper/deltafield.tex) records [the two depths](Ternary/DeltaFieldState.lean) and proves [the iteration on a whole row](Ternary/DeltaFieldStep.lean).

[Appendix AMK](paper/deltachild.tex) pairs [the two insertions](Ternary/DeltaChildTwins.lean) with [the closed trade](Ternary/DeltaChildTrade.lean).

[Appendix AMJ](paper/deltalist.tex) extracts [the spare cells](Ternary/DeltaListReserve.lean) and proves [the exact doubled tally](Ternary/DeltaListCost.lean).

[Appendix AMI](paper/deltamaps.tex) checks [separation in the new zones](Ternary/DeltaMapsNew.lean) and [the carried lists](Ternary/DeltaMapsLists.lean).

[Appendix AMH](paper/deltabeam.tex) defines [regularity](Ternary/DeltaBeamRegular.lean) and [a common signal on both rows](Ternary/DeltaBeamSignal.lean).

[Appendix AMG](paper/deltaentry.tex) keeps [unselected zones](Ternary/DeltaEntryCarry.lean) and gives both children [a shared enlarged zone](Ternary/DeltaEntryPair.lean).

[Appendix AMF](paper/deltaunits.tex) constructs [the adaptive partition](Ternary/DeltaUnitsFloor.lean) and preserves [the pivot](Ternary/DeltaUnitsPivot.lean).

[Appendix AME](paper/deltashift.tex) uses [two separate rows](Ternary/DeltaShiftRows.lean) to [assemble one partition](Ternary/DeltaShiftAnchor.lean).

[Appendix AMD](paper/deltaroots.tex) identifies [the three pair sides](Ternary/DeltaRootsFaces.lean) and [the tally on a lifted slice](Ternary/DeltaRootsCopies.lean).

[Appendix AMC](paper/reefladder.tex) checks [the sharper power comparison](Ternary/ReefLadderExact.lean) and constructs [actual double-cover witnesses](Ternary/ReefLadderUpper.lean).

[Appendix AMB](paper/reefbound.tex) converts [the power bound](Ternary/ReefBoundPower.lean) into [vanishing normalized square excess](Ternary/ReefBoundTail.lean).

[Appendix AMA](paper/reefproof.tex) proves [a room criterion](Ternary/ReefProofCriterion.lean) and [an exponent greater than one half](Ternary/ReefProofBetter.lean).

[Appendix ALZ](paper/reefcompact.tex) selects [a height](Ternary/ReefCompactSelect.lean) and [eliminates it by integer powers](Ternary/ReefCompactEliminate.lean).

[Appendix ALY](paper/reefmatrix.tex) proves [all dimensions above each threshold](Ternary/ReefMatrixLadder.lean) and [geometric bracketing](Ternary/ReefMatrixLocate.lean).

[Appendix ALX](paper/reeftest.tex) bounds [the cost of repetition](Ternary/ReefTestBudget.lean) and [preserves the preceding scale](Ternary/ReefTestScale.lean).

[Appendix ALW](paper/reefnotice.tex) repeats [one mixed cover](Ternary/ReefNoticeRepeat.lean) to prove [a one-level improvement](Ternary/ReefNoticeImprove.lean).

[Appendix ALV](paper/reefwindow.tex) maintains [a two-case account](Ternary/ReefWindowAccount.lean) for [actual double covers](Ternary/ReefWindowMove.lean).

[Appendix ALU](paper/reefsignal.tex) proves [stability at the target](Ternary/ReefSignalStable.lean) and [uniform descent above it](Ternary/ReefSignalDrop.lean).

[Appendix ALT](paper/reefpieces.tex) factors [the palette bound](Ternary/ReefPiecesPrice.lean) to obtain [an actual mixed cover at every height](Ternary/ReefPiecesCovers.lean).

[Appendix ALS](paper/reefnumber.tex) selects [one class by its net gain](Ternary/ReefNumberNet.lean) and obtains [two simultaneous prices](Ternary/ReefNumberYield.lean).

[Appendix ALR](paper/reefquota.tex) proves [compatibility with the packing test](Ternary/ReefQuotaSafe.lean) and [realizability of each class](Ternary/ReefQuotaClass.lean).

[Appendix ALQ](paper/reeflabels.tex) maps [the colored family](Ternary/ReefLabelsPlan.lean) to [valid packing data](Ternary/ReefLabelsValid.lean).

[Appendix ALP](paper/reefpair.tex) gives [conflict-free color classes](Ternary/ReefPairColor.lean) with [the same mean and dimension bounds](Ternary/ReefPairTree.lean).

[Appendix ALO](paper/reeflocal.tex) encodes [the three residues](Ternary/ReefLocalShade.lean) and proves [the palette size](Ternary/ReefLocalLimit.lean).

[Appendix ALN](paper/reefmove.tex) proves [certification at all heights](Ternary/ReefMoveCert.lean) and [short residue recovery](Ternary/ReefMoveResidue.lean).

[Appendix ALM](paper/reefexpand.tex) combines [the arrival cases](Ternary/ReefExpandRead.lean) and [iterates all invariants](Ternary/ReefExpandPass.lean).

[Appendix ALL](paper/reefpack.tex) recovers [the parent key](Ternary/ReefPackParent.lean) before [the child key](Ternary/ReefPackChild.lean).

[Appendix ALK](paper/reefpulse.tex) decodes [stationary arrivals](Ternary/ReefPulseStill.lean) and excludes [mixed arrivals](Ternary/ReefPulseMixed.lean).

[Appendix ALJ](paper/reefslots.tex) proves [residue cancellation](Ternary/ReefSlotsCancel.lean) and [the equal-arrival rule](Ternary/ReefSlotsCommon.lean).

[Appendix ALI](paper/braidflow.tex) proves [the new index interval](Ternary/BraidFlowBand.lean) and [propagates the trace](Ternary/BraidFlowMove.lean).

[Appendix ALH](paper/braidsupply.tex) defines [joint potentials](Ternary/BraidSupplyJoin.lean) and derives [the movement equations](Ternary/BraidSupplyIncrements.lean).

[Appendix ALG](paper/braidplan.tex) sets [the initial potentials](Ternary/BraidPlanInitial.lean) and proves [the pending move rule](Ternary/BraidPlanPending.lean).

[Appendix ALF](paper/braidloop.tex) bounds [the new increments](Ternary/BraidLoopCeiling.lean) and [closes a full layer](Ternary/BraidLoopReady.lean).

[Appendix ALE](paper/braidcount.tex) derives [synchronization](Ternary/BraidCountSync.lean) and [the sharp index interval](Ternary/BraidCountShort.lean).

[Appendix ALD](paper/braidsplit.tex) checks [the radix step](Ternary/BraidSplitRadix.lean) and [the partial trace](Ternary/BraidSplitTrace.lean).

[Appendix ALC](paper/braidcover.tex) specifies [the two power limits](Ternary/BraidCoverBounds.lean) and [the full certificate](Ternary/BraidCoverCertificate.lean).

[Appendix ALB](paper/braiddeep.tex) defines [four potentials](Ternary/BraidDeepMeter.lean) and [synchronized increments](Ternary/BraidDeepRead.lean).

[Appendix ALA](paper/braidhold.tex) constructs [exponential mean gain](Ternary/BraidHoldTree.lean) and verifies [the dimension budget](Ternary/BraidHoldDimension.lean).

[Appendix AKZ](paper/braidply.tex) iterates [families of valid rows](Ternary/BraidPlyFamily.lean) and bounds [the remaining queue](Ternary/BraidPlyExpand.lean).

[Appendix AKY](paper/braidlocal.tex) compares [the initial credit](Ternary/BraidLocalStart.lean) to [the realized gain](Ternary/BraidLocalFinish.lean).

[Appendix AKX](paper/braidkeys.tex) defines [credit for pending slots](Ternary/BraidKeysValue.lean) and proves [monotonicity in the mean](Ternary/BraidKeysAverage.lean).

[Appendix AKW](paper/braidbranch.tex) uses [monotonicity of sums](Ternary/BraidBranchSum.lean) to prove [the product average bound](Ternary/BraidBranchGrid.lean).

[Appendix AKV](paper/braidsites.tex) proves [preservation of short moves](Ternary/BraidSitesSignals.lean) and [alignment of surviving slots](Ternary/BraidSitesAlign.lean).

[Appendix AKU](paper/braidtree.tex) counts [new terminal outputs](Ternary/BraidTreeStop.lean) and certifies [the product family](Ternary/BraidTreeValid.lean).

[Appendix AKT](paper/braidfield.tex) tracks [the shorter queue](Ternary/BraidFieldTail.lean) and [the original slot index](Ternary/BraidFieldLocate.lean).

[Appendix AKS](paper/braidroll.tex) proves [reserve disjointness](Ternary/BraidRollDisjoint.lean) and [a move dichotomy](Ternary/BraidRollClassify.lean).

[Appendix AKR](paper/braidbox.tex) verifies [the ordered product lists](Ternary/BraidBoxLists.lean) and [the trade equation](Ternary/BraidBoxPay.lean).

[Appendix AKQ](paper/braidline.tex) describes [the stationary case](Ternary/BraidLineQuiet.lean) and [the expanded reserve](Ternary/BraidLineBranch.lean).

[Appendix AKP](paper/braidroom.tex) proves [the local identity](Ternary/BraidRoomIdentity.lean) and [an open trade substitution](Ternary/BraidRoomOpen.lean).

[Appendix AKO](paper/grovemacro.tex) combines [fixed key labels](Ternary/GroveMacroCode.lean) and [the separated many-root construction](Ternary/GroveMacroParameters.lean).

[Appendix AKN](paper/grovebulk.tex) assembles [the simultaneous entry conditions](Ternary/GroveBulkPortal.lean) from [one room](Ternary/GroveBulkBuild.lean).

[Appendix AKM](paper/groveready.tex) counts [a sublist of keys](Ternary/GroveReadyCount.lean) to establish [the mean branching bound](Ternary/GroveReadyMean.lean).

[Appendix AKL](paper/grovestage.tex) obtains [short increments](Ternary/GroveStageShort.lean) and [alignment at each slot](Ternary/GroveStageAligned.lean).

[Appendix AKK](paper/groveclass.tex) chooses [the row type](Ternary/GroveClassCases.lean) and bounds [the slot count](Ternary/GroveClassChoose.lean).

[Appendix AKJ](paper/grovepath.tex) distinguishes [idle entries](Ternary/GrovePathEntry.lean) and [active entries](Ternary/GrovePathRealize.lean).

[Appendix AKI](paper/grovejoin.tex) isolates [the nonroot inputs](Ternary/GroveJoinTail.lean) and gives [a trade along the line](Ternary/GroveJoinLine.lean).

[Appendix AKH](paper/grovesum.tex) transports both [the zone certificates](Ternary/GroveSumSeat.lean) and [the trade identities](Ternary/GroveSumTrade.lean).

[Appendix AKG](paper/groverule.tex) proves [half-density matching](Ternary/GroveRuleHalf.lean) and [recovery in a common zone](Ternary/GroveRuleDecode.lean).

[Appendix AKF](paper/groveextend.tex) proves [an absolute density increment](Ternary/GroveExtendDensity.lean) and [a finite iteration](Ternary/GroveExtendNext.lean).

[Appendix AKE](paper/grovepoint.tex) merges [labelled slices](Ternary/GrovePointVertical.lean) with [transverse lines](Ternary/GrovePointHorizontal.lean).

[Appendix AKD](paper/groveinsert.tex) bounds [both budgets](Ternary/GroveInsertBounds.lean) and [iterates over the labels](Ternary/GroveInsertInduct.lean).

[Appendix AKC](paper/groveforest.tex) multiplies [the spare sets](Ternary/GroveForestVacant.lean) and counts [the new stack](Ternary/GroveForestMerge.lean).

[Appendix AKB](paper/groveecho.tex) adds [a separate layer](Ternary/GroveEchoLayer.lean) and checks [all columns together](Ternary/GroveEchoColumn.lean).

[Appendix AKA](paper/grovelive.tex) lifts [the old rows](Ternary/GroveLivePrior.lean) with [injective reassociation](Ternary/GroveLiveSeparate.lean).

[Appendix AJZ](paper/groveread.tex) specifies [diagonal exclusion](Ternary/GroveReadTagged.lean) and [the empty stack](Ternary/GroveReadEmpty.lean).

[Appendix AJY](paper/grovelabels.tex) combines [common increments](Ternary/GroveLabelsShift.lean) with [columnwise injectivity](Ternary/GroveLabelsMatch.lean).

[Appendix AJX](paper/grovespine.tex) proves [image uniqueness](Ternary/GroveSpineImage.lean) and [complement counting](Ternary/GroveSpineRest.lean).

[Appendix AJW](paper/groveroot.tex) extends a slice by [a left key](Ternary/GroveRootLeft.lean) or [a right key](Ternary/GroveRootRight.lean).

[Appendix AJV](paper/groveseed.tex) defines [physical slices](Ternary/GroveSeedSlice.lean) and proves [composition](Ternary/GroveSeedCompose.lean).

[Appendix AJU](paper/forksolution.tex) verifies [integer parameters](Ternary/ForkSolutionParameters.lean) and constructs [a separated room](Ternary/ForkSolutionBlock.lean).

[Appendix AJT](paper/forkproof.tex) uses [clipping](Ternary/ForkProofClip.lean) to build a [room with terminal boxes](Ternary/ForkProofRoom.lean).

[Appendix AJS](paper/forkunit.tex) uses [the total weight](Ternary/ForkUnitLight.lean) to select a [permuted prefix](Ternary/ForkUnitQuota.lean).

[Appendix AJR](paper/forkparts.tex) verifies [the common residues](Ternary/ForkPartsResidues.lean) and [the strict power inequality](Ternary/ForkPartsIteration.lean).

[Appendix AJQ](paper/forkkernel.tex) constructs [extraction certificates](Ternary/ForkKernelSplit.lean) for [the five zones](Ternary/ForkKernelZones.lean).

[Appendix AJP](paper/forkblend.tex) checks [all eight cells](Ternary/ForkBlendEight.lean) and the [five children with masks](Ternary/ForkBlendFive.lean).

[Appendix AJO](paper/forkadd.tex) uses [queue induction](Ternary/ForkAddClose.lean) to obtain [all powers](Ternary/ForkAddMultiply.lean).

[Appendix AJN](paper/forkstocks.tex) introduces [stages](Ternary/ForkStocksStage.lean) and verifies the [one-seat transition](Ternary/ForkStocksStep.lean).

[Appendix AJM](paper/forkbudget.tex) identifies the [box list](Ternary/ForkBudgetGraft.lean) and proves [budget invariance](Ternary/ForkBudgetInvariant.lean).

[Appendix AJL](paper/forkmoves.tex) checks [local multiplicity](Ternary/ForkMovesArithmetic.lean) and constructs the [replacement](Ternary/ForkMovesReplace.lean).

[Appendix AJK](paper/forkroutes.tex) keeps [fixed rows](Ternary/ForkRoutesFlat.lean) and appends the [expanded row](Ternary/ForkRoutesExpand.lean).

[Appendix AJJ](paper/forkregion.tex) proves [decodability](Ternary/ForkRegionDecode.lean) and [inheritance at a fixed cell](Ternary/ForkRegionFixed.lean).

[Appendix AJI](paper/forkletters.tex) pairs [zone signals](Ternary/ForkLettersPitch.lean) by a [variable radix](Ternary/ForkLettersAppend.lean).

[Appendix AJH](paper/forktrail.tex) defines the [rank sum](Ternary/ForkTrailWeights.lean) and proves [multiplicativity](Ternary/ForkTrailTensor.lean).

[Appendix AJG](paper/forkoffer.tex) uses [completion of a seat](Ternary/ForkOfferFull.lean) to interpret a [closed continuation](Ternary/ForkOfferClosed.lean).

[Appendix AJF](paper/forkchart.tex) connects [trades](Ternary/ForkChartTrade.lean) to continuations and verifies [transport](Ternary/ForkChartExtend.lean).

[Appendix AJE](paper/forkseat.tex) forms [product zones](Ternary/ForkSeatZone.lean) and [lists of paired seats](Ternary/ForkSeatPair.lean).

[Appendix AJD](paper/forkcut.tex) combines [extraction of an occurrence](Ternary/ForkCutExtract.lean) with [two-factor extraction](Ternary/ForkCutProduct.lean).

[Appendix AJC](paper/forkboard.tex) combines the [tally identity](Ternary/ForkBoardTally.lean) with [indexed partitions](Ternary/ForkBoardTiles.lean).

[Appendix AJB](paper/forkcells.tex) uses [ordered rows](Ternary/ForkCellsProduct.lean) and [disjointness](Ternary/ForkCellsSeparate.lean).

[Appendix AJA](paper/maskpress.tex) counts [overloaded occurrences](Ternary/MaskPressLoad.lean) and [rules out a lone cost of six](Ternary/MaskPressNecessary.lean).

[Appendix AIZ](paper/maskpath.tex) uses [the side-based weight](Ternary/MaskPathWeight.lean) to prove [evenness](Ternary/MaskPathEven.lean) for every payer.

[Appendix AIY](paper/maskcharge.tex) derives [the side conditions](Ternary/MaskChargeTouch.lean) and [reconstructs an edge](Ternary/MaskChargeMeet.lean) from them.

[Appendix AIX](paper/maskquiet.tex) counts [one meeting face](Ternary/MaskQuietMass.lean) and [sums over every partner](Ternary/MaskQuietFormula.lean).

[Appendix AIW](paper/masklayout.tex) uses [common-bit transport](Ternary/MaskLayoutCommon.lean) and [the reverse inclusion](Ternary/MaskLayoutFace.lean).

[Appendix AIV](paper/maskbridge.tex) transports [the span](Ternary/MaskBridgeCarry.lean) and [the singleton activation](Ternary/MaskBridgeSwitch.lean) separately.

[Appendix AIU](paper/maskbalance.tex) uses [reuse capacity](Ternary/MaskBalanceCap.lean) for [a necessary competition pattern](Ternary/MaskBalanceObstruction.lean).

[Appendix AIT](paper/maskecho.tex) reduces to [one axis](Ternary/MaskEchoFocus.lean) and [a fixed exterior](Ternary/MaskEchoExterior.lean).

[Appendix AIS](paper/maskvalue.tex) balances [individual allowances](Ternary/MaskValueUnit.lean) in [a universal profit and risk test](Ternary/MaskValueAccount.lean).

[Appendix AIR](paper/maskcriterion.tex) uses [one-axis separation](Ternary/MaskCriterionSingle.lean) to [exclude any other payer](Ternary/MaskCriterionPositive.lean).

[Appendix AIQ](paper/maskedge.tex) combines [per-occurrence credit](Ternary/MaskEdgeCredit.lean) into [the edge inequality](Ternary/MaskEdgeGlobal.lean).

[Appendix AIP](paper/masklift.tex) uses [the exact face size](Ternary/MaskLiftCell.lean) for [thin masks and bounded sums](Ternary/MaskLiftThin.lean).

[Appendix AIO](paper/maskfree.tex) counts [witnesses at the common tip](Ternary/MaskFreeWitness.lean) to [bound a whole wide footprint](Ternary/MaskFreeWide.lean).

[Appendix AIN](paper/maskrule.tex) identifies [a unique tip](Ternary/MaskRuleTip.lean) and proves [simultaneous extension to it](Ternary/MaskRuleForce.lean).

[Appendix AIM](paper/maskgrid.tex) uses [occurrence deletion](Ternary/MaskGridDetach.lean) to find a [simultaneous companion](Ternary/MaskGridCompanion.lean).

[Appendix AIL](paper/maskprobe.tex) uses the [paired identity](Ternary/MaskProbePaired.lean) to [sum all charges](Ternary/MaskProbeExchange.lean) without choosing a matching.

[Appendix AIK](paper/maskquery.tex) bounds [wide spans](Ternary/MaskQueryCross.lean) and gives the [exact two-end charge](Ternary/MaskQueryCharge.lean).

[Appendix AIJ](paper/maskflow.tex) identifies [spanning sides](Ternary/MaskFlowMatching.lean) and [third-point-only hits](Ternary/MaskFlowApex.lean).

[Appendix AII](paper/maskshare.tex) combines [side tests](Ternary/MaskShareContact.lean) and [bit flips](Ternary/MaskShareFlip.lean) through the same third point.

[Appendix AIH](paper/maskweight.tex) uses [occurrence sums](Ternary/MaskWeightGather.lean) and [binary integration](Ternary/MaskWeightIntegrate.lean) for the edge count.

[Appendix AIG](paper/masksplit.tex) proves [the equal-or-disjoint test](Ternary/MaskSplitBlocks.lean) and its [isolated-label corollary](Ternary/MaskSplitSparse.lean).

[Appendix AIF](paper/maskstrict.tex) combines [core strictness and heredity](Ternary/MaskStrictStable.lean) for the [exponential surplus](Ternary/MaskStrictBonus.lean).

[Appendix AIE](paper/maskchoice.tex) uses [injectivity of the coordinates](Ternary/MaskChoiceInjection.lean) to prove [slice closure](Ternary/MaskChoiceHereditary.lean).

[Appendix AID](paper/masklink.tex) checks [the sides at a match](Ternary/MaskLinkAvoid.lean) and proves [the link criterion](Ternary/MaskLinkLinked.lean).

[Appendix AIC](paper/masklist.tex) identifies [the ordered obstruction](Ternary/MaskListClash.lean) and proves [the strict test](Ternary/MaskListStrict.lean).

[Appendix AIB](paper/maskword.tex) derives the [unconditional inequality](Ternary/MaskWordAccount.lean) and [its deficit test](Ternary/MaskWordDebt.lean).

[Appendix AIA](paper/maskshift.tex) integrates the [reserve contribution](Ternary/MaskShiftReserve.lean) and sums [over occurrences](Ternary/MaskShiftSum.lean).

[Appendix AHZ](paper/maskproof.tex) sets up [nested sums](Ternary/MaskProofTotal.lean) and integrates [one term](Ternary/MaskProofPiece.lean).

[Appendix AHY](paper/maskcorner.tex) characterizes [high boxes](Ternary/MaskCornerHigh.lean) and proves [the two-unit minimum](Ternary/MaskCornerReserve.lean).

[Appendix AHX](paper/maskbill.tex) uses the [translated reading](Ternary/MaskBillRead.lean) for a [single-occurrence integral](Ternary/MaskBillFull.lean).

[Appendix AHW](paper/masktally.tex) charges [one mask per box](Ternary/MaskTallySingle.lean) and sums [the initial prices](Ternary/MaskTallyPoint.lean).

[Appendix AHV](paper/maskblock.tex) bounds [the local loss](Ternary/MaskBlockLoss.lean) and finds [an actual witness](Ternary/MaskBlockWitness.lean).

[Appendix AHU](paper/maskpower.tex) pairs [complementary inputs](Ternary/MaskPowerThin.lean) to prove [the thin-mask bound](Ternary/MaskPowerPair.lean).

[Appendix AHT](paper/maskforce.tex) identifies [the relevant bits](Ternary/MaskForceRead.lean) and [a valid reserve](Ternary/MaskForceWatch.lean).

[Appendix AHS](paper/maskline.tex) proves the [frame identity](Ternary/MaskLineBudget.lean) and the [guarded price rule](Ternary/MaskLineGuard.lean).

[Appendix AHR](paper/masksource.tex) checks the [guard](Ternary/MaskSourceGuard.lean) and the [owner invariance](Ternary/MaskSourceOwner.lean).

[Appendix AHQ](paper/maskslope.tex) defines the [frame and six side cases](Ternary/MaskSlopeFrame.lean) and multiplies [one-box ratios](Ternary/MaskSlopeScore.lean).

[Appendix AHP](paper/maskspot.tex) records [product edits](Ternary/MaskSpotProduct.lean) and the [Boolean integral](Ternary/MaskSpotIntegrate.lean).

[Appendix AHO](paper/maskchart.tex) uses the [two-unit budget](Ternary/MaskChartBudget.lean) to prove the [owner rule](Ternary/MaskChartGate.lean).

[Appendix AHN](paper/maskaim.tex) proves [closure under addition](Ternary/MaskAimSteady.lean) from the [one-term property](Ternary/MaskAimMild.lean).

[Appendix AHM](paper/maskcost.tex) proves the [reserve inequality](Ternary/MaskCostCoupon.lean) and two [direct special cases](Ternary/MaskCostDirect.lean).

[Appendix AHL](paper/maskface.tex) defines an [admissible reserve](Ternary/MaskFaceWatch.lean) and proves [the half-cube payment](Ternary/MaskFaceCrossing.lean).

[Appendix AHK](paper/maskgate.tex) defines [two rules](Ternary/MaskGateRule.lean) and checks their [heredity](Ternary/MaskGateCut.lean).

[Appendix AHJ](paper/pricesplit.tex) lifts [the strict bound](Ternary/PriceSplitSurplus.lean) and shows that [every six words miss a box](Ternary/PriceSplitEscape.lean) below the threshold.

[Appendix AHI](paper/pricemass.tex) proves [strictness on the full core](Ternary/PriceMassStrict.lean) and [heredity](Ternary/PriceMassStable.lean).

[Appendix AHH](paper/priceeven.tex) bounds the [average degree](Ternary/PriceEvenPay.lean) and derives the [price contradiction](Ternary/PriceEvenCost.lean).

[Appendix AHG](paper/priceedge.tex) compares [profits with actual costs](Ternary/PriceEdgeComparison.lean) and bounds [local degree](Ternary/PriceEdgeBound.lean).

[Appendix AHF](paper/priceproof.tex) defines [the leaf indicator](Ternary/PriceProofToken.lean) and sums [over slot-specific flips](Ternary/PriceProofCharge.lean).

[Appendix AHE](paper/priceshift.tex) proves the [unit charge](Ternary/PriceShiftUnit.lean) and [translated isolation](Ternary/PriceShiftAlone.lean).

[Appendix AHD](paper/pricebound.tex) lifts [one Boolean trigger](Ternary/PriceBoundLift.lean) and obtains [a rich alternative](Ternary/PriceBoundCrowded.lean) for two.

[Appendix AHC](paper/pricebalance.tex) counts [disjoint triples](Ternary/PriceBalanceUnique.lean) and proves [uniqueness of the center letter](Ternary/PriceBalanceExclusive.lean).

[Appendix AHB](paper/priceoffset.tex) rules out the [vacant tag](Ternary/PriceOffsetVacant.lean) and extracts [three distinct slots](Ternary/PriceOffsetRich.lean).

[Appendix AHA](paper/priceaffine.tex) uses [exhaustion at multiplicity two](Ternary/PriceAffineCount.lean) to force [both corner tags](Ternary/PriceAffineCorner.lean).

[Appendix AGZ](paper/pricemap.tex) specifies a [two-coordinate plane](Ternary/PriceMapPlane.lean) and realizes it from [actual readings](Ternary/PriceMapActual.lean).

[Appendix AGY](paper/priceend.tex) tracks [the dropping slot](Ternary/PriceEndOwner.lean) and proves [line cleanliness](Ternary/PriceEndClean.lean).

[Appendix AGX](paper/priceterm.tex) compares [the three line equations](Ternary/PriceTermLine.lean) to force the [rigid profile](Ternary/PriceTermRigid.lean).

[Appendix AGW](paper/priceorigin.tex) forms the [tag groups](Ternary/PriceOriginGroups.lean) and extracts a [unit member](Ternary/PriceOriginMember.lean).

[Appendix AGV](paper/priceblock.tex) uses a [slot-dependent flip](Ternary/PriceBlockTranslation.lean) to preserve the [trigger](Ternary/PriceBlockTrigger.lean).

[Appendix AGU](paper/pricesample.tex) orders the [individual changes](Ternary/PriceSampleMonotone.lean) to find a [decreasing witness](Ternary/PriceSampleWitness.lean).

[Appendix AGT](paper/pricetemplate.tex) reflects [one slot](Ternary/PriceTemplateOpposite.lean) and obtains the [four-price identity](Ternary/PriceTemplateBill.lean).

[Appendix AGS](paper/priceform.tex) commutes [bit edits](Ternary/PriceFormEdits.lean) and excludes [mixed differences on the marks](Ternary/PriceFormSparse.lean).

[Appendix AGR](paper/pricelayout.tex) defines the [complementary mask](Ternary/PriceLayoutComplement.lean) and sums the [opposite faces](Ternary/PriceLayoutBill.lean).

[Appendix AGQ](paper/priceshape.tex) selects [rare letters](Ternary/PriceShapeSelect.lean) and proves the [physical budget](Ternary/PriceShapePhysical.lean).

[Appendix AGP](paper/pricefix.tex) partitions the [three readings](Ternary/PriceFixPartition.lean) to derive the [endpoint law](Ternary/PriceFixFormula.lean).

[Appendix AGO](paper/pricegrid.tex) counts [ternary inputs](Ternary/PriceGridWorld.lean) using the [Boolean bias](Ternary/PriceGridBias.lean).

[Appendix AGN](paper/priceorder.tex) eliminates [all singleton links](Ternary/PriceOrderNoLink.lean) and [all nonsilent balanced squares](Ternary/PriceOrderSilent.lean).

[Appendix AGM](paper/pricelattice.tex) chooses [four different corners](Ternary/PriceLatticePick.lean) and realizes [the balanced square layout](Ternary/PriceLatticeLocate.lean).

[Appendix AGL](paper/pricecorners.tex) chooses [three complementary cells](Ternary/PriceCornersPick.lean) and realizes [the link layout](Ternary/PriceCornersLocate.lean).

[Appendix AGK](paper/priceweights.tex) reads [the signs of the locked integer](Ternary/PriceWeightsSigns.lean) and [puts them in order](Ternary/PriceWeightsOrder.lean).

[Appendix AGJ](paper/balancefinal.tex) checks [both orientations](Ternary/BalanceFinalOrient.lean) and [applies the prices to locked triples](Ternary/BalanceFinalReject.lean).

[Appendix AGI](paper/balancecommon.tex) preserves [three independent letter tests](Ternary/BalanceCommonRelabel.lean) and [the joint budget](Ternary/BalanceCommonTransport.lean).

[Appendix AGH](paper/balancepacking.tex) checks [the first three slot caps](Ternary/BalancePackingPrice.lean) and [the final three and the contradiction](Ternary/BalancePackingExclude.lean).

[Appendix AGG](paper/balanceinterval.tex) checks [the first three slot caps](Ternary/BalanceIntervalPrice.lean) and [the final three and the contradiction](Ternary/BalanceIntervalExclude.lean).

[Appendix AGF](paper/balancetrace.tex) checks [the first three slot caps](Ternary/BalanceTracePrice.lean) and [the final three and the contradiction](Ternary/BalanceTraceExclude.lean).

[Appendix AGE](paper/balancetilt.tex) checks [the first three slot caps](Ternary/BalanceTiltPrice.lean) and [the final three and the contradiction](Ternary/BalanceTiltExclude.lean).

[Appendix AGD](paper/balanceboth.tex) defines [two ordered layouts](Ternary/BalanceBothTypes.lean) and proves [invariance under slot permutation](Ternary/BalanceBothRemap.lean).

[Appendix AGC](paper/balancespread.tex) sums [nonnegative physical weights](Ternary/BalanceSpreadWeights.lean) and [refutes the budget by six caps](Ternary/BalanceSpreadTest.lean).

[Appendix AGB](paper/balanceextend.tex) combines [the signs, price and budget](Ternary/BalanceExtendCompact.lean) in [one finite test](Ternary/BalanceExtendReduce.lean).

[Appendix AGA](paper/balancematch.tex) reads [the original triple in order](Ternary/BalanceMatchRead.lean) and [applies the three-halves price](Ternary/BalanceMatchPrice.lean).

[Appendix AFZ](paper/balancerigid.tex) sums [the eight entries](Ternary/BalanceRigidGrid.lean) while preserving [a signed unit floor](Ternary/BalanceRigidSigned.lean).

[Appendix AFY](paper/balanceequality.tex) forces [a cost at most nine](Ternary/BalanceEqualitySmall.lean) and [balances the frozen columns](Ternary/BalanceEqualityReduced.lean).

[Appendix AFX](paper/balancepairs.tex) reflects [the selected exterior bits](Ternary/BalancePairsReflection.lean) and keeps [one common physical point](Ternary/BalancePairsCredit.lean).

[Appendix AFW](paper/balanceend.tex) selects [one rare label](Ternary/BalanceEndPick.lean) and excludes [all links among the selected bits](Ternary/BalanceEndRegular.lean).

[Appendix AFV](paper/balancegate.tex) preserves [the eight-entry sums under freezing](Ternary/BalanceGatePreserve.lean) and obtains [an integral mean](Ternary/BalanceGateRound.lean).

[Appendix AFU](paper/balanceslice.tex) annuls [the exterior mixed differences](Ternary/BalanceSliceOuter.lean) and [commutes them past the triple sum](Ternary/BalanceSliceLinear.lean).

[Appendix AFT](paper/balancedefect.tex) commutes [freezing with a bit edit](Ternary/BalanceDefectFixed.lean) and [transports silent pairs](Ternary/BalanceDefectQuiet.lean).

[Appendix AFS](paper/balancelight.tex) forces [the only possible moving coordinate](Ternary/BalanceLightPin.lean) and obtains [silence outside the triple](Ternary/BalanceLightSilent.lean).

[Appendix AFR](paper/balancedual.tex) counts [four full square costs and an extra occurrence](Ternary/BalanceDualCost.lean) to force [a moving coordinate](Ternary/BalanceDualCapture.lean).

[Appendix AFQ](paper/balancezero.tex) passes [one sign to the six slots](Ternary/BalanceZeroCommon.lean) and [locks its value](Ternary/BalanceZeroLocked.lean).

[Appendix AFP](paper/balanceshared.tex) synchronizes [the four single slots](Ternary/BalanceSharedCorner.lean) and forces [the remaining two letters](Ternary/BalanceSharedSplit.lean).

[Appendix AFO](paper/balancepolar.tex) transfers [the missing-permutation equations](Ternary/BalancePolarMissing.lean) and applies [the square test](Ternary/BalancePolarQuiet.lean).

[Appendix AFN](paper/balanceexterior.tex) keeps [two designated columns](Ternary/BalanceExteriorLocal.lean) and identifies [the opposite pair](Ternary/BalanceExteriorPair.lean).

[Appendix AFM](paper/balancesums.tex) finds [a uniquely rare full column](Ternary/BalanceSumsUnique.lean) and [a distinct balanced column](Ternary/BalanceSumsNecessary.lean).

[Appendix AFL](paper/balancetriple.tex) proves [inheritance under slicing](Ternary/BalanceTripleCore.lean) and [the exponential bonus](Ternary/BalanceTripleSurplus.lean).

[Appendix AFK](paper/balancemixed.tex) selects [two rare letters](Ternary/BalanceMixedChoice.lean) and gets [automatic marked affineness](Ternary/BalanceMixedAffine.lean).

[Appendix AFJ](paper/balancerare.tex) forces [a parity contradiction](Ternary/BalanceRareOdd.lean) and proves [strictness](Ternary/BalanceRarePositive.lean).

[Appendix AFI](paper/balancehalf.tex) splits [the third-letter charge](Ternary/BalanceHalfOff.lean) and proves [its parity](Ternary/BalanceHalfEven.lean).

[Appendix AFH](paper/balancetotal.tex) compares [slotwise changes](Ternary/BalanceTotalSwap.lean) and proves [line conservation](Ternary/BalanceTotalEqual.lean).

[Appendix AFG](paper/balancelift.tex) uses [the zero upper face](Ternary/BalanceLiftDecompose.lean) to give [total charge two](Ternary/BalanceLiftBalance.lean).

[Appendix AFF](paper/balanceedges.tex) computes [upper-face edits](Ternary/BalanceEdgesUpper.lean) and [the edge increments](Ternary/BalanceEdgesDifference.lean).

[Appendix AFE](paper/balanceparity.tex) commutes [two finite sums](Ternary/BalanceParitySum.lean) and isolates [a unit contribution](Ternary/BalanceParitySingle.lean).

[Appendix AFD](paper/balancesupport.tex) sets [the marked coordinates](Ternary/BalanceSupportMark.lean) and derives [the reserve bound](Ternary/BalanceSupportReserve.lean).

[Appendix AFC](paper/balancecost.tex) tracks [the two masks](Ternary/BalanceCostMasks.lean) and proves [the exact three-term identity](Ternary/BalanceCostTriple.lean).

[Appendix AFB](paper/balancecharge.tex) aggregates [six face sums](Ternary/BalanceChargeAggregate.lean) and gives [both lower bounds](Ternary/BalanceChargeLower.lean).

[Appendix AFA](paper/balancefloor.tex) counts [mixed Boolean arguments](Ternary/BalanceFloorTwist.lean) to compute [the sampled cost](Ternary/BalanceFloorSample.lean).

[Appendix AEZ](paper/balanceweight.tex) replaces [the frozen columns](Ternary/BalanceWeightFreeze.lean) and keeps [the full normalization](Ternary/BalanceWeightLower.lean).

[Appendix AEY](paper/balancesplit.tex) restricts [the balanced description](Ternary/BalanceSplitDescent.lean) and proves [three halves on the full core](Ternary/BalanceSplitCore.lean).

[Appendix AEX](paper/balancelock.tex) establishes [the stronger inequality](Ternary/BalanceLockThreeHalves.lean) and [a sharp witness](Ternary/BalanceLockSharpness.lean).

[Appendix AEW](paper/balanceshape.tex) propagates [pointwise equality](Ternary/BalanceShapeEquality.lean) and derives [a contradiction on one square](Ternary/BalanceShapeStrict.lean).

[Appendix AEV](paper/balanceeven.tex) counts [five required units](Ternary/BalanceEvenFive.lean) and determines [the tight single-slot charges](Ternary/BalanceEvenEquality.lean).

[Appendix AEU](paper/balancecube.tex) checks [the two-bit substitution](Ternary/BalanceCubeSquare.lean) and [the six-unit price](Ternary/BalanceCubePrice.lean).

[Appendix AET](paper/balancestep.tex) derives [the divisibility by induction](Ternary/BalanceStepQuarters.lean) and [the jump past five quarters](Ternary/BalanceStepJump.lean).

[Appendix AES](paper/balancecore.tex) restricts [a quadratic table](Ternary/BalanceCoreFace.lean) and [compares opposite sums](Ternary/BalanceCoreOpposites.lean).

[Appendix AER](paper/tagjoint.tex) checks [the words of all emitted boxes](Ternary/TagJointTags.lean) and [the affine mass identity](Ternary/TagJointHalf.lean).

[Appendix AEQ](paper/tagangle.tex) computes [the multiple of three](Ternary/TagAngleScale.lean) and proves [quadraticity of the total](Ternary/TagAngleQuadratic.lean).

[Appendix AEP](paper/tagobstruction.tex) proves [constancy of the sum](Ternary/TagObstructionConstancy.lean) and [the common square pattern](Ternary/TagObstructionPattern.lean).

[Appendix AEO](paper/tagflat.tex) checks [the balanced square](Ternary/TagFlatSquare.lean) and [each corner equation](Ternary/TagFlatEquations.lean).

[Appendix AEN](paper/tagmass.tex) defines [the common table](Ternary/TagMassDifference.lean) and proves [zero interaction at missing permutations](Ternary/TagMassMissing.lean).

[Appendix AEM](paper/tagtally.tex) applies [the four-point contrast](Ternary/TagTallyContrast.lean) with [the two surviving signs](Ternary/TagTallyObserved.lean).

[Appendix AEL](paper/tagassign.tex) locates [the two crossing cells](Ternary/TagAssignCross.lean) and [partitions all six slots](Ternary/TagAssignPartition.lean).

[Appendix AEK](paper/tagpairs.tex) checks [thinness](Ternary/TagPairsThin.lean) and [the two remaining slots](Ternary/TagPairsRemaining.lean).

[Appendix AEJ](paper/tagsplit.tex) constructs [three observations](Ternary/TagSplitCorners.lean) and [transfers their signed identity](Ternary/TagSplitTransfer.lean).

[Appendix AEI](paper/tagreduction.tex) forces [a balanced full column](Ternary/TagReductionBalanced.lean) and [the simultaneous presence of both types](Ternary/TagReductionMixed.lean).

[Appendix AEH](paper/tagpacking.tex) checks [preservation under slicing](Ternary/TagPackingDescent.lean) and [the exponential bonus](Ternary/TagPackingBonus.lean).

[Appendix AEG](paper/tagcut.tex) combines [seventeen units against sixteen](Ternary/TagCutSeventeen.lean) to prove [strictness for unbalanced columns](Ternary/TagCutStrict.lean).

[Appendix AEF](paper/tagpolarity.tex) retains [the reflected floor](Ternary/TagPolarityFloor.lean) and sums [on one common sample](Ternary/TagPolarityAggregate.lean).

[Appendix AEE](paper/tagaffine.tex) proves [independence of the internal coordinates](Ternary/TagAffineInternal.lean) and [flatness on all chosen bits](Ternary/TagAffineFlat.lean).

[Appendix AED](paper/tagformula.tex) checks [substitution of three variables](Ternary/TagFormulaSlice.lean) and [the local bill](Ternary/TagFormulaPrice.lean).

[Appendix AEC](paper/tagcounting.tex) constructs [a tagged family](Ternary/TagCountingEmit.lean) and passes [from tables to actual covers](Ternary/TagCountingRealize.lean).

[Appendix AEB](paper/taggeometry.tex) handles [the two-value alternative](Ternary/TagGeometryTwoValues.lean) and [excludes exterior links](Ternary/TagGeometryExclude.lean).

[Appendix AEA](paper/tagfamily.tex) forces [one common moving coordinate](Ternary/TagFamilyCentre.lean) and [two possible values per single slot](Ternary/TagFamilyPin.lean).

[Appendix ADZ](paper/tagcritical.tex) verifies [commutation on distinct bits](Ternary/TagCriticalCommutation.lean) and [the three-halves charge](Ternary/TagCriticalDisjoint.lean).

[Appendix ADY](paper/taginduction.tex) defines [the eight-entry sum](Ternary/TagInductionCube.lean) and prices [contrasts above the floor](Ternary/TagInductionPayment.lean).

[Appendix ADX](paper/tagmap.tex) prices [a nonmoving square](Ternary/TagMapCost.lean) and deduces [a locked triple](Ternary/TagMapCapture.lean).

[Appendix ADW](paper/tagheavy.tex) combines [four charges](Ternary/TagHeavyAccount.lean) with [a positive remaining cost](Ternary/TagHeavyExtra.lean).

[Appendix ADV](paper/tagrank.tex) proves [constancy on ternary points](Ternary/TagRankRigid.lean) and [locking on all Boolean inputs](Ternary/TagRankLocked.lean).

[Appendix ADU](paper/tagchoice.tex) extracts [the two third differences](Ternary/TagChoiceDerivative.lean) and verifies [all six signs](Ternary/TagChoiceSigns.lean).

[Appendix ADT](paper/tagrelation.tex) compares [the four single slots](Ternary/TagRelationMoving.lean) and determines [the moving column](Ternary/TagRelationShape.lean).

[Appendix ADS](paper/tagsymmetry.tex) records [the two signed equations](Ternary/TagSymmetryEquations.lean) and [exclusivity at the ends](Ternary/TagSymmetryEnds.lean).

[Appendix ADR](paper/taggap.tex) chooses [four representatives](Ternary/TagGapSpare.lean) and isolates [the one repeated position](Ternary/TagGapCollision.lean).

[Appendix ADQ](paper/tagexterior.tex) derives [the four evaluations](Ternary/TagExteriorConserve.lean) and [occupancy opposite the anchor](Ternary/TagExteriorOpposite.lean).

[Appendix ADP](paper/tagblock.tex) transfers [each occurrence](Ternary/TagBlockLedger.lean) and finds [an interacting pair](Ternary/TagBlockLink.lean).

[Appendix ADO](paper/tagprojection.tex) defines [the six tables](Ternary/TagProjectionTables.lean) and verifies [the signed sums with small support](Ternary/TagProjectionSums.lean).

[Appendix ADN](paper/tagfibre.tex) verifies [reversal of the projection](Ternary/TagFibreSwap.lean) and [the two rigid ends criterion](Ternary/TagFibreRigid.lean).

[Appendix ADM](paper/tagdensity.tex) finds [the three reading corners](Ternary/TagDensityWitness.lean) and [forces cancellation below five quarters](Ternary/TagDensityCost.lean).

[Appendix ADL](paper/tagprofile.tex) proves [separation from three forced letters](Ternary/TagProfileReading.lean) and [the resulting criterion](Ternary/TagProfileCriterion.lean).

[Appendix ADK](paper/tagwords.tex) proves [a one-step implication](Ternary/TagWordsCorner.lean) and [the common-letter lemma](Ternary/TagWordsCommon.lean).

[Appendix ADJ](paper/taglinks.tex) checks [all the actual cells](Ternary/TagLinksCells.lean) and [the simultaneous failure of the earlier tests](Ternary/TagLinksSeparation.lean).

[Appendix ADI](paper/tagexample.tex) defines [the mask table](Ternary/TagExampleRows.lean) and [checks the full cover in the kernel](Ternary/TagExampleExact.lean).

[Appendix ADH](paper/tagtrial.tex) rules out [a triangle of paths](Ternary/TagTrialTriangle.lean) and [a matrix using actual sides](Ternary/TagTrialSides.lean).

[Appendix ADG](paper/tagcomparison.tex) calculates [the balance equation](Ternary/TagComparisonBalance.lean) and [the obstruction on a shared axis](Ternary/TagComparisonConflict.lean).

[Appendix ADF](paper/tagpattern.tex) proves [stability with five slots](Ternary/TagPatternFive.lean) and [the surplus and escape statements](Ternary/TagPatternSurplus.lean).

[Appendix ADE](paper/tagsix.tex) checks [projected balance](Ternary/TagSixProjected.lean) and [the unique-slot obstruction](Ternary/TagSixRare.lean).

[Appendix ADD](paper/tagcrowd.tex) derives [the exponential bonus](Ternary/TagCrowdExcess.lean) and [three different core words](Ternary/TagCrowdThree.lean).

[Appendix ADC](paper/taglift.tex) tracks [the selected positions](Ternary/TagLiftBonus.lean) and [lifts the bound by induction](Ternary/TagLiftInduction.lean).

[Appendix ADB](paper/tagcore.tex) defines [agreement on full columns](Ternary/TagCoreCompare.lean) and [proves heredity](Ternary/TagCoreHereditary.lean).

[Appendix ADA](paper/tagremoval.tex) derives [the exact sum](Ternary/TagRemovalSum.lean) and [the dimension reduction](Ternary/TagRemovalDescent.lean).

[Appendix ACZ](paper/suncrest.tex) tracks [indices after deletion](Ternary/SuncrestSurvivors.lean) and [preimages in the old list](Ternary/SuncrestColumns.lean).

[Appendix ACY](paper/bronzejay.tex) checks [six slots](Ternary/BronzejaySlots.lean) and [applies balance to the actual list](Ternary/BronzejayBalanced.lean).

[Appendix ACX](paper/acornjay.tex) proves [the multiplicity dichotomy](Ternary/AcornjayCriterion.lean) and [extracts an actual triple](Ternary/AcornjayTriple.lean).

[Appendix ACW](paper/shalejay.tex) explains [how a cell forces a letter](Ternary/ShalejayRead.lean) and [how three positions suffice](Ternary/ShalejaySeparate.lean).

[Appendix ACV](paper/rushjay.tex) proves [pairwise thinness](Ternary/RushjayCap.lean) and [uniqueness at branching rows](Ternary/RushjayUnique.lean).

[Appendix ACU](paper/birchjay.tex) deduces [the lock](Ternary/BirchjaySparse.lean) and [the simultaneous obstruction](Ternary/BirchjayObstruction.lean).

[Appendix ACT](paper/clayjay.tex) gives [the finite implication](Ternary/ClayjayHall.lean) and [the square alternative](Ternary/ClayjaySquare.lean).

[Appendix ACS](paper/cedarjay.tex) proves [the joint criterion](Ternary/CedarjayJoint.lean) and [forces a simultaneous obstruction in a small cover](Ternary/CedarjayWitness.lean).

[Appendix ACR](paper/flowjay.tex) counts [the five allowed cells](Ternary/FlowjayMask.lean) and [derives the five-quarter threshold](Ternary/FlowjayThreshold.lean).

[Appendix ACQ](paper/wavejay.tex) discards [forbidden positions](Ternary/WavejaySupport.lean) and [uses integrality in the five allowed cells](Ternary/WavejayDichotomy.lean).

[Appendix ACP](paper/reefjay.tex) normalizes [a product of binary tests](Ternary/ReefjayMass.lean) and [counts its signed terms](Ternary/ReefjayCost.lean).

[Appendix ACO](paper/nightfinch.tex) factors [the exterior volume](Ternary/NightfinchVolume.lean) and [all signed tests at once](Ternary/NightfinchNormalize.lean).

[Appendix ACN](paper/glassjay.tex) uses [multilinearity](Ternary/GlassjayLinear.lean) to [factor the mass of a signed test](Ternary/GlassjayReplace.lean).

[Appendix ACM](paper/wrenjay.tex) uses [the equality test within a cell](Ternary/WrenjayOutside.lean) to [force a constant on a whole line](Ternary/WrenjayForce.lean).

[Appendix ACL](paper/darkjay.tex) restricts [a centered square](Ternary/DarkjayCorners.lean) to [the two positive positions](Ternary/DarkjayContrast.lean).

[Appendix ACK](paper/swiftjay.tex) partitions [the occurrence sum](Ternary/SwiftjayCells.lean) and [uses interpolation in each cell](Ternary/SwiftjayCoefficients.lean).

[Appendix ACJ](paper/scarletjay.tex) chooses [one unused tag](Ternary/ScarletjayMissing.lean) at each place to [interpolate an exterior product](Ternary/ScarletjayExterior.lean).

[Appendix ACI](paper/cometjay.tex) uses [only the aggregate identity](Ternary/CometjayFromIdentity.lean) to [force a simultaneous failure](Ternary/CometjayCriterion.lean).

[Appendix ACH](paper/mosslark.tex) checks [the still open pairs](Ternary/MosslarkResolve.lean) and [extends reflection to the whole list](Ternary/MosslarkGlobal.lean).

[Appendix ACG](paper/reedfin.tex) formulates [nullity on a list](Ternary/ReedfinTerms.lean) and [applies it to the error](Ternary/ReedfinClear.lean).

[Appendix ACF](paper/tanglejay.tex) specifies [the uniform menu](Ternary/TanglejayUniform.lean) and [its aggregate error](Ternary/TanglejayResidue.lean).

[Appendix ACE](paper/pearlwing.tex) factors [two local tests](Ternary/PearlwingFactors.lean) and [sums their differences](Ternary/PearlwingMixed.lean).

[Appendix ACD](paper/lakejay.tex) uses [a freezing difference](Ternary/LakejayFreeze.lean) to [propagate an identity](Ternary/LakejayInduct.lean).

[Appendix ACC](paper/ospreyjay.tex) allows [different tests on different pairs](Ternary/OspreyjayJoint.lean) and [separates two criteria on an exponential profile](Ternary/OspreyjayDistinction.lean).

[Appendix ACB](paper/cinderjay.tex) checks [synchronized letters](Ternary/CinderjayLocked.lean) and [pairings by paths](Ternary/CinderjayMatching.lean) at the same weights.

[Appendix ACA](paper/gulljay.tex) proves [necessity of balance for the matrix](Ternary/GulljayDual.lean) and [a dual obstruction at small size](Ternary/GulljayObstruction.lean).

[Appendix ABZ](paper/copperjay.tex) uses [normalized masses on each projection](Ternary/CopperjayBalance.lean) in [a simultaneous strict criterion](Ternary/CopperjayCriterion.lean).

[Appendix ABY](paper/rockjay.tex) uses [unit routes on missing pairs](Ternary/RockjayPaths.lean) to [realize the balanced margins](Ternary/RockjayFlow.lean).

[Appendix ABX](paper/grayjay.tex) formulates [balance on components](Ternary/GrayjayMass.lean) and [chooses representatives](Ternary/GrayjayRepresentatives.lean).

[Appendix ABW](paper/beachjay.tex) combines [the four queries](Ternary/BeachjayMenu.lean) and [reduces the check to open pairs](Ternary/BeachjayBound.lean).

[Appendix ABV](paper/woodjay.tex) derives [the prices from capped weights](Ternary/WoodjayBias.lean) and [allows a zero residual weight](Ternary/WoodjayTests.lean).

[Appendix ABU](paper/limejay.tex) combines [the four sums](Ternary/LimejaySum.lean) into [a strict bound](Ternary/LimejayLower.lean) for double covers.

[Appendix ABT](paper/icejay.tex) uses [the common point](Ternary/IcejayPoint.lean) to obtain [the local lower bound](Ternary/IcejayLocal.lean).

[Appendix ABS](paper/mistjay.tex) combines [even and odd tests](Ternary/MistjayTransport.lean) to prove [weighted reflection](Ternary/MistjayIdentity.lean).

[Appendix ABR](paper/dawnjay.tex) transports [the local matrices](Ternary/DawnjayLinks.lean) and formulates [the two tests on tails](Ternary/DawnjayTargets.lean).

[Appendix ABQ](paper/firejay.tex) specifies [a menu of local tests](Ternary/FirejayQuery.lean) and [products with a common positive point](Ternary/FirejayBook.lean).

[Appendix ABP](paper/bayjay.tex) derives [a necessary cut for every word](Ternary/BayjayWall.lean) and treats [an exponential set of permitted words](Ternary/BayjayFringe.lean).

[Appendix ABO](paper/stonjay.tex) uses [potential differences](Ternary/StonjayPotential.lean) to prove [the converse and equivalence](Ternary/StonjayCriterion.lean).

[Appendix ABN](paper/pinejay.tex) adds [signed rectangles](Ternary/PinejayEdges.lean) along [paths through missing cells](Ternary/PinejayRoute.lean).

[Appendix ABM](paper/mossjay.tex) derives [the exact surplus identity](Ternary/MossjayExcess.lean) and [an exponential improvement for narrow hits](Ternary/MossjayReward.lean).

[Appendix ABL](paper/cloudjay.tex) evaluates [the avoiding cube](Ternary/CloudjayLeft.lean) and retains [the weighted hits at its opposite point](Ternary/CloudjayRight.lean).

[Appendix ABK](paper/dustjay.tex) adds [the occurrence prices](Ternary/DustjayPool.lean) before proving [flatness and endpoint balance](Ternary/DustjayBalance.lean).

[Appendix ABJ](paper/windjay.tex) normalizes [the product price](Ternary/WindjayTicket.lean) and realizes [the exterior factors](Ternary/WindjayMixed.lean).

[Appendix ABI](paper/amberjay.tex) constructs [a signed extension of binary prices](Ternary/AmberjayPrices.lean) using [a vacancy on the selected row](Ternary/AmberjayGaps.lean).

[Appendix ABH](paper/inkbird.tex) computes [two side restrictions](Ternary/InkbirdRows.lean) and [cancels their signed sum](Ternary/InkbirdCancel.lean).

[Appendix ABG](paper/greenjay.tex) separates [two factors](Ternary/GreenjayProduct.lean) from [a product of signed measures](Ternary/GreenjayMeasure.lean).

[Appendix ABF](paper/goldjay.tex) passes through [the occurrence list](Ternary/GoldjayLedger.lean) to [the strict five-word theorem](Ternary/GoldjayStrict.lean).

[Appendix ABE](paper/snowjay.tex) identifies [the observation giving a hit](Ternary/SnowjayRead.lean) and [the cost of one insertion](Ternary/SnowjayInsert.lean).

[Appendix ABD](paper/sunjay.tex) proves [the strict table theorem](Ternary/SunjayTable.lean) and counts [a point mass](Ternary/SunjayPoint.lean).

[Appendix ABC](paper/kitejay.tex) proves [the sum over pinned tables](Ternary/KitejayFibre.lean) and [simultaneous realization](Ternary/KitejaySeparate.lean).

[Appendix ABB](paper/sandjay.tex) counts [occurrences per square](Ternary/SandjayCount.lean) and proves the [varying-column dichotomy](Ternary/SandjayBound.lean).

[Appendix ABA](paper/rosejay.tex) uses [two distinct equality tests](Ternary/RosejayRigid.lean) to force [nonzero differences everywhere](Ternary/RosejayEverywhere.lean).

[Appendix AAZ](paper/fawnjay.tex) proves [uniqueness by counting slots](Ternary/FawnjayBijection.lean) and the [partner identities](Ternary/FawnjayPartners.lean).

[Appendix AAY](paper/skyjay.tex) identifies the [surviving orientations](Ternary/SkyjayCorners.lean) and [conserves the sum](Ternary/SkyjayConservation.lean).

[Appendix AAX](paper/juniperjay.tex) retains [the contribution at the excluded point](Ternary/JuniperjayAverage.lean) to [force a nonzero mixed difference](Ternary/JuniperjayInteraction.lean).

[Appendix AAW](paper/reedjay.tex) chooses [a letter used by at most one slot](Ternary/ReedjayRare.lean) and [parametrizes the avoiding subcube](Ternary/ReedjaySample.lean).

[Appendix AAV](paper/rainjay.tex) defines [the five slots](Ternary/RainjaySlots.lean) and [their observations at a common point](Ternary/RainjayRead.lean).

[Appendix AAU](paper/fernjay.tex) uses [constancy of each slope](Ternary/FernjaySquares.lean) to prove [a bound after setting bits to zero](Ternary/FernjayMirror.lean).

[Appendix AAT](paper/larkjay.tex) defines [single edits](Ternary/LarkjayPath.lean) and proves [the fibre lemma](Ternary/LarkjayBridge.lean).

[Appendix AAS](paper/marshjay.tex) builds [Boolean finite sums](Ternary/MarshjayBits.lean) with [translation and interchange](Ternary/MarshjayTranslation.lean).

[Appendix AAR](paper/cliffwing.tex) reduces [the tag list](Ternary/CliffwingEdges.lean) to [a four-pair certificate](Ternary/CliffwingFew.lean) and [the global template corollary](Ternary/CliffwingTemplates.lean).

[Appendix AAQ](paper/limetail.tex) builds [a centered matrix](Ternary/LimetailMatrix.lean) by [checking six permutations](Ternary/LimetailAssignments.lean).

[Appendix AAP](paper/leafjay.tex) derives [the suffix links](Ternary/LeafjayTransport.lean) and [a specific obstructed pair in a small cover](Ternary/LeafjayLocal.lean).

[Appendix AAO](paper/waterjay.tex) checks [coordinate access](Ternary/WaterjayAxes.lean) and [the choice of a chart](Ternary/WaterjayPlan.lean).

[Appendix AAN](paper/archwing.tex) sums [the reflection prices](Ternary/ArchwingLower.lean) and proves [strictness and the inactive equality](Ternary/ArchwingExtremes.lean).

[Appendix AAM](paper/thistlejay.tex) sums [all queries of a box](Ternary/ThistlejaySum.lean) and [the levels and bonuses](Ternary/ThistlejayPrices.lean).

[Appendix AAL](paper/nightjay.tex) proves [divisibility and support](Ternary/NightjayDivisibility.lean) and [a positive charge](Ternary/NightjayThreshold.lean).

[Appendix AAK](paper/firelark.tex) combines [two signed tests](Ternary/FirelarkInduction.lean) and proves [the reflection identity](Ternary/FirelarkReflection.lean).

[Appendix AAJ](paper/nightsun.tex) introduces [the active pair condition](Ternary/NightsunLinks.lean) and [two simultaneous tests](Ternary/NightsunTests.lean).

[Appendix AAI](paper/treejay.tex) checks [contraction against a balanced triple](Ternary/TreejayFold.lean) and [transport of a letter](Ternary/TreejayPass.lean).

[Appendix AAH](paper/emberjay.tex) proves [linearity and the first-coordinate split](Ternary/EmberjayMeasure.lean) and [evaluation on exact covers](Ternary/EmberjayCoverage.lean).

[Appendix AAG](paper/dawnfinch.tex) defines [the two prices](Ternary/DawnfinchTables.lean) and proves [their arithmetic properties](Ternary/DawnfinchPrices.lean).

[Appendix AAF](paper/limebird.tex) builds [one-coordinate examples](Ternary/LimebirdBuild.lean) realizing [every admissible size](Ternary/LimebirdSpectrum.lean).

[Appendix AAE](paper/greywing.tex) gives [list-level uniqueness](Ternary/GreywingClassification.lean) and [an exact cardinality identity](Ternary/GreywingSurplus.lean).

[Appendix AAD](paper/starjay.tex) verifies [separation of labels](Ternary/StarjayEntries.lean) and [recovery of native lists](Ternary/StarjayRecover.lean).

[Appendix AAC](paper/frostbird.tex) implements [the multiplicity tree](Ternary/FrostbirdBook.lean) and [the path count](Ternary/FrostbirdMatch.lean).

[Appendix AAB](paper/firewing.tex) recovers [the reduced coefficients](Ternary/FirewingUnique.lean) and [applies the characterization to canonical covers](Ternary/FirewingEquivalence.lean).

[Appendix AAA](paper/riverlark.tex) proves [the additive formula](Ternary/RiverlarkNormal.lean) and [its converse](Ternary/RiverlarkLayer.lean).

[Appendix ZZ](paper/icewing.tex) constructs [the nonnegative split](Ternary/IcewingPeel.lean) and [computes its charge](Ternary/IcewingBudget.lean).

[Appendix ZY](paper/moonlark.tex) passes to [match tables](Ternary/MoonlarkTables.lean) and proves [a context-independent increment](Ternary/MoonlarkStep.lean).

[Appendix ZX](paper/oceanbird.tex) realizes [the split orbit](Ternary/OceanbirdSplit.lean) and [the first two invariant sizes](Ternary/OceanbirdSpectrum.lean).

[Appendix ZW](paper/fieldthrush.tex) removes [a submultiset](Ternary/FieldthrushRemainder.lean) and verifies [the invariant exchange](Ternary/FieldthrushExchange.lean).

[Appendix ZV](paper/coppersong.tex) splits [a distinguished pair side](Ternary/CoppersongSpike.lean) and checks [the entire position orbit](Ternary/CoppersongOrbit.lean).

[Appendix ZU](paper/finchlet.tex) recovers [two labels](Ternary/FinchletLabels.lean) and proves [the multiset classification and gap](Ternary/FinchletGap.lean).

[Appendix ZT](paper/goldbird.tex) deduces [canonicity](Ternary/GoldbirdTight.lean) and [constancy of the multiplicities](Ternary/GoldbirdConstant.lean).

[Appendix ZS](paper/pipette.tex) uses [the two profiles jointly](Ternary/PipetteTwin.lean) to [saturate all counts](Ternary/PipetteComplete.lean).

[Appendix ZR](paper/antwing.tex) restricts [hits one step from a corner](Ternary/AntwingFixed.lean) and [pairs their scores](Ternary/AntwingPaired.lean).

[Appendix ZQ](paper/skyrunner.tex) extends [the injection argument](Ternary/SkyrunnerCharge.lean) to obtain [exact interior scores](Ternary/SkyrunnerMiddle.lean).

[Appendix ZP](paper/plumelet.tex) proves [the nonconstant threshold](Ternary/PlumeletGrow.lean) and [the interior threshold](Ternary/PlumeletInterior.lean).

[Appendix ZO](paper/chinwing.tex) gives [a strict face inequality](Ternary/ChinwingStrict.lean) and [a stability bound](Ternary/ChinwingStability.lean).

[Appendix ZN](paper/waterdove.tex) verifies [partition multiplicities](Ternary/WaterdoveOrbit.lean) and [the exact invariant minimum](Ternary/WaterdoveOptimum.lean).

[Appendix ZM](paper/cloudlark.tex) proves [an exponential penalty](Ternary/CloudlarkBarrier.lean) and [the lower bound with a near-minimum corner condition](Ternary/CloudlarkLower.lean).

[Appendix ZL](paper/ladybird.tex) uses [twelve finite checks](Ternary/LadybirdTwelve.lean) and [an induction in blocks of twelve](Ternary/LadybirdProfiles.lean).

[Appendix ZK](paper/goldwing.tex) proves [concatenation](Ternary/GoldwingCount.lean) and [the simultaneous threshold](Ternary/GoldwingJoint.lean).

[Appendix ZJ](paper/stonebird.tex) builds [profile lists](Ternary/StonebirdWords.lean) and proves [distinctness and the saturation test](Ternary/StonebirdDistinct.lean).

[Appendix ZI](paper/dodo.tex) uses [complementary counts](Ternary/DodoRows.lean) to [exclude four simultaneous profile orbits](Ternary/DodoObstruction.lean).

[Appendix ZH](paper/blossomwing.tex) derives [corner frequencies](Ternary/BlossomwingCorners.lean) and [a saturation threshold](Ternary/BlossomwingThreshold.lean).

[Appendix ZG](paper/cloudwing.tex) proves [injectivity at thin boxes](Ternary/CloudwingThin.lean) and [the distinct witness count](Ternary/CloudwingDistinct.lean).

[Appendix ZF](paper/dryad.tex) uses [letter counts at actual hits](Ternary/DryadHistogram.lean) for [two rigid kinds of profile](Ternary/DryadRich.lean).

[Appendix ZE](paper/windhover.tex) counts [canonical hits](Ternary/WindhoverTest.lean) and [produces a witness at a deficient point](Ternary/WindhoverScore.lean).

[Appendix ZD](paper/sandwing.tex) proves [uniqueness at a given label](Ternary/SandwingPaint.lean) and [the frequency formula](Ternary/SandwingOrder.lean).

[Appendix ZC](paper/rosetail.tex) uses [overlapping side types](Ternary/RosetailOverlap.lean) to [classify box shapes](Ternary/RosetailShapes.lean).

[Appendix ZB](paper/emutail.tex) excludes a [three-box collision](Ternary/EmutailRotate.lean) and [extracts the side restrictions](Ternary/EmutailExtract.lean).

[Appendix ZA](paper/gliderwing.tex) constructs [binary partitions](Ternary/GliderwingCuts.lean) and [a sharp example](Ternary/GliderwingSharp.lean).

[Appendix YZ](paper/nightbird.tex) derives [individual charges](Ternary/NightbirdCosts.lean), a [frame inequality and counterexample test](Ternary/NightbirdBalance.lean).

[Appendix YY](paper/greenbrow.tex) covers [canonical boxes](Ternary/GreenbrowFlat.lean) and [boxes with at most one pair](Ternary/GreenbrowThin.lean).

[Appendix YX](paper/amberwing.tex) computes [individual face sizes](Ternary/AmberwingLabels.lean) and [corner credit](Ternary/AmberwingTips.lean).

[Appendix YW](paper/rustywing.tex) transfers the [word model](Ternary/RustywingWords.lean) to [three face and corner totals](Ternary/RustywingTotal.lean).

[Appendix YV](paper/woodnymph.tex) checks [a four-centre instance](Ternary/WoodnymphSample.lean) and [its actual mixed cover](Ternary/WoodnymphActual.lean).

[Appendix YU](paper/longtailed.tex) proves [the rate comparison](Ternary/LongtailedRate.lean) and [strict improvement over all cycle schedules](Ternary/LongtailedCompare.lean).

[Appendix YT](paper/jackbird.tex) proves [the scaled excess inequality](Ternary/JackbirdCap.lean) and [the all-dimensional upper bound](Ternary/JackbirdUpper.lean).

[Appendix YS](paper/cinereous.tex) proves [seven explicit price transitions](Ternary/CinereousLadder.lean) and [exhaustion of all dimensions](Ternary/CinereousBands.lean).

[Appendix YR](paper/meadowpipit.tex) proves [the rescaling rule](Ternary/MeadowpipitRange.lean) and [the uniform threshold step](Ternary/MeadowpipitAdvance.lean).

[Appendix YQ](paper/browncap.tex) derives [one extension](Ternary/BrowncapDiscount.lean) and [the quarter-scale estimate](Ternary/BrowncapIterate.lean).

[Appendix YP](paper/snowbird.tex) combines [the structural invariants](Ternary/SnowbirdTrees.lean) into [a compatible gain and cost inequality](Ternary/SnowbirdPrices.lean).

[Appendix YO](paper/kingrail.tex) balances [dimension](Ternary/KingrailBlocks.lean) and [average gain](Ternary/KingrailDensity.lean) by an explicit sequence of block widths.

[Appendix YN](paper/juniperwing.tex) sums gains [per open sheet](Ternary/JuniperwingTable.lean) and [over the entire product](Ternary/JuniperwingCount.lean).

[Appendix YM](paper/rubythroat.tex) gives [weighted selection](Ternary/RubythroatFilter.lean) and [the mixed-cover estimate](Ternary/RubythroatFind.lean).

[Appendix YL](paper/wrenlet.tex) constructs [mixed covers](Ternary/WrenletGrowth.lean) and [lifts the size exactly](Ternary/WrenletLift.lean).

[Appendix YK](paper/stripehead.tex) justifies [occurrence removal](Ternary/StripeheadRemove.lean) and [the simultaneous remainder](Ternary/StripeheadReserve.lean).

[Appendix YJ](paper/queenbird.tex) resolves [the common-child case](Ternary/QueenbirdParallel.lean) and proves [simultaneous separation](Ternary/QueenbirdOrigins.lean).

[Appendix YI](paper/stumpbill.tex) proves [detection of moves](Ternary/StumpbillStrict.lean) and [control at each lower precision](Ternary/StumpbillSlope.lean).

[Appendix YH](paper/harlequin.tex) compares [opposite branches](Ternary/HarlequinCross.lean) as well as [moves in the same branch](Ternary/HarlequinParallel.lean).

[Appendix YG](paper/maskedowl.tex) builds [the tree](Ternary/MaskedowlNode.lean) and checks [all reserves without repetitions](Ternary/MaskedowlSeat.lean).

[Appendix YF](paper/helmetbird.tex) counts [the masks used at a fork](Ternary/HelmetbirdLedger.lean) and proves [the two-branch identity](Ternary/HelmetbirdJoin.lean).

[Appendix YE](paper/greyshrike.tex) proves [the local product rule](Ternary/GreyshrikeProduct.lean) and [its indexed form for partitions](Ternary/GreyshrikeTriple.lean).

[Appendix YD](paper/palehead.tex) records the [precise moves](Ternary/PaleheadSites.lean) and [how many starting cells admit them](Ternary/PaleheadCount.lean).

[Appendix YC](paper/reedtail.tex) proves [the fork equations](Ternary/ReedtailFork.lean) and [the quadratic block size](Ternary/ReedtailChains.lean).

[Appendix YB](paper/papyrus.tex) proves the [explicit finite bound](Ternary/PapyrusTransfer.lean) and [unrestricted asymptotic coefficient](Ternary/PapyrusBound.lean) of $177/7$.

[Appendix YA](paper/rosewing.tex) uses [disjoint distance filters](Ternary/RosewingWeights.lean) to produce an [unrestricted local certificate](Ternary/RosewingField.lean).

[Appendix XZ](paper/alula.tex) proves the [centred identity](Ternary/AlulaCentring.lean) and [pointwise summation](Ternary/AlulaPool.lean).

[Appendix XY](paper/greaterwing.tex) gives the [diagonal cost](Ternary/GreaterwingDiagonal.lean) and [all-triples estimate](Ternary/GreaterwingIntegrate.lean).

[Appendix XX](paper/bobwhite.tex) proves the [uncapped grid estimate](Ternary/BobwhiteGrid.lean) and [window transfer](Ternary/BobwhiteWindow.lean).

[Appendix XW](paper/batbird.tex) checks [the split at the zero key](Ternary/BatbirdCorner.lean) and [the complete list of size triples](Ternary/BatbirdPass.lean).

[Appendix XV](paper/tricolour.tex) proves the [high-mass bound](Ternary/TricolourScores.lean) and [sorted low-mass reduction](Ternary/TricolourInspect.lean).

[Appendix XU](paper/bricktail.tex) sums the [affine and finite page prices](Ternary/BricktailAffine.lean) over [all three pages](Ternary/BricktailTriple.lean).

[Appendix XT](paper/dovelet.tex) checks the [unordered reduction](Ternary/DoveletLift.lean) and [all sixteen length pairs](Ternary/DoveletCases.lean).

[Appendix XS](paper/stiltfinch.tex) checks [the shifted accounting identity](Ternary/StiltfinchPricing.lean) and [page invariance](Ternary/StiltfinchPage.lean).

[Appendix XR](paper/barbtail.tex) excludes [both orders of the critical pair](Ternary/BarbtailOrder.lean) and [certifies minimum width two](Ternary/BarbtailOptimal.lean).

[Appendix XQ](paper/daggerbill.tex) shows [persistence of the overlap](Ternary/DaggerbillConflict.lean) and [failure of coherence under relabelling](Ternary/DaggerbillRelabel.lean).

[Appendix XP](paper/ashwing.tex) derives [the three required forms](Ternary/AshwingThree.lean) and [the order obstruction on actual sharp instances](Ternary/AshwingRobust.lean).

[Appendix XO](paper/feathertail.tex) checks [the forcing pairs](Ternary/FeathertailDetermine.lean) and [their lifted versions](Ternary/FeathertailPaths.lean).

[Appendix XN](paper/blueplume.tex) proves [joint containment](Ternary/BlueplumeTogether.lean) and [persistence under even regrouping](Ternary/BlueplumeRegroup.lean).

[Appendix XM](paper/peregrinus.tex) checks [distinct realized profiles](Ternary/PeregrinusPatterns.lean) and [the minimum number of labels](Ternary/PeregrinusRequired.lean).

[Appendix XL](paper/pearleye.tex) proves [uniqueness on a fixed face](Ternary/PearleyeUnique.lean) and [acceptance at width two](Ternary/PearleyeCheck.lean).

[Appendix XK](paper/flamefinch.tex) proves [disjointness of leaf shadows](Ternary/FlamefinchLeaves.lean) and [all central intersections](Ternary/FlamefinchStar.lean).

[Appendix XJ](paper/greycap.tex) checks [the actual mixed equation](Ternary/GreycapFamily.lean) and [exact cost for all guard depths](Ternary/GreycapEquality.lean).

[Appendix XI](paper/bluebreast.tex) uses [a second guard partition](Ternary/BluebreastWings.lean) with [an exact pointwise identity](Ternary/BluebreastBalance.lean).

[Appendix XH](paper/greenbreast.tex) proves [the central recursion](Ternary/GreenbreastCentre.lean) and [its exact cost](Ternary/GreenbreastReplace.lean).

[Appendix XG](paper/leafbirdtail.tex) proves [guard multiplicity](Ternary/LeafbirdtailPrepend.lean) and [preservation of the group labels](Ternary/LeafbirdtailPreserve.lean).

[Appendix XF](paper/sootywing.tex) certifies [the four-coordinate switches](Ternary/SootywingTiles.lean) and [the resulting panels](Ternary/SootywingHeads.lean).

[Appendix XE](paper/thrushlet.tex) checks [ordered overlaps](Ternary/ThrushletOriented.lean) and [the complete sufficient certificate](Ternary/ThrushletCertificate.lean).

[Appendix XD](paper/kitefinch.tex) gives [a joint witness search](Ternary/KitefinchSearch.lean) and [its exact width specification](Ternary/KitefinchWidth.lean).

[Appendix XC](paper/lancebill.tex) checks [profile equality](Ternary/LancebillProfile.lean) and [the exact one-profile recursion](Ternary/LancebillEliminate.lean).

[Appendix XB](paper/rufftail.tex) checks [reachable positions](Ternary/RufftailReach.lean) and [simultaneous reachability](Ternary/RufftailSimultaneous.lean).

[Appendix XA](paper/rockpigeon.tex) turns [local width](Ternary/RockpigeonWidth.lean) into [a strict bound with unbounded global labels](Ternary/RockpigeonSurplus.lean).

[Appendix WZ](paper/bronzewing.tex) proves [directional containment](Ternary/BronzewingContainment.lean) and [a sufficient test on the remaining list](Ternary/BronzewingRemaining.lean).

[Appendix WY](paper/sharpwing.tex) separates [labels and anchors](Ternary/SharpwingAnchor.lean) in [a local-to-global mixed bound](Ternary/SharpwingAtlas.lean).

[Appendix WX](paper/pygmyowl.tex) establishes [filling without mixedness](Ternary/PygmyowlTags.lean) and [rates for four and five labels](Ternary/PygmyowlCredit.lean).

[Appendix WW](paper/kingquail.tex) proves [joint recovery](Ternary/KingquailRecover.lean) and [background-dependent pricing](Ternary/KingquailFace.lean).

[Appendix WV](paper/hookbill.tex) converts a [common fractional price](Ternary/HookbillPrices.lean) into [a global surplus](Ternary/HookbillRate.lean).

[Appendix WU](paper/blackspur.tex) proves [directional stability](Ternary/BlackspurDirection.lean) and [integration after removing earlier shadows](Ternary/BlackspurRegion.lean).

[Appendix WT](paper/silvercap.tex) extends [projection](Ternary/SilvercapEnlarge.lean) and [transfer](Ternary/SilvercapEntry.lean) to larger frames.

[Appendix WS](paper/whistlingduck.tex) gives [the rational-budget inequality](Ternary/WhistlingduckSplit.lean) and [the three-quarter exponent and converse](Ternary/WhistlingduckSparse.lean).

[Appendix WR](paper/snowcrest.tex) rounds [both sides of the fourth root](Ternary/SnowcrestRoot.lean) and obtains [the integer tradeoff](Ternary/SnowcrestFine.lean).

[Appendix WQ](paper/siberianjay.tex) bounds [all arrivals](Ternary/SiberianjayArrival.lean) and then [total demand](Ternary/SiberianjayBalance.lean) at the selected scales.

[Appendix WP](paper/orangebreast.tex) protects [all three truncated degrees](Ternary/OrangebreastSiblings.lean) and gives [the resulting demand floor](Ternary/OrangebreastNeeded.lean).

[Appendix WO](paper/lightwing.tex) proves [single-source transport](Ternary/LightwingPickup.lean) and [the demand inequality](Ternary/LightwingDemand.lean).

[Appendix WN](paper/goosefinch.tex) bounds [the incoming depth charge](Ternary/GoosefinchDepth.lean) and [the source pair cost](Ternary/GoosefinchPairs.lean).

[Appendix WM](paper/screamer.tex) proves a [cubic interpolation inequality](Ternary/ScreamerTangent.lean) and [the bound on all arriving weights](Ternary/ScreamerArrivals.lean).

[Appendix WL](paper/capercaillie.tex) charges [one comparison](Ternary/CapercaillieOffer.lean) in each failed triple and bounds [the surviving sum](Ternary/CapercaillieTotal.lean).

[Appendix WK](paper/ridgetop.tex) forces [a repeated orientation](Ternary/RidgetopThrice.lean) and proves [at most six times the error tolerance in common columns](Ternary/RidgetopWidth.lean).

[Appendix WJ](paper/redcrest.tex) proves [the two rows survive deletion](Ternary/RedcrestFaces.lean) and [a collision theorem for fans](Ternary/RedcrestClash.lean).

[Appendix WI](paper/bluehood.tex) finds [a central line through each contributing box](Ternary/BluehoodVisibility.lean) and [the forced missing letter](Ternary/BluehoodOmission.lean).

[Appendix WH](paper/olivewing.tex) proves [the common occurrence](Ternary/OlivewingBridge.lean) and [the fan lemma using three separate pairs](Ternary/OlivewingFan.lean).

[Appendix WG](paper/moorhen.tex) proves [the two-plane puncture](Ternary/MoorhenPuncture.lean) and [its orientation by an actual occurrence](Ternary/MoorhenOrient.lean).

[Appendix WF](paper/tawnyeye.tex) gives [the homogeneous fifth-power inequality](Ternary/TawnyeyeTrade.lean) and [the four-fifths exponent on the full sparse range](Ternary/TawnyeyeSparse.lean).

[Appendix WE](paper/lackey.tex) sets [integer thresholds](Ternary/LackeyRound.lean), absorbs [the quadratic error](Ternary/LackeyAbsorb.lean) and [cancels the common factor](Ternary/LackeyCancel.lean).

[Appendix WD](paper/yellowwing.tex) preserves [the potential up to a shifted cutoff](Ternary/YellowwingTogether.lean) and [improves its lower bound](Ternary/YellowwingEnvelope.lean).

[Appendix WC](paper/topknot.tex) proves [the clipped collision price](Ternary/TopknotCross.lean) and [the new second moment](Ternary/TopknotFlow.lean).

[Appendix WB](paper/tangara.tex) proves [lossless clipping along a move](Ternary/TangaraClip.lean) and [the new first moment](Ternary/TangaraOrdered.lean).

[Appendix WA](paper/grayhood.tex) recovers [eight elevenths of a potential](Ternary/GrayhoodSiblings.lean) and [the new directional demand](Ternary/GrayhoodThreshold.lean).

[Appendix VZ](paper/tigerfinch.tex) builds [a common line price](Ternary/TigerfinchCrest.lean) and [sums it on the heavy side of a resampling](Ternary/TigerfinchPanel.lean).

[Appendix VY](paper/bluecap.tex) proves [the general tradeoff](Ternary/BluecapTrade.lean) and [the new exponent for few heavy windows](Ternary/BluecapDensity.lean).

[Appendix VX](paper/cloudfinch.tex) chooses [integer weights](Ternary/CloudfinchTangent.lean) and proves [a large weighted demand](Ternary/CloudfinchThreshold.lean) without a loss from large degrees.

[Appendix VW](paper/topaza.tex) proves [the weighted collision estimate](Ternary/TopazaFlux.lean) with [one fewer independent sum](Ternary/TopazaPack.lean).

[Appendix VV](paper/whiskerwing.tex) bounds [the weighted third moment](Ternary/WhiskerwingCubic.lean) with [one price budget](Ternary/WhiskerwingPurse.lean) for either transverse direction.

[Appendix VU](paper/specklewing.tex) proves [the reduced-index collision bound](Ternary/SpecklewingWash.lean), including the missing side test and an [interior example](Ternary/SpecklewingInterior.lean).

[Appendix VT](paper/violetcap.tex) locates [an opening with a surviving receipt](Ternary/VioletcapAdvance.lean) and proves [agreement of its missing letter](Ternary/VioletcapAgree.lean).

[Appendix VS](paper/whiteneck.tex) proves [the two-plane obstruction](Ternary/WhiteneckExposed.lean) even with singleton sides in the rest of the grid.

[Appendix VR](paper/barbthroat.tex) improves the [width-eight bounds](Ternary/BarbthroatFloors.lean) and proves [resilience under deletion](Ternary/BarbthroatDeletion.lean).

[Appendix VQ](paper/variedwing.tex) gives [two uniform prices after deletions](Ternary/VariedwingRobust.lean), without first fixing the source order.

[Appendix VP](paper/ridgetail.tex) raises the [eight-axis nonpoint floor to 248](Ternary/RidgetailBound.lean) with [explicit integer certificates](Ternary/RidgetailSqueeze.lean).

[Appendix VO](paper/redcap.tex) separates [low](Ternary/RedcapLow.lean), [middle](Ternary/RedcapMiddle.lean) and [high](Ternary/RedcapHigh.lean) star-depth tests for the eight-axis profile.

[Appendix VN](paper/shama.tex) charges [all axes without lines](Ternary/ShamaBlank.lean) and deduces [a discrete eight-axis trade](Ternary/ShamaPrice.lean).

[Appendix VM](paper/sunlark.tex) gives [explicit width-eight lower bounds](Ternary/SunlarkNine.lean) through dimension twelve and an [all-dimensional source price](Ternary/SunlarkWidth.lean).

[Appendix VL](paper/whitetail.tex) proves [stronger source prices](Ternary/WhitetailSources.lean) and a [dimension-twelve deletion budget](Ternary/WhitetailEight.lean).

[Appendix VK](paper/chattybird.tex) raises [nonpoint floors](Ternary/ChattybirdLift.lean) to 39, 72, 133 and 247 and [matches the exact prices](Ternary/ChattybirdTable.lean).

[Appendix VJ](paper/slimbill.tex) proves [at least 21 on four axes without point demands](Ternary/SlimbillBound.lean) via a [common pointed cut](Ternary/SlimbillCut.lean).

[Appendix VI](paper/antvireo.tex) shows that [twelve sections have at most one spare unit](Ternary/AntvireoWidth.lean) for a hypothetical list of size twenty.

[Appendix VH](paper/blacktop.tex) proves the [one-full-box bound for pointed minimum cubes](Ternary/BlacktopPointed.lean) by charging two sections to the same parent boxes.

[Appendix VG](paper/lyrebirdfinch.tex) links the [complementary cap](Ternary/LyrebirdfinchCap.lean) to a [two-direction alternative](Ternary/LyrebirdfinchFork.lean).

[Appendix VF](paper/buntingbird.tex) chooses [complementary widths](Ternary/BuntingbirdOrientation.lean) when a minimum cube has point boxes and at least two full boxes.

[Appendix VE](paper/redpollfinch.tex) combines [minimum sections](Ternary/RedpollfinchNarrow.lean) with [two width charges](Ternary/RedpollfinchPrice.lean).

[Appendix VD](paper/brushtail.tex) bounds [full rank on a cube](Ternary/BrushtailPrice.lean) by the list size minus six.

[Appendix VC](paper/sapayoa.tex) counts [parent and section ranks](Ternary/SapayoaSlices.lean) with a [top-rank constraint](Ternary/SapayoaTop.lean).

[Appendix VB](paper/xenicus.tex) derives a [parallel line demand](Ternary/XenicusVacancy.lean) without imposing coverage of points.

[Appendix VA](paper/xenops.tex) gives a [three-template separation](Ternary/XenopsSplit.lean) for arbitrary suffixes.

[Appendix UZ](paper/forestking.tex) proves an [obstruction](Ternary/ForestkingColumns.lean) to the earlier suffix test in every coordinate order.

[Appendix UY](paper/paintedwing.tex) verifies [a columnwise executable check for coherence](Ternary/PaintedwingCheck.lean).

[Appendix UX](paper/bluebird.tex) proves [a surplus per suitable group with any singleton counts](Ternary/BluebirdGroups.lean) using compatibility only on actual shadow intersections.

[Appendix UW](paper/russetwing.tex) proves [automatic transfer for suitable groups](Ternary/RussetwingInactive.lean) by the two possible shadow statuses.

[Appendix UV](paper/silveryeye.tex) proves [the three-statistic transfer theorem](Ternary/SilveryeyeSufficient.lean).

[Appendix UU](paper/pinkwing.tex) uses [one extra mark demand per group](Ternary/PinkwingBudget.lean) in the local integration theorem.

[Appendix UT](paper/goldenthroat.tex) gives [a local-to-global theorem for compatible overlapping shadows](Ternary/GoldenthroatGlue.lean).

[Appendix US](paper/monarchfly.tex) proves [summation on unions of parallel faces](Ternary/MonarchflyDomains.lean).

[Appendix UR](paper/hihi.tex) checks [the second bit on and off each shadow](Ternary/HihiBits.lean).

[Appendix UQ](paper/bandbird.tex) proves the [common fixed-slot factorization for trace sums](Ternary/BandbirdVolume.lean).

[Appendix UP](paper/fairyfly.tex) computes the [full projected mark cost on each face](Ternary/FairyflyMass.lean).

[Appendix UO](paper/ravenhawk.tex) defines [marked shadows and arbitrary coordinate frames](Ternary/RavenhawkShadow.lean).

[Appendix UN](paper/brushturkey.tex) proves the [size-free thin clique theorem](Ternary/BrushturkeyBound.lean), strict for a nonempty ordinary family.

[Appendix UM](paper/prinia.tex) obtains [the mixed panel bound without a separate separation hypothesis](Ternary/PriniaPanels.lean).

[Appendix UL](paper/potoobird.tex) proves [automatic separation by selecting two actual occurrences](Ternary/PotoobirdMeet.lean).

[Appendix UK](paper/rufouswing.tex) constructs [tight templates by recording all constant columns](Ternary/RufouswingTight.lean).

[Appendix UJ](paper/sparrowlark.tex) gives the [separated-strip conservation law and bound](Ternary/SparrowlarkConservation.lean).

[Appendix UI](paper/goshawk.tex) proves [the per-group and summed account identities](Ternary/GoshawkAccounts.lean) without group-size estimates.

[Appendix UH](paper/mannikin.tex) computes the [global odd-lane prices of fitted groups](Ternary/MannikinGlobal.lean).

[Appendix UG](paper/ricebird.tex) computes the [exact odd-lane price of every mask](Ternary/RicebirdPrice.lean).

[Appendix UF](paper/snowcap.tex) proves [joint packing into one common parity lane](Ternary/SnowcapPacking.lean).

[Appendix UE](paper/dawncaller.tex) proves an [exact surplus identity per ordinary group](Ternary/DawncallerSpare.lean).

[Appendix UD](paper/humminghawk.tex) proves [pointwise vanishing in separated strips](Ternary/HumminghawkMiss.lean).

[Appendix UC](paper/moonbird.tex) identifies [the two normalized lane totals](Ternary/MoonbirdTwo.lean) for every fitted partial double.

[Appendix UB](paper/starchaser.tex) gives the [row calculus for the two parity tests](Ternary/StarchaserTests.lean).

[Appendix UA](paper/pitohui.tex) proves [signed cancellation of mask marks](Ternary/PitohuiMasks.lean) from physical disjointness.

[Appendix TZ](paper/rockthrush.tex) computes the [signed mass of physical strips](Ternary/RockthrushBalance.lean).

[Appendix TY](paper/honeybuzzard.tex) links [all three forced deficit tails](Ternary/HoneybuzzardJoint.lean) using a common middle witness.

[Appendix TX](paper/tropicfinch.tex) proves an [exact graph test for the nested switches](Ternary/TropicfinchOrders.lean).

[Appendix TW](paper/thickknee.tex) proves the [nested two-switch criterion](Ternary/ThickkneePlan.lean).

[Appendix TV](paper/helmetbill.tex) links [deficit tails by alternating walks](Ternary/HelmetbillPair.lean).

[Appendix TU](paper/mountainwren.tex) performs [simultaneous component switches](Ternary/MountainwrenEdges.lean) on the actual tails.

[Appendix TT](paper/pettybird.tex) proves the [tail-dependent selector criterion](Ternary/PettybirdSelect.lean).

[Appendix TS](paper/flyrobin.tex) computes the [exact two-cover cost and pooled reserve](Ternary/FlyrobinExact.lean).

[Appendix TR](paper/fourspot.tex) shows [equivalence to a finite mask completion](Ternary/FourspotConverse.lean).

[Appendix TQ](paper/verdin.tex) proves the [two-cover criterion](Ternary/VerdinTest.lean) with one exceptional mass value.

[Appendix TP](paper/dovesong.tex) derives the [total tail mass equations](Ternary/DovesongTotals.lean) and the [single-occurrence rule](Ternary/DovesongOne.lean).

[Appendix TO](paper/antbird.tex) relates [all six sections on one tail set](Ternary/AntbirdSlices.lean).

[Appendix TN](paper/forestfinch.tex) constructs an [injective choice of three deficit tails](Ternary/ForestfinchTriad.lean) per axis.

[Appendix TM](paper/whiteface.tex) gives an [arbitrary-axis nonnegative-net test](Ternary/WhitefacePositive.lean).

[Appendix TL](paper/nestingbird.tex) locates an [incoming face on the deficient panel](Ternary/NestingbirdCut.lean).

[Appendix TK](paper/quelea.tex) proves the [global signed tiling inequality](Ternary/QueleaGlobal.lean) and a [confinement criterion](Ternary/QueleaClosed.lean).

[Appendix TJ](paper/whydah.tex) finds [one- and two-switch witnesses](Ternary/WhydahDirection.lean) in distinct fibres.

[Appendix TI](paper/graywing.tex) compares [anchored cost with distinct positive fibres](Ternary/GraywingBooks.lean).

[Appendix TH](paper/canopybird.tex) partitions [both budgets](Ternary/CanopybirdRent.lean) over arbitrary Boolean subcube tilings.

[Appendix TG](paper/hawkeagle.tex) constructs a [mixed cover from nonnegative nets](Ternary/HawkeagleFloor.lean).

[Appendix TF](paper/crimsonchat.tex) proves [fibrewise cancellation](Ternary/CrimsonchatImage.lean) with strict-sign witnesses.

[Appendix TE](paper/skylarkfinch.tex) gives the [signed contraction identity](Ternary/SkylarkfinchImage.lean) on arbitrary panels.

[Appendix TD](paper/cranehawk.tex) proves [global compensation](Ternary/CranehawkJoint.lean) with [a necessary collision bound](Ternary/CranehawkMixed.lean) for every deficient root.

[Appendix TC](paper/frostwing.tex) closes [the width-three exception](Ternary/FrostwingIn.lean) by counting half-units.

[Appendix TB](paper/shiningbird.tex) proves [a price on every free set](Ternary/ShiningbirdWidth.lean).

[Appendix TA](paper/owletnightjar.tex) bounds [all clear directions together](Ternary/OwletnightjarExit.lean).

[Appendix SZ](paper/myrtlefinch.tex) normalizes [the signs of all terms in a pool](Ternary/MyrtlefinchSign.lean).

[Appendix SY](paper/leaftosser.tex) identifies [isolated unpaid vertices](Ternary/LeaftosserNeed.lean) and their [neighbours](Ternary/LeaftosserReply.lean).

[Appendix SX](paper/sapphirefly.tex) prices [rivals at a shared vertex](Ternary/SapphireflyCharge.lean) without charging their magnitudes.

[Appendix SW](paper/eagleowl.tex) matches [opposite signed class totals](Ternary/EagleowlMatch.lean).

[Appendix SV](paper/blossomhead.tex) pools [coincident exceptional faces](Ternary/BlossomheadSheet.lean) before charging an interference.

[Appendix SU](paper/teita.tex) excludes [every seven-member component](Ternary/TeitaEight.lean) and updates the [closed-class degree obstruction](Ternary/TeitaCredit.lean).

[Appendix ST](paper/redwing.tex) proves the [column formula](Ternary/RedwingWeights.lean) and its [three values](Ternary/RedwingCensus.lean).

[Appendix SS](paper/eremomela.tex) compares [all seven rows](Ternary/EremomelaRows.lean) with the [gap in the column sum](Ternary/EremomelaBand.lean).

[Appendix SR](paper/bronzemannikin.tex) determines the [six-cell depth sums](Ternary/BronzemannikinCells.lean) by an [integer rounding argument](Ternary/BronzemannikinUnits.lean).

[Appendix SQ](paper/helmetshrike.tex) reduces [order seven to pair sides alone](Ternary/HelmetshrikeDescend.lean) by [filling a missing letter](Ternary/HelmetshrikeFill.lean).

[Appendix SP](paper/brushfinch.tex) transports [solidity and partitions](Ternary/BrushfinchPullback.lean) through restrictions while tracking [singleton sides](Ternary/BrushfinchCost.lean).

[Appendix SO](paper/spurfowl.tex) reduces [order seven](Ternary/SpurfowlVacant.lean) to a column eligible for star completion.

[Appendix SN](paper/malimbe.tex) gives the [joint two-section price](Ternary/MalimbeJoint.lean) with [exact size data](Ternary/MalimbeCommon.lean).

[Appendix SM](paper/woodshrike.tex) partitions [the common union of two sections](Ternary/WoodshrikeShare.lean) using only one of the two completions.

[Appendix SL](paper/oriolefinch.tex) rules out [a fourfold hit on a small star section](Ternary/OriolefinchStar.lean) by [vanishing of the second pair](Ternary/OriolefinchVanish.lean).

[Appendix SK](paper/yellowfront.tex) excludes [all six-vertex ordinary components](Ternary/YellowfrontSeven.lean) after mixed-cover reduction.

[Appendix SJ](paper/blackbun.tex) realises an [even-row identity](Ternary/BlackbunIdentity.lean) by [at most six masks](Ternary/BlackbunPartition.lean).

[Appendix SI](paper/rivertern.tex) shows that [both alternative representations](Ternary/RiverternJoint.lean) must occur with the very same two new factors.

[Appendix SH](paper/halfcollar.tex) determines the [three side choices](Ternary/HalfcollarOrder.lean) and their [forced residuals](Ternary/HalfcollarRows.lean).

[Appendix SG](paper/leaflove.tex) extracts the [binary side span](Ternary/LeafloveExtract.lean) even for nested residual supports.

[Appendix SF](paper/tuftbill.tex) shows how an [intersecting pair](Ternary/TuftbillPivot.lean) exposes an independent coordinate cut.

[Appendix SE](paper/yellowcrown.tex) pays for [one common parity partition](Ternary/YellowcrownPayout.lean) and [settles the disjoint pair case](Ternary/YellowcrownDisjoint.lean).

[Appendix SD](paper/crestedhawk.tex) identifies [the three equal parity signals](Ternary/CrestedhawkParity.lean) and [the disjointness of their representations](Ternary/CrestedhawkDistinct.lean).

[Appendix SC](paper/jackalhawk.tex) establishes [the two possible cut profiles](Ternary/JackalhawkCensus.lean) and [the only one needing a joint construction](Ternary/JackalhawkReduction.lean).

[Appendix SB](paper/parrotfinch.tex) proves [a strict saving in physical masks through order four](Ternary/ParrotfinchFour.lean) and [glues the three letter sections](Ternary/ParrotfinchGlue.lean).

[Appendix SA](paper/gouldian.tex) shows [why a three-entry cut forces all four cuts to be occupied](Ternary/GouldianClosure.lean).

[Appendix RZ](paper/nightowl.tex) proves [the symmetric-difference exchange](Ternary/NightowlExchange.lean) and [its stability under removing a constant column](Ternary/NightowlConstant.lean).

[Appendix RY](paper/kiwi.tex) turns [completed lists](Ternary/KiwiSplit.lean) into [bounds at arbitrary test boxes](Ternary/KiwiRealise.lean) and [degree obstructions](Ternary/KiwiDegree.lean).

[Appendix RX](paper/citrilfinch.tex) gives [a family of integer prices](Ternary/CitrilfinchFrontier.lean) as well as [a closed-form bound](Ternary/CitrilfinchTriple.lean) with arbitrary exceptions.

[Appendix RW](paper/bluegill.tex) combines [parity cancellation](Ternary/BluegillFlat.lean) and [interpolation](Ternary/BluegillScale.lean) for coincident exceptions.

[Appendix RV](paper/roughleg.tex) introduces an [even list with exceptions](Ternary/RoughlegModel.lean) and its [splitting axis](Ternary/RoughlegSpread.lean).

[Appendix RU](paper/orangechat.tex) deduces [a degree spectrum in the local dimension of one box](Ternary/OrangechatOrder.lean).

[Appendix RT](paper/wryneck.tex) proves [a partial double even with one neighbour losing pair positions](Ternary/WryneckDrop.lean).

[Appendix RS](paper/sunangel.tex) turns [any neighbourhood into an even list of a single key](Ternary/SunangelGraft.lean).

[Appendix RR](paper/greenfinch.tex) proves [the reduced mean-degree threshold and its additive margin](Ternary/GreenfinchReduced.lean).

[Appendix RQ](paper/needletail.tex) raises [the connected threshold to 360/71 with any number of masks](Ternary/NeedletailConnected.lean).

[Appendix RP](paper/millbird.tex) proves [a lower joint cost for the two directions of each crossing](Ternary/MillbirdTandem.lean).

[Appendix RO](paper/honeyguide.tex) uses [both directions of each external edge in a class-weighted bound](Ternary/HoneyguideCredits.lean).

[Appendix RN](paper/treefinch.tex) bounds [the aggregate share of a single incoming box](Ternary/TreefinchCapacity.lean).

[Appendix RM](paper/beecreeper.tex) excludes [all five-vertex components after reduction](Ternary/BeecreeperSix.lean).

[Appendix RL](paper/waterpipit.tex) proves [a distance gap even inside open classes](Ternary/WaterpipitTwins.lean).

[Appendix RK](paper/weaverbird.tex) proves [the joint perimeter identity and unique triangle completion](Ternary/WeaverbirdJoint.lean).

[Appendix RJ](paper/longclaw.tex) gives [an arbitrary-union test and a directed two-vertex bound](Ternary/LongclawCharges.lean).

[Appendix RI](paper/redbird.tex) constructs [optimal directed differences with a matching lower bound](Ternary/RedbirdOptimal.lean).

[Appendix RH](paper/whitecap.tex) proves [the missing-edge theorem for directed side mismatches](Ternary/WhitecapExposed.lean).

[Appendix RG](paper/barnowl.tex) proves [the reduced-cover criterion without a connectivity restriction](Ternary/BarnowlDensity.lean).

[Appendix RF](paper/coucal.tex) gives [a constructive compression by independent sets and actual edge cells](Ternary/CoucalCompress.lean).

[Appendix RE](paper/pipipi.tex) allows [31 exceptional triangles at average degree 86/17](Ternary/PipipiAverage.lean).

[Appendix RD](paper/quailthrush.tex) proves [the compensation formula](Ternary/QuailthrushComponents.lean) and [the sharp eight-unit example](Ternary/QuailthrushSharp.lean).

[Appendix RC](paper/pinefinch.tex) shows [which degrees earn refunds in the pure part](Ternary/PinefinchSaving.lean).

[Appendix RB](paper/shorelark.tex) proves [the vertex-dependent entropy tariff](Ternary/ShorelarkSum.lean).

[Appendix RA](paper/ploverling.tex) keeps [the cancellation between open and closed parts](Ternary/PloverlingDivide.lean).

[Appendix QZ](paper/greenthroat.tex) shows [how to apply the class bound to partial support](Ternary/GreenthroatOpen.lean).

[Appendix QY](paper/booby.tex) derives [all the dyadic entropy slopes on partial support](Ternary/BoobyTangent.lean).

[Appendix QX](paper/sandgrouse.tex) proves [the degree-five support estimate without a completion](Ternary/SandgrousePrice.lean).

[Appendix QW](paper/kingeider.tex) proves [the connected ordinary-graph and shared-side tests](Ternary/KingeiderConnected.lean).

[Appendix QV](paper/woodcreeper.tex) shows [exact cancellation of masks in the entropy estimate](Ternary/WoodcreeperImbalance.lean).

[Appendix QU](paper/reedbunting.tex) derives [the class-size correction for arbitrary masks](Ternary/ReedbuntingMixed.lean).

[Appendix QT](paper/skuabird.tex) proves [the average-degree-five test for mixed covers](Ternary/SkuabirdMixed.lean).

[Appendix QS](paper/snowbunting.tex) retains [the whole nonempty-row rebate for repeated and untargeted edges](Ternary/SnowbuntingRepeated.lean).

[Appendix QR](paper/heronbill.tex) proves [the connected-graph criterion at average degree 86/17](Ternary/HeronbillConnected.lean).

[Appendix QQ](paper/redshank.tex) derives [a weighted bill from the number of outside neighbors](Ternary/RedshankFees.lean).

[Appendix QP](paper/pochard.tex) proves [the weighted inequality with occurrence multiplicities](Ternary/PochardWeighted.lean).

[Appendix QO](paper/mountainjay.tex) characterizes [classes that meet other classes](Ternary/MountainjayClass.lean).

[Appendix QN](paper/velvetwing.tex) proves [the flow floor for a visible class](Ternary/VelvetwingFlow.lean).

[Appendix QM](paper/redhead.tex) controls [incidences across singleton-pattern classes](Ternary/RedheadLeakage.lean).

[Appendix QL](paper/knot.tex) gives [a logarithmic average-degree criterion via the second moment](Ternary/KnotLogarithmic.lean).

[Appendix QK](paper/snowfinch.tex) proves [the general distance criterion and its diameter-two specialization](Ternary/SnowfinchDiameter.lean).

[Appendix QJ](paper/smew.tex) bounds [the scaled bill at an arbitrary cutoff](Ternary/SmewGroup.lean).

[Appendix QI](paper/beardedreedling.tex) derives [exponential decay of joint marks of two actual cells](Ternary/BeardedreedlingPrice.lean).

[Appendix QH](paper/seagull.tex) allows [different local rules at different boxes](Ternary/SeagullMixture.lean).

[Appendix QG](paper/owlfinch.tex) proves [the cell disagreement bound including multiplicities](Ternary/OwlfinchResidual.lean).

[Appendix QF](paper/fairywren.tex) proves [the average-degree 26/5 criterion for recursive partitions](Ternary/FairywrenTree.lean).

[Appendix QE](paper/silverwing.tex) proves [the exact half-overlap identity for packed siblings](Ternary/SilverwingEqual.lean).

[Appendix QD](paper/waterthrush.tex) reduces [the average-degree 26/5 test to local cell costs](Ternary/WaterthrushHalf.lean).

[Appendix QC](paper/silverbill.tex) proves [end-local parity cancellation](Ternary/SilverbillBound.lean).

[Appendix QB](paper/whipbird.tex) checks [rational caps for maximum degrees six to eight](Ternary/WhipbirdExamples.lean).

[Appendix QA](paper/striatedfinch.tex) computes [the exact binomial exposure tail](Ternary/StriatedfinchTail.lean).

[Appendix PZ](paper/swamphen.tex) uses [dyadic subtotals to bound depth by physical degree](Ternary/SwamphenDegree.lean).

[Appendix PY](paper/broadwing.tex) gives [a degree criterion with a splitting-depth cap](Ternary/BroadwingShallow.lean).

[Appendix PX](paper/coppersmith.tex) proves [the budget for nonempty rows](Ternary/CoppersmithSpare.lean).

[Appendix PW](paper/reedwarbler.tex) demands [a simultaneous marked path and exit](Ternary/ReedwarblerCongestion.lean).

[Appendix PV](paper/bronzeeye.tex) restricts [the shared-side test to routes with a positive exit](Ternary/BronzeeyeThreshold.lean).

[Appendix PU](paper/crestedlark.tex) writes the tariff as [a fixed entropy plus cut capacity](Ternary/CrestedlarkBill.lean).

[Appendix PT](paper/mangotree.tex) computes [the exact static switch tariff](Ternary/MangotreeGlobal.lean) from physical edge data.

[Appendix PS](paper/skatebird.tex) allows [arbitrary relays](Ternary/SkatebirdTransport.lean) in the three omission cuts of each child.

[Appendix PR](paper/seedcracker.tex) gives the [entropy interpolation](Ternary/SeedcrackerDepth.lean) with the seven-window price.

[Appendix PQ](paper/flowerpiercer.tex) proves [the average-degree-five criterion](Ternary/FlowerpiercerDegree.lean) and [the bound retaining local surpluses](Ternary/FlowerpiercerGlobal.lean).

[Appendix PP](paper/titmouse.tex) handles [three triangles sharing an edge](Ternary/TitmouseDouble.lean) via an [isolated leaf](Ternary/TitmouseLeaf.lean).

[Appendix PO](paper/groundlark.tex) bounds the charge for [one common vertex](Ternary/GroundlarkOne.lean).

[Appendix PN](paper/emeraldtoucan.tex) relates [physical diagonals](Ternary/EmeraldtoucanTips.lean) to [cross-polygon repairs](Ternary/EmeraldtoucanPivot.lean).

[Appendix PM](paper/firetail.tex) splits off a [marked triangle](Ternary/FiretailPeel.lean) and [an edge-disjoint square](Ternary/FiretailSquare.lean).

[Appendix PL](paper/cootbill.tex) proves [the charge bound for seven-cycles](Ternary/CootbillCost.lean) using actual neighbouring repairs.

[Appendix PK](paper/marshwren.tex) recognizes [seven-cycles](Ternary/MarshwrenCircuit.lean) and [the two possible hints](Ternary/MarshwrenLocation.lean).

[Appendix PJ](paper/paintedfinch.tex) tracks [trail parity](Ternary/PaintedfinchExtend.lean) and [small remainders](Ternary/PaintedfinchSmall.lean).

[Appendix PI](paper/rosybill.tex) proves [weighted edge deletion](Ternary/RosybillSum.lean) on physical box occurrences.

[Appendix PH](paper/chukar.tex) proves [separation of two stops](Ternary/ChukarTwo.lean) and [uniqueness per missing tip](Ternary/ChukarOnly.lean).

[Appendix PG](paper/treehunter.tex) turns a missing chord into a [compulsory star next door](Ternary/TreehunterShadow.lean).

[Appendix PF](paper/sittella.tex) proves [survival of a triangle link](Ternary/SittellaSurvive.lean) at every unmarked row.

[Appendix PE](paper/greenlet.tex) proves the [global inequality with local rebates](Ternary/GreenletRebate.lean) via the new half-unit price.

[Appendix PD](paper/indigochick.tex) gives [a half-price triangle bound](Ternary/IndigochickPrice.lean) via private exits.

[Appendix PC](paper/fruitdove.tex) proves [uniqueness of a repair](Ternary/FruitdoveUnique.lean) under any one instruction word.

[Appendix PB](paper/citrine.tex) proves [half-price competition](Ternary/CitrineDiscount.lean) by removing targets with multiple discounted neighbours.

[Appendix PA](paper/desertlark.tex) proves a [rank bound](Ternary/DesertlarkKernel.lean) under a one-neighbour cap.

[Appendix OZ](paper/fantailshrike.tex) bounds the [energy loss](Ternary/FantailshrikeTransfer.lean) from two competing neighbours.

[Appendix OY](paper/longbill.tex) proves [the private exit credit](Ternary/LongbillGain.lean) and [the sum over labels](Ternary/LongbillCredit.lean).

[Appendix OX](paper/crowtit.tex) establishes [a local square identity](Ternary/CrowtitSingle.lean) and [packet energy cancellation](Ternary/CrowtitEnergy.lean).

[Appendix OW](paper/berrypecker.tex) proves [the new five-window price](Ternary/BerrypeckerPrice.lean), [the 4.8 degree criterion](Ternary/BerrypeckerDegree.lean) and [the new interpolation](Ternary/BerrypeckerInterpolate.lean).

[Appendix OV](paper/gyrfalcon.tex) uses [one surviving incidence](Ternary/GyrfalconPin.lean) to [extend the pin](Ternary/GyrfalconPacket.lean) and [sum charges](Ternary/GyrfalconTransfer.lean).

[Appendix OU](paper/trumpeter.tex) proves [the hint location](Ternary/TrumpeterLocation.lean) and [the one-edge limit](Ternary/TrumpeterBill.lean).

[Appendix OT](paper/whimbrel.tex) extracts [the actual pivot coordinate](Ternary/WhimbrelProjection.lean) and forces [a missing physical chord](Ternary/WhimbrelChord.lean).

[Appendix OS](paper/treetop.tex) recognizes [pentagons](Ternary/TreetopRing.lean) and [their neighbours](Ternary/TreetopRotate.lean) on actual occurrences.

[Appendix OR](paper/plumetail.tex) charges [only selected exterior rows](Ternary/PlumetailReach.lean) by [orthogonality](Ternary/PlumetailIsolate.lean).

[Appendix OQ](paper/frogmouth.tex) combines [both prices](Ternary/FrogmouthEliminate.lean) to obtain [degree thresholds up to eight](Ternary/FrogmouthCriterion.lean).

[Appendix OP](paper/turnstone.tex) derives [an entropy bound](Ternary/TurnstoneScore.lean) with [a shared-side penalty](Ternary/TurnstoneCost.lean).

[Appendix OO](paper/saltator.tex) evaluates [directed incidence counts and the exact opening refund](Ternary/SaltatorAll.lean).

[Appendix ON](paper/stoneturner.tex) derives [three simultaneous recurrences on actual edges](Ternary/StoneturnerRecur.lean).

[Appendix OM](paper/scaup.tex) proves [ordered endpoint accounting](Ternary/ScaupAccount.lean) and [the exact imbalance sum](Ternary/ScaupMixed.lean).

[Appendix OL](paper/tuftedduck.tex) proves [the four-unit refund with any census weights](Ternary/TuftedduckScore.lean).

[Appendix OK](paper/riverchat.tex) tracks [coincident two-point traces on subwindows](Ternary/RiverchatMatched.lean).

[Appendix OJ](paper/sabrewing.tex) proves [the unit-cost triangle deletion criterion](Ternary/SabrewingCriteria.lean) with [a weighted cap](Ternary/SabrewingWeighted.lean).

[Appendix OI](paper/scrubwren.tex) limits [each residual triangle incidence by a two-way cap](Ternary/ScrubwrenCap.lean).

[Appendix OH](paper/triller.tex) proves [coherence after vertex stripping](Ternary/TrillerPatch.lean).

[Appendix OG](paper/pinkfoot.tex) proves [the average intersection degree threshold of 9/2](Ternary/PinkfootGraph.lean).

[Appendix OF](paper/duskywing.tex) bounds the [union over third boxes for each edge](Ternary/DuskywingHalf.lean).

[Appendix OE](paper/forktail.tex) proves [one-sided persistence](Ternary/ForktailJoint.lean) and [pinning for triangles](Ternary/ForktailPin.lean).

[Appendix OD](paper/hawkowl.tex) bounds [pinned packets on the induced toggle graph](Ternary/HawkowlBound.lean).

[Appendix OC](paper/coalcrest.tex) proves [self-adjointness on the full list of windows](Ternary/CoalcrestAdjoint.lean).

[Appendix OB](paper/shortwing.tex) constructs a [signed cube operator with skips](Ternary/ShortwingSquare.lean).

[Appendix OA](paper/torrentduck.tex) proves an [integral orthogonal packet bound](Ternary/TorrentduckHalf.lean).

[Appendix NZ](paper/littleowl.tex) forces [common two-axis colour counts and forward--reverse parity separation](Ternary/LittleowlSeparate.lean).

[Appendix NY](paper/tailorbird.tex) forces [eight strongly connected rich axes](Ternary/TailorbirdRich.lean) and proves [the strict bound at core width seven](Ternary/TailorbirdStrict.lean).

[Appendix NX](paper/scarletwing.tex) reduces seven simultaneous deletion tests to [two endpoint inequalities](Ternary/ScarletwingTests.lean).

[Appendix NW](paper/clapperrail.tex) transfers [robust strict arrows to strongly connected sets of unpatchable axes](Ternary/ClapperrailCore.lean).

[Appendix NV](paper/whistler.tex) makes the [strict pair work on a whole region of deletion costs](Ternary/WhistlerPair.lean).

[Appendix NU](paper/bluefinch.tex) proves [joint prices with pinned and ordinary repairs](Ternary/BluefinchExclude.lean).

[Appendix NT](paper/longspur.tex) certifies the [half price for pinned marking products](Ternary/LongspurSplit.lean).

[Appendix NS](paper/gumleaf.tex) fixes [both ends of a robust incoming pressure arrow](Ternary/GumleafHard.lean).

[Appendix NR](paper/cardinal.tex) forces [eight axes in a source component, nine in dimensions ten and eleven](Ternary/CardinalWidth.lean).

[Appendix NQ](paper/bristlebird.tex) proves a [strict incoming margin up to seven axes](Ternary/BristlebirdGains.lean).

[Appendix NP](paper/rosyfinch.tex) prices [misses with a star in the prescribed set](Ternary/RosyfinchForce.lean).

[Appendix NO](paper/treepipit.tex) certifies [strict nonpoint floors on two through seven axes](Ternary/TreepipitNumbers.lean).

[Appendix NN](paper/copperbird.tex) proves the [eleven-box floor with no point demands in three dimensions](Ternary/CopperbirdCube.lean).

[Appendix NM](paper/meadowlark.tex) prices [unmarked nonpoints without requiring coverage at points](Ternary/MeadowlarkLayer.lean).

[Appendix NL](paper/stork.tex) forces [nine fixed pressure columns in dimensions ten through twelve](Ternary/StorkPacking.lean).

[Appendix NK](paper/whiteeye.tex) [packs disjoint triangular arrays on eight fixed columns](Ternary/WhiteeyePacking.lean).

[Appendix NJ](paper/thrush.tex) [reduces the eight mixed-budget checks to a single threshold](Ternary/ThrushSeven.lean).

[Appendix NI](paper/flyeater.tex) [selects one triangular order for all allowed deletion counts](Ternary/FlyeaterSteps.lean) and extracts distinct witnesses.

[Appendix NH](paper/mistletoebird.tex) [counts missed rows with an exact-cover correction](Ternary/MistletoebirdBound.lean).

[Appendix NG](paper/hornedowl.tex) [pairs individual exceptions under one box](Ternary/HornedowlPair.lean) and tracks them through a cut.

[Appendix NF](paper/greylark.tex) forces [eight fixed pressure columns with exponential deletion tolerance](Ternary/GreylarkLimits.lean) in the original cover.

[Appendix NE](paper/pintail.tex) [selects columns before the additional deletions](Ternary/PintailSelect.lean) and isolates every nonempty subset.

[Appendix ND](paper/goosander.tex) certifies [local pressure floors through dimension eight](Ternary/GoosanderTable.lean).

[Appendix NC](paper/browncreeper.tex) [reduces pressure transversals to a local floor](Ternary/BrowncreeperProjection.lean) without assuming criticality.

[Appendix NB](paper/brushbird.tex) forces [exponentially many disjoint deficient slices for every adaptive schedule](Ternary/BrushbirdForce.lean).

[Appendix NA](paper/catbird.tex) derives [the factor 4^k minus 3^k in the weighted sum](Ternary/CatbirdSum.lean).

[Appendix MZ](paper/hawkfinch.tex) applies [quadratic stopping to adaptive cut trees](Ternary/HawkfinchLast.lean).

[Appendix MY](paper/antpitta.tex) proves [a quadratic charge for the last large shortages](Ternary/AntpittaCascade.lean).

[Appendix MX](paper/seaparrot.tex) proves [independence of distinct nonzero critical columns after five deletions](Ternary/SeaparrotTwin.lean).

[Appendix MW](paper/fairybird.tex) forces [a separate singleton budget at every selected axis](Ternary/FairybirdThree.lean).

[Appendix MV](paper/woodsnipe.tex) builds [one nonnegative integer table on all selected partial assignments](Ternary/WoodsnipeTable.lean).

[Appendix MU](paper/ochrewing.tex) uses [a letter retaining all side types to exclude a joint three-axis cost of six](Ternary/OchrewingTriple.lean).

[Appendix MT](paper/hatchetwing.tex) places [the rooted obstruction and robust pressure columns on the same original axes](Ternary/HatchetwingHard.lean).

[Appendix MS](paper/campion.tex) sharpens [the deletion threshold for every sum involving a mixed axis](Ternary/CampionDelete.lean).

[Appendix MR](paper/turaco.tex) proves [a robust full-column-rank theorem for the actual pressure matrix](Ternary/TuracoRobust.lean).

[Appendix MQ](paper/tody.tex) descends [to a filled critical instance with all proper projected repair inequalities](Ternary/TodyDescent.lean).

[Appendix MP](paper/puffleg.tex) locates [a closed strongly connected unmarked subgraph of size at least four in each obstruction](Ternary/PufflegHub.lean).

[Appendix MO](paper/sunbittern.tex) proves [an outgoing unmarked pressure arrow from each convergent triple](Ternary/SunbitternMore.lean).

[Appendix MN](paper/monkbird.tex) forces [two unused targets in the graph of actual unmarked pressures](Ternary/MonkbirdExit.lean).

[Appendix MM](paper/crossbill.tex) establishes [the exact range at a last hot path and two sharp children per free coordinate](Ternary/CrossbillBranches.lean).

[Appendix ML](paper/greatauk.tex) proves [three-symbol variation for the unmarked crossings of every mixed axis](Ternary/GreataukAxis.lean).

[Appendix MK](paper/firefinch.tex) gives [the repair cost of simultaneous parity losses at both test levels](Ternary/FirefinchRepair.lean).

[Appendix MJ](paper/crake.tex) gives [a necessary and sufficient condition for losing a test after arbitrary cuts](Ternary/CrakeLoss.lean).

[Appendix MI](paper/cattleegret.tex) proves [a two-unit activation gap without induction hypotheses on descendants](Ternary/CattleegretQuiet.lean).

[Appendix MH](paper/wheatears.tex) proves [an exact pressure parity identity and uniqueness of the second trace bit](Ternary/WheatearsOdd.lean).

[Appendix MG](paper/stilts.tex) proves [every homogeneous parity relation on pressure directions is determined on the holes](Ternary/StiltsLinear.lean).

[Appendix MF](paper/redstart.tex) proves [the three replacement inequalities in every pressured direction](Ternary/RedstartEvery.lean).

[Appendix ME](paper/elepaio.tex) couples [any two starred zero leaves of the actual shifted price](Ternary/ElepaioZero.lean).

[Appendix MD](paper/tinkerbird.tex) shows [uniqueness of parity signals from nonpoints and holes](Ternary/TinkerbirdUnique.lean).

[Appendix MC](paper/treepie.tex) proves [a common exterior hole for every pair of short mask paths](Ternary/TreepieCommon.lean).

[Appendix MB](paper/bristlehead.tex) proves [the exact minimum 134 for the seven-axis boundary and its exponential generalization](Ternary/BristleheadSharp.lean).

[Appendix MA](paper/tapaculo.tex) determines [the exact minimum root over all point completions of a mobile system](Ternary/TapaculoMinimum.lean).

[Appendix LZ](paper/snowcock.tex) classifies [all monotone unit losses that reduce the root](Ternary/SnowcockLoss.lean).

[Appendix LY](paper/fieldfare.tex) proves [removal of a flat point rectangle and the resulting hitting condition](Ternary/FieldfareForce.lean).

[Appendix LX](paper/guira.tex) excludes [all point completions of signed-cylinder boundaries](Ternary/GuiraExclusion.lean).

[Appendix LW](paper/seabird.tex) proves [an integral comparison principle for the full point layer](Ternary/SeabirdCompare.lean).

[Appendix LV](paper/ptarmigan.tex) proves [the rooted reduction for the original problem](Ternary/PtarmiganRooted.lean).

[Appendix LU](paper/tinamous.tex) proves [descent along actual cuts into the original three-patch core](Ternary/TinamousDescent.lean).

[Appendix LT](paper/bullfinch.tex) proves [simultaneous obstruction on every closed mixed block of a failed step](Ternary/BullfinchActual.lean).

[Appendix LS](paper/goldeneye.tex) defines [a rooted price obstruction](Ternary/GoldeneyeAlarm.lean) and derives all single-star deficits from it.

[Appendix LR](paper/honeysucker.tex) tracks [one common branching odd support on every letter prefix](Ternary/HoneysuckerFork.lean).

[Appendix LQ](paper/twite.tex) proves [an exponential obstruction to the local criterion at every size from seven on](Ternary/TwiteGap.lean).

[Appendix LP](paper/seedeater.tex) proves [exact product formulas for the scores](Ternary/SeedeaterScore.lean).

[Appendix LO](paper/yellowhammer.tex) gives [a seven-axis counterexample to the local criterion](Ternary/YellowhammerFailure.lean), not to the cover conjecture.

[Appendix LN](paper/oropendola.tex) constructs [integer prices from the signed scores](Ternary/OropendolaQuote.lean).

[Appendix LM](paper/piculet.tex) proves [reversal for disjoint signed cylinders](Ternary/PiculetSum.lean).

[Appendix LL](paper/pardalote.tex) gives [an explicit local obstruction to any violation](Ternary/PardaloteGeneral.lean).

[Appendix LK](paper/creeper.tex) proves [strictness for arbitrarily many four-axis components](Ternary/CreeperStrict.lean) on the three-patch core.

[Appendix LJ](paper/malkoha.tex) proves [all three bounds for arbitrarily many pressure components of size at most four](Ternary/MalkohaForest.lean) on the two-patch core.

[Appendix LI](paper/woodswallow.tex) permits [arbitrary masks covering the pressure windows](Ternary/WoodswallowLight.lean).

[Appendix LH](paper/monal.tex) closes [all three bounds at one pivot](Ternary/MonalStep.lean).

[Appendix LG](paper/parrotbill.tex) transfers [the abstract price to a closed block with all points exempt](Ternary/ParrotbillExit.lean).

[Appendix LF](paper/weka.tex) restricts [closure to the assigned stars](Ternary/WekaBurst.lean) under a proper-descendant hypothesis.

[Appendix LE](paper/crane.tex) gives [one deficit bound for lengths one to four](Ternary/CraneStandard.lean).

[Appendix LD](paper/sandhill.tex) proves [a price of at least seven on a single star](Ternary/SandhillSeven.lean) with splitting only on starred paths.

[Appendix LC](paper/pittas.tex) derives [the six simultaneous assignments from the zero rule](Ternary/PittasRegister.lean).

[Appendix LB](paper/antwren.tex) cancels [all six panels against the twelve layers](Ternary/AntwrenLedger.lean).

[Appendix LA](paper/stonechat.tex) bounds [charges of the parallel layers using centre parity](Ternary/StonechatGroup.lean).

[Appendix KZ](paper/leafbird.tex) charges [real high lines and their intersections](Ternary/LeafbirdBalance.lean).

[Appendix KY](paper/koel.tex) proves [the joint layer inequality by 1732 signatures](Ternary/KoelReceipt.lean).

[Appendix KX](paper/bluebill.tex) certifies [a shared 3-by-3 panel charge](Ternary/BluebillPanel.lean).

[Appendix KW](paper/barkingowl.tex) proves [strictness for one terminal four and arbitrarily many upper triples](Ternary/BarkingowlMain.lean).

[Appendix KV](paper/fishowl.tex) obtains [a two-unit star allowance with a ranked remainder](Ternary/FishowlExit.lean).

[Appendix KU](paper/goawaybird.tex) finds [one star with three strict replacements at every deficit](Ternary/GoawaybirdFirst.lean).

[Appendix KT](paper/fernbird.tex) uses [one parity witness to protect all three letters](Ternary/FernbirdHigh.lean).

[Appendix KS](paper/broadbill.tex) carries [parity support across a closed set of cuts](Ternary/BroadbillTotal.lean).

[Appendix KR](paper/treecreeper.tex) proves [strictness with a parity support and exempt points](Ternary/TreecreeperStrict.lean).

[Appendix KQ](paper/trogon.tex) forces [a price of at least six without arrow hypotheses](Ternary/TrogonSix.lean).

[Appendix KP](paper/baldibis.tex) combines [six panels and four line budgets](Ternary/BaldibisPrices.lean).

[Appendix KO](paper/poliolimnas.tex) bounds [lines of high cells](Ternary/PoliolimnasLanes.lean).

[Appendix KN](paper/scops.tex) forces [at least five rich axes in any failure of strictness](Ternary/ScopsRich.lean).

[Appendix KM](paper/littleauk.tex) proves [the strict bound for at most four mixed coordinates](Ternary/LittleaukMixed.lean).

[Appendix KL](paper/songlark.tex) gives [a two-unit star deficit for four named axes with two exits each](Ternary/SonglarkRelease.lean).

[Appendix KK](paper/cisticola.tex) proves [simultaneous witnesses for every deficient full cut](Ternary/CisticolaExpense.lean).

[Appendix KJ](paper/riflebird.tex) [excludes the four-axis price system](Ternary/RiflebirdImpossible.lean).

[Appendix KI](paper/fantail.tex) forces [reciprocal missing arrows via common visibility](Ternary/FantailMates.lean).

[Appendix KH](paper/rufous.tex) excludes [three incoming arrows under a star cap](Ternary/RufousFan.lean).

[Appendix KG](paper/rosella.tex) proves [a zero-price rule from three simultaneous variations](Ternary/RosellaBill.lean).

[Appendix KF](paper/hamerkop.tex) forces [seven source projections on one common rich set](Ternary/HamerkopStall.lean).

[Appendix KE](paper/silvereye.tex) settles [unbounded stacks of nested tickets at pure nodes](Ternary/SilvereyePure.lean).

[Appendix KD](paper/hillmyna.tex) proves a [two-unit surplus for two through five ordinary labels](Ternary/HillmynaGap.lean).

[Appendix KC](paper/petronia.tex) gives a [compressing conflict for even lists](Ternary/PetroniaPivot.lean).

[Appendix KB](paper/turnicid.tex) proves [strictness for five individually assigned templates](Ternary/TurnicidStrict.lean).

[Appendix KA](paper/pomarine.tex) proves [a two-unit surplus for two to four labels](Ternary/PomarineGain.lean) and a [sharp one-unit rate](Ternary/PomarineRate.lean).

[Appendix JZ](paper/robinchat.tex) proves [strictness for four templates assigned per box](Ternary/RobinchatUnassigned.lean) and [separates this from the grouped hypothesis](Ternary/RobinchatSeparate.lean).

[Appendix JY](paper/sparrowhawk.tex) proves [automatic evenness of label classes](Ternary/SparrowhawkPeel.lean) and a [common-window obstruction](Ternary/SparrowhawkRival.lean).

[Appendix JX](paper/sungrebe.tex) sharpens [two intermediate charges](Ternary/SungrebeReserve.lean) with four slots.

[Appendix JW](paper/coot.tex) gives the [three-slot subroutine](Ternary/CootThree.lean) for actual outstanding sheets.

[Appendix JV](paper/rockjumper.tex) forces a [single source](Ternary/RockjumperScar.lean) with [odd counts in all three colours](Ternary/RockjumperOdd.lean).

[Appendix JU](paper/shoveler.tex) replaces the chain by a [test on simultaneous tricolour witnesses](Ternary/ShovelerFailure.lean).

[Appendix JT](paper/dovekie.tex) permits [one unrestricted coordinate](Ternary/DovekieMain.lean) outside the nested order.

[Appendix JS](paper/tattler.tex) proves [first-surplus rigidity](Ternary/TattlerPanel.lean) and the [sharp ordinary count](Ternary/TattlerMaximum.lean) in every dimension under that colour condition.

[Appendix JR](paper/bulbul.tex) gives [signed prices](Ternary/BulbulAccount.lean), [compression](Ternary/BulbulCompress.lean) and [packing](Ternary/BulbulPacking.lean) with an exceptional pair colour.

[Appendix JQ](paper/greenshank.tex) bounds [independent peak multiplicities without point tests](Ternary/GreenshankPeaks.lean) and recovers the [partial-double spectrum at unit surplus](Ternary/GreenshankSpectrum.lean).

[Appendix JP](paper/rockfowl.tex) gives [the exact positive-part minimum through six dimensions](Ternary/RockfowlCost.lean) and a [binomial identity in arbitrary dimension](Ternary/RockfowlPascal.lean).

[Appendix JO](paper/laughingthrush.tex) settles the [full-mask case](Ternary/LaughingthrushTwenty.lean) and proves the [optimal linear coefficients through dimension five](Ternary/LaughingthrushBest.lean).

[Appendix JN](paper/frigatebird.tex) uses [tight prices on three letters](Ternary/FrigatebirdLight.lean) to [bound the cost-34 case without a full mask](Ternary/FrigatebirdCredit.lean).

[Appendix JM](paper/waxbill.tex) bounds the [slack of every section](Ternary/WaxbillAllowance.lean) and proves that [ten is the exact maximum at cost 33](Ternary/WaxbillSharp.lean) in dimension five.

[Appendix JL](paper/takahe.tex) proves a [cube and mask-line obstruction](Ternary/TakaheCollision.lean) and [removes the seventeen-ordinary row](Ternary/TakaheFive.lean).

[Appendix JK](paper/aracari.tex) proves the [unconditional mixed floor through six axes](Ternary/AracariThrough.lean) using [two incompatible mask incidence counts](Ternary/AracariFloor.lean).

[Appendix JJ](paper/brambling.tex) lowers the [five-axis mixed coefficient to 17](Ternary/BramblingCredit.lean) and derives the [necessary ranks](Ternary/BramblingSeventeen.lean) for equality at cost 33.

[Appendix JI](paper/woodhen.tex) proves a [reverse-cut obstruction](Ternary/WoodhenBridge.lean) and [reduced square coefficients](Ternary/WoodhenPrice.lean) for three and four axes.

[Appendix JH](paper/kokako.tex) gives a [sharp cost of 33](Ternary/KokakoBound.lean) with ordinary boxes in dimension five and [binomial mask ranks](Ternary/KokakoEquality.lean) at 32.

[Appendix JG](paper/hillstar.tex) finds the [exact mixed surplus rates](Ternary/HillstarSlope.lean) on one to four axes and forces the [eight-box support counts](Ternary/HillstarEight.lean) at cost seventeen.

[Appendix JF](paper/darter.tex) raises the [dimension 7–11 bounds](Ternary/DarterNine.lean) and [dimension 12–16 bounds](Ternary/DarterRange.lean) and counts the tight sections at each threshold.

[Appendix JE](paper/galah.tex) limits the weak cuts to [seventeen hits](Ternary/GalahWeak.lean), thereby [proving the unconditional bound $f(6)\ge79$](Ternary/GalahSeventyNine.lean).

[Appendix JD](paper/sheathbill.tex) uses a [combined degree price](Ternary/SheathbillDegrees.lean) to [force a two-three split of the lines](Ternary/SheathbillRear.lean).

[Appendix JC](paper/saddleback.tex) prices [all six crossings together](Ternary/SaddlebackCharges.lean) to [force a single rank vector at size 78](Ternary/SaddlebackTen.lean).

[Appendix JB](paper/jacamar.tex) proves a [premium for cuts containing both points](Ternary/JacamarPoints.lean) and [reduces size 78 to two point-free rank vectors](Ternary/JacamarParity.lean).

[Appendix JA](paper/potoo.tex) proves [a blank-edge bound in all dimensions](Ternary/PotooBlanks.lean) and [excludes two of the five lists](Ternary/PotooThree.lean) by retaining integer surpluses.

[Appendix IZ](paper/honeyeater.tex) uses [two exact price decompositions](Ternary/HoneyeaterPayments.lean) to restrict [all seven ranks to just five possibilities](Ternary/HoneyeaterFive.lean) at size 78.

[Appendix IY](paper/bateleur.tex) rules out the last crossing by [a weighted degree identity](Ternary/BateleurPartners.lean): [any 78-box cover in dimension six has one plane of size 41 and seventeen of size 42](Ternary/BateleurSpectrum.lean).

[Appendix IX](paper/cockatiel.tex) uses [an all-dimensional parity lemma](Ternary/CockatielParity.lean) to show that [ten edges cannot support two minima](Ternary/CockatielTen.lean).

[Appendix IW](paper/kookaburra.tex) uses [two exact support identities](Ternary/KookaburraPrices.lean) to [force five lines and eight or ten edges at any crossing](Ternary/KookaburraFive.lean).

[Appendix IV](paper/caracara.tex) combines [a reverse bound on rank two](Ternary/CaracaraAlone.lean) with the preceding floor: [every six-dimensional double cover with no points and three lines needs at least 79 boxes](Ternary/CaracaraExclude.lean).

[Appendix IU](paper/bellminer.tex) combines [a two-four incidence price](Ternary/BellminerCharge.lean) with [a disjoint budget](Ternary/BellminerSplit.lean) to [rule out both fifteen-edge lists](Ternary/BellminerSeventeen.lean).

[Appendix IT](paper/bushlark.tex) gives [a parity bonus for all odd edge counts](Ternary/BushlarkParity.lean) and [raises the six-dimensional floor with no points and three lines to fifteen rank-two boxes at size 78](Ternary/BushlarkFifteen.lean).

[Appendix IS](paper/wattlebird.tex) [caps payments from concentrated triples in any dimension](Ternary/WattlebirdGeneral.lean) and [rules out both lists](Ternary/WattlebirdExclude.lean): with three lines and no points, size 78 requires at least thirteen rank-two boxes.

[Appendix IR](paper/goose.tex) [excludes all two-plane cases with no points, three lines and eleven rank-two boxes](Ternary/GooseLists.lean), leaving only two rank lists in that stratum.

[Appendix IQ](paper/lapland.tex) leaves [at most two exterior singleton sides](Ternary/LaplandSpare.lean) on the remaining front axis and [restricts the three-line case](Ternary/LaplandSpokes.lean).

[Appendix IP](paper/scoter.tex) forces [at least two sections of size 42 with 130 or more pair sides](Ternary/ScoterNeed.lean), each with [one of nine rank lists](Ternary/ScoterNine.lean).

[Appendix IO](paper/sunbird.tex) proves that [every crossing has size 21](Ternary/SunbirdIntersection.lean), via incompatible bounds of 38 and 37 on the same supports.

**[Appendix IN](paper/bluejay.tex) proves that [every remaining crossing is of type J](Ternary/BluejayCross.lean) at size 78.**

[Appendix IM](paper/juniper.tex) uses all three children along a blank axis to [exclude a central crossing](Ternary/JuniperCentre.lean).

[Appendix IL](paper/kingbird.tex) forces a [perfect matching of the six axes](Ternary/KingbirdMatching.lean) and locates the three parallel lines.

[Appendix IK](paper/prionbird.tex) fixes the [entire rank vector](Ternary/PrionbirdRanks.lean) whenever two transverse size-41 planes share their J pair at size 78.

**[Appendix IJ](paper/firecrest.tex) proves that at most [two of eighteen letter sections](Ternary/FirecrestWidth.lean) can have size 41 at size 78; they must be on distinct axes.**

[Appendix II](paper/partridge.tex) strengthens the [nine front–rear prices to 510](Ternary/PartridgeMixed.lean) and forces a [reserve of 160](Ternary/PartridgeReserve.lean).

[Appendix IH](paper/brolga.tex) determines [visible counts and capped hit counts](Ternary/BrolgaCount.lean) for three transverse J planes.

[Appendix IG](paper/solitaire.tex) shows that [three marked directions must form a J triple](Ternary/SolitaireTriple.lean) at size 78.

[Appendix IF](paper/megapode.tex) recovers [all four remaining labels](Ternary/MegapodeAlign.lean) when two minima cross through a centre, without a size assumption.

**[Appendix IE](paper/batara.tex) proves that a six-dimensional cover of size 78 has [at most one size-41 plane on each axis](Ternary/BataraUnique.lean).**

[Appendix ID](paper/lorikeet.tex) excludes both rear line directions, leaving [only the common J pair](Ternary/LorikeetAxis.lean).

[Appendix IC](paper/swiftlet.tex) rules out [all three orientations with different centres](Ternary/SwiftletCommon.lean) by four integer certificates.

[Appendix IB](paper/motacilla.tex) reduces two parallel minima to [six orientations](Ternary/MotacillaCases.lean) on [23 or 25 allowed supports](Ternary/MotacillaFlags.lean).

[Appendix IA](paper/thornbill.tex) gives [degree](Ternary/ThornbillRear.lean) and [codegree](Ternary/ThornbillCross.lean) inequalities for eleven edges and twenty-two triples.

[Appendix HZ](paper/mesite.tex) forces [82 weighted low-rank incidences](Ternary/MesiteLow.lean) by charging for the same 24 rank-four projections as the high-axis count.

[Appendix HY](paper/kinglet.tex) forces the [unique rank vector](Ternary/KingletRanks.lean) and [all exterior plane sizes](Ternary/KingletDepth.lean) for a doubled direction.

[Appendix HX](paper/groundjay.tex) excludes the interchange by [64 integer tests](Ternary/GroundjayTable.lean), proving [alignment of the J positions](Ternary/GroundjayAligned.lean) without a transverse mark.

[Appendix HW](paper/palmchat.tex) reduces two parallel minima to [alignment or a complete swap](Ternary/PalmchatDichotomy.lean) by [two local inequalities](Ternary/PalmchatMove.lean).

[Appendix HV](paper/bellbird.tex) forces [two shared rank-two projections](Ternary/BellbirdBridge.lean) between parallel minimum planes via a [24-row price](Ternary/BellbirdPrice.lean).

[Appendix HU](paper/puffbird.tex) excludes [every $2+1$ pattern](Ternary/PuffbirdIsolated.lean) at size $78$ by a [118-row certificate](Ternary/PuffbirdTable.lean).

[Appendix HT](paper/seriema.tex) permits [switching the direction](Ternary/SeriemaSwitch.lean) of these two payments to [avoid the spare column too](Ternary/SeriemaBoth.lean).

[Appendix HS](paper/cacique.tex) uses the single vacancy across planes to force [two rank-four occurrences missing the transverse mark](Ternary/CaciqueTwo.lean).

[Appendix HR](paper/cockatoo.tex) forces one square and [two complementary pairs](Ternary/CockatooRim.lean) with [one vacancy per colour](Ternary/CockatooVacancy.lean) on any minimum plane.

[Appendix HQ](paper/puffin.tex) determines [four forced pair squares](Ternary/PuffinForced.lean) and [the two possible positions for the others](Ternary/PuffinOthers.lean).

[Appendix HP](paper/starling.tex) restricts rank five to the four unrepeated colours and [at most four omissions per axis](Ternary/StarlingFour.lean).

[Appendix HO](paper/chiffchaff.tex) separates the [two collisions in both coordinates](Ternary/ChiffchaffSites.lean) and makes [every rank-five parent visible](Ternary/ChiffchaffVisible.lean).

[Appendix HN](paper/towhee.tex) bounds the number of [full masks by eight](Ternary/TowheeEight.lean) for a common J front and forces [two cells with duplicate rear masks](Ternary/TowheeSite.lean) in the 78-box case.

[Appendix HM](paper/tinamou.tex) proves that either J cut of a minimum plane gives [sizes 21, 21, 23](Ternary/TinamouMinima.lean), with [six full pairs per row](Ternary/TinamouRows.lean).

[Appendix HL](paper/mockingbird.tex) proves that [even one transverse minimum forces alignment](Ternary/MockingbirdAlignment.lean) using a [line bound that allows points](Ternary/MockingbirdDiscount.lean).

[Appendix HK](paper/goldfinch.tex) rules out [the four-minimum pattern](Ternary/GoldfinchExclusion.lean) by reversing two cuts. In a six-dimensional 78-box cover there are [at most three minimum planes and at least 285 pair sides](Ternary/GoldfinchWidth.lean).

[Appendix HJ](paper/killdeer.tex) forces [parallel alignment](Ternary/KilldeerAlignment.lean) and [two disjoint transverse lists](Ternary/KilldeerSeparate.lean) if a six-dimensional 78-box cover has four minimum planes.

[Appendix HI](paper/guillemot.tex) rules out [two doubled directions](Ternary/GuillemotExclusion.lean) in a six-dimensional 78-box cover. It forces [at most four minimum planes and at least 284 pairs](Ternary/GuillemotWidth.lean).

[Appendix HH](paper/blackbird.tex) determines the [actual rear letters](Ternary/BlackbirdDiagonal.lean) of twelve boxes in a minimum five-dimensional section by [line parity](Ternary/BlackbirdStrand.lean) and pairwise intersections.

[Appendix HG](paper/grouse.tex) excludes [every full direction at order 78](Ternary/GrouseFull.lean) in dimension six, allowing the three minimum planes to have different J pairs.

[Appendix HF](paper/chickadee.tex) uses an [exact surcharge](Ternary/ChickadeeBalance.lean) to [exclude a common J pair](Ternary/ChickadeeAlone.lean) on a full direction at size 78. This also excludes any transverse mark in that case.

[Appendix HE](paper/chough.tex) gives a [two-axis bound](Ternary/ChoughQuota.lean) for arbitrary six-dimensional covers. At size 78 only the [J positions](Ternary/ChoughOrientation.lean) can carry marks across a doubled direction.

[Appendix HD](paper/currawong.tex) establishes [one extra unit per panel or clique component through dimension six](Ternary/CurrawongSix.lean). Its [integer certificate](Ternary/CurrawongCertificate.lean) beats the deficit threshold by 22.

[Appendix HC](paper/shoebill.tex) proves a [price recursion for arbitrary unions](Ternary/ShoebillFloor.lean) and [binomial inequalities on every star layer](Ternary/ShoebillLayers.lean) in arbitrary dimension.

[Appendix HB](paper/fulvetta.tex) bounds [all ordered arcs of a panel](Ternary/FulvettaProfile.lean) by two falling squares. The proof [splits the two-column data](Ternary/FulvettaSeparate.lean) on the actual omission words.

[Appendix HA](paper/bowerbird.tex) proves a [five-dimensional single-star inequality](Ternary/BowerbirdRepair.lean) by forcing [actual contact](Ternary/BowerbirdContact.lean) between two panels whose destinations span the other four coordinates.

[Appendix GZ](paper/bustard.tex) proves a [sharp five-occurrence bound](Ternary/BustardStrips.lean) at a missing corner and gives a [local proof of clique closure](Ternary/BustardClusters.lean) directly for arbitrary panels.

[Appendix GY](paper/babbler.tex) lifts all three planes to actual lines. A seven-unit double-star branch needs [at least nineteen on its tag branch](Ternary/BabblerCharge.lean), forcing [two surplus units at the five-axis root](Ternary/BabblerPhysical.lean).

[Appendix GX](paper/raven.tex) proves [one extra unit per even panel through dimension five](Ternary/RavenCliques.lean). A five-dimensional shortfall would require 60 directed incidences, but an [all-rank volume bound](Ternary/RavenGlobal.lean) permits at most 53.

[Appendix GW](paper/nighthawk.tex) [clips the rounding correction](Ternary/NighthawkAccount.lean) in all dimensions, removes the pair-only assumption on the first star, and requires [three broad groups per ordered pair](Ternary/NighthawkEvery.lean) for a five-dimensional shortfall.

[Appendix GV](paper/nunbird.tex) admits arbitrary extra high bits of partial-double panels at three remaining positions. Even with masks, [disjointness of the low bits alone](Ternary/NunbirdPrice.lean) forces the private sum back up to eight.

[Appendix GU](paper/nene.tex) proves that [one pair star cannot cause this deficit](Ternary/NenePrice.lean) with three coordinates left, allowing arbitrary masks. [Two stars suffice](Ternary/NeneCost.lean), with a single unit of pooling and only two triple windows.

[Appendix GT](paper/fruitcrow.tex) proves [seven signals are necessary](Ternary/FruitcrowSeven.lean) even for an ordinary union in the three-coordinate low-bit model, and [eight are needed with disjoint point supports](Ternary/FruitcrowSeparate.lean).

[Appendix GS](paper/drongo.tex) exhibits an [actual star branch](Ternary/DrongoJoint.lean) whose seven individual prices add to seven but give eight together. [Tensor powers](Ternary/DrongoBarrier.lean) apply only to the unrestricted panel low bits, not to covers.

[Appendix GR](paper/curassow.tex) shows that [a lost half-unit needs three positions](Ternary/CurassowLocate.lean). It gives an [additive bound for cliques](Ternary/CurassowSparse.lean) via a static test on the omission tables.

[Appendix GQ](paper/railbird.tex) gives an [integral test for pooling half-units](Ternary/RailbirdCollision.lean) from any number of groups. [Switching the order of the two blocks](Ternary/RailbirdCylinder.lean) can change the saving by at least 160 on the same partial double.

[Appendix GP](paper/bluethroat.tex) gives a [seven-eighths bound with a component credit](Ternary/BluethroatGraph.lean) for arbitrary cliques together with arbitrary components through thirteen. The [thirteen-box excess, if positive, is exactly one quarter](Ternary/BluethroatExact.lean).

[Appendix GO](paper/wheatear.tex) proves that [thirteen-box overruns must be panels](Ternary/WheatearRigidity.lean). With all ordinary components of order at most thirteen, a deficit of one requires [at least five actual overruns](Ternary/WheatearDeficit.lean).

[Appendix GN](paper/waxwing.tex) recovers [coincidences of marks in any one panel letter child](Ternary/WaxwingRecover.lean). A [joint dyadic triangle bound](Ternary/WaxwingTriangle.lean) improves the guaranteed saving for three projections from three units to five.

[Appendix GM](paper/woodcock.tex) determines the [sharp partial-double prices through thirteen](Ternary/WoodcockAll.lean) for arbitrary sides. When every ordinary component has at most thirteen occurrences, [the total cost exceeds 52/53 of the conjectured bound](Ternary/WoodcockFraction.lean).

[Appendix GL](paper/shearwater.tex) proves the [parity budget through twelve occurrences](Ternary/ShearwaterTwelve.lean) for arbitrary partial doubles, and hence a [strict bound for components through twelve](Ternary/ShearwaterEscape.lean). A seven-dimensional list of size thirteen exceeds the parity budget.

[Appendix GK](paper/rosefinch.tex) gives a [strict bound for arbitrary numbers of components of order at most nine](Ternary/RosefinchEscape.lean). Its [signed coefficient test](Ternary/RosefinchTile.lean) rules out a tiling by parity sets at the exact budget.

[Appendix GJ](paper/roller.tex) keeps [every credit with four arbitrary templates](Ternary/RollerCover.lean) and gives strictness for five. A deficient nonempty list needs [six disjoint boxes or a local change of partners](Ternary/RollerPacking.lean).

[Appendix GI](paper/pratincole.tex) prices [arbitrary suffix sets](Ternary/PratincoleBudget.lean). A failure of the additive bound forces a [common expensive coordinate](Ternary/PratincoleJam.lean), including after all earlier letters have been dropped without filtering.

[Appendix GH](paper/oilbird.tex) proves the [additive bound for three arbitrary templates](Ternary/OilbirdCover.lean) by adapting the coordinate order after the cut. A nonempty deficient cover needs [four disjoint ordinary occurrences or an adjacent change of partners](Ternary/OilbirdFour.lean).

[Appendix GG](paper/noddy.tex) proves the [strict bound at six](Ternary/NoddyClose.lean) for disjoint singleton classes on the rich axes. A [nonpoint estimate](Ternary/NoddyInduct.lean) and an odd-window bound cancel the unrestricted number of all-pair masks after projection.

[Appendix GF](paper/mynah.tex) cuts the six-occurrence capacity from eight to six. [Four active inputs](Ternary/MynahHeavy.lean) have total price at most five. Both local limits are attained. The [necessary fraction](Ternary/MynahShare.lean) in the separate case increases to one third.

[Appendix GE](paper/motmot.tex) forces a [common weighted subgraph](Ternary/MotmotExtract.lean) in the original coordinates. The [projection budget](Ternary/MotmotShare.lean) includes the deficit, all three letter excesses and the cost of separation.

[Appendix GD](paper/lyrebird.tex) gives a [joint rank bound](Ternary/LyrebirdJoint.lean) for the directions contributing oddly with an arbitrary set of prescribed stars. It holds at all list sizes, including six, and is [sharp in every dimension](Ternary/LyrebirdSharp.lean).

[Appendix GC](paper/kea.tex) excludes the five-singleton cap in every dimension. On an even list of five boxes, [three tricoloured axes force all remaining sides to be constant](Ternary/KeaFive.lean). [A common rich set](Ternary/KeaCollapse.lean) must have a coordinate with at least six singleton occurrences.

[Appendix GB](paper/jay.tex) obtains [strict surplus using only nonpoint tests](Ternary/JayStep.lean) on every nonempty even all-pair list. [Shared repairs](Ternary/JayReserve.lean) need at least four masks at every separate source of a common rich set, with no cap on singleton counts.

[Appendix GA](paper/icterine.tex) proves the strict bound when every rich direction has at most four singleton occurrences. [Two incoming arrows](Ternary/IcterineColumn.lean) are the most a four-singleton target can receive. A nonempty ordinary list at or below the threshold requires [a separated 2 by 4 subgraph](Ternary/IcterineBarrier.lean).

[Appendix FZ](paper/hawfinch.tex) forces [at least four rich coordinates](Ternary/HawfinchTraffic.lean) on one projected obstruction. A sole exit requires [nine singleton occurrences](Ternary/HawfinchSource.lean) on its source. The [ordering test](Ternary/HawfinchTier.lean) allows directed cycles of unbounded length.

[Appendix FY](paper/goldcrest.tex) proves the sharp mixed bound for [two isolated cliques](Ternary/GoldcrestClique.lean) without prescribed templates. [Every nonempty ordinary list at or below the threshold](Ternary/GoldcrestBarrier.lean) forces either three pairwise disjoint boxes or a change of disjoint partners on two adjacent physical points.

[Appendix FX](paper/flycatcher.tex) proves a [three-colour criterion](Ternary/FlycatcherTrack.lean) for the exact mixed bound with one extra unit per nonempty even group. The [pairwise test](Ternary/FlycatcherCheck.lean) permits incomparable and overlapping all-pair heads; the masks are unrestricted.

[Appendix FW](paper/euphonia.tex) proves an [unconditional asymptotic coefficient](Ternary/EuphoniaBound.lean) of at least $3737400/149477>25.003$ for $d f(d)/2^d$, with a [stability estimate](Ternary/EuphoniaField.lean) before passing from clean fields to the full cover.

[Appendix FV](paper/dunnock.tex) sums over [all ordered triples](Ternary/DunnockDiagonal.lean) in a clean field and obtains an [exact loss](Ternary/DunnockNet.lean) at each vacancy with a [modulus-91 obstruction](Ternary/DunnockStrict.lean).

[Appendix FU](paper/cassowary.tex) proves an [uncapped three-axis energy inequality](Ternary/CassowaryGrid.lean) and a sharp stronger bound up to eight words. Its [kernel test](Ternary/CassowaryPass.lean) uses three simultaneous relabellings.

[Appendix FT](paper/blackcap.tex) tests [three parallel pages together](Ternary/BlackcapHigh.lean) for at least nine omission words, using a [kernel-checked table](Ternary/BlackcapTests.lean) of two-sheet prices and an [uncapped affine estimate](Ternary/BlackcapRebate.lean).

[Appendix FS](paper/anhinga.tex) gives an [unrestricted bound](Ternary/AnhingaBound.lean): the lower limit of $d f(d)/2^d$ is at least $126856/5191>24.4375$. The [local inequality](Ternary/AnhingaPrice.lean) uses the diameter of **all** marks, with no cutoff.

[Appendix FR](paper/zapata.tex) [drops unbalanced payments at four marks](Ternary/ZapataSum.lean), bounds [both new moments](Ternary/ZapataTotals.lean) and shares a [line budget](Ternary/ZapataSpent.lean) with the rim count.

[Appendix FQ](paper/yelkouan.tex) excludes idle lines not touching a light point from the [two-axis price](Ternary/YelkouanBudget.lean) and [three-axis price](Ternary/YelkouanSum.lean). It [bounds the reduced first moment](Ternary/YelkouanCost.lean).

[Appendix FP](paper/xantus.tex) turns [all pair distances](Ternary/XantusGap.lean) into [unequal neighbour counts](Ternary/XantusSample.lean). It includes a sharp four-mark example.

[Appendix FO](paper/vireo.tex) takes the [maximum over all co-marking pairs](Ternary/VireoDiameter.lean). A [quadratic tail bound](Ternary/VireoTail.lean) holds without any mark cap.

[Appendix FN](paper/upland.tex) obtains [simultaneous deficits](Ternary/UplandReturn.lean) for every proper cut on a single connected slice. The [escape test](Ternary/UplandEscape.lean) does not bound the size of a component.

[Appendix FM](paper/teal.tex) extracts a [single expanding sublist](Ternary/TealExpand.lean). The [tail estimate](Ternary/TealTails.lean) works for any Lipschitz tests chosen after that sublist.

[Appendix FL](paper/sanderling.tex) proves an [integer concentration inequality](Ternary/SanderlingConcentration.lean) and retains the leading coefficient under [simultaneous Lipschitz tests](Ternary/SanderlingRadius.lean). For $m=O(2^d)$ and polynomially many tests, the width is $O(\sqrt{d\log d})$.

[Appendix FK](paper/redpoll.tex) narrows the [rank interval](Ternary/RedpollWidth.lean) to $O(\sqrt d)$ for bounded $dm/2^d$; even the [joint restriction](Ternary/RedpollRoot.lean) to light windows and typical marks preserves the coefficient.

[Appendix FJ](paper/parula.tex) uses a [single star replacement](Ternary/ParulaVertical.lean) to charge an upper shadow instead of multiplying the erased count by the dimension. The [deletion theorem](Ternary/ParulaDeletion.lean) needs only a shadow of size $o(4^d)$.

[Appendix FI](paper/oystercatcher.tex) gives a [uniform shadow bound](Ternary/OystercatcherTables.lean) for arbitrary sublists. The asymptotic price [survives deletion](Ternary/OystercatcherResidual.lean) of both rank tails and all boxes with signatures in a sufficiently small dictionary.

[Appendix FH](paper/nightingale.tex) proves the coefficient with a [fixed cap on mark counts](Ternary/NightingaleSharp.lean). For bounded $dm/2^d$, [windows above a fixed threshold can be omitted](Ternary/NightingaleLow.lean).

[Appendix FG](paper/merganser.tex) recovers this coefficient [inside a strip](Ternary/MerganserStrip.lean) of pair ranks of width $O(d^{3/4})$ for covers of size $O(2^d)$, with constants depending on the target ratio.

[Appendix FF](paper/loon.tex) shows that the same coefficient holds [after deleting boxes](Ternary/LoonDeletion.lean) whose mark union is $o(4^d/d)$, without imposing any multiplicity condition on the remainder.

[Appendix FE](paper/kiskadee.tex) improves the unrestricted coefficient to **$3186/131$** with [explicit rational thresholds](Ternary/KiskadeeBound.lean). The [conversion](Ternary/KiskadeeBridge.lean) accepts any local estimate of the specified form.

[Appendix FD](paper/jacana.tex) uses [even transverse pages](Ternary/JacanaFork.lean) to put openings and two kinds of crossing under a [single budget](Ternary/JacanaSum.lean).

[Appendix FC](paper/hornbill.tex) sharpens the [cubic estimate](Ternary/HornbillBill.lean) using [parity on the gap page](Ternary/HornbillPages.lean) and an excluded return direction.

[Appendix FB](paper/hoatzin.tex) proves the unconditional bound **$\liminf d f(d)/2^d\ge 24+120/1037$**. The [finite inequalities and rational thresholds](Ternary/HoatzinBound.lean) follow from a [clean-grid estimate](Ternary/HoatzinField.lean) that retains the heavy second moment.

[Appendix FA](paper/gallinule.tex) eliminates both mixed costs from the [cubic count](Ternary/GallinulePrice.lean) by [jointly pricing corners and full crossings](Ternary/GallinuleJoint.lean).

[Appendix EZ](paper/flamingo.tex) gives a [cubic count on each clean grid](Ternary/FlamingoCubic.lean), using two successive line counts to localize the charge for a heavy point.

[Appendix EY](paper/eider.tex) gives a [joint price for opening empty lines](Ternary/EiderActual.lean) on any three clean axes. The price is [sharp in the even grid model](Ternary/EiderEquality.lean), with no multiplicity cap.

[Appendix EX](paper/dotterel.tex) proves a [polynomial improvement for every fixed cap on marks](Ternary/DotterelTail.lean). At the inverse-linear scale every fixed upper tail must contain a positive fraction of the mass in distinct windows.

[Appendix EW](paper/cormorant.tex) forces [at least $2^r$ distinct marks](Ternary/CormorantForce.lean) from complete $r$-row grids of omissions on clean panels. The [abstract avoidance bound is sharp](Ternary/CormorantSharp.lean).

[Appendix EV](paper/brant.tex) proves a [sixth-power tradeoff](Ternary/BrantBound.lean). If $H=O(M/d)$ the lower bound improves to $\Omega(2^d/d^{5/6})$, by counting both the creation and reuse of opening witnesses.

[Appendix EU](paper/auk.tex) proves [uniqueness of the opening direction of an empty line](Ternary/AukQuartet.lean) on clean light panels. Four live axes force openings via a [rigid pair of identical punctured planes](Ternary/AukRigid.lean).

[Appendix ET](paper/zosterops.tex) proves **$\liminf d f(d)/2^d\ge24+16/1235$** without assumptions. It [charges quiet sections and live heavy incidences simultaneously](Ternary/ZosteropsPurchase.lean) and provides a [dimension threshold for each smaller rational coefficient](Ternary/ZosteropsBound.lean).

[Appendix ES](paper/yellowleg.tex) realizes [square-root directional shortfalls](Ternary/YellowlegSharp.lean) in genuine double covers. Weighted majority gives an exact formula for every nonnegative integer weight vector.

[Appendix ER](paper/warbler.tex) bounds the [sum of squared directional shortfalls](Ternary/WarblerSquares.lean) using all root layers. It [doubles the leading coefficient](Ternary/WarblerNecessary.lean) of the necessary total fee at a violating row.

[Appendix EQ](paper/veery.tex) replaces the single ceiling with a [sum of reciprocal directional fees](Ternary/VeeryMarket.lean). A violation forces [simultaneous lower bounds on fee concentration](Ternary/VeeryObstruction.lean) for a single occurrence at each root.

[Appendix EP](paper/tropicbird.tex) proves a [first-boundary inequality](Ternary/TropicbirdUnscaled.lean) at every root. A [local contact test](Ternary/TropicbirdStrict.lean) implies the strict ordinary bound, with no conditions on boxes having two or more matching singleton sides.

[Appendix EO](paper/spoonbill.tex) gives an [if and only if criterion](Ternary/SpoonbillCharacter.lean) for light all-pair grids with prescribed antipodes and rows: the table must be a tournament with no two directed triangles meeting in just one vertex. The same lift simultaneously realizes every feasible light panel.

[Appendix EN](paper/razorbill.tex) [constructs an even grid](Ternary/RazorbillLift.lean) with two antipodes and arbitrary prescribed Boolean rows. The XOR rule fixes its coefficients uniquely; in tournaments every nonempty selected set has odd size, no directed cut and [no twins](Ternary/RazorbillTwins.lean).

[Appendix EM](paper/quetzal.tex) requires the cap only up to four changes. Two cycles meeting at one vertex then [force an adjacent pair of heavy points](Ternary/QuetzalTwin.lean). The bound of [ten distinct points](Ternary/QuetzalRing.lean) on a regular five-set is [sharp](Ternary/QuetzalSharp.lean).

[Appendix EL](paper/peafowl.tex) [reconstructs every labelled omission word](Ternary/PeafowlLabel.lean) in light all-pair grids with two antipodes. A directed triangle forces a unique XOR extension. Two triangles sharing just one vertex force overload.

[Appendix EK](paper/owlet.tex) proves a [sharp stability inequality](Ternary/OwletMixed.lean) when the only exception at a root is the root point itself as a mask. At total cost $2^d+1$ a nonempty ordinary part must consist of $2d$ all-pair boxes, without any a priori all-pair restriction.

[Appendix EJ](paper/nightjar.tex) improves the [positive signed count at every root](Ternary/NightjarRoot.lean) to at least $(1+1/(d+7))2^d$. This counts occurrences if no box has two matching singletons. The mixed bound is [strict at every protected root](Ternary/NightjarStrict.lean) with a nonempty ordinary part.

[Appendix EI](paper/murre.tex) proves a [realization theorem](Ternary/MurreTrace.lean): a list of arbitrary proper boxes can be the exact ordered trace with all exterior symbols starred if and only if its multiplicities are even, provided there is at least one exterior axis and at least one exterior site per occurrence. An [edge completion theorem](Ternary/MurreSolve.lean) gives logarithmic overhead. In particular the [linear pressure obstruction really occurs in exact double covers](Ternary/MurreBound.lean).

[Appendix EH](paper/lapwing.tex) constructs [even all-pair grids of every width](Ternary/LapwingGrid.lean) in which lines with exactly two hits at each point alone give a linear number of live directions per unit mass. The [uniform coefficient is at least 4725/16384](Ternary/LapwingBound.lean). These grids may have heavy points or holes; they are not counterexamples to the conjecture.

[Appendix EG](paper/kittiwake.tex) proves a [strict bound by rectangular exceptions](Ternary/KittiwakeBound.lean). It uses the actual empty stars with an odd field. On every nonempty subset of the rich axes it suffices to find a direction whose sources, projected onto that subset, fit in two products of two-symbol sets. A violation needs [one common subset resisting every such choice](Ternary/KittiwakeModes.lean).

[Appendix EF](paper/jackdaw.tex) proves the [strict bound for ranked blocks of up to three rich coordinates](Ternary/JackdawMain.lean), with unrestricted arrows within a block and arbitrarily many arrows to lower blocks. Its [joint cut](Ternary/JackdawPair.lean) uses both reverse witness arrows in a complete triple. This graph is not the parity projection graph.

[Appendix EE](paper/hoopoe.tex) gives a [strict mixed bound](Ternary/HoopoeBound.lean) from joint singleton witnesses. Call an axis rich if it has an ordinary singleton and each of the three pair types occurs at least four times. Draw an arrow between rich axes when each pair type on the first occurs with a singleton on the second. Outdegree at most one suffices; directed cycles are allowed. This also settles every pair-type sparse list, with no size limit, even for the weaker filling tests.

[Appendix ED](paper/greylag.tex) removes the width limit: [every such block saves a full unit](Ternary/GreylagBlocks.lean), with arbitrary masks and tail boxes. The [four-cut induction](Ternary/GreylagInduction.lean) allows one unit for dropping all point tests. It also gives [a strict mixed bound](Ternary/GreylagStrict.lean) for any nonempty ordinary list whose sets of pair coordinates form a chain, in the corresponding coordinate order.

[Appendix EC](paper/fulmar.tex) proves [the mixed threshold](Ternary/FulmarUnion.lean) for ordinary blocks on a common head of width at most 13, with separate tail boxes and arbitrary masks. In particular the result holds for the [same set of at most 13 pair positions](Ternary/FulmarUniform.lean) in all ordinary boxes. Singleton letters may vary freely. A bound through width 21 charges the union of active tail windows only once.

[Appendix EB](paper/gannet.tex) bounds the possible shortfall by [interference between signed faces](Ternary/GannetBudget.lean) at **every** root. If at some root the exceptional faces are disjoint or coincident, [the mixed bound gains one for each face of dimension at least two](Ternary/GannetCoherent.lean), counting occurrences. [An infinite family](Ternary/GannetSharp.lean) makes this correction sharp.

[Appendix EA](paper/skua.tex) proves **$\liminf d f(d)/2^d\ge24+240/58481$** with no sparsity assumption. The [finite estimates](Ternary/SkuaBound.lean) include a cutoff for $6001/250$. The argument [charges quiet sections](Ternary/SkuaDivide.lean) to heavy windows and [recovers a fraction of that cost](Ternary/SkuaConvex.lean) from the children of live lines.

[Appendix DZ](paper/heron.tex) gives a [tradeoff with the number of distinct heavy windows](Ternary/HeronGross.lean). If no window has four marks, the lower bound gains a factor of order $\log d$. Conversely, a family with $dm/2^d$ bounded must have [at least a constant times $4^d/d$ heavy windows](Ternary/HeronBound.lean).

[Appendix DY](paper/plover.tex) proves **$\liminf_{d\to\infty} d f(d)/2^d\ge24$**. The [Lean theorem](Ternary/PloverBound.lean) gives the explicit cutoff for every coefficient $24-1/n$. It compares [two product operators](Ternary/PloverLink.lean) on the same box occurrences and [bounds the cost of discarding axes](Ternary/PloverSample.lean). The cutoff is very large. The result does not give $f(d)\ge2^d$ in general.

[Appendix DX](paper/shrike.tex) proves **$(d+80)f(d)\ge20\cdot2^d$** with [no structural assumptions](Ternary/ShrikeBound.lean). A [missing pair of edges](Ternary/ShrikeTwin.lean) at a light window forces a nonempty parent when the opposite two edges are good. Counting at the diagonal [limits reuse](Ternary/ShrikeSpark.lean). This improves the earlier unrestricted estimates before rounding for $d\ge2081$, but it does not establish the conjecture in all dimensions.

[Appendix DW](paper/tanager.tex) proves **$f(8)\ge274$ and $f(9)\ge514$**, so the conjectured inequality is [strict through dimension nine](Ternary/TanagerStrict.lean). A [transfer theorem](Ternary/TanagerTransfer.lean) in arbitrary dimension, conditional on zero point boxes and three lines, excludes the [last eight-dimensional row](Ternary/TanagerLimit.lean) by 64 units. The general conjecture remains open.

[Appendix DV](paper/curlew.tex) proves **$10m-W_6\ge25$** for every six-dimensional double cover, with $W_6$ the sum of its 18 section sizes. Recovering the [old pair entries](Ternary/CurlewFrost.lean) in the third section excludes the remaining cases at [depth 24](Ternary/CurlewBound.lean).

[Appendix DU](paper/stilt.tex) excludes the first even excess over the triple-system bound in two residue classes. Both the [six-point family](Ternary/StiltGap.lean) and the [nine-line family](Ternary/StiltNine.lean) need at least 24 rank-three boxes in their smallest eligible dimensions. These are conditional rank bounds.

[Appendix DT](paper/grebe.tex) proves **$2(d+26)f(d)\ge39\cdot2^d$** for all dimensions. The key step is to [charge a reverse image](Ternary/GrebeReserve.lean) against a squared change of degree on the Boolean cube of a box. The [new bound](Ternary/GrebeBound.lean) improves the leading constant to $39/2$ on the scale $2^d/d$; the conjecture remains open in general.

[Appendix DS](paper/egret.tex) rules out the six-dimensional rank prefix $(0,5,8,19)$ by comparing matching edges in two orders of restriction. The new [depth estimates](Ternary/EgretEight.lean) leave at most two excess occurrences over the 24 section bounds at size 273 in dimension eight. [Dimensions 10–15](Ternary/EgretLevel15.lean): **962, 1811, 3417, 6462, 12252, 23285**. This does not settle dimension ten.

[Appendix DR](paper/drake.tex) gives **$3(d+40)f(d)\ge58\cdot2^d$** without restrictions on the cover. The [Lean proof](Ternary/DrakeBound.lean) uses charges on pairs of directions and the distribution of stars conditional on a mark. This improves the asymptotic constant from 19 to $58/3$, not the order in $d$. A separate carry argument gives $\Delta_6\ge24$ and $\Delta_7\ge106$.

[Appendix DQ](paper/canary.tex) proves the conjectured lower bound in dimension nine: **$f(9)\ge512$**. [Lean theorem](Ternary/CanaryThreshold.lean): `Ternary.Canary.lower9`. The proof establishes $m+x_5\ge47$ in dimension five by inverting three letter sections at once, and excludes the last cases using their common subcuts. It also gives lower bounds 961, 1807, 3407 in dimensions 10–12. The case of arbitrary dimension remains open. The earlier results below are listed in reverse chronological order.

[Appendix DP](paper/bittern.tex) proves $3x_2+2x_3\ge59$ for two points and no lines in dimension five. The six-dimensional price is at least 180. Only seven numerical alternatives below 182 remain. A 511-box cover in dimension nine would need at least 238 ordered restrictions ending at these alternatives.

[Appendix DO](paper/albatross.tex) proves that every five-dimensional cover with no points and three lines satisfies $3x_2+2x_3\ge56$, or equivalently $m+x_5\ge47$. Ten numerical rows remain below the six-dimensional price 182; none is asserted to be realizable.

[Appendix DN](paper/sandpiper.tex) proves depth bounds 104, 310 and 801 in dimensions 7, 8 and 9. The lower bounds in dimensions 10 through 12 are now 959, 1804 and 3403.

[Appendix DM](paper/ouzel.tex) deduces the rank-four bound from either of the two numerical prefixes alone. A 511-box cover in dimension nine now needs at least 161 ordered restrictions in twelve remaining rows.

[Appendix DL](paper/rail.tex) charges all 48 triple/four-set incidences of a labelled six-axis configuration, proving a conditional lower bound of 26 on rank four.

[Appendix DK](paper/godwit.tex) bounds simultaneous odd projections after extending an even fivefold triple. The three singleton colours on the new coordinate may all occur.

[Appendix DJ](paper/dunlin.tex) proves that a 511-box cover in dimension nine would require at least 119 ordered restrictions with one of fifteen specified low-rank profiles in dimension six.

[Appendix DI](paper/falcon.tex) combines five low-rank prices to prove lower bounds 511, 958, 1801 and 3395 in dimensions 9–12. A nine-dimensional counterexample would have exactly 511 boxes.

[Appendix DH](paper/wigeon.tex) proves f(7) ≥ 146, f(8) ≥ 273 and f(9) ≥ 510 by rounding the section-sum bound before each lift. Thus any nine-dimensional violation saves at most two boxes.

[Appendix DG](paper/osprey.tex) closes the six-axis depth-22 case: W ≤ 10m − 23. At ranks (0,3,11,20) the next rank is at least 22; the last letter would otherwise have a forbidden four-cycle.

[Appendix DF](paper/merlin.tex) excludes (0,3,10,11) at every size in dimension five. The new universal price 7a + 6b + 4c + 2t ≥ 82 leaves a single six-axis candidate through rank four when 10m − W = 22.

[Appendix DE](paper/finch.tex) retains labelled supports: a two-axis floor inequality for every double cover and triangle prices for the three-line case. At (0,3,10,11) in five dimensions the linear test leaves six possible pair tables up to relabelling.

[Appendix DD](paper/martin.tex) lowers the coefficient of c to 5(d − 2) in the two third-rank inequalities for all d ≥ 9. In dimension nine, 35c + 12t is at least 1190 for three lines with no points, and at least 1260 for two points with no lines.

[Appendix DC](paper/magpie.tex) uses the degrees of incident edge types to reduce the five six-dimensional candidates at W = 10m − 22 to three. In dimension nine, (a,b,c) = (0,3,18) forces t ≥ 49.

[Appendix DB](paper/dipper.tex) excludes the top level from DA. Thus W ≤ 10m − 22, with just five candidate prefixes at equality. This is not a new bound on m itself.

[Appendix DA](paper/petrel.tex) proves W ≤ 10m − 21 without a size assumption. At depth loss at most 22 only six low-rank prefixes remain, all point-free with three parallel lines. An independent pairing bound works in every dimension.

[Appendix CZ](paper/harrier.tex) rules out that six-dimensional depth apex: for two points and no lines the sum of the 18 section sizes is at most 10m minus 23, independently of the size m.

[Appendix CY](paper/skylark.tex) removes the artificial centre in the two-point case. It proves a sharp five-dimensional rank inequality and isolates the only possible histogram at depth 758 for a 78-box six-dimensional cover with two points and no lines.

[Appendix CX](paper/nuthatch.tex) proves the homogeneous third-rank bound for three lines and its suspension for two points, using the joint capacity of central edges.

[Appendix CW](paper/wagtail.tex) proves a joint rank-three bound on arbitrary pair graphs, with a separate parity improvement at one extra rank-two occurrence.

[Appendix CV](paper/quail.tex) separates transverse parity from uniform five-section rank tests. Its 507-box histogram is not a cover or a new size lower bound.

[Appendix CU](paper/avocet.tex) rules out 503 boxes in dimension nine by comparing two new prices and retaining the volume residue modulo 32. The updated lower bounds for dimensions 9–12 are 504, 942, 1769 and 3335.

[Appendix CT](paper/ibis.tex) uses two opposite orders to round matched claims on triples. This sharpens the conditional third-rank bound in dimension nine from 54 to 56, and the fourth-rank bounds for two profiles from 70 and 144 to 74 and 154.

[Appendix CS](paper/hazel.tex) gives a common four-term price in every dimension from five on. The proof suspends two coincident points into an isolated star. At two third-rank thresholds this forces cubic fourth-rank counts.

[Appendix CR](paper/myrtle.tex) proves quadratic third-rank bounds on the boundary $x_2=0$, $3x_0+2x_1=18$. Equality for the two outer profiles requires a Steiner triple system with each block used six times.

[Appendix CQ](paper/lyra.tex) determines the least equally divided rank budget on triangles for all ranks. Actual double covers force every price. The resulting integer certificates give $f(12)\ge3334$, $f(20)\ge598833$ and $f(28)\ge120484031$.

[Appendix CP](paper/linnet.tex) proves the sharp price $41x_0+34x_1+20x_2+8x_3\ge390$ in dimension five. A 43-box double cover attains it. Lifting the price gives $f(8)\ge270$ and $f(9)\ge503$. The bounds from dimension twelve were subsequently improved in Appendix CQ.

[Appendix CO](paper/kestrel.tex) proves that six minimum sections anywhere on the six-cube force at least 81 boxes. Below 81 there are at most five minima. For a putative 78-box cover the total rank must be at least 283.

[Appendix CN](paper/sora.tex) gives a quadratic rank-three bound from the first three ranks. With no point boxes, three rank-one boxes and minimum rank-two cost, there must be at least $5(d-1)^2/6$ rank-three boxes. The stability theorem also handles excess rank-two cost without a matching assumption.

[Appendix CM](paper/pipit.tex) determines the exact minimum completion cost of every nonempty all-pair partial double. Each affine leaf costs one extra mask, irrespective of the tree. The sharp joint price is attained by joins of five-cycles and affine leaves.

[Appendix CL](paper/oriole.tex) classifies the actual connected all-pair partial doubles: a twisted cycle or the affine nine. In every dimension at least nine the maximal list is unique up to relabelling.

[Appendix CK](paper/tilia.tex) classifies all attainable triples of dimension, size and full lines for all-pair partial doubles. It determines sharp odd-window prices at fixed dimension and at fixed size, including the least dimension attaining each size bound.

[Appendix CJ](paper/junco.tex) proves the omission interaction graph is a union of cliques in every dimension. With a universal pivot and at least two axes, only 2d boxes or the four-dimensional nine-box profile can occur.

[Appendix CI](paper/elm.tex) constructs partial all-pair double covers on 4s axes with 7s+2 boxes and normalized odd-window count 8s+1. This rules out slopes below 8/7 even with an additive constant, not the original conjecture.

[Appendix CH](paper/willow.tex) removes one minimum-section hypothesis: five of six on two axes force 81 boxes. Below 81, at most six of all eighteen sections are minimum, and six would have to split as (2,2,2).

[Appendix CG](paper/violet.tex) shows that at most three directions of a six-cube can carry 41-box sections. Two directions with all sections minimum force at least 81 boxes. A Lean-checked witness attains this with nine minimum sections.

[Appendix CF](paper/umber.tex) excludes size 77 in dimension six by integer rank and volume identities. This gave $f(9)\ge501$, subsequently improved in Appendix CP.

[Appendix CE](paper/thorn.tex) determines the complete pair-support table of every 41-box double cover in dimension five up to permutation. Its rank vector is $(0,3,16,4,12,6)$. This does not classify the letter choices.

[Appendix CD](paper/spruce.tex) rules out fourteen rank-three boxes at profile $(0,3,8)$ by comparing actual carriers across five cuts. In dimension nine the new lower bound is 498.

[Appendix CC](paper/rowan.tex) reserves all edges inside a chosen set of axes. A five-dimensional minimum has at most 127 pair sides.

[Appendix CB](paper/quill.tex) finds a minimum four-dimensional section in every minimum five-dimensional cover. It also gives an odd-dimensional column estimate.

[Appendix CA](paper/pine.tex) proves the leading constant 19 via transverse parity and a clique exclusion for reverse squares. [Appendix BZ](paper/oak.tex) removes the dimension cap for the strict bound with at most eight active axes. Its modular floors in dimensions six through nine are 76, 140, 259, 482. [Appendix BY](paper/nettle.tex) proves the modular bounds 41, 75, 138, 255 in dimensions five through eight and the strict threshold for exact covers with at most eight active axes through dimension sixteen. [Appendix BX](paper/mallow.tex) proves modular rigidity at 21 boxes in dimension four, a modular bound of 250 in dimension eight, and the exact-cover lower bound 2054 in dimension eleven with at most eight active axes. [Appendix BW](paper/larch.tex) proves the new bounds by closing the five-dimensional exceptions and then lifting the resulting six-dimensional price. [Appendix BV](paper/cedar.tex) excludes all three rank-two-eight profiles by simultaneous reconstruction of the five cuts. [Appendix BU](paper/birch.tex) gives a dimension-free stability estimate for rank two and thirteen necessary templates in dimension five. [Appendix BT](paper/aster.tex) proves the exact 23-orbit, 10-profile classification at size 22 in dimension four. [Appendix BS](paper/zinc.tex) rules out two profiles by transverse exchange. [Appendix BR](paper/yarrow.tex) reduces the size-76 case in dimension six to seven possible minimum five-face profiles. [Appendix BQ](paper/xylem.tex) bounds the size-22 support tables in dimension four by 33 up to permutation, giving eight prices valid at all sizes. [Appendix BP](paper/wren.tex) classifies the 13 pair-support tables for size 12 in dimension three up to coordinate permutation. It exhibits nine realizable plane marginals with no common cover. [Appendix BO](paper/vale.tex) raises the unrestricted mixed cutoffs to twenty-three for the floor and eighteen for strictness. [Appendix BN](paper/umbra.tex) proves the mixed bound through twenty-one and strictness from one through sixteen, without sparsity. [Appendix BM](paper/tide.tex) bounds the shortfall by singleton frequencies averaged on individual boxes, without sparsity. [Appendix BL](paper/sail.tex) proves the mixed floor through twenty ordinary occurrences in every dimension. It also gives an unbounded case based on disjoint mask layers. [Appendix BK](paper/ray.tex) compares a single distance distribution on all faces. [Appendix BJ](paper/quartz.tex) forces at least 73 singleton sides per axis in a nine-dimensional counterexample. [Appendix BI](paper/peakmatch.tex) matches minimum partitions by actual intersections and proves a strict inequality for one through fifteen ordinary occurrences. The full conjecture is open.

[Appendix BG](paper/nova.tex) rules out both mixed instances (11, 13, 2034) and (12, 14, 4081), proving the mixed floor through fourteen ordinary occurrences in every dimension. A geometric estimate for arbitrary even lists forces at least sixty singleton sides on each axis in a nine-dimensional counterexample.

[Appendix BF](paper/mint.tex) rules out the (9, 11, 500) mixed instance, proves the mixed floor through twelve ordinary occurrences, and gives a size-dependent bound for arbitrary even lists.

[Appendix BE](paper/lime.tex) proves the mixed floor through ten ordinary occurrences, reduces the eleven-occurrence question to a single finite instance, and improves the sparse energy bound.

[Appendix BD](paper/kite.tex) proves the mixed floor in all dimensions with at most seven ordinary occurrences and gives a uniform upper bound on normalized overlap for sparse ordinary lists.

[Appendix BC](paper/jade.tex) proves a matching constraint, exact three-cell contractions, a mask-only concentration alternative and a stronger additive test for a positive density of ordinary boxes.

[Appendix BB](paper/iris.tex) bounds joint marks by actual point capacities and transports two binary digits to detect a one-occurrence shortfall. In a first mixed violation a fixed fractional loss forces exponential concentration even after removing narrow tails and outliers. Without minimality, ordinary covers approaching the target from above can have exponential concentration on every prefix.

[Appendix BA](paper/halo.tex) bounds the shortfall on arbitrary prefixes by projected pairs and by window-dependent cuts. Under the preceding mixed bound a fixed fractional deficit forces exponentially many joint marks relative to the square of the price on every prefix. The finite estimates include a conditional 99.9% test. The common-axis asymptotic guarantee improves to 891/896.

[Appendix AZ](paper/gale.tex) rules out the entire tight line as the support of a deficient mixed cover with three common ordinary pair axes. Under the preceding mixed bound the guarantee in that class rises to 555/568, with a finite estimate tending to 159/160. A separate shortfall bound applies to any prefix. The general conjecture remains open.

[Appendix AY](paper/flare.tex) allows a separate pair of prefix directions at each window. An overlap estimate cancels all mask volumes, and a pooled trace bound gives 97.5% of the target for a class of first mixed violations with arbitrary masks. Two individually attainable windows certify the limit of a two-statistic relaxation, not a counterexample.

[Appendix AX](paper/ember.tex) extends the nine projections to variable activity. A second, unconditional window argument gives at least $9\cdot2^d$ boxes in dimension $d+3$ for pair-prefix ordinary boxes and point-prefix masks. Signed completion costs allow different intersection tests at different prefix points. A mixed violation in dimension $d$ implies an ordinary one in dimension $2^d$. The unrestricted conjecture is not proved.

[Appendix AW](paper/dawn.tex) disproves the auxiliary support estimate with a minimum five-box example, not the original conjecture. It determines the exact cost of completing this example over arbitrary tail partitions. It also gives a mixed-cover equivalence, a nine-instance reduction and a triangle-price test.

For every nonempty all-pair skeleton with a proper partition of its holes we prove $S+c\ge2^j+1$, answering White's Remark 8.3 negatively. A twisted binary cycle attains equality for every $j\ge2$. The resulting unbounded family yields $\limsup f(d)/2^d\le1$. The main Lean project classifies all optimal four-dimensional covers into exactly fourteen equivalence classes and proves $(3d+44)f(d)\ge57\cdot2^d$. It gives $f(4)=21$, $f(5)=41$ and lower bounds of 78, 145, 270, 504, 942, 1769, 3335 and 6314 in dimensions six through thirteen, and 12000, 22873 and 43756 in the next three. No Python is needed. In the specified layer-and-slice proof system the leading constant on the $2^d/d$ scale is exactly 18 and the ceilings in dimensions nine through eleven are exactly 489, 916 and 1724. These are limits on a method, not upper bounds on $f$. A joint price separates the old nine-dimensional profile; a second integer model passes one-step tests on all 27 sections but fails their shared-support constraints. A binary-span condition on large supports suffices for the strict threshold in every dimension. For a cover of size $m$ whose largest strongly connected component in the projection graph has $h$ axes, we obtain $(h+5)m\ge9\cdot2^d$. We also give a second-moment criterion for intersections of chosen lines, a signed inequality for each root and an exponential diversity condition: for $d\ge1024$, any cover with $m\le2^d$ uses more than $(23/20)^d$ distinct pair supports. For $h\le5$ we improve the bound to $11m\ge10\cdot2^d$ and prove $m\ge2^d$ if each five-axis component has at most two hubs. A violation under that size cap requires intersecting lines with $2R+H\ge19$ as in Appendix Q. In any dimension a violation needs at least eight active axes in total. In dimension nine every projection would require at least six boxes to reproduce its parity. Appendix S forces pure triangles and intense crossings on the same lines, and realizes the combined pattern in a 269-box five-dimensional cover. Appendix T forces six or more strained cluster lines in a single deficient island of at most 1024 windows when $h\le5$; it also gives $17m\ge14\cdot2^d$ when $h\le6$. Appendices U and V reduce a violation for $h\le5$ to a mask with 197 to 1023 positions and 9 to 135 distinct projected boxes, and give a Lean checker for one proposed input. A separate five-axis result for ternary all-pair boxes of multiplicity zero or two bounds the number of boxes by ten and the number of complete lines by the support size. Both bounds are sharp. Appendix W gives a global triple count: when $h\le6$, a shortfall of $k$ boxes forces at least $192k$ distinct eligible triples. Appendix X exhibits a 15-box input accepted by the finite screen and an exact six-dimensional 183-box cover with a genuinely deficient five-axis island satisfying the strict suffix test. This is a limitation of the local method, not a counterexample.

Appendix Y restricts charges to the union of islands that still fall short after reserves. Under the five-axis cap, a shortage of $k\ge1$ boxes requires at least $192k+13$ distinct triples actually charging that union, before crediting the outside surplus. Appendix Z proves $182272m\ge182547\cdot2^d$ when a terminal five-axis component has only components of size at most three outside it. The proof uses a single budget per box across all islands.

Appendix AA proves the width-four exterior balance and the terminal bound $17920m\ge17289\cdot2^d$. The full threshold follows when on each mixed fibre exterior activity depends on one interior coordinate. Appendix AB proves $3025m\ge3038\cdot2^d$ for any number of five-axis blocks with no cross-block arrows and block-local activity indicators. Appendix AC gives a dimension-dependent improvement over $10/11$ for the entire class with component size at most five, and a separate necessary hole count for every axis of a deficient island.

Appendix AD allows two controlling coordinates chosen separately on each mixed fibre. A six-dimensional exact cover realizes a difficult fraction of one; it uses 910 boxes and does not violate the conjecture. Appendix AE removes the no-cross-arrow condition. For component size at most five and block-local activity indicators, $16m\ge17\cdot2^d$ for five-axis parts and $40m\ge41\cdot2^d$ for parts of size at most seven. A separate sufficient condition uses different cuts to cover holes with just one odd axis, without requiring a common partition.

Appendix AF distinguishes abstract priced weights from stable masks supported on the inactive side of a proper cut. A single-odd-axis hole in the 183-box example cannot be reached by any such mask. After deleting one axis per five-axis component, we give an automatic disjoint line packing of all holes not served by the retained axes. Independently we exclude islands entirely made up of maximal pure lines, obtaining $36839m>33502\cdot2^d$ whenever all components have at most five axes, without local activity or separation assumptions.

Appendix AG proves the full bound whenever deleting up to three axes in each component leaves a directed acyclic graph, without a size cap. Under the five-axis cap a violation requires all twenty arrows in one component. The earlier ratio was $30041m>27322\cdot2^d$. The same 183-box example contains one connected island of 408 windows and mass 384, with a short line in every direction even after distributing the transverse surplus. Appendix AH improves the ratio to $1760m>1601\cdot2^d$ under the five-axis cap and forces at least 49 distinct pairs with simultaneous completions in a counterexample. The three disjoint letter translates of the example's island have surplus 648 in total. An unrestricted-size sufficient condition uses connected graphs on the co-marking boxes at each positive window.

Appendix AI proves an exact balance across arbitrary window sets. Without a size cap, a counterexample needs at least 192 distinct pairs, each with simultaneous completions on at least four axes at one window. Under the five-axis cap, a different catalogue requires at least 62 mass-two pairs. The counts may overlap. We also bound the reuse of a completing box across islands and improve the five-axis ratio to $277m>252\cdot2^d$. The balance does not yet imply unconditional compensation.

Appendix AJ cancels charges along actual box edges. In any counterexample at least 193 distinct pairs survive the payments; each has at least nine pair sides in total. At residual degree four, a supporting triple has at least fourteen pair sides. A mixed criterion lets each remaining window use either pair records or completing boxes, with joint accounting across islands. Under the five-axis cap the strict bound improves to $255m>232\cdot2^d$. The unrestricted conjecture $f(d)\ge2^d$ remains open in this work.

Appendix AK improves the five-axis bound to $1009m>918\cdot2^d$. It lowers the sufficient exterior threshold to $(9600/443)4^d$ and proves a separate criterion from the productive components containing weak lines. Without a graph restriction a nine-dimensional counterexample must have at least 199 residual pairs. The test $D\le4\cdot2^d F_3+W$ fails by unbounded factors even under the five-axis cap, despite simultaneous completions in five directions. A heavy-window reserve pays for this family. These examples do not violate the conjecture.

[Appendix AL](paper/front.tex) proves $499m>454\cdot2^d$ under the five-axis cap. The weak closure can occupy more than 96.77% of the grid even with four axes per component. Instead, a small cover under the five-axis cap needs one island failing both a direct-incidence test and a red-line crossing test. Without a component cap a nine-dimensional violation with only 199 residual pairs requires $m=511$, at least 197 full charges, and identical pair supports within each pair. Neither the five-axis case nor the unrestricted conjecture is settled.

[Appendix AM](paper/junction.tex) shows both tests can fail together on a genuine island with 310 windows and mass 320. The new endpoint allocation and line refund clear this example. Under explicit two-step hypotheses the five gold axes form a tournament; its cycles force additional distinct boxes. The five-axis bound improves to $477m>434\cdot2^d$. Equality in the local rate forces at least 114 hubs and at most five positions outside the direct weak set on that same island.

[Appendix AN](paper/ring.tex) proves $211m>192\cdot2^d$ under the five-axis component cap. At a regular crossing of charge 24, five wide shared completions force two distinct heavy windows with all five ordinary letters changed. In dimension nine a heavy target has at most twelve such sources, even across islands. This pays at least nine units of the charge. The proof treats partial completions, split boxes, and shared heavy targets separately; it does not settle the full conjecture.

[Appendix AO](paper/span.tex) improves the uniform factor under the five-axis cap to $536/589$ by excluding a productive island profile via four projections. At a regular crossing, compatible exterior codes replace single wide boxes. If all five cycles lack such codes, the light, low-mass case forces at least six distinct secondary boxes. A joint two-, three- and five-direction payment bounds reuse across islands. For $|J|\le5$ one split paired on the entire triangle suffices to pay that crossing in full, not necessarily every crossing.

[Appendix AP](paper/fold.tex) improves the uniform factor under the five-axis component cap to $152/167$. A regular crossing without panels on any cycle forces six distinct binary patterns of odd multiplicity. An exact six-dimensional cover with 353 boxes attains six, yet all ordinary payments at distances two through five vanish at its centre. The reserve including starred targets clears every ordinary source in that fibre. The example refutes a local payment claim only; the general threshold remains unresolved.

[Appendix AQ](paper/vault.tex) proves $569m>518\cdot 2^d$ under the five-axis component cap. The same cap allows a 281-box example with bill 24 but no heavy window anywhere in its 1024-window fibre. Keeping its singleton-prefixed boxes forces 135 heavy sites in a sibling fibre in every exact completion. They pay all high bills under the cap. The general packing bound is 54 high centres per fixed five-axis component and exterior word, or 36 for regular crossings. The corresponding sufficient excess thresholds are 62 and 42, not necessary floors.

[Appendix AR](paper/prism.tex) removes the common-colour restriction. For arbitrary exact completions of the 25 visible tails, under the five-axis cap any two sibling fibres together have at least 135 heavy windows, and all three have at least 270. These pay every bill with at least 2059 units left. Without the cap at least five heavy sites are forced. A separate argument improves the uniform bound under the cap to $257m>234\cdot2^d$. The general conjecture remains open here.

[Appendix AS](paper/surge.tex) gives a genuine deficient island for which even the best full-grid trigger gain is 36, not the required 235. Unused line payments and high-tariff credits nevertheless settle every completion of the visible list under the five-axis cap. The Appendix AS bound is $235m>214\cdot2^d$, or $384m>353\cdot2^d$ with at most one five-axis component. Without any cap, $dk\le2^d$ suffices if $k$ boxes have a singleton in the first direction.

[Appendix AT](paper/aurora.tex) gives $459m>418\cdot2^d$ under the five-axis cap. Joint pricing gives $37748736m>34395347\cdot2^d$ for at most two contributing components, and a lower trigger threshold for up to three. Arbitrary coordinate cuts and visible colour parities provide separate tests when triggers are scarce. No independence of component activity is assumed. These tests do not yet prove the conjecture under the cap.

[Appendix AU](paper/beacon.tex) improves the five-axis ratio to $92/101$. Net trigger density $1/19$ suffices with any number of components under this cap. At $1/20$, weighted eight-cycles or a bound on the total box excess can make up the difference. Without any size cap we obtain a global fee inequality from the complete graph on co-marking occurrences. All 512 even plane masks are checked separately by Lean and by a Python shortest-path calculation.

**Publication status.** AI-generated research draft for independent review. No peer review or priority certification. Check the bibliography, proof scope, attribution and applicable submission terms before publishing.
