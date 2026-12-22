# 三元立方体的精确双覆盖

**Lower bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。设 $m$ 是精确双覆盖的盒数。**只假设投影图的强连通分量至多五轴**，不限制跨块箭头，也不要求活跃状态只依赖本块，已证明与维数无关的下界：

$m>\frac{92}{101}\,2^d=\left(\frac{10}{11}+\frac{2}{1111}\right)2^d.$

若其中至多一个分量恰有五轴，还可提高至 $384m>353\cdot2^d$。

若再假设每个块是否活跃只由本块符号决定，将坐标划成任意多个五轴块时有 $16m\ge17\cdot2^d$；每块至多七轴时有 $40m\ge41\cdot2^d$。

更一般地，若每个强连通分量都可删去至多三轴使剩余箭头无环（不要求分量大小至多五），则 $m\ge2^d$。当 $d\ge1024$ 时，反例必须有超过 $(23/20)^d$ 种不同的双元素侧支撑。九维无条件下界仍为 **489**，距 512 差 23。无条件的任意维统一下界为

$(31d+441)f(d)\ge576\cdot2^d.$

**原猜想尚未解决。** 目前在 $1\le d\le8$ 已严格证明 $f(d)>2^d$。下列结论均不需要 Python、外部证书或未经证明的分类假设。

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
- **九维五轴受限情形。** 反例至少需要 1025 个仍有费用的交叉窗口，或存在一个费用超过 18 的五金线交叉。后一种情况若同时满足上述邻域条件，至少需要 12 个不同的实际盒子。九维无条件下界仍为 489。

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
| Lean 下界 | 3 | 6 | 11 | 21 | 41 | 76 | 141 | 262 | 489 | 916 | 1724 | 3261 | 6185 |
| 猜想阈值 $2^d$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 |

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
- **活跃坐标总数与投影修复（[附录 R](paper/modular.tex)）。** 活跃指 $G_i$ 不恒为零。[ActiveFive](Ternary/ActiveFive.lean) 证明活跃坐标至多 7 时 $m>2^d$，其中至多 5 个且 $d\ge5$ 时有 $32m\ge39\cdot2^d$。[ActiveFiveEight](Ternary/ActiveFiveEight.lean) 证明八维模四覆盖至少有 248 个盒子；[ActiveFiveMixed](Ternary/ActiveFiveMixed.lean) 证明活跃坐标至多 8 时，九维至少 517 个，十维至少 1024 个。这里限制的是全图活跃坐标总数，不是最大分量大小。
- **九维。** 对任一坐标 $i$，若八维盒子列表 $R$ 的逐点覆盖次数与该方向的双元素侧投影逐点同奇偶，[Repair](Ternary/Repair.lean) 证明 $m+|R|\ge517$。因此任一坐标有 $|R|\le5$ 的修复就足以推出 $m\ge512$。反例的每个坐标都需要至少 6 个盒子修复；若 $m=489$ 则每个坐标至少需要 28 个。

这些同时成立的必要条件还没有导出一般矛盾。上述结果不改变无条件的九维下界。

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
| $f(d)\ge576\cdot2^d/(31d+441)$ | [comet_bound](Ternary/CometBound.lean) |
| 前八维严格下界，九至十三维新下界 | [through_eight_verified](Ternary/Verified.lean)、[step_nine、step_ten](Ternary/StepNine.lean)、[projected_eleven 至 projected_thirteen](Ternary/ProjectedBounds.lean) |

上极限至多为 1 并不推出每一维的比值都至少为 1。即便每个固定宽度骨架的极限系数都大于 1，允许宽度随维数增长，仍可把上界系数逼近 1。

## 复现

在安装了 elan 的环境中进入项目根目录。主项目固定为 Lean 4.37.1，只使用随 Lean 提供的标准库，不需要 Mathlib。

```sh
lake build
lake env lean Check.lean
```

以上两条命令即可完成主项目的证明核验。`Check.lean` 检查 3758 个声明的公理依赖。3554 个使用 `propext`、`Classical.choice` 和 `Quot.sound`，29 个仅用 `propext` 和 `Quot.sound`，23 个仅用 `propext` 和 `Classical.choice`，133 个仅用 `propext`，1 个仅用 `Quot.sound`，18 个不依赖任何公理。另有明确的类型检查，包括联合计数、单坐标阈值和统一下界。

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

[Appendix BB](paper/iris.tex) bounds joint marks by actual point capacities and transports two binary digits to detect a one-occurrence shortfall. In a first mixed violation a fixed fractional loss forces exponential concentration even after removing narrow tails and outliers. Without minimality, ordinary covers approaching the target from above can have exponential concentration on every prefix.

[Appendix BA](paper/halo.tex) bounds the shortfall on arbitrary prefixes by projected pairs and by window-dependent cuts. Under the preceding mixed bound a fixed fractional deficit forces exponentially many joint marks relative to the square of the price on every prefix. The finite estimates include a conditional 99.9% test. The common-axis asymptotic guarantee improves to 891/896.

[Appendix AZ](paper/gale.tex) rules out the entire tight line as the support of a deficient mixed cover with three common ordinary pair axes. Under the preceding mixed bound the guarantee in that class rises to 555/568, with a finite estimate tending to 159/160. A separate shortfall bound applies to any prefix. The general conjecture remains open.

[Appendix AY](paper/flare.tex) allows a separate pair of prefix directions at each window. An overlap estimate cancels all mask volumes, and a pooled trace bound gives 97.5% of the target for a class of first mixed violations with arbitrary masks. Two individually attainable windows certify the limit of a two-statistic relaxation, not a counterexample.

[Appendix AX](paper/ember.tex) extends the nine projections to variable activity. A second, unconditional window argument gives at least $9\cdot2^d$ boxes in dimension $d+3$ for pair-prefix ordinary boxes and point-prefix masks. Signed completion costs allow different intersection tests at different prefix points. A mixed violation in dimension $d$ implies an ordinary one in dimension $2^d$. The unrestricted conjecture is not proved.

[Appendix AW](paper/dawn.tex) disproves the auxiliary support estimate with a minimum five-box example, not the original conjecture. It determines the exact cost of completing this example over arbitrary tail partitions. It also gives a mixed-cover equivalence, a nine-instance reduction and a triangle-price test.

For every nonempty all-pair skeleton with a proper partition of its holes we prove $S+c\ge2^j+1$, answering White's Remark 8.3 negatively. A twisted binary cycle attains equality for every $j\ge2$. The resulting unbounded family yields $\limsup f(d)/2^d\le1$. The main Lean project classifies all optimal four-dimensional covers into exactly fourteen equivalence classes and proves $(31d+441)f(d)\ge576\cdot2^d$. It gives $f(4)=21$, $f(5)=41$ and lower bounds of 76, 141, 262, 489, 916, 1724, 3261 and 6185 in dimensions six through thirteen. No Python is needed. In the specified layer-and-slice proof system the leading constant on the $2^d/d$ scale is exactly 18 and the ceilings in dimensions nine through eleven are exactly 489, 916 and 1724. These are limits on a method, not upper bounds on $f$. A joint price separates the old nine-dimensional profile; a second integer model passes one-step tests on all 27 sections but fails their shared-support constraints. A binary-span condition on large supports suffices for the strict threshold in every dimension. For a cover of size $m$ whose largest strongly connected component in the projection graph has $h$ axes, we obtain $(h+5)m\ge9\cdot2^d$. We also give a second-moment criterion for intersections of chosen lines, a signed inequality for each root and an exponential diversity condition: for $d\ge1024$, any cover with $m\le2^d$ uses more than $(23/20)^d$ distinct pair supports. For $h\le5$ we improve the bound to $11m\ge10\cdot2^d$ and prove $m\ge2^d$ if each five-axis component has at most two hubs. A violation under that size cap requires intersecting lines with $2R+H\ge19$ as in Appendix Q. In any dimension a violation needs at least eight active axes in total. In dimension nine every projection would require at least six boxes to reproduce its parity. Appendix S forces pure triangles and intense crossings on the same lines, and realizes the combined pattern in a 269-box five-dimensional cover. Appendix T forces six or more strained cluster lines in a single deficient island of at most 1024 windows when $h\le5$; it also gives $17m\ge14\cdot2^d$ when $h\le6$. Appendices U and V reduce a violation for $h\le5$ to a mask with 197 to 1023 positions and 9 to 135 distinct projected boxes, and give a Lean checker for one proposed input. A separate five-axis result for ternary all-pair boxes of multiplicity zero or two bounds the number of boxes by ten and the number of complete lines by the support size. Both bounds are sharp. Appendix W gives a global triple count: when $h\le6$, a shortfall of $k$ boxes forces at least $192k$ distinct eligible triples. Appendix X exhibits a 15-box input accepted by the finite screen and an exact six-dimensional 183-box cover with a genuinely deficient five-axis island satisfying the strict suffix test. This is a limitation of the local method, not a counterexample.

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
