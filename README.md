# 三元立方体的精确双覆盖

**Lower bounds and sharp skeletons for ternary double covers**

[英文论文 PDF](output/pdf/ternary-covers.pdf) · [LaTeX](paper/ternary-covers.tex) · [Lean 入口](Ternary.lean) · [检索记录](docs/priority.md) · [独立投稿文件](submission/README.md)

研究草稿，尚未同行评审。**[八维 $f(8)\ge274$、九维 $f(9)\ge514$](Ternary/TanagerStrict.lean)**。设 $m$ 是精确双覆盖的盒数。

**只假设投影图的强连通分量至多五轴**，不限制跨块箭头，也不要求活跃状态只依赖本块，已证明与维数无关的下界：

$m>\frac{92}{101}\,2^d=\left(\frac{10}{11}+\frac{2}{1111}\right)2^d.$

若其中至多一个分量恰有五轴，还可提高至 $384m>353\cdot2^d$。

若再假设每个块是否活跃只由本块符号决定，将坐标划成任意多个五轴块时有 $16m\ge17\cdot2^d$；每块至多七轴时有 $40m\ge41\cdot2^d$。

更一般地，若每个强连通分量都可删去至多三轴使剩余箭头无环（不要求分量大小至多五），则 $m\ge2^d$。当 $d\ge1024$ 时，反例必须有超过 $(23/20)^d$ 种不同的双元素侧支撑。下面三个显式下界对任意维数成立：

$(3d+44)f(d)\ge57\cdot2^d$、[$2(d+26)f(d)\ge39\cdot2^d$](Ternary/GrebeBound.lean) 和 [$(d+80)f(d)\ge20\cdot2^d$](Ternary/ShrikeBound.lean)。

新的[显式下界族](Ternary/EuphoniaBound.lean)进一步给出 **$\liminf_{d\to\infty}d f(d)/2^d\ge3737400/149477$**，不需要限制重窗口数量。

若重窗口数为 $O(2^dm/d)$，则覆盖的盒数 $m$ 满足[多项式改进的条件下界](Ternary/BrantBound.lean) $m=\Omega(2^d/d^{5/6})$。

更一般地，**只要窗口标记数有任意固定上界**，就存在只依赖这个上界的 $\epsilon>0$，使 [Lean 验证的下界](Ternary/DotterelTail.lean) 达到 $m=\Omega(2^d/d^{1-\epsilon})$。这里的标记数不是原覆盖在点上的重数。

**任意维的原猜想尚未解决。** 已证明 $1\le d\le9$ 时 $f(d)>2^d$。下列结论均不需要 Python、外部证书或未经证明的分类假设。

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

以上两条命令即可完成主项目的证明核验。`Check.lean` 检查 12123 个声明的公理依赖。10399 个使用 `propext`、`Classical.choice` 和 `Quot.sound`，304 个仅用 `propext` 和 `Quot.sound`，139 个仅用 `propext` 和 `Classical.choice`，744 个仅用 `propext`，4 个仅用 `Quot.sound`，533 个不依赖任何公理。另有明确的类型检查，包括联合计数、单坐标阈值和统一下界。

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
