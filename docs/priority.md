# 检索记录 · 2026-12-18

**检索对象**：三元立方体精确双覆盖；特别是 White §8 的非空、全二元侧骨架是否存在
$S+c=2^j$ 的情形。检索日期按 UTC。以下是能复查的公开记录，不构成“全球首证”保证。

## 找到了什么

| 来源 | 对本项目的意义 |
| --- | --- |
| [Leader–Milićević–Tan，Question 4](https://arxiv.org/abs/1701.08335) | 原始问题研究均匀覆盖，范围比本项目更广。 |
| [PatternBoost，§4.5，问题 4.1 和定理 4.2](https://arxiv.org/pdf/2411.00566#page=23) | 指出精确双覆盖的阈值问题；对三元情形给出 $d\ge5$ 时系数 $41/32$，提出进一步降低系数。 |
| [Patrick White，arXiv:2607.09014v1](https://arxiv.org/abs/2607.09014v1)；[配套代码](https://github.com/pw/box-double-covers/tree/678f3041eee646f14a2adca9fde1a634acf339eb) | 第 3 节给出 $2^{d+1}/(d+1)$ 的下界。第 7 节给出系数 $8/7$，第 8 节还记录了宽度 5、极限系数 $10/9$ 的例子。第 8 节定理 8.1 只在部分情形证明骨架界；备注 8.3 提出等号能否出现。本项目继承其乘积提升法，未将提升法本身作为新成果。 |
| [Lean4Human 上的形式化问题](https://github.com/lean4human/L4H-20261212-012756-E110-TernarySkeletonConstructionMeetsThePartitionThreshold/blob/ae3e6326249b550067f6872c66e3c01ba953e92c/lean/targets/proposition/Target.lean) | 问是否存在非空骨架使 $S+c=2^j$。截至检索，主分支的合并请求 #1 是题目登记，不是证明。 |
| [同一仓库的 issue #2](https://github.com/lean4human/L4H-20261212-012756-E110-TernarySkeletonConstructionMeetsThePartitionThreshold/issues/2) | **有近期进展**：2026-12-18 的计算报告称已排除 $j\le4$，未解决 $j=5$。例如报告中 $j=5,S=8$ 的目标是 $c=24$，本文定理 1 要求 $c\ge25$，不需枚举。该报告不是定理 1 的前提。 |
| [Trureturing 六维证明记录](https://www.trureturing.org/research/white-2026-ternary-six-cube-double-covers/) | 报告 $f(6)\ge64$，比 White 的 60 高；没有把这一改进归于本项目。新版以分层证书给出 72；附加有限排除后为 76。 |
| [一般下界问题登记](https://github.com/lean4human/L4H-20261212-012336-68E1-TernaryDoubleCoverLowerBoundInEveryDimension) | 与骨架等号问题是两道不同的题，本文没有证明一般猜想。 |

## 本轮补充核对

- 对照 [PatternBoost，第 23 页和附录 E](https://arxiv.org/pdf/2411.00566#page=23) 的表 5、定理 4.2 和 41 盒数据。表列的 21 和 41 是已有构造大小，区分于本项目的最小性证明。见 [Five.lean](../Ternary/Five.lean)。
- 再查 White 的 arXiv 页面、Trureturing 六维记录、一般下界问题登记，及组合关键词
  `"ternary" "double covers" "White" f(7) "128"`、`"2607.09014" "f(7)" boxes 129 github`。
  未在所核材料中确认已有相同的七维、八维结论；不据此宣称首创或断定原猜想在其他地方尚未解决。
- 上版的四维有限排除现已由 Lean 内核独立验证，五维精确值和八维结果不再依赖外部计算。附录 D 的通用下界也已在 Lean 中加强。这里的检索记录不是对新增结果的优先权认定。

## 查找方式和边界

- arXiv 原文、版本记录、网页检索及可检索的论文镜像：使用精确文章号、标题及
  `"double covers" "PatternBoost" boxes`、`"proper sub-boxes" "double"`、
  `"uniform cover" "boxes" Leader`、`"skeleton" "2^j" "all-pair"` 等组合。
  检索日 White 条目的提交历史仅显示 v1。
- GitHub 的仓库、分支、PR、议题及公开代码记录：检索
  [骨架及阈值](https://github.com/search?q=%22skeleton+construction%22+%22partition+threshold%22+in%3Areadme&type=repositories)、
  [双覆盖及盒子](https://github.com/search?q=%22double+cover%22+%22proper+sub-boxes%22+in%3Areadme&type=repositories)、
  `"ternary" "double covers" "White" in:readme` 和完整题目名。用 GitHub REST API
  得到的前两组仓库数分别为 1 和 3；对 E110 还检查了已登记目标、PR、fork 和 issue。
  仓库名、README 和网页索引检索不是全站逐文件搜索。
- [OpenAlex 引用索引](https://api.openalex.org/works?filter=cites:W7168149126&select=title,doi)
  返回两项（arXiv:2609.17561、2609.14281），按题名均不是本问题的后续证明。
  [Crossref 标题查询](https://api.crossref.org/works?query.title=double%20covers%20of%20the%20discrete%20box&rows=4)
  前列有同名异义结果。Zenodo 关键词搜索噪声高，未逐一审查全部记录。
  Semantic Scholar API 限流、DBLP TLS 连接失败，不能作为排除性证据。
- 在实际核看的材料中，未找到先前覆盖全部维数的同一骨架证明、同一无界宽度构造，
  或同一加权下界。**未检出不等于不存在**：未索引的预印本、私人仓库、新提交及其他语言表述均可能遗漏。
  如要主张优先权，投稿前应重跑检索并请相关领域研究者复核。
