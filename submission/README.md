# Lean4Human · E110 反证文件

[Solution.lean](lean/proofs/proposition/Solution.lean) 是独立的单文件版本，供
[题目仓库](https://github.com/lean4human/L4H-20261212-012756-E110-TernarySkeletonConstructionMeetsThePartitionThreshold)使用。
它导入上游提供的 `Target`，不是主项目的默认编译目标。文件包含主项目的盒子模型和骨架不等式，
并以 `Finset.toList` 枚举两个有限集，证明每个 `filter` 的基数等于相应列表的覆盖次数。
因此最终结论直接针对上游命题：

```lean
theorem wishpool_disproof : ¬ wishpool_target_prop
```

## 已核验的范围

- [目标源文件](https://github.com/lean4human/L4H-20261212-012756-E110-TernarySkeletonConstructionMeetsThePartitionThreshold/blob/ae3e6326249b550067f6872c66e3c01ba953e92c/lean/targets/proposition/Target.lean)，换行归一为 LF 后的 SHA-256：
  `ec90b5ff13a20dad27cfab79d78a06dd97a8acd79376c88f7fcdfc8a216f961c`。
- 环境按上游 [targets.json](https://github.com/lean4human/L4H-20261212-012756-E110-TernarySkeletonConstructionMeetsThePartitionThreshold/blob/ae3e6326249b550067f6872c66e3c01ba953e92c/lean/targets.json) 固定：
  Lean 4.35.0，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。
- 本地取精简导入方式：只在测试副本中将第一行 `import Mathlib` 换为
  `import Mathlib.Data.Finset.Card`，其余源码与上游逐字相同。目标、反证均通过编译；
  公理输出为 `[propext, Classical.choice, Quot.sound]`。
- **未运行上游完整 Mathlib 导入、投稿流水线或官方 CI**。本地结果不代表已获平台认证。

## 复验

在版本正确且已准备好 Mathlib 的 Lake 项目目录下运行，参数分别是此处脚本和上游原始题目文件的路径：

```sh
lake env python -X utf8 /path/to/submission/check.py /path/to/Target.lean --narrow
```

脚本先校验源文件摘要，再在临时目录编译，绝不修改上游文件。已安装完整 Mathlib 时可去掉
`--narrow` 测试原始导入。若准备发 PR，先复查题目是否仍然开放、上游贡献条款与署名要求，
再将本目录下的 `lean/proofs/proposition/Solution.lean` 放到题目仓库同一路径；
不要替换上游 `Target.lean`。本项目没有代为上传、签署条款或认领结果。
