# 已由 Lean 检查的整数引理

在仓库根目录使用 Lean 4.16.0 运行以下两条命令。两份文件可分别检查，无需下载第三方数学库。

```sh
lean formal/Denominator.lean
lean formal/Grid.lean
```

- [区间分母排除](Denominator.lean) 的主要定理是 `Paie.Denominator.no_small_denominator_in_interval`。给定分数 \(a/b\)、证明其既约的一组贝祖系数和左右有理端点，若端点满足代码中的交叉乘不等式，则区间中没有分母在 \(1\) 至 \(H<b\) 之间的分数。文件还对一个具体的有理区间证明了分母大于 156。该例的形式化内容是区间上的整数结论。
- [共同分母下分数相等](Grid.lean) 的定理是 `Paie.equal_of_common_spacing`。若两个整数均为正整数 \(s\) 的倍数，且其差严格介于 \(-s\) 与 \(s\) 之间，则它们相等。主报告在比较相邻行的有理数时用到了这个步骤。

百万位有理端点由仓库的 Python 核验程序产生。积分的数学界、晚段中大素数的计数和整个区段的定理见研究报告。

此外，仓库根目录的 Lake 工程 [`PiPlusE`](../PiPlusE/README.md) 提供了 8 个纯 Lean 4.16.0（无 Mathlib）自包含模块的 82 条核心定理机器证明（含通用 $(d+1)\times(d+1)$ Hermite 矩阵 $p$-进整除定理、四节点 $2^{n-1}$ 整除定理、Bessel 通用单值周期/回文公式/修正版定理 16、Frobenius 半群与修正版 Record 154 定理 1、ZZ 表观奇点消奇、合流阶乘矩阵精确逆以及 Apéry $\zeta(2)$ Casoratian 核心），可通过 `lake build && lake env lean PiPlusE/VerifyAxioms.lean` 一键核验。
