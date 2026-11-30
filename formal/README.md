# 已由 Lean 检查的整数引理

在仓库根目录使用 Lean 4.16.0 运行以下两条命令。两份文件可分别检查，无需下载第三方数学库。

```sh
lean formal/Denominator.lean
lean formal/Grid.lean
```

- [区间分母排除](Denominator.lean) 的主要定理是 `Paie.Denominator.no_small_denominator_in_interval`。给定分数 \(a/b\)、证明其既约的一组贝祖系数和左右有理端点，若端点满足代码中的交叉乘不等式，则区间中没有分母在 \(1\) 至 \(H<b\) 之间的分数。文件还对一个具体的有理区间证明了分母大于 156。该例的形式化内容是区间上的整数结论。
- [共同分母下分数相等](Grid.lean) 的定理是 `Paie.equal_of_common_spacing`。若两个整数均为正整数 \(s\) 的倍数，且其差严格介于 \(-s\) 与 \(s\) 之间，则它们相等。主报告在比较相邻行的有理数时用到了这个步骤。

百万位有理端点由仓库的 Python 核验程序产生。积分的数学界、晚段中大素数的计数和整个区段的定理见研究报告。
