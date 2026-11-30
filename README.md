# 圆周率与自然常数之和的无理性研究

**研究问题是能否证明 $\pi+e$ 不是两个整数之比。本仓库目前给出中间定理、证明及可复算的有限证据。原问题仍未解决。**

| 结果 | 已证范围 | 证明 |
| --- | --- | --- |
| 两个实际余数排除一族有理分母 | 两行的归一化余数是 12 和 35，假设分母整除指定公倍数会迫使两者相等 | [原积分与早期取整](reports/integral-inputs.md) |
| 只针对和的有限区段定理 | 对每个整数 $312500\le n\le10^{10}$，在 $[n,3n]$ 内至少有 $\lceil n/1000\rceil$ 个不同的实际首行，各自对任意正整数放大倍数及额外分母 $1\le v\le2^{300}$ 均失败 | [定义、证明和量词](reports/finite-blocks.md) |
| 早期信息的局限 | 保持真实圆周率与早期取整时，存在其他实数能代替 $e$，使第 312500 至 343750 行全部通过 | [替代输入的构造](reports/finite-blocks.md) |
| 四节点埃尔米特矩阵的整除引理 | 对每个 $n\ge1$，矩阵全部 16 个元素都被 $2^{n-1}$ 整除 | [整数证明](reports/hermite.md) |

“行”是圆周率积分序列中的一个下标。“实际首行”由逼近 $e$ 的固定分数序列选出。“失败”表示该行逼近 $\pi+e$ 的特定有理数无法满足假设有理和最终必满足的整除关系。区段定理利用早期有理端点和整除证明覆盖到一百亿，无需逐行求值。要解决原题，还需证明在任意给定上限之后仍然有真实违例。

若假设和无理，还可证明有任意晚的整数 $n$，使从 $n+1$ 到 $\lfloor n^2/2\rfloor$ 的每个起点都产生很多失败首行。证明给出了相邻两段无法换成不同候选分数的条件。这个条件结论尚不能判定和是否无理。[跨区段推导](reports/finite-blocks.md#两个很远的区段能否偷偷换成不同分数)

## 复算

在仓库根目录使用 Python 3 和任意支持所列依赖的环境，按以下命令复算。程序使用精确整数和有理数，恢复早期积分分子时使用向外舍入的圆周率端点。请保留 Python 的断言检查。

```sh
python -m pip install -r verification/requirements.txt
python verification/check.py
```

[预期输出](verification/expected.txt) 列出了行号、两个早期余数、各公倍数的二进制位数和分母排除的不等式余量。主报告中未被程序枚举的区段由数论推导覆盖。

## 形式化范围

Lean 是可逐步核查数学推导的证明助手。仓库固定 Lean 4.16.0，使用其自带库（零第三方数学库依赖）。已形式化的结论列在 [核验说明](formal/README.md) 以及扩展核心定理库 [`PiPlusE`](PiPlusE/README.md)。积分估计、有限区段定理和原问题的状态以各自的数学说明为准。

### `PiPlusE` 核心定理库（8 模块 / 82 定理，纯 Lean 4.16.0 零 Mathlib）

在仓库根目录运行以下命令，即可从零构建并完成全部 82 条定理的公理审计（所有定理均为纯构造性证明，仅依赖 `[propext, Quot.sound]`，零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、零 `Classical.choice`）：

```sh
lake build
lake env lean PiPlusE/VerifyAxioms.lean
```

- [`PiPlusE/BesselMonodromy.lean`](PiPlusE/BesselMonodromy.lean)：Bessel 渐近分数行列式恒等式、奇偶性与互素性（定理 A、定理 16）、闭式二项式求和，以及对所有合数与素数模 $M \ge 1$ 成立的通用单值周期与回文定理（定理 7）。
- [`PiPlusE/FrobeniusSemigroup.lean`](PiPlusE/FrobeniusSemigroup.lean)：整数 Cramer 唯一解、奇偶抵消、嵌套 Frobenius 硬币半群刻画（定理 4 核心），以及统一覆盖 $q_k = 1$ 与 $q_k \ge 2$ 的修正版 Record 154 定理 1。
- [`PiPlusE/HermiteDivisibility.lean`](PiPlusE/HermiteDivisibility.lean)：奇双阶乘与二项式-阶乘恒等式、形式 Hermite 积分算子整除性，以及四节点 Hermite 矩阵全部 16 个元素对所有 $n \ge 1$ 均被 $2^{n-1}$ 整除的完整机器证明（定理 3A.1 第二部分），附 $n = 1, 2, 3$ 行列式 $\det M_n = 144^n$ 核验。
- [`PiPlusE/ZZDesingularization.lean`](PiPlusE/ZZDesingularization.lean)：Zeilberger–Zudilin 三阶递推表观奇点 $F(n+1)$ 的内核级（`rfl`）多项式消奇证明（定理 1），包括三项交叉相容整除以及 Pair 0（5 次首项显式因式分解）与 Pair 3（5 次尾项显式因式分解）四阶递推。
- [`PiPlusE/ConfluentMatrixInverse.lean`](PiPlusE/ConfluentMatrixInverse.lean)：交错二项反演与交错 Chu–Vandermonde 恒等式、对所有 $K, d \ge 0$（含 $K = 0$ 与 $K < d$）成立的合流阶乘矩阵精确整数与有理逆 $W(K, d) W(K, d)^{-1} = I$（定理 2.2），以及多项式不变量消元误差恒等式与精确次数非零定理（定理 3B.1）。
- [`PiPlusE/UniversalHermiteDivisibility.lean`](PiPlusE/UniversalHermiteDivisibility.lean)：通用 $(d+1)\times(d+1)$ Hermite 矩阵 $p$-进整除定理（定理 6.5 多项解耦）：精确构造素数 $p$-进赋值 `vp`、Legendre 递推与上界 $(p-1) v_p(q!) \le q$，对所有素数 $p \ge 2$、所有 $d \ge 1, n \ge 1$ 与所有 $(i, j)$ 证明 $p^{((d+1)/p - 1) v_p((n-1)!)} \mid P_{i,j}^{(d)}(n)$，并核验 $5\times 5$ 行列式 $\det_5 M_1 = 82944$、$\det_5 M_2 = 82944^2$。
- [`PiPlusE/BesselPalindromicFormula.lean`](PiPlusE/BesselPalindromicFormula.lean)：Bessel 序列一行回文乘积公式 $\frac{(j+k)!}{(j-k)!} = \prod_{m<k}(j(j+1)-m(m+1))$；修正版定理 16（解决 $j \equiv 2 \pmod 5$ 障碍，对所有 $j \ge 3$ 证明 $\operatorname{lcm}(j-2, j+3) \mid Q_j - (-1)^j \cdot 7$）；以及定理 15 双变量网格精确恒等式 $(-1)^j R_{j+1} Q_j + (-1)^{j+1} R_j Q_{j+1} = 2 b B$。
- [`PiPlusE/AperyCasoratian.lean`](PiPlusE/AperyCasoratian.lean)：Apéry $\zeta(2)$ 二阶递推 Casoratian 精确恒等式（定理 18B）：整数与精确有理版本 $(k+1)^2(u_k v_{k+1} - u_{k+1} v_k) = (-1)^k(u_0 v_1 - u_1 v_0)$、具体 Apéry 有理序列对 $(b_k, a_k)$ 的全 $k$ 非奇异性与常数值 $(-1)^k \cdot 5$，以及去分母后的精确 $p^2$ 抵消引理。

详细定理清单见 [`PiPlusE/README.md`](PiPlusE/README.md)。
