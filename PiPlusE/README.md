# `PiPlusE` — Machine-Verified Core Theorems in Pure Lean 4

A self-contained, zero-dependency Lean 4.16.0 formalization (`Init` / `Std` only — **no Mathlib dependency**) of five core algebraic, modular, and combinatorial theorems proved during our research program on Diophantine approximation of $\pi$, $e$, $\pi + e$, and $\pi e$.

> **Scope & Honesty Note:** The irrationality of $\pi + e$ itself ($\pi + e \notin \mathbb{Q}$) remains an **open problem**. This library formalizes exact, self-contained structural theorems established within the research program (Bessel convergent monodromy & coprimality, Frobenius coin semigroup & modular recovery, Hermite $2$-adic divisibility, Zeilberger–Zudilin apparent-singularity desingularization, confluent factorial matrix inversion, and polynomial-invariant elimination).

## Verified Modules & Main Theorems

| Module | File | Theorems Formalized |
| :--- | :--- | :--- |
| **1. Bessel Monodromy & Coprimality** | [`BesselMonodromy.lean`](BesselMonodromy.lean) | **Determinant identity** $P_{n+1} Q_n - P_n Q_{n+1} = 2(-1)^n$; **Theorem A Parity** ($P_n, Q_n$ odd for all $n$, $\gcd(Q_n, Q_{n+1}) = 1$); exact **closed-form binomial/falling-factorial sums**; exact congruences mod $n(n+1)$, $n-1$, $n+2$; **Theorem 16 Coprimality** $\gcd(Q_n, (n-1)n(n+1)(n+2)) = 1$ ($n \ge 2$); **Theorem 7 Universal Composite Monodromy & Palindrome** for all composite/prime $M \ge 1$ and all $n \ge 0$, $j < M$: $P_{n+M} \equiv P_n$, $Q_{n+M} \equiv (-1)^M Q_n$, $P_{M-1-j} \equiv P_j$, $Q_{M-1-j} \equiv (-1)^{M-1} Q_j \pmod M$. |
| **2. Frobenius Coin Semigroup & Record 154 Recovery** | [`FrobeniusSemigroup.lean`](FrobeniusSemigroup.lean) | **Theorem 4 Core**: unique integer Cramer solution of $x Q_j + y Q_{j+1} = 2B$, $x P_j + y P_{j+1} = 2z$; parity cancellation ($2 \mid x'+y'$ and $2 \mid x'P_j + y'P_{j+1}$); nested semigroup inclusion $\mathcal{S}_{j+1} \subseteq \mathcal{S}_j$; exact Frobenius membership equivalence ($M \in \mathcal{S}_j \iff y_0 \ge 0$ for $0 \le x_0 < Q_{j+1}$) and single-bit non-membership criterion. **Fixed Record 154 Theorem 1**: pure integer modular recovery $A \equiv \pm N \pmod L$ from consecutive convergent distances $\operatorname{dist}_L(q_k A) = |r_k|$, $\operatorname{dist}_L(q_{k+1} A) = |r_{k+1}|$, proved uniformly for both $q_k = 1$ (resolving the $q_k=1, q_{k+1}=2$ gap) and $q_k \ge 2$. |
| **3. Hermite $2^{n-1}$ Divisibility** | [`HermiteDivisibility.lean`](HermiteDivisibility.lean) | **Theorem 3A.1 Part 2**: odd double-factorial identity $(2r)! = 2^r r! (2r-1)!!$; exact binomial-factorial identity $\binom{m}{r} 2^{m-r} \frac{(m+r+s)!}{m!} = 2^m \binom{m+r}{2r} (2r-1)!! \frac{(m+r+s)!}{(m+r)!}$; formal Hermite operator divisibility $2^m \mid \operatorname{hermiteEval}_m((u \pm 2)^m Q(u))$ for all $Q \in \mathbb{Z}[u]$; universal **$2^{n-1} \mid P_{i,j}^{(n)}$** for every entry $(i,j) \in \{0,1,2,3\}^2$ and every $n \ge 1$ of the $4\times 4$ Hermite cubic matrix for $(1, e, e^2, e^3)$, plus exact determinant checks $\det M_n = 144^n$ for $n = 1, 2, 3$. |
| **4. ZZ Apparent Singularity Desingularization** | [`ZZDesingularization.lean`](ZZDesingularization.lean) | **Theorem 1**: exact $\mathbb{Z}[n]$ list polynomial ring with proved evaluation homomorphism; positivity $F(n+1) > 0$ for all $n \in \mathbb{N}$; pure kernel-verified (`rfl`) cross-compatibility divisibility of $P_2(n+1)P_2(n) - P_3(n)P_1(n+1)$, $P_1(n+1)P_1(n) - P_2(n)P_0(n+1)$, $P_2(n+1)P_1(n) - P_3(n)P_0(n+1)$ by $F(n+1)$; exact primitive Pair 0 (degree-5 leading factor $C_4 (n+4)(3n+10)(3n+11)(4n+13)(4n+15)$) and Pair 3 (degree-5 trailing factor $C_0 (n+1)(n+2)(2n+1)(2n+3)(2n+5)$) desingularized 4th-order recurrences satisfied by every solution $u : \mathbb{N} \to \mathbb{Z}$ of the Zeilberger–Zudilin 3rd-order recurrence. |
| **5. Confluent Matrix Inverse & Elimination** | [`ConfluentMatrixInverse.lean`](ConfluentMatrixInverse.lean) | **Theorem 2.2**: alternating binomial inversion and alternating Chu–Vandermonde (shifted binomial inverse) proved via Cauchy convolution for all $K, d \in \mathbb{N}$ (including $K = 0$ and $K < d$); exact integer inverse $M M^{-1} = I$, cleared-denominator inverse $\sum_{r=0}^d W_{\text{num}}(K,i,r) W^{-1}_{\text{num}}(K,d,r,j) = \delta_{i,j} (K+i)! d!$, and exact rational matrix inverse $W(K,d) W(K,d)^{-1} = I$. **Theorem 3B.1**: exact algebraic error identity for $P(x) = q_1 q_2 R_1(x) R_2(x) - p_1 q_2 R_2(x) + q_1 p_2$ and proof that $P \not\equiv 0$ of exact degree $\deg R_1 + \deg R_2$ whenever $q_1, q_2 \ne 0$, $R_1, R_2 \ne 0$, and $\deg R_1 \ge 1$. |

## Toolchain & Verification

- **Lean toolchain:** Lean 4.16.0 (`leanprover/lean4:v4.16.0`, see [`../lean-toolchain`](../lean-toolchain))
- **Dependencies:** None (pure Lean 4 core `Init` / `Std`, builds from scratch in seconds)

Run from the repository root:

```bash
lake build
lake env lean PiPlusE/VerifyAxioms.lean
```

### Axiom Audit Summary

Running `lake env lean PiPlusE/VerifyAxioms.lean` verifies all **51 exported theorems** across all five modules:
- **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, **0 custom axioms**, and **0 `Classical.choice`**.
- Every single theorem is **purely constructive**, depending solely on Lean's core axioms `[propext, Quot.sound]` (or `[propext]`, or no axioms at all for definitional degree/equality theorems).
