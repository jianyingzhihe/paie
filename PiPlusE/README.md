# `PiPlusE` — Machine-Verified Core Theorems in Pure Lean 4

A self-contained, zero-dependency Lean 4.16.0 formalization (`Init` / `Std` only — **no Mathlib dependency**) of eight modules (82 exported theorems) proved during our research program on Diophantine approximation of $\pi$, $e$, $\pi + e$, $\pi e$, and $\zeta(2)$.

> **Scope & Honesty Note:** The irrationality of $\pi + e$ itself ($\pi + e \notin \mathbb{Q}$) remains an **open problem**. This library formalizes exact, self-contained algebraic, modular, $p$-adic, and combinatorial theorems established within the research program.

## Verified Modules & Main Theorems (8 Modules / 82 Constructive Theorems)

| Module | File | Theorems Formalized |
| :--- | :--- | :--- |
| **1. Bessel Monodromy & Coprimality** | [`BesselMonodromy.lean`](BesselMonodromy.lean) | **Determinant identity** $P_{n+1} Q_n - P_n Q_{n+1} = 2(-1)^n$; **Theorem A Parity** ($P_n, Q_n$ odd for all $n$, $\gcd(Q_n, Q_{n+1}) = 1$); exact **closed-form binomial/falling-factorial sums**; exact congruences mod $n(n+1)$, $n-1$, $n+2$; **Theorem 16 Coprimality** $\gcd(Q_n, (n-1)n(n+1)(n+2)) = 1$ ($n \ge 2$); **Theorem 7 Universal Composite Monodromy & Palindrome** for all composite/prime $M \ge 1$ and all $n \ge 0$, $j < M$. |
| **2. Frobenius Coin Semigroup & Record 154 Recovery** | [`FrobeniusSemigroup.lean`](FrobeniusSemigroup.lean) | **Theorem 4 Core**: unique integer Cramer solution, parity cancellation, nested semigroup inclusion $\mathcal{S}_{j+1} \subseteq \mathcal{S}_j$, exact Frobenius membership equivalence ($M \in \mathcal{S}_j \iff y_0 \ge 0$ for $0 \le x_0 < Q_{j+1}$), and single-bit non-membership criterion. **Fixed Record 154 Theorem 1**: pure integer modular recovery $A \equiv \pm N \pmod L$ proved uniformly for both $q_k = 1$ and $q_k \ge 2$. |
| **3. Hermite $2^{n-1}$ Divisibility** | [`HermiteDivisibility.lean`](HermiteDivisibility.lean) | **Theorem 3A.1 Part 2**: odd double-factorial identity $(2r)! = 2^r r! (2r-1)!!$, exact binomial-factorial identity, formal Hermite operator divisibility $2^m \mid \operatorname{hermiteEval}_m((u \pm 2)^m Q(u))$, universal **$2^{n-1} \mid P_{i,j}^{(n)}$** for all $n \ge 1$ and $(i,j) \in \{0,1,2,3\}^2$, plus exact determinant checks $\det M_n = 144^n$ ($n = 1, 2, 3$). |
| **4. ZZ Apparent Singularity Desingularization** | [`ZZDesingularization.lean`](ZZDesingularization.lean) | **Theorem 1**: exact $\mathbb{Z}[n]$ list polynomial ring with evaluation homomorphism; positivity $F(n+1) > 0$; kernel-verified (`rfl`) cross-compatibility divisibility by $F(n+1)$; exact primitive Pair 0 (degree-5 factored leading coeff) and Pair 3 (degree-5 factored trailing coeff) 4th-order desingularized recurrences. |
| **5. Confluent Matrix Inverse & Elimination** | [`ConfluentMatrixInverse.lean`](ConfluentMatrixInverse.lean) | **Theorem 2.2**: alternating binomial inversion and alternating Chu–Vandermonde via Cauchy convolution for all $K, d \in \mathbb{N}$ (including $K = 0$ and $K < d$), exact integer inverse $M M^{-1} = I$, cleared-denominator inverse, and exact rational matrix inverse $W(K,d) W(K,d)^{-1} = I$. **Theorem 3B.1**: exact algebraic error identity and exact degree $\deg R_1 + \deg R_2$ non-vanishing theorem. |
| **6. Universal $(d+1)\times(d+1)$ Hermite $p$-adic Divisibility** | [`UniversalHermiteDivisibility.lean`](UniversalHermiteDivisibility.lean) | **Theorem 6.5 (Multinomial Decoupling)**: exact $p$-adic valuation `vp` (multiplicativity, Legendre recursion, $(p-1) v_p(q!) \le q$, $v_p(m!) \le v_p(p^q \cdot e!/q!)$); universal **$p^{((d+1)/p - 1) v_p((n-1)!)} \mid P_{i,j}^{(d)}(n)$** for EVERY prime $p \ge 2$, EVERY $d \ge 1$, EVERY $n \ge 1$, and EVERY $i, j \in \{0, \dots, d\}$; plus exact $5\times 5$ determinant verifications $\det_5(M_1) = 82944$ and $\det_5(M_2) = 82944^2$. |
| **7. Bessel Palindromic Formula & Bivariate Grid** | [`BesselPalindromicFormula.lean`](BesselPalindromicFormula.lean) | **Palindromic falling-product formula** $\frac{(j+k)!}{(j-k)!} = \prod_{m=0}^{k-1}(j(j+1) - m(m+1))$ for `besselP` and `besselQ`; **Fixed Theorem 16 Part A** resolving the $j \equiv 2 \pmod 5$ obstruction: $(j-2)$, $(j+3)$, and $\operatorname{lcm}(j-2, j+3)$ all divide $Q_j - (-1)^j \cdot 7$ for every $j \ge 3$; **Theorem 15 exact bivariate grid identity** $(-1)^j R_{j+1} Q_j + (-1)^{j+1} R_j Q_{j+1} = 2 b B$. |
| **8. Apéry $\zeta(2)$ Order-2 Casoratian Core** | [`AperyCasoratian.lean`](AperyCasoratian.lean) | **Theorem 18B**: exact order-2 Casoratian identity $(k+1)^2 (u_k v_{k+1} - u_{k+1} v_k) = (-1)^k (u_0 v_1 - u_1 v_0)$ over both `Int` and exact rationals `RatPair`; concrete rational Apéry $\zeta(2)$ pair $(b_k, a_k)$ with $(k+1)^2 (b_k a_{k+1} - b_{k+1} a_k) = (-1)^k \cdot 5$ (proving non-singularity for ALL $k \in \mathbb{N}$); cleared-denominator identity and exact $p^2$-cancellation corollary for Theorem 18B's Multiple-Shift Lemma. |

## Toolchain & Verification

- **Lean toolchain:** Lean 4.16.0 (`leanprover/lean4:v4.16.0`, see [`../lean-toolchain`](../lean-toolchain))
- **Dependencies:** None (pure Lean 4 core `Init` / `Std`, builds from scratch in seconds)

Run from the repository root:

```bash
lake build
lake env lean PiPlusE/VerifyAxioms.lean
```

### Axiom Audit Summary

Running `lake env lean PiPlusE/VerifyAxioms.lean` verifies all **82 exported theorems** across all eight modules:
- **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, **0 custom axioms**, and **0 `Classical.choice`**.
- Every single theorem is **purely constructive**, depending solely on Lean's core axioms `[propext, Quot.sound]` (or `[propext]`, or no axioms at all).
