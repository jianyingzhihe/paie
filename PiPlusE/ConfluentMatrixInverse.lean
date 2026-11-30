/-
Copyright (c) 2026. All rights reserved.
Module 5: `PiPlusE.ConfluentMatrixInverse`

Formalizes:
1. **Theorem 2.2 — Exact Inverse of the Confluent Factorial Matrix `W(K, d)`** for ALL `K, d : Nat`
   (including `K = 0` and all `K < d`):
   - Combinatorial Core Identity 1: Alternating binomial inversion
     `∑_{m=j}^i (-1)^(m-j) * choose i m * choose m j = δ_{i, j}`
   - Combinatorial Core Identity 2: Alternating Chu–Vandermonde (shifted binomial inverse)
     `∑_{s=0}^n (-1)^s * choose K (n - s) * genChoose K s = δ_{n, 0}`
   - Exact integer binomial matrix inverse: `∑_{r=0}^d M_{i,r} * M^{-1}_{r,j} = δ_{i, j}`
   - Exact cleared-denominator factorial matrix inverse:
     `∑_{r=0}^d W_num K i r * Winv_num K d r j = if i = j then (K + i)! * d! else 0`
   - Exact rational matrix inverse `W(K, d) * W(K, d)^{-1} = I` over `RatPair`.
2. **Theorem 3B.1 — Master Polynomial-Invariant Elimination Identity**:
   - For any integer polynomials `R1, R2` and integers `p1, q1, p2, q2`, defines
     `P(x) = q1*q2*R1(x)*R2(x) - p1*q2*R2(x) + q1*p2`
   - Proves the exact error identity for all `x, y : Int`:
     `P(x) = q2 * (q1 * (y + R1(x)) - p1) * R2(x) - q1 * (q2 * (y * R2(x)) - p2)`
   - Proves `P` is nonzero of exact degree `deg R1 + deg R2` whenever `q1 ≠ 0`, `q2 ≠ 0`,
     `R1 ≠ 0`, `R2 ≠ 0`, and `1 ≤ deg R1`.
-/

import PiPlusE.BesselMonodromy
import PiPlusE.HermiteDivisibility
import PiPlusE.ZZDesingularization

namespace PiPlusE.ConfluentMatrixInverse

open PiPlusE.BesselMonodromy
open PiPlusE.HermiteDivisibility (fact_dvd_fact)
open PiPlusE.ZZDesingularization (polyAdd polyNeg polySub polyScale polyMul polyTrim polyEval
  polyEval_add polyEval_sub polyEval_scale polyEval_mul polyEval_trim)

/-! ### 1. Finite Integer Sum Utilities -/

theorem sumUpTo_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k ≤ n → f k = g k) : sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]

theorem sumUpTo_eq_zero {n : Nat} {f : Nat → Int}
    (h : ∀ k, k ≤ n → f k = 0) : sumUpTo n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _), Int.add_zero]

theorem sumUpTo_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumUpTo n (fun k => f k * c) = sumUpTo n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih, Int.add_mul]

theorem sumUpTo_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumUpTo m (fun i => sumUpTo n (fun j => f i j))
    = sumUpTo n (fun j => sumUpTo m (fun i => f i j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumUpTo]
    rw [ih, ← sumUpTo_add]

theorem sumUpTo_single (n a : Nat) (ha : a ≤ n) (v : Int) :
    sumUpTo n (fun k => if k = a then v else 0) = v := by
  induction n with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [sumUpTo]
  | succ n ih =>
    simp only [sumUpTo]
    by_cases h : n + 1 = a
    · subst h
      have hzero : sumUpTo n (fun k => if k = n + 1 then v else 0) = 0 :=
        sumUpTo_eq_zero (fun k hk => by
          have hne : k ≠ n + 1 := by omega
          simp [hne])
      rw [hzero]
      simp
    · have hle : a ≤ n := by omega
      rw [ih hle]
      simp [h]

theorem sumUpTo_reverse (n : Nat) (f : Nat → Int) :
    sumUpTo n (fun k => f (n - k)) = sumUpTo n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumUpTo_shift n (fun k => f (n + 1 - k))]
    have h0 : n + 1 - 0 = n + 1 := by omega
    rw [h0]
    have hsub : sumUpTo n (fun k => f (n + 1 - (k + 1))) = sumUpTo n (fun k => f (n - k)) :=
      sumUpTo_congr (fun k _ => by congr 1; omega)
    rw [hsub, ih]
    simp only [sumUpTo]
    omega

/-! ### 2. Combinatorial Core Identity 1: Alternating Binomial Inversion -/

theorem choose_mul_choose (i m j : Nat) (hjm : j ≤ m) (hmi : m ≤ i) :
    choose i m * choose m j = choose i j * choose (i - j) (m - j) := by
  have hd_pos : 0 < fact j * fact (m - j) * fact (i - m) * fact m * fact (i - j) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  have h1 := choose_mul_fact i m hmi
  have h2 := choose_mul_fact m j hjm
  have h3 := choose_mul_fact i j (by omega)
  have h4 : choose (i - j) (m - j) * (fact (m - j) * fact (i - m)) = fact (i - j) := by
    have := choose_mul_fact (i - j) (m - j) (by omega)
    have hsub : (i - j) - (m - j) = i - m := by omega
    rw [hsub] at this
    exact this
  calc choose i m * choose m j * (fact j * fact (m - j) * fact (i - m) * fact m * fact (i - j))
      = (choose i m * (fact m * fact (i - m))) * (choose m j * (fact j * fact (m - j))) * fact (i - j) := by
          ac_rfl
    _ = fact i * fact m * fact (i - j) := by rw [h1, h2]
    _ = (choose i j * (fact j * fact (i - j))) * (choose (i - j) (m - j) * (fact (m - j) * fact (i - m))) * fact m := by
          rw [h3, h4]; ac_rfl
    _ = choose i j * choose (i - j) (m - j) * (fact j * fact (m - j) * fact (i - m) * fact m * fact (i - j)) := by
          ac_rfl

/-- Alternating row sum of Pascal's triangle: `∑_{t=0}^N (-1)^t * choose N t = δ_{N, 0}`. -/
theorem alt_choose_sum (N : Nat) :
    sumUpTo N (fun t => (-1 : Int) ^ t * (choose N t : Int)) = if N = 0 then 1 else 0 := by
  cases N with
  | zero => decide
  | succ n =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [sumUpTo_shift n]
    have h0 : (-1 : Int) ^ 0 * (choose (n + 1) 0 : Int) = 1 := by simp [choose_zero_right]
    rw [h0]
    have hsplit :
        sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose (n + 1) (t + 1) : Int))
        = sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose n t : Int))
          + sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose n (t + 1) : Int)) := by
      rw [← sumUpTo_add]
      apply sumUpTo_congr
      intro t _
      simp only [choose, Int.ofNat_add, Int.mul_add]
    rw [hsplit]
    have h1 : sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose n t : Int))
        = -sumUpTo n (fun t => (-1 : Int) ^ t * (choose n t : Int)) := by
      have hmul : sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose n t : Int))
          = sumUpTo n (fun t => (-1 : Int) * ((-1 : Int) ^ t * (choose n t : Int))) := by
        apply sumUpTo_congr
        intro t _
        rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ t) (-1), Int.mul_assoc]
      rw [hmul, sumUpTo_mul_left]
      omega
    have h2 : 1 + sumUpTo n (fun t => (-1 : Int) ^ (t + 1) * (choose n (t + 1) : Int))
        = sumUpTo n (fun t => (-1 : Int) ^ t * (choose n t : Int)) := by
      have hsh := sumUpTo_shift n (fun t => (-1 : Int) ^ t * (choose n t : Int))
      have hz0 : (-1 : Int) ^ 0 * (choose n 0 : Int) = 1 := by simp [choose_zero_right]
      rw [hz0] at hsh
      have hlast : sumUpTo (n + 1) (fun t => (-1 : Int) ^ t * (choose n t : Int))
          = sumUpTo n (fun t => (-1 : Int) ^ t * (choose n t : Int)) := by
        simp only [sumUpTo, choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega),
                   Int.ofNat_zero, Int.mul_zero, Int.add_zero]
      omega
    omega

/-- **Combinatorial Core Identity 1 (Alternating Binomial Inversion)**:
    For all `j ≤ i`, `∑_{t=0}^{i-j} (-1)^t * choose i (j + t) * choose (j + t) j = δ_{i, j}`. -/
theorem binomial_inversion (i j : Nat) (hji : j ≤ i) :
    sumUpTo (i - j) (fun t => (-1 : Int) ^ t * (choose i (j + t) : Int) * (choose (j + t) j : Int))
    = if i = j then 1 else 0 := by
  have hrew :
      sumUpTo (i - j) (fun t => (-1 : Int) ^ t * (choose i (j + t) : Int) * (choose (j + t) j : Int))
      = (choose i j : Int) * sumUpTo (i - j) (fun t => (-1 : Int) ^ t * (choose (i - j) t : Int)) := by
    rw [← sumUpTo_mul_left]
    apply sumUpTo_congr
    intro t ht
    have hcc := choose_mul_choose i (j + t) j (by omega) (by omega)
    have hsub : j + t - j = t := by omega
    rw [hsub] at hcc
    have hcast : (choose i (j + t) : Int) * (choose (j + t) j : Int)
        = (choose i j : Int) * (choose (i - j) t : Int) := by
      rw [← Int.ofNat_mul, ← Int.ofNat_mul, hcc]
    rw [Int.mul_assoc, hcast, ← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ t) (choose i j : Int),
        Int.mul_assoc]
  rw [hrew, alt_choose_sum (i - j)]
  by_cases hij : i = j
  · subst hij
    simp [choose_self]
  · have hne : i - j ≠ 0 := by omega
    simp [hij, hne]

/-- Matrix form of alternating binomial inversion on `0 .. d`. -/
theorem binomial_inversion_matrix (d i j : Nat) (hi : i ≤ d) (hj : j ≤ d) :
    sumUpTo d (fun m => if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0)
    = if i = j then 1 else 0 := by
  by_cases hji : j ≤ i
  · -- First trim the upper limit from d down to i (since choose i m = 0 for m > i)
    have htrim : ∀ (N : Nat), i ≤ N →
        sumUpTo N (fun m => if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0)
        = sumUpTo i (fun m => if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0) := by
      intro N hN
      induction N with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; rfl
      | succ N ih =>
        by_cases hiN : i ≤ N
        · simp only [sumUpTo]
          rw [ih hiN]
          have hch0 : choose i (N + 1) = 0 := choose_eq_zero_of_lt (by omega)
          split <;> simp [hch0]
        · have heq : i = N + 1 := by omega
          subst heq; rfl
    rw [htrim d hi]
    -- Next shift lower index from 0 to j
    have hshift : ∀ (a : Nat) (f : Nat → Int),
        sumUpTo (j + a) (fun m => if j ≤ m then f (m - j) else 0)
        = sumUpTo a f := by
      intro a f
      induction a with
      | zero =>
        simp only [Nat.add_zero]
        have hsing : sumUpTo j (fun m => if j ≤ m then f (m - j) else 0)
            = sumUpTo j (fun m => if m = j then f 0 else 0) := by
          apply sumUpTo_congr
          intro m hm
          by_cases hmj : m = j
          · subst hmj; simp
          · have hlt : ¬(j ≤ m) := by omega
            simp [hmj, hlt]
        rw [hsing, sumUpTo_single j j (Nat.le_refl j) (f 0)]
        rfl
      | succ a ih =>
        have h1 : j + (a + 1) = (j + a) + 1 := by omega
        rw [h1]
        simp only [sumUpTo]
        rw [ih]
        have hle : j ≤ j + a + 1 := by omega
        have hsub : j + a + 1 - j = a + 1 := by omega
        simp [hle, hsub]
    have hi_eq : i = j + (i - j) := by omega
    conv => lhs; rw [hi_eq]
    have hcongr :
        sumUpTo (j + (i - j)) (fun m => if j ≤ m then (-1 : Int) ^ (m - j) * (choose (j + (i - j)) m : Int) * (choose m j : Int) else 0)
        = sumUpTo (j + (i - j)) (fun m => if j ≤ m then
            (fun t => (-1 : Int) ^ t * (choose (j + (i - j)) (j + t) : Int) * (choose (j + t) j : Int)) (m - j) else 0) := by
      apply sumUpTo_congr
      intro m _
      by_cases hjm : j ≤ m
      · have hm : j + (m - j) = m := by omega
        simp [hjm, hm]
      · simp [hjm]
    rw [hcongr]
    rw [hshift (i - j) (fun t => (-1 : Int) ^ t * (choose (j + (i - j)) (j + t) : Int) * (choose (j + t) j : Int))]
    have hbi := binomial_inversion i j hji
    have heq2 : j + (i - j) = i := by omega
    rw [heq2]
    exact hbi
  · have hne : i ≠ j := by omega
    simp only [hne, ↓reduceIte]
    apply sumUpTo_eq_zero
    intro m _
    by_cases hjm : j ≤ m
    · have hlt : i < m := by omega
      simp [hjm, choose_eq_zero_of_lt hlt]
    · simp [hjm]

/-! ### 3. Combinatorial Core Identity 2: Alternating Chu–Vandermonde -/

/-- Shifted binomial coefficient `genChoose K s = choose (K + s - 1) s` for `s ≥ 1`, and `1` for `s = 0`.
    Handles `K = 0` cleanly (`genChoose 0 0 = 1`, `genChoose 0 (s + 1) = 0`). -/
def genChoose (K s : Nat) : Nat :=
  if s = 0 then 1 else choose (K + s - 1) s

theorem genChoose_zero_right (K : Nat) : genChoose K 0 = 1 := rfl

theorem genChoose_zero_left_succ (s : Nat) : genChoose 0 (s + 1) = 0 := by
  unfold genChoose
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  have hsub : 0 + (s + 1) - 1 = s := by omega
  rw [hsub]
  exact choose_eq_zero_of_lt (by omega)

theorem genChoose_pascal (K s : Nat) :
    genChoose (K + 1) (s + 1) = genChoose K (s + 1) + genChoose (K + 1) s := by
  unfold genChoose
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  cases s with
  | zero =>
    simp only [↓reduceIte]
    have h1 : K + 1 + 1 - 1 = K + 1 := by omega
    have h2 : K + 1 - 1 = K := by omega
    rw [h1, h2]
    cases K with
    | zero => decide
    | succ k =>
      show choose (k + 2) 1 = choose (k + 1) 1 + 1
      have hc : ∀ m : Nat, choose m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          show choose m 0 + choose m 1 = m + 1
          rw [choose_zero_right, ihm]; omega
      rw [hc (k + 2), hc (k + 1)]
  | succ s' =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have h1 : K + 1 + (s' + 2) - 1 = (K + (s' + 2) - 1) + 1 := by omega
    have h2 : K + 1 + (s' + 1) - 1 = K + (s' + 2) - 1 := by omega
    rw [h1, h2]
    show choose (K + (s' + 2) - 1) (s' + 1) + choose (K + (s' + 2) - 1) (s' + 2)
      = choose (K + (s' + 2) - 1) (s' + 2) + choose (K + (s' + 2) - 1) (s' + 1)
    omega

/-- Discrete Cauchy convolution `(f * g)(n) = ∑_{s=0}^n f(n - s) * g(s)`. -/
def conv (f g : Nat → Int) (n : Nat) : Int :=
  sumUpTo n (fun s => f (n - s) * g s)

/-- The binomial shift operator `f ↦ (1 + x) * f`: `e1Shift f 0 = f 0`, `e1Shift f (k+1) = f (k+1) + f k`. -/
def e1Shift (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k + 1 => f (k + 1) + f k

/-- Associativity of the `(1 + x)` shift operator inside Cauchy convolution:
    `conv (e1Shift f) g n = conv f (e1Shift g) n` for ALL `f, g, n`. -/
theorem conv_e1Shift (f g : Nat → Int) (n : Nat) :
    conv (e1Shift f) g n = conv f (e1Shift g) n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold conv
    -- LHS: split off s = n + 1
    have hL : sumUpTo (n + 1) (fun s => e1Shift f (n + 1 - s) * g s)
        = sumUpTo (n + 1) (fun s => f (n + 1 - s) * g s)
          + sumUpTo n (fun s => f (n - s) * g s) := by
      have h1 : sumUpTo (n + 1) (fun s => e1Shift f (n + 1 - s) * g s)
          = sumUpTo n (fun s => e1Shift f (n + 1 - s) * g s) + e1Shift f 0 * g (n + 1) := by
        simp only [sumUpTo, Nat.sub_self]
      rw [h1]
      have h2 : sumUpTo n (fun s => e1Shift f (n + 1 - s) * g s)
          = sumUpTo n (fun s => f (n + 1 - s) * g s) + sumUpTo n (fun s => f (n - s) * g s) := by
        rw [← sumUpTo_add]
        apply sumUpTo_congr
        intro s hs
        have hsub : n + 1 - s = (n - s) + 1 := by omega
        rw [hsub]
        simp only [e1Shift, Int.add_mul]
      rw [h2]
      have h3 : sumUpTo (n + 1) (fun s => f (n + 1 - s) * g s)
          = sumUpTo n (fun s => f (n + 1 - s) * g s) + f 0 * g (n + 1) := by
        simp only [sumUpTo, Nat.sub_self]
      rw [h3]
      simp only [e1Shift]
      omega
    -- RHS: split off s = 0
    have hR : sumUpTo (n + 1) (fun s => f (n + 1 - s) * e1Shift g s)
        = sumUpTo (n + 1) (fun s => f (n + 1 - s) * g s)
          + sumUpTo n (fun s => f (n - s) * g s) := by
      rw [sumUpTo_shift n (fun s => f (n + 1 - s) * e1Shift g s)]
      have h2 : sumUpTo n (fun s => f (n + 1 - (s + 1)) * e1Shift g (s + 1))
          = sumUpTo n (fun s => f (n + 1 - (s + 1)) * g (s + 1))
            + sumUpTo n (fun s => f (n - s) * g s) := by
        rw [← sumUpTo_add]
        apply sumUpTo_congr
        intro s _
        have hsub : n + 1 - (s + 1) = n - s := by omega
        simp only [e1Shift, Int.mul_add, hsub]
      rw [h2]
      rw [sumUpTo_shift n (fun s => f (n + 1 - s) * g s)]
      simp only [e1Shift]
      omega
    rw [hL, hR]

/-- Standard Chu–Vandermonde identity: `choose (K + i) r = ∑_{m=0}^r choose i m * choose K (r - m)`. -/
theorem chu_vandermonde (K i r : Nat) :
    (choose (K + i) r : Int) = sumUpTo r (fun m => (choose i m : Int) * (choose K (r - m) : Int)) := by
  induction i generalizing r with
  | zero =>
    simp only [Nat.add_zero]
    have hsing : sumUpTo r (fun m => (choose 0 m : Int) * (choose K (r - m) : Int))
        = sumUpTo r (fun m => if m = 0 then (choose K r : Int) else 0) := by
      apply sumUpTo_congr
      intro m _
      cases m with
      | zero => simp [choose]
      | succ m' => simp [choose]
    rw [hsing, sumUpTo_single r 0 (Nat.zero_le r) (choose K r : Int)]
  | succ i ih =>
    have hK : K + (i + 1) = (K + i) + 1 := by omega
    rw [hK]
    -- choose (K + i + 1) r = e1Shift (choose (K + i)) r
    have hstep1 : (choose (K + i + 1) r : Int) = e1Shift (fun t => (choose (K + i) t : Int)) r := by
      cases r with
      | zero => simp [choose_zero_right, e1Shift]
      | succ r' =>
        simp only [choose, e1Shift, Int.ofNat_add]
        omega
    rw [hstep1]
    -- Express RHS as conv (fun t => choose K t) (fun m => choose (i + 1) m) r
    have hstep2 : e1Shift (fun t => (choose (K + i) t : Int)) r
        = conv (fun t => (choose K t : Int)) (e1Shift (fun m => (choose i m : Int))) r := by
      have hconv_eq : ∀ t, (choose (K + i) t : Int) = conv (fun s => (choose K s : Int)) (fun m => (choose i m : Int)) t := by
        intro t
        rw [ih t]
        unfold conv
        apply sumUpTo_congr
        intro m _
        exact Int.mul_comm _ _
      -- Wait: e1Shift (conv f g) r = conv (e1Shift f) g r! Let's check directly:
      cases r with
      | zero =>
        simp only [e1Shift, hconv_eq 0, conv, sumUpTo, Nat.sub_self]
      | succ r' =>
        simp only [e1Shift, hconv_eq (r' + 1), hconv_eq r']
        -- conv f g (r' + 1) + conv f g r' = conv f (e1Shift g) (r' + 1)!
        unfold conv
        rw [sumUpTo_shift r' (fun s => (choose K (r' + 1 - s) : Int) * e1Shift (fun m => (choose i m : Int)) s)]
        rw [sumUpTo_shift r' (fun s => (choose K (r' + 1 - s) : Int) * (choose i s : Int))]
        have hmid :
            sumUpTo r' (fun s => (choose K (r' + 1 - (s + 1)) : Int) * e1Shift (fun m => (choose i m : Int)) (s + 1))
            = sumUpTo r' (fun s => (choose K (r' + 1 - (s + 1)) : Int) * (choose i (s + 1) : Int))
              + sumUpTo r' (fun s => (choose K (r' - s) : Int) * (choose i s : Int)) := by
          rw [← sumUpTo_add]
          apply sumUpTo_congr
          intro s _
          have hsub : r' + 1 - (s + 1) = r' - s := by omega
          simp only [e1Shift, Int.mul_add, hsub]
        rw [hmid]
        simp only [e1Shift]
        omega
    rw [hstep2]
    unfold conv
    apply sumUpTo_congr
    intro m _
    have hcm : e1Shift (fun t => (choose i t : Int)) m = (choose (i + 1) m : Int) := by
      cases m with
      | zero => simp [choose_zero_right, e1Shift]
      | succ m' => simp only [choose, e1Shift, Int.ofNat_add]; omega
    rw [hcm, Int.mul_comm]

/-- **Combinatorial Core Identity 2 (Alternating Chu–Vandermonde / Shifted Binomial Inverse)**:
    For ALL `K, n : Nat` (including `K = 0`):
    `∑_{s=0}^n (-1)^s * choose K (n - s) * genChoose K s = δ_{n, 0}`. -/
theorem alt_chu_vandermonde (K n : Nat) :
    sumUpTo n (fun s => (-1 : Int) ^ s * (choose K (n - s) : Int) * (genChoose K s : Int))
    = if n = 0 then 1 else 0 := by
  -- Express as conv (a K) (b K) n
  let a : Nat → Nat → Int := fun k r => (choose k r : Int)
  let b : Nat → Nat → Int := fun k s => (-1 : Int) ^ s * (genChoose k s : Int)
  have hgoal :
      sumUpTo n (fun s => (-1 : Int) ^ s * (choose K (n - s) : Int) * (genChoose K s : Int))
      = conv (a K) (b K) n := by
    unfold conv
    apply sumUpTo_congr
    intro s _
    dsimp only [a, b]
    rw [← Int.mul_assoc, Int.mul_comm (choose K (n - s) : Int) ((-1 : Int) ^ s), Int.mul_assoc]
  rw [hgoal]
  have hstep : ∀ k m, conv (a (k + 1)) (b (k + 1)) m = conv (a k) (b k) m := by
    intro k m
    have ha : ∀ r, a (k + 1) r = e1Shift (a k) r := by
      intro r
      cases r with
      | zero => simp [a, choose_zero_right, e1Shift]
      | succ r' => simp only [a, choose, e1Shift, Int.ofNat_add]; omega
    have hb : ∀ s, b k s = e1Shift (b (k + 1)) s := by
      intro s
      cases s with
      | zero => simp [b, genChoose_zero_right, e1Shift]
      | succ s' =>
        dsimp only [b, e1Shift]
        have hp := genChoose_pascal k s'
        rw [hp, Int.ofNat_add, Int.mul_add]
        have hsign : (-1 : Int) ^ (s' + 1) = -((-1 : Int) ^ s') := by
          rw [Int.pow_succ]; omega
        rw [Int.pow_succ]
        have h1 : (-1 : Int) ^ s' * (-1) * (genChoose (k + 1) s' : Int)
            = -((-1 : Int) ^ s' * (genChoose (k + 1) s' : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (-1 : Int), ← Int.mul_assoc]; omega
        omega
    have h1 : conv (a (k + 1)) (b (k + 1)) m = conv (e1Shift (a k)) (b (k + 1)) m :=
      sumUpTo_congr (fun s _ => by rw [ha])
    have h2 : conv (a k) (e1Shift (b (k + 1))) m = conv (a k) (b k) m :=
      sumUpTo_congr (fun s _ => by rw [← hb])
    rw [h1, conv_e1Shift, h2]
  have hind : ∀ k, conv (a k) (b k) n = conv (a 0) (b 0) n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep, ih]
  rw [hind K]
  cases n with
  | zero => decide
  | succ n' =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    unfold conv
    apply sumUpTo_eq_zero
    intro s _
    dsimp only [a, b]
    cases s with
    | zero => simp [choose]
    | succ s' => simp [genChoose_zero_left_succ]

/-! ### 4. Theorem 2.2: Exact Confluent Matrix Inverse (Integer, Cleared-Denominator & Rational) -/

/-- Integer binomial matrix `M_{i, r} = choose (K + i) r`. -/
def matM (K i r : Nat) : Int :=
  (choose (K + i) r : Int)

/-- Exact integer inverse of `M`:
    `M^{-1}_{r, j} = (-1)^(r + j) * ∑_{m = max(r, j)}^d genChoose K (m - r) * choose m j`. -/
def matMinv (K d r j : Nat) : Int :=
  (-1 : Int) ^ (r + j) *
    sumUpTo d (fun m => if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0)

private theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem neg_one_pow_parity (r j m : Nat) (hrm : r ≤ m) (hjm : j ≤ m) :
    (-1 : Int) ^ (r + j) = (-1 : Int) ^ (m - r) * (-1 : Int) ^ (m - j) := by
  have heven : ∀ k : Nat, (-1 : Int) ^ (2 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h, Int.pow_succ, Int.pow_succ, ih]
      decide
  have hsum : (m - r) + (m - j) + (r + j) = 2 * m := by omega
  have hmul : ((-1 : Int) ^ (m - r) * (-1 : Int) ^ (m - j)) * (-1 : Int) ^ (r + j) = 1 := by
    rw [← int_pow_add, ← int_pow_add, hsum, heven m]
  rcases neg_one_pow_cases (r + j) with h | h <;>
    rcases neg_one_pow_cases (m - r) with h1 | h1 <;>
    rcases neg_one_pow_cases (m - j) with h2 | h2 <;>
    simp_all

private theorem int_mul6_rearrange (a1 a2 a3 a4 a5 a6 : Int) :
    (a1 * a2) * (a3 * a4 * (a5 * a6)) = (a4 * a1 * a6) * (a3 * a2 * a5) := by
  simp only [Int.mul_assoc]
  calc a1 * (a2 * (a3 * (a4 * (a5 * a6))))
      = a1 * (a2 * (a3 * (a4 * (a6 * a5)))) := by rw [Int.mul_comm a5 a6]
    _ = a1 * (a2 * (a4 * (a3 * (a6 * a5)))) := by
          congr 2; rw [← Int.mul_assoc, Int.mul_comm a3 a4, Int.mul_assoc]
    _ = a1 * (a4 * (a2 * (a3 * (a6 * a5)))) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm a2 a4, Int.mul_assoc]
    _ = a4 * (a1 * (a2 * (a3 * (a6 * a5)))) := by
          rw [← Int.mul_assoc, Int.mul_comm a1 a4, Int.mul_assoc]
    _ = a4 * (a1 * (a2 * (a6 * (a3 * a5)))) := by
          congr 3; rw [← Int.mul_assoc, Int.mul_comm a3 a6, Int.mul_assoc]
    _ = a4 * (a1 * (a6 * (a2 * (a3 * a5)))) := by
          congr 2; rw [← Int.mul_assoc, Int.mul_comm a2 a6, Int.mul_assoc]
    _ = a4 * (a1 * (a6 * (a3 * (a2 * a5)))) := by
          congr 3; rw [← Int.mul_assoc, Int.mul_comm a2 a3, Int.mul_assoc]

private theorem int_mul5_rearrange (a m u v den : Int) :
    a * m * (u * v * den) = (u * (v * a * m)) * den := by
  simp only [Int.mul_assoc]
  calc a * (m * (u * (v * den)))
      = a * (u * (m * (v * den))) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm m u, Int.mul_assoc]
    _ = u * (a * (m * (v * den))) := by
          rw [← Int.mul_assoc, Int.mul_comm a u, Int.mul_assoc]
    _ = u * (a * (v * (m * den))) := by
          congr 2; rw [← Int.mul_assoc, Int.mul_comm m v, Int.mul_assoc]
    _ = u * (v * (a * (m * den))) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm a v, Int.mul_assoc]

/-- Exact integer matrix inverse theorem: `M * M^{-1} = I` for ALL `K, d : Nat` and `i, j ≤ d`. -/
theorem matM_mul_matMinv (K d i j : Nat) (hi : i ≤ d) (hj : j ≤ d) :
    sumUpTo d (fun r => matM K i r * matMinv K d r j) = if i = j then 1 else 0 := by
  -- Step 1: Expand matM K i r = ∑_{m'=0}^d (if m' ≤ r then choose i m' * choose K (r - m') else 0)
  have hM_expand : ∀ r, r ≤ d →
      matM K i r = sumUpTo d (fun m' => if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0) := by
    intro r hrd
    unfold matM
    rw [chu_vandermonde K i r]
    have hpad : ∀ (N : Nat), r ≤ N →
        sumUpTo N (fun m' => if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
        = sumUpTo r (fun m' => (choose i m' : Int) * (choose K (r - m') : Int)) := by
      intro N hN
      induction N with
      | zero =>
        have hr0 : r = 0 := by omega
        subst hr0; simp [sumUpTo]
      | succ N ih =>
        by_cases hrN : r ≤ N
        · simp only [sumUpTo]
          rw [ih hrN]
          have hnot : ¬(N + 1 ≤ r) := by omega
          simp [hnot]
        · have heq : r = N + 1 := by omega
          subst heq
          apply sumUpTo_congr
          intro m' hm'
          simp [hm']
    exact (hpad d hrd).symm
  -- Step 2: Substitute hM_expand and matMinv, distribute sums, and swap summation order to m, m', r
  have hstep1 :
      sumUpTo d (fun r => matM K i r * matMinv K d r j)
      = sumUpTo d (fun m => sumUpTo d (fun m' =>
          sumUpTo d (fun r =>
            (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
            * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0))))) := by
    have h1 :
        sumUpTo d (fun r => matM K i r * matMinv K d r j)
        = sumUpTo d (fun r => sumUpTo d (fun m' => sumUpTo d (fun m =>
            (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
            * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0))))) := by
      apply sumUpTo_congr
      intro r hrd
      rw [hM_expand r hrd]
      unfold matMinv
      rw [← sumUpTo_mul_right]
      apply sumUpTo_congr
      intro m' _
      rw [← sumUpTo_mul_left, ← sumUpTo_mul_left]
    rw [h1]
    -- Swap (r, m', m) -> (m', r, m) -> (m', m, r) -> (m, m', r)
    rw [sumUpTo_swap d d]
    have h2 :
        sumUpTo d (fun m' => sumUpTo d (fun r => sumUpTo d (fun m =>
          (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
          * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0)))))
        = sumUpTo d (fun m' => sumUpTo d (fun m => sumUpTo d (fun r =>
          (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
          * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0))))) :=
      sumUpTo_congr (fun m' _ => sumUpTo_swap d d _)
    rw [h2, sumUpTo_swap d d]
  rw [hstep1]
  -- Step 3: Evaluate the inner r-sum using alt_chu_vandermonde!
  have hinner : ∀ m m', m ≤ d → m' ≤ d →
      sumUpTo d (fun r =>
        (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
        * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0)))
      = if m' = m then (if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0) else 0 := by
    intro m m' hmd hm'd
    by_cases hjm : j ≤ m
    · by_cases hm'm : m' ≤ m
      · -- Inner sum over m' ≤ r ≤ m collapses via alt_chu_vandermonde K (m - m')
        have hfactor :
            sumUpTo d (fun r =>
              (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
              * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0)))
            = ((-1 : Int) ^ (m - j) * (choose i m' : Int) * (choose m j : Int))
              * sumUpTo d (fun r =>
                  if m' ≤ r ∧ r ≤ m then (-1 : Int) ^ (m - r) * (choose K (r - m') : Int) * (genChoose K (m - r) : Int) else 0) := by
          rw [← sumUpTo_mul_left]
          apply sumUpTo_congr
          intro r _
          by_cases h1 : m' ≤ r
          · by_cases h2 : r ≤ m
            · simp only [h1, h2, hjm, and_self, ↓reduceIte]
              rw [neg_one_pow_parity r j m h2 hjm]
              exact int_mul6_rearrange (choose i m' : Int) (choose K (r - m') : Int)
                ((-1 : Int) ^ (m - r)) ((-1 : Int) ^ (m - j))
                (genChoose K (m - r) : Int) (choose m j : Int)
            · simp [h1, h2, hjm]
          · simp [h1, hjm]
        rw [hfactor]
        -- Reindex sum over m' ≤ r ≤ m by s = m - r ∈ 0 .. m - m'
        have hsum_eq :
            sumUpTo d (fun r => if m' ≤ r ∧ r ≤ m then (-1 : Int) ^ (m - r) * (choose K (r - m') : Int) * (genChoose K (m - r) : Int) else 0)
            = sumUpTo (m - m') (fun s => (-1 : Int) ^ s * (choose K ((m - m') - s) : Int) * (genChoose K s : Int)) := by
          -- First truncate upper bound from d to m
          have htrunc : ∀ N, m ≤ N →
              sumUpTo N (fun r => if m' ≤ r ∧ r ≤ m then (-1 : Int) ^ (m - r) * (choose K (r - m') : Int) * (genChoose K (m - r) : Int) else 0)
              = sumUpTo m (fun r => if m' ≤ r then (-1 : Int) ^ (m - r) * (choose K (r - m') : Int) * (genChoose K (m - r) : Int) else 0) := by
            intro N hN
            induction N with
            | zero =>
              have hm0 : m = 0 := by omega
              subst hm0; simp [sumUpTo]
            | succ N ih =>
              by_cases hmN : m ≤ N
              · simp only [sumUpTo]; rw [ih hmN]
                have hgt : ¬(N + 1 ≤ m) := by omega
                simp [hgt]
              · have heq : m = N + 1 := by omega
                subst heq
                apply sumUpTo_congr
                intro r hr; simp [hr]
          rw [htrunc d hmd]
          -- Reverse r ↦ m - r so m' ≤ m - s becomes s ≤ m - m'
          rw [← sumUpTo_reverse m]
          have hrev_simp :
              sumUpTo m (fun s => if m' ≤ m - s then (-1 : Int) ^ (m - (m - s)) * (choose K (m - s - m') : Int) * (genChoose K (m - (m - s)) : Int) else 0)
              = sumUpTo m (fun s => if s ≤ m - m' then (-1 : Int) ^ s * (choose K ((m - m') - s) : Int) * (genChoose K s : Int) else 0) := by
            apply sumUpTo_congr
            intro s hs
            by_cases hsm : s ≤ m - m'
            · have h1 : m' ≤ m - s := by omega
              have h2 : m - (m - s) = s := by omega
              have h3 : m - s - m' = (m - m') - s := by omega
              simp [hsm, h1, h2, h3]
            · have h1 : ¬(m' ≤ m - s) := by omega
              simp [hsm, h1]
          rw [hrev_simp]
          -- Truncate from m down to m - m'
          have htrunc2 : ∀ N, m - m' ≤ N →
              sumUpTo N (fun s => if s ≤ m - m' then (-1 : Int) ^ s * (choose K ((m - m') - s) : Int) * (genChoose K s : Int) else 0)
              = sumUpTo (m - m') (fun s => (-1 : Int) ^ s * (choose K ((m - m') - s) : Int) * (genChoose K s : Int)) := by
            intro N hN
            induction N with
            | zero =>
              have h0 : m - m' = 0 := by omega
              rw [h0]; simp [sumUpTo]
            | succ N ih =>
              by_cases hle : m - m' ≤ N
              · simp only [sumUpTo]; rw [ih hle]
                have hgt : ¬(N + 1 ≤ m - m') := by omega
                simp [hgt]
              · have heq : m - m' = N + 1 := by omega
                rw [← heq]
                apply sumUpTo_congr
                intro s hs; simp [hs]
          exact htrunc2 m (by omega)
        rw [hsum_eq, alt_chu_vandermonde K (m - m')]
        by_cases heq : m' = m
        · subst heq; simp [hjm]
        · have hne : m - m' ≠ 0 := by omega
          simp [heq, hne]
      · have hne : m' ≠ m := by omega
        simp only [hne, ↓reduceIte]
        apply sumUpTo_eq_zero
        intro r _
        by_cases h1 : m' ≤ r
        · have h2 : ¬(r ≤ m) := by omega
          simp [h1, h2]
        · simp [h1]
    · simp only [hjm, and_false, ↓reduceIte, Int.mul_zero]
      split
      · exact sumUpTo_eq_zero (fun _ _ => rfl)
      · exact sumUpTo_eq_zero (fun _ _ => rfl)
  -- Step 4: Collapse m' = m and apply binomial_inversion_matrix!
  have hcollapse :
      sumUpTo d (fun m => sumUpTo d (fun m' =>
        sumUpTo d (fun r =>
          (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
          * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0)))))
      = sumUpTo d (fun m => if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0) := by
    apply sumUpTo_congr
    intro m hmd
    have hinner' :
        sumUpTo d (fun m' =>
          sumUpTo d (fun r =>
            (if m' ≤ r then (choose i m' : Int) * (choose K (r - m') : Int) else 0)
            * ((-1 : Int) ^ (r + j) * (if r ≤ m ∧ j ≤ m then (genChoose K (m - r) * choose m j : Int) else 0))))
        = sumUpTo d (fun m' => if m' = m then
            (if j ≤ m then (-1 : Int) ^ (m - j) * (choose i m : Int) * (choose m j : Int) else 0) else 0) :=
      sumUpTo_congr (fun m' hm'd => hinner m m' hmd hm'd)
    rw [hinner', sumUpTo_single d m hmd]
  rw [hcollapse]
  exact binomial_inversion_matrix d i j hi hj

/-- Cleared-denominator confluent factorial matrix entry:
    `W_num K i r = (K + i)! / (K + i - r)!` if `r ≤ K + i`, else `0` (so `W_{i, r} = W_num K i r / (K + i)!`). -/
def W_num (K i r : Nat) : Nat :=
  if r ≤ K + i then fact (K + i) / fact (K + i - r) else 0

theorem W_num_eq (K i r : Nat) : W_num K i r = choose (K + i) r * fact r := by
  unfold W_num
  by_cases h : r ≤ K + i
  · simp only [h, ↓reduceIte]
    have hpos : 0 < fact (K + i - r) := fact_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.div_mul_cancel (fact_dvd_fact (by omega))]
    have hch := choose_mul_fact (K + i) r h
    rw [← hch]; ac_rfl
  · simp only [h, ↓reduceIte]
    rw [choose_eq_zero_of_lt (by omega), Nat.zero_mul]

/-- Cleared-denominator confluent inverse entry:
    `Winv_num K d r j = (d! / r!) * (K + j)! * M^{-1}_{r, j}` (so `W^{-1}_{r, j} = Winv_num K d r j / d!`). -/
def Winv_num (K d r j : Nat) : Int :=
  ((fact d / fact r : Nat) : Int) * (fact (K + j) : Int) * matMinv K d r j

/-- **Theorem 2.2 (Cleared-Denominator Exact Matrix Inverse)** for ALL `K, d : Nat` and `i, j ≤ d`:
    `∑_{r=0}^d W_num K i r * Winv_num K d r j = if i = j then (K + i)! * d! else 0`.
    Dividing by `(K + i)! * d!` gives `∑_{r=0}^d W_{i, r} * W^{-1}_{r, j} = δ_{i, j}`! -/
theorem W_mul_Winv_cleared (K d i j : Nat) (hi : i ≤ d) (hj : j ≤ d) :
    sumUpTo d (fun r => (W_num K i r : Int) * Winv_num K d r j)
    = if i = j then ((fact (K + i) * fact d : Nat) : Int) else 0 := by
  have hrew :
      sumUpTo d (fun r => (W_num K i r : Int) * Winv_num K d r j)
      = ((fact (K + j) * fact d : Nat) : Int) * sumUpTo d (fun r => matM K i r * matMinv K d r j) := by
    rw [← sumUpTo_mul_left]
    apply sumUpTo_congr
    intro r hrd
    rw [W_num_eq]
    unfold Winv_num matM
    have hfr : fact r * (fact d / fact r) = fact d := Nat.mul_div_cancel' (fact_dvd_fact hrd)
    have hcast :
        ((choose (K + i) r * fact r : Nat) : Int) * (((fact d / fact r : Nat) : Int) * (fact (K + j) : Int))
        = ((fact (K + j) * fact d : Nat) : Int) * (choose (K + i) r : Int) := by
      rw [← Int.ofNat_mul, ← Int.ofNat_mul]
      have hnat : choose (K + i) r * fact r * (fact d / fact r * fact (K + j))
          = fact (K + j) * fact d * choose (K + i) r := by
        calc choose (K + i) r * fact r * (fact d / fact r * fact (K + j))
            = fact (K + j) * (fact r * (fact d / fact r)) * choose (K + i) r := by ac_rfl
          _ = fact (K + j) * fact d * choose (K + i) r := by rw [hfr]
      rw [← Int.ofNat_mul, hnat]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc ((choose (K + i) r * fact r : Nat) : Int), hcast, Int.mul_assoc]
  rw [hrew, matM_mul_matMinv K d i j hi hj]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-! ### 5. Exact Rational Matrix Inverse `W(K, d) * W(K, d)^{-1} = I` -/

/-- Lightweight exact rational representation (`num / den` with `den > 0`). -/
structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatPair.equiv (a b : RatPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def RatPair.zero : RatPair := ⟨0, 1, by decide⟩
def RatPair.one : RatPair := ⟨1, 1, by decide⟩

def RatPair.add (a b : RatPair) : RatPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatPair.mul (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sumUpToRat : Nat → (Nat → RatPair) → RatPair
  | 0, f => f 0
  | n + 1, f => RatPair.add (sumUpToRat n f) (f (n + 1))

private theorem sumUpToRat_common_den (n : Nat) (D : Nat) (hD : 0 < D)
    (f : Nat → RatPair) (g : Nat → Int)
    (hfg : ∀ k, k ≤ n → RatPair.equiv (f k) ⟨g k, D, hD⟩) :
    RatPair.equiv (sumUpToRat n f) ⟨sumUpTo n g, D, hD⟩ := by
  induction n with
  | zero => exact hfg 0 (Nat.le_refl 0)
  | succ n ih =>
    have h1 := ih (fun k hk => hfg k (by omega))
    have h2 := hfg (n + 1) (Nat.le_refl _)
    unfold RatPair.equiv at h1 h2
    unfold sumUpToRat sumUpTo RatPair.add RatPair.equiv
    simp only [Int.ofNat_mul, Int.add_mul]
    have t1 : (sumUpToRat n f).num * ((f (n + 1)).den : Int) * (D : Int)
        = (sumUpTo n g) * (((sumUpToRat n f).den : Int) * ((f (n + 1)).den : Int)) := by
      calc (sumUpToRat n f).num * ((f (n + 1)).den : Int) * (D : Int)
          = ((sumUpToRat n f).num * (D : Int)) * ((f (n + 1)).den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm ((f (n + 1)).den : Int), ← Int.mul_assoc]
        _ = (sumUpTo n g * ((sumUpToRat n f).den : Int)) * ((f (n + 1)).den : Int) := by rw [h1]
        _ = sumUpTo n g * (((sumUpToRat n f).den : Int) * ((f (n + 1)).den : Int)) := Int.mul_assoc _ _ _
    have t2 : (f (n + 1)).num * ((sumUpToRat n f).den : Int) * (D : Int)
        = g (n + 1) * (((sumUpToRat n f).den : Int) * ((f (n + 1)).den : Int)) := by
      calc (f (n + 1)).num * ((sumUpToRat n f).den : Int) * (D : Int)
          = ((f (n + 1)).num * (D : Int)) * ((sumUpToRat n f).den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm ((sumUpToRat n f).den : Int), ← Int.mul_assoc]
        _ = (g (n + 1) * ((f (n + 1)).den : Int)) * ((sumUpToRat n f).den : Int) := by rw [h2]
        _ = g (n + 1) * (((sumUpToRat n f).den : Int) * ((f (n + 1)).den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm ((f (n + 1)).den : Int)]
    rw [t1, t2]

/-- Exact rational entry `W_{i, r} = 1 / (K + i - r)!` (if `r ≤ K + i`, else `0`). -/
def W_rat (K i r : Nat) : RatPair :=
  if r ≤ K + i then ⟨1, fact (K + i - r), fact_pos _⟩ else RatPair.zero

/-- Exact rational inverse entry `W^{-1}_{r, j} = ((K + j)! / r!) * M^{-1}_{r, j}`. -/
def Winv_rat (K d r j : Nat) : RatPair :=
  ⟨(fact (K + j) : Int) * matMinv K d r j, fact r, fact_pos _⟩

/-- **Theorem 2.2 (Exact Rational Matrix Inverse)**:
    For ALL `K, d : Nat` and ALL `i, j ≤ d`, `∑_{r=0}^d W_{i, r} * W^{-1}_{r, j} = δ_{i, j}` in `ℚ`! -/
theorem W_mul_Winv_rat (K d i j : Nat) (hi : i ≤ d) (hj : j ≤ d) :
    RatPair.equiv
      (sumUpToRat d (fun r => RatPair.mul (W_rat K i r) (Winv_rat K d r j)))
      (if i = j then RatPair.one else RatPair.zero) := by
  let D := fact (K + i) * fact d
  have hD : 0 < D := Nat.mul_pos (fact_pos _) (fact_pos _)
  have hterm : ∀ r, r ≤ d →
      RatPair.equiv (RatPair.mul (W_rat K i r) (Winv_rat K d r j))
        ⟨(W_num K i r : Int) * Winv_num K d r j, D, hD⟩ := by
    intro r hrd
    unfold W_rat Winv_rat W_num Winv_num RatPair.mul RatPair.equiv
    by_cases h : r ≤ K + i
    · simp only [h, ↓reduceIte, Int.one_mul]
      have hdiv1 : (fact (K + i) / fact (K + i - r)) * fact (K + i - r) = fact (K + i) :=
        Nat.div_mul_cancel (fact_dvd_fact (by omega))
      have hdiv2 : (fact d / fact r) * fact r = fact d :=
        Nat.div_mul_cancel (fact_dvd_fact hrd)
      have hnat :
          (fact (K + i) / fact (K + i - r)) * (fact d / fact r) * (fact (K + i - r) * fact r)
          = fact (K + i) * fact d := by
        calc (fact (K + i) / fact (K + i - r)) * (fact d / fact r) * (fact (K + i - r) * fact r)
            = ((fact (K + i) / fact (K + i - r)) * fact (K + i - r)) * ((fact d / fact r) * fact r) := by ac_rfl
          _ = fact (K + i) * fact d := by rw [hdiv1, hdiv2]
      have hcast :
          ((fact (K + i) / fact (K + i - r) : Nat) : Int) * ((fact d / fact r : Nat) : Int)
            * ((fact (K + i - r) * fact r : Nat) : Int)
          = (D : Int) := by
        rw [← Int.ofNat_mul, ← Int.ofNat_mul, hnat]
      let a : Int := (fact (K + j) : Int)
      let m : Int := matMinv K d r j
      let u : Int := ((fact (K + i) / fact (K + i - r) : Nat) : Int)
      let v : Int := ((fact d / fact r : Nat) : Int)
      let den : Int := ((fact (K + i - r) * fact r : Nat) : Int)
      change a * m * (D : Int) = (u * (v * a * m)) * den
      rw [← hcast]
      exact int_mul5_rearrange a m u v den
    · simp [h, RatPair.zero]
  have hsum := sumUpToRat_common_den d D hD _ _ hterm
  rw [W_mul_Winv_cleared K d i j hi hj] at hsum
  unfold RatPair.equiv at hsum ⊢
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, RatPair.one] at hsum ⊢
    -- hsum : num * D = D * den -> num * 1 = 1 * den
    have hD_ne : (D : Int) ≠ 0 := by omega
    have hdiff : ((sumUpToRat d (fun r => RatPair.mul (W_rat K i r) (Winv_rat K d r i))).num
        - ((sumUpToRat d (fun r => RatPair.mul (W_rat K i r) (Winv_rat K d r i))).den : Int)) * (D : Int) = 0 := by
      rw [Int.sub_mul, hsum, Int.mul_comm]
      exact Int.sub_self _
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · omega
    · exact absurd h0 hD_ne
  · simp only [hij, ↓reduceIte, RatPair.zero, Int.zero_mul] at hsum ⊢
    have hD_ne : (D : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hsum with h0 | h0
    · rw [h0]; rfl
    · exact absurd h0 hD_ne

/-! ### 6. Theorem 3B.1: Master Polynomial-Invariant Elimination Identity & Degree Theorem -/

/-- Exact integer elimination polynomial:
    `P(x) = q1*q2*R1(x)*R2(x) - p1*q2*R2(x) + q1*p2`. -/
def elimPoly (q1 q2 p1 p2 : Int) (R1 R2 : List Int) : List Int :=
  polyAdd (polySub (polyScale (q1 * q2) (polyMul R1 R2)) (polyScale (p1 * q2) R2)) [q1 * p2]

theorem elimPoly_eval (q1 q2 p1 p2 x : Int) (R1 R2 : List Int) :
    polyEval (elimPoly q1 q2 p1 p2 R1 R2) x
    = q1 * q2 * polyEval R1 x * polyEval R2 x - p1 * q2 * polyEval R2 x + q1 * p2 := by
  unfold elimPoly
  rw [polyEval_add, polyEval_sub, polyEval_scale, polyEval_scale, polyEval_mul]
  simp only [polyEval, Int.mul_zero, Int.add_zero, Int.mul_assoc]

/-- **Theorem 3B.1 (Exact Algebraic Error Identity)**:
    For ANY integer polynomials `R1, R2` and ANY `x, y, p1, q1, p2, q2 : Int`:
    `P(x) = q2 * (q1 * (y + R1(x)) - p1) * R2(x) - q1 * (q2 * (y * R2(x)) - p2)`. -/
theorem elimPoly_error_identity (q1 q2 p1 p2 x y : Int) (R1 R2 : List Int) :
    polyEval (elimPoly q1 q2 p1 p2 R1 R2) x
    = q2 * (q1 * (y + polyEval R1 x) - p1) * polyEval R2 x
      - q1 * (q2 * (y * polyEval R2 x) - p2) := by
  rw [elimPoly_eval]
  let r1 := polyEval R1 x
  let r2 := polyEval R2 x
  change q1 * q2 * r1 * r2 - p1 * q2 * r2 + q1 * p2
    = q2 * (q1 * (y + r1) - p1) * r2 - q1 * (q2 * (y * r2) - p2)
  rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_sub]
  have c1 : q2 * (q1 * y) * r2 = q1 * (q2 * (y * r2)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm q2 (q1 * (y * r2)),
        Int.mul_assoc, Int.mul_comm (y * r2) q2]
  have c2 : q2 * (q1 * r1) * r2 = q1 * q2 * r1 * r2 := by
    rw [← Int.mul_assoc q2 q1, Int.mul_comm q2 q1]
  have c3 : q2 * p1 * r2 = p1 * q2 * r2 := by
    rw [Int.mul_comm q2 p1]
  rw [c1, c2, c3]
  omega

/-- `k`-th coefficient of a polynomial list (`0` past the end). -/
def polyCoeff (p : List Int) (k : Nat) : Int :=
  p.getD k 0

/-- Degree of a polynomial list (`(polyTrim p).length - 1`). -/
def polyDeg (p : List Int) : Nat :=
  (polyTrim p).length - 1

/-- Non-vanishing predicate (`polyTrim p ≠ []`). -/
def polyNonzero (p : List Int) : Prop :=
  polyTrim p ≠ []

private theorem polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := by
  cases k <;> rfl

private theorem polyCoeff_cons_zero (a : Int) (p : List Int) : polyCoeff (a :: p) 0 = a := rfl

private theorem polyCoeff_cons_succ (a : Int) (p : List Int) (k : Nat) :
    polyCoeff (a :: p) (k + 1) = polyCoeff p k := rfl

private theorem polyCoeff_add (p q : List Int) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => cases q <;> simp [polyAdd, polyCoeff_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff_nil]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k' => exact ih q k'

private theorem polyCoeff_neg (p : List Int) (k : Nat) :
    polyCoeff (polyNeg p) k = -polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyNeg, polyCoeff_nil]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem polyCoeff_sub (p q : List Int) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  unfold polySub
  rw [polyCoeff_add, polyCoeff_neg]
  omega

private theorem polyCoeff_scale (c : Int) (p : List Int) (k : Nat) :
    polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyScale, polyCoeff_nil]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem polyCoeff_mul (p q : List Int) (k : Nat) :
    polyCoeff (polyMul p q) k = sumUpTo k (fun i => polyCoeff p i * polyCoeff q (k - i)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyMul, polyCoeff_nil, Int.zero_mul]
    exact (sumUpTo_eq_zero (fun _ _ => rfl)).symm
  | cons a p ih =>
    simp only [polyMul, polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp [sumUpTo, polyCoeff_cons_zero]
    | succ k' =>
      rw [polyCoeff_cons_succ, ih k', sumUpTo_shift k']
      simp only [Nat.sub_zero, polyCoeff_cons_zero]
      congr 1
      apply sumUpTo_congr
      intro i _
      have hsub : k' + 1 - (i + 1) = k' - i := by omega
      rw [polyCoeff_cons_succ, hsub]

private theorem polyCoeff_trim (p : List Int) (k : Nat) :
    polyCoeff (polyTrim p) k = polyCoeff p k := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      have hp0 : ∀ j, polyCoeff p j = 0 := by
        intro j; rw [← ih j, h]; exact polyCoeff_nil j
      by_cases ha : a = 0
      · subst ha
        simp only [beq_self_eq_true, ↓reduceIte, polyCoeff_nil]
        cases k with
        | zero => rfl
        | succ k' => exact (hp0 k').symm
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' => rw [polyCoeff_cons_succ, polyCoeff_nil, polyCoeff_cons_succ, hp0 k']
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' =>
        rw [polyCoeff_cons_succ, polyCoeff_cons_succ, ← ih k', h]

private theorem polyCoeff_eq_zero_of_ge_length (p : List Int) (k : Nat) (h : p.length ≤ k) :
    polyCoeff p k = 0 := by
  induction p generalizing k with
  | nil => exact polyCoeff_nil k
  | cons a p ih =>
    cases k with
    | zero => simp at h
    | succ k' =>
      simp only [List.length_cons] at h
      exact ih k' (by omega)

theorem polyCoeff_gt_deg (p : List Int) (k : Nat) (hk : polyDeg p < k) :
    polyCoeff p k = 0 := by
  rw [← polyCoeff_trim p k]
  unfold polyDeg at hk
  cases h : polyTrim p with
  | nil => exact polyCoeff_nil k
  | cons b bs =>
    rw [h] at hk
    simp only [List.length_cons] at hk
    apply polyCoeff_eq_zero_of_ge_length
    simp only [List.length_cons]
    omega

private theorem polyTrim_last_ne_zero (p : List Int) (hp : polyTrim p ≠ []) :
    polyCoeff (polyTrim p) ((polyTrim p).length - 1) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a p ih =>
    simp only [polyTrim] at hp ⊢
    cases h : polyTrim p with
    | nil =>
      rw [h] at hp
      by_cases ha : a = 0
      · subst ha; simp at hp
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Nat.sub_self]
        exact ha
    | cons b bs =>
      have hne : polyTrim p ≠ [] := by rw [h]; intro hc; cases hc
      have ih' := ih hne
      rw [h] at ih'
      simp only [List.length_cons] at ih' ⊢
      have hsub : bs.length + 1 + 1 - 1 = (bs.length + 1 - 1) + 1 := by omega
      rw [hsub, polyCoeff_cons_succ]
      exact ih'

theorem polyCoeff_deg_ne_zero (p : List Int) (hp : polyNonzero p) :
    polyCoeff p (polyDeg p) ≠ 0 := by
  rw [← polyCoeff_trim p (polyDeg p)]
  exact polyTrim_last_ne_zero p hp

private theorem polyNonzero_and_deg_of_coeff {p : List Int} {d : Nat}
    (hd : polyCoeff p d ≠ 0) (hgt : ∀ k, d < k → polyCoeff p k = 0) :
    polyNonzero p ∧ polyDeg p = d := by
  have hnz : polyNonzero p := by
    intro hzero
    have h0 : polyCoeff p d = 0 := by
      rw [← polyCoeff_trim p d, hzero]; exact polyCoeff_nil d
    exact hd h0
  have hle1 : polyDeg p ≤ d := by
    by_cases h : polyDeg p ≤ d
    · exact h
    · exact False.elim (polyCoeff_deg_ne_zero p hnz (hgt (polyDeg p) (by omega)))
  have hle2 : d ≤ polyDeg p := by
    by_cases h : d ≤ polyDeg p
    · exact h
    · exact False.elim (hd (polyCoeff_gt_deg p d (by omega)))
  exact ⟨hnz, by omega⟩

/-- **Theorem 3B.1 (Non-vanishing & Exact Degree Theorem)**:
    If `q1 ≠ 0`, `q2 ≠ 0`, `R1 ≠ 0`, `R2 ≠ 0`, and `deg R1 ≥ 1`, then the elimination polynomial
    `P(x) = q1*q2*R1(x)*R2(x) - p1*q2*R2(x) + q1*p2` is nonzero of exact degree `deg R1 + deg R2`. -/
theorem elimPoly_nonzero_and_deg (q1 q2 p1 p2 : Int) (R1 R2 : List Int)
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
    (hR1 : polyNonzero R1) (hR2 : polyNonzero R2) (hdeg1 : 1 ≤ polyDeg R1) :
    polyNonzero (elimPoly q1 q2 p1 p2 R1 R2)
    ∧ polyDeg (elimPoly q1 q2 p1 p2 R1 R2) = polyDeg R1 + polyDeg R2 := by
  let d1 := polyDeg R1
  let d2 := polyDeg R2
  let d := d1 + d2
  apply polyNonzero_and_deg_of_coeff (d := d)
  · -- Show coeff at d is q1 * q2 * lead(R1) * lead(R2) ≠ 0
    unfold elimPoly
    rw [polyCoeff_add, polyCoeff_sub, polyCoeff_scale, polyCoeff_scale, polyCoeff_mul]
    have hc_const : polyCoeff [q1 * p2] d = 0 := by
      apply polyCoeff_eq_zero_of_ge_length
      simp only [List.length_singleton]; omega
    have hc_R2 : polyCoeff R2 d = 0 := polyCoeff_gt_deg R2 d (by omega)
    have hmul_lead :
        sumUpTo d (fun i => polyCoeff R1 i * polyCoeff R2 (d - i))
        = polyCoeff R1 d1 * polyCoeff R2 d2 := by
      have hsing :
          sumUpTo d (fun i => polyCoeff R1 i * polyCoeff R2 (d - i))
          = sumUpTo d (fun i => if i = d1 then polyCoeff R1 d1 * polyCoeff R2 d2 else 0) := by
        apply sumUpTo_congr
        intro i hi
        by_cases heq : i = d1
        · subst heq
          have hsub : d - d1 = d2 := by omega
          simp [hsub]
        · simp only [heq, ↓reduceIte]
          by_cases hgt : d1 < i
          · rw [polyCoeff_gt_deg R1 i hgt, Int.zero_mul]
          · have hgt2 : d2 < d - i := by omega
            rw [polyCoeff_gt_deg R2 (d - i) hgt2, Int.mul_zero]
      rw [hsing, sumUpTo_single d d1 (by omega)]
    rw [hc_const, hc_R2, hmul_lead, Int.mul_zero, Int.sub_zero, Int.add_zero]
    have h1 : q1 * q2 ≠ 0 := by
      intro h; rcases Int.mul_eq_zero.mp h with h0 | h0
      · exact hq1 h0
      · exact hq2 h0
    have h2 : polyCoeff R1 d1 * polyCoeff R2 d2 ≠ 0 := by
      intro h; rcases Int.mul_eq_zero.mp h with h0 | h0
      · exact polyCoeff_deg_ne_zero R1 hR1 h0
      · exact polyCoeff_deg_ne_zero R2 hR2 h0
    intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · exact h1 h0
    · exact h2 h0
  · -- Show coeff at k > d is 0
    intro k hk
    unfold elimPoly
    rw [polyCoeff_add, polyCoeff_sub, polyCoeff_scale, polyCoeff_scale, polyCoeff_mul]
    have hc_const : polyCoeff [q1 * p2] k = 0 := by
      apply polyCoeff_eq_zero_of_ge_length
      simp only [List.length_singleton]; omega
    have hc_R2 : polyCoeff R2 k = 0 := polyCoeff_gt_deg R2 k (by omega)
    have hmul_zero : sumUpTo k (fun i => polyCoeff R1 i * polyCoeff R2 (k - i)) = 0 := by
      apply sumUpTo_eq_zero
      intro i _
      by_cases hgt : d1 < i
      · rw [polyCoeff_gt_deg R1 i hgt, Int.zero_mul]
      · have hgt2 : d2 < k - i := by omega
        rw [polyCoeff_gt_deg R2 (k - i) hgt2, Int.mul_zero]
    rw [hc_const, hc_R2, hmul_zero]
    simp

end PiPlusE.ConfluentMatrixInverse
