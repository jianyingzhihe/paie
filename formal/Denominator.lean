/-
Pure-integer denominator exclusion lemmas for rational approximations and
interval certificates (in particular, denominator lower bounds for π + e).

Self-contained in Lean 4 core (`Init` only): complete kernel-checked proofs
with no external dependencies and only standard Lean core axioms.
-/

namespace Paie.Denominator

/-!
## 1. Integer Absolute Value and Multiplication-Order Lemmas
-/

/-- Integer-valued absolute value `|n| : Int`, defined via `Int.natAbs`. -/
def intAbs (n : Int) : Int :=
  (n.natAbs : Int)

theorem intAbs_eq_ofNat (n : Int) : intAbs n = Int.ofNat n.natAbs :=
  rfl

theorem intAbs_eq_ite (n : Int) : intAbs n = if 0 ≤ n then n else -n := by
  unfold intAbs
  rcases Int.natAbs_eq n with h | h <;> split <;> omega

theorem intAbs_nonneg (n : Int) : 0 ≤ intAbs n := by
  unfold intAbs
  omega

theorem intAbs_of_nonneg {n : Int} (hn : 0 ≤ n) : intAbs n = n := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem intAbs_of_neg {n : Int} (hn : n < 0) : intAbs n = -n := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem le_intAbs (n : Int) : n ≤ intAbs n := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem neg_le_intAbs (n : Int) : -n ≤ intAbs n := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem intAbs_lt_iff (n B : Int) : intAbs n < B ↔ -B < n ∧ n < B := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem intAbs_le_iff (n B : Int) : intAbs n ≤ B ↔ -B ≤ n ∧ n ≤ B := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem one_le_intAbs_of_ne_zero {n : Int} (hn : n ≠ 0) : 1 ≤ intAbs n := by
  rw [intAbs_eq_ite]
  split <;> omega

theorem intAbs_mul (m n : Int) : intAbs (m * n) = intAbs m * intAbs n := by
  unfold intAbs
  rw [Int.natAbs_mul, Int.ofNat_mul]

/-- Order monotonicity for right multiplication by a nonnegative integer. -/
theorem mul_le_mul_nonneg_right {p q r : Int} (hpq : p ≤ q) (hr : 0 ≤ r) :
    p * r ≤ q * r :=
  Int.mul_le_mul_of_nonneg_right hpq hr

/-- Order monotonicity for left multiplication by a nonnegative integer. -/
theorem mul_le_mul_nonneg_left {p q r : Int} (hpq : p ≤ q) (hr : 0 ≤ r) :
    r * p ≤ r * q :=
  Int.mul_le_mul_of_nonneg_left hpq hr

/-- Strict order monotonicity for right multiplication by a positive integer. -/
theorem mul_lt_mul_pos_right {p q r : Int} (hpq : p < q) (hr : 0 < r) :
    p * r < q * r :=
  Int.mul_lt_mul_of_pos_right hpq hr

/-- Strict order monotonicity for left multiplication by a positive integer. -/
theorem mul_lt_mul_pos_left {p q r : Int} (hpq : p < q) (hr : 0 < r) :
    r * p < r * q :=
  Int.mul_lt_mul_of_pos_left hpq hr

/-- Scaling an absolute value by a smaller coefficient preserves `≤`. -/
theorem mul_intAbs_le_of_le {v H d : Int} (hvH : v ≤ H) :
    v * intAbs d ≤ H * intAbs d :=
  mul_le_mul_nonneg_right hvH (intAbs_nonneg d)

/-- Equivalence between `H * |d| < T` and the two-sided inequality `-T < H * d < T` for `H ≥ 0`. -/
theorem mul_intAbs_lt_iff_two_sided {H d T : Int} (hH : 0 ≤ H) :
    H * intAbs d < T ↔ -T < H * d ∧ H * d < T := by
  have habs : H * intAbs d = intAbs (H * d) := by
    rw [intAbs_mul, intAbs_of_nonneg hH]
  rw [habs, intAbs_lt_iff]

/-- Equivalence between `-T < H * (b * x - a * T) < T` and cross-multiplied bounds
`(H * a - 1) * T < H * b * x < (H * a + 1) * T`. -/
theorem two_sided_iff_cross_bounds (H a b x T : Int) :
    (-T < H * (b * x - a * T) ∧ H * (b * x - a * T) < T) ↔
      ((H * a - 1) * T < H * b * x ∧ H * b * x < (H * a + 1) * T) := by
  have h1 : H * (b * x - a * T) = H * b * x - H * a * T := by
    calc
      H * (b * x - a * T) = H * (b * x) - H * (a * T) := Int.mul_sub H (b * x) (a * T)
      _ = H * b * x - H * a * T := by rw [← Int.mul_assoc H b x, ← Int.mul_assoc H a T]
  have h2 : (H * a - 1) * T = H * a * T - T := by
    calc
      (H * a - 1) * T = (H * a) * T - 1 * T := Int.sub_mul (H * a) 1 T
      _ = H * a * T - T := by rw [Int.one_mul T]
  have h3 : (H * a + 1) * T = H * a * T + T := by
    calc
      (H * a + 1) * T = (H * a) * T + 1 * T := Int.add_mul (H * a) 1 T
      _ = H * a * T + T := by rw [Int.one_mul T]
  rw [h1, h2, h3]
  omega

/-- Equivalence between `H * |b * x - a * T| < T` and cross-multiplied rational bounds for `H ≥ 0`. -/
theorem mul_intAbs_lt_iff_cross_bounds {H a b x T : Int} (hH : 0 ≤ H) :
    H * intAbs (b * x - a * T) < T ↔
      ((H * a - 1) * T < H * b * x ∧ H * b * x < (H * a + 1) * T) := by
  rw [mul_intAbs_lt_iff_two_sided hH, two_sided_iff_cross_bounds]


/-!
## 2. Bézout Divisibility and Rational Separation Lemmas
-/

/-- Explicit quotient witness: if `a * s + b * t = 1` and `b * z = a * v`, then `v` is a multiple of `b`. -/
theorem bezout_mul_eq_implies_eq_mul {a b s t v z : Int}
    (hbez : a * s + b * t = 1) (heq : b * z = a * v) :
    v = b * (z * s + t * v) := by
  calc
    v = 1 * v := (Int.one_mul v).symm
    _ = (a * s + b * t) * v := by rw [hbez]
    _ = (a * s) * v + (b * t) * v := Int.add_mul (a * s) (b * t) v
    _ = (a * v) * s + b * (t * v) := by
      rw [Int.mul_assoc a s v, Int.mul_comm s v, ← Int.mul_assoc a v s, Int.mul_assoc b t v]
    _ = (b * z) * s + b * (t * v) := by rw [heq]
    _ = b * (z * s) + b * (t * v) := by rw [Int.mul_assoc b z s]
    _ = b * (z * s + t * v) := (Int.mul_add b (z * s) (t * v)).symm

/-- Bézout divisibility lemma: if `a * s + b * t = 1` and `b * z = a * v`, then `b ∣ v`. -/
theorem bezout_dvd_of_mul_eq {a b s t v z : Int}
    (hbez : a * s + b * t = 1) (heq : b * z = a * v) :
    b ∣ v :=
  ⟨z * s + t * v, bezout_mul_eq_implies_eq_mul hbez heq⟩

/-- A positive integer `v` strictly smaller than `b` cannot be divisible by `b`. -/
theorem not_dvd_of_pos_of_lt {b v : Int} (hv : 0 < v) (hvb : v < b) :
    ¬ (b ∣ v) := by
  intro ⟨k, hk⟩
  have hb : 0 < b := by omega
  by_cases hk0 : k ≤ 0
  · have hmul : b * k ≤ b * 0 := mul_le_mul_nonneg_left hk0 (by omega)
    rw [Int.mul_zero] at hmul
    omega
  · have hk1 : 1 ≤ k := by omega
    have hmul : b * 1 ≤ b * k := mul_le_mul_nonneg_left hk1 (by omega)
    rw [Int.mul_one] at hmul
    omega

/-- Non-vanishing of the cross-difference `b * z - a * v` when `0 < v < b` and `gcd(a, b) = 1`. -/
theorem bezout_cross_ne_zero {a b s t v : Int}
    (hv : 0 < v) (hvb : v < b) (hbez : a * s + b * t = 1) (z : Int) :
    b * z - a * v ≠ 0 := by
  intro hzero
  have heq : b * z = a * v := by omega
  exact not_dvd_of_pos_of_lt hv hvb (bezout_dvd_of_mul_eq hbez heq)

/-- Algebraic identity transferring `v * x = z * T` into the scaled cross-difference. -/
theorem scale_cross_diff_eq {a b v x z T : Int} (hvx : v * x = z * T) :
    v * (b * x - a * T) = (b * z - a * v) * T := by
  calc
    v * (b * x - a * T)
      = v * (b * x) - v * (a * T) := Int.mul_sub v (b * x) (a * T)
    _ = b * (v * x) - (a * v) * T := by
      rw [Int.mul_left_comm v b x, ← Int.mul_assoc v a T, Int.mul_comm v a]
    _ = b * (z * T) - (a * v) * T := by rw [hvx]
    _ = (b * z) * T - (a * v) * T := by rw [Int.mul_assoc b z T]
    _ = (b * z - a * v) * T := (Int.sub_mul (b * z) (a * v) T).symm

/-- Rational separation lower bound: if `v * x = z * T` with `0 < v < b`, `T > 0`, and
`a * s + b * t = 1`, then `T ≤ v * |b * x - a * T|` (i.e. `|x/T - a/b| ≥ 1 / (b * v)`). -/
theorem scale_cross_diff_abs_ge {a b s t v x z T : Int}
    (hv : 0 < v) (hvb : v < b) (hT : 0 < T)
    (hbez : a * s + b * t = 1) (hvx : v * x = z * T) :
    T ≤ v * intAbs (b * x - a * T) := by
  have hneq : b * z - a * v ≠ 0 := bezout_cross_ne_zero hv hvb hbez z
  have h1 : 1 ≤ intAbs (b * z - a * v) := one_le_intAbs_of_ne_zero hneq
  have hT_le : 1 * T ≤ intAbs (b * z - a * v) * T :=
    mul_le_mul_nonneg_right h1 (by omega)
  rw [Int.one_mul] at hT_le
  have hEq : intAbs (b * z - a * v) * T = v * intAbs (b * x - a * T) := by
    calc
      intAbs (b * z - a * v) * T
        = intAbs (b * z - a * v) * intAbs T := by rw [intAbs_of_nonneg (n := T) (by omega)]
      _ = intAbs ((b * z - a * v) * T) := (intAbs_mul (b * z - a * v) T).symm
      _ = intAbs (v * (b * x - a * T)) := by rw [scale_cross_diff_eq hvx]
      _ = intAbs v * intAbs (b * x - a * T) := intAbs_mul v (b * x - a * T)
      _ = v * intAbs (b * x - a * T) := by rw [intAbs_of_nonneg (n := v) (by omega)]
  rw [← hEq]
  exact hT_le


/-!
## 3. Main Pure-Integer Denominator Exclusion Theorems
-/

/-- Main theorem (absolute-value form):
If `0 < v ≤ H < b`, `T > 0`, `a * s + b * t = 1`, and `H * |b * x - a * T| < T`,
then `v * x ≠ z * T` for every integer `z` (so `x / T` cannot have denominator `v`). -/
theorem exclude_denominator_abs {a b s t H v x T : Int}
    (hv : 0 < v) (hvH : v ≤ H) (hHb : H < b) (hT : 0 < T)
    (hbez : a * s + b * t = 1)
    (happrox : H * intAbs (b * x - a * T) < T) :
    ∀ z : Int, v * x ≠ z * T := by
  intro z hvx
  have hvb : v < b := by omega
  have hlow : T ≤ v * intAbs (b * x - a * T) :=
    scale_cross_diff_abs_ge hv hvb hT hbez hvx
  have hmono : v * intAbs (b * x - a * T) ≤ H * intAbs (b * x - a * T) :=
    mul_intAbs_le_of_le hvH
  omega

/-- Main theorem (`Int.natAbs` form directly using Lean core `Int.natAbs`):
If `0 < v ≤ H < b`, `T > 0`, `a * s + b * t = 1`, and `H * Int.ofNat (b * x - a * T).natAbs < T`,
then `v * x ≠ z * T` for every integer `z`. -/
theorem exclude_denominator_natAbs {a b s t H v x T : Int}
    (hv : 0 < v) (hvH : v ≤ H) (hHb : H < b) (hT : 0 < T)
    (hbez : a * s + b * t = 1)
    (happrox : H * Int.ofNat (b * x - a * T).natAbs < T) :
    ∀ z : Int, v * x ≠ z * T :=
  exclude_denominator_abs hv hvH hHb hT hbez happrox

/-- Main theorem (two-sided inequality form, no absolute value):
If `0 < v ≤ H < b`, `T > 0`, `a * s + b * t = 1`, `-T < H * (b * x - a * T)`, and
`H * (b * x - a * T) < T`, then `v * x ≠ z * T` for every integer `z`. -/
theorem exclude_denominator_two_sided {a b s t H v x T : Int}
    (hv : 0 < v) (hvH : v ≤ H) (hHb : H < b) (hT : 0 < T)
    (hbez : a * s + b * t = 1)
    (hlow : -T < H * (b * x - a * T))
    (hhigh : H * (b * x - a * T) < T) :
    ∀ z : Int, v * x ≠ z * T := by
  have happrox : H * intAbs (b * x - a * T) < T :=
    (mul_intAbs_lt_iff_two_sided (by omega)).2 ⟨hlow, hhigh⟩
  exact exclude_denominator_abs hv hvH hHb hT hbez happrox

/-- Main theorem (cross-multiplied rational-input form):
Directly expresses `(H * a - 1) / (H * b) < x / T < (H * a + 1) / (H * b)` without division. -/
theorem exclude_denominator_cross {a b s t H v x T : Int}
    (hv : 0 < v) (hvH : v ≤ H) (hHb : H < b) (hT : 0 < T)
    (hbez : a * s + b * t = 1)
    (hlow : (H * a - 1) * T < H * b * x)
    (hhigh : H * b * x < (H * a + 1) * T) :
    ∀ z : Int, v * x ≠ z * T := by
  have htwo : -T < H * (b * x - a * T) ∧ H * (b * x - a * T) < T :=
    (two_sided_iff_cross_bounds H a b x T).2 ⟨hlow, hhigh⟩
  exact exclude_denominator_two_sided hv hvH hHb hT hbez htwo.1 htwo.2

/-- Range exclusion (absolute-value form):
Excludes every denominator `v` with `0 < v ≤ H` simultaneously. -/
theorem exclude_denominators_le_abs {a b s t H x T : Int}
    (hHb : H < b) (hT : 0 < T) (hbez : a * s + b * t = 1)
    (happrox : H * intAbs (b * x - a * T) < T) :
    ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T :=
  fun _ z hv hvH => exclude_denominator_abs hv hvH hHb hT hbez happrox z

/-- Range exclusion (two-sided form):
Excludes every denominator `v` with `0 < v ≤ H` simultaneously. -/
theorem exclude_denominators_le_two_sided {a b s t H x T : Int}
    (hHb : H < b) (hT : 0 < T) (hbez : a * s + b * t = 1)
    (hlow : -T < H * (b * x - a * T))
    (hhigh : H * (b * x - a * T) < T) :
    ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T :=
  fun _ z hv hvH => exclude_denominator_two_sided hv hvH hHb hT hbez hlow hhigh z

/-- Range exclusion (cross-multiplied form):
Excludes every denominator `v` with `0 < v ≤ H` simultaneously. -/
theorem exclude_denominators_le_cross {a b s t H x T : Int}
    (hHb : H < b) (hT : 0 < T) (hbez : a * s + b * t = 1)
    (hlow : (H * a - 1) * T < H * b * x)
    (hhigh : H * b * x < (H * a + 1) * T) :
    ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T :=
  fun _ z hv hvH => exclude_denominator_cross hv hvH hHb hT hbez hlow hhigh z


/-!
## 4. Endpoint Testing Covers Every Rational in the Interval `[Ln / Ld, Rn / Rd]`
-/

private theorem endpoint_lhs_expand (H a b num den T : Int) :
    (H * (b * num - a * den)) * T = (H * b) * (num * T) - H * a * den * T := by
  calc
    (H * (b * num - a * den)) * T
      = (H * (b * num) - H * (a * den)) * T := by rw [Int.mul_sub]
    _ = (H * (b * num)) * T - (H * (a * den)) * T := Int.sub_mul _ _ _
    _ = (H * b) * (num * T) - H * a * den * T := by
      rw [← Int.mul_assoc H b num, Int.mul_assoc (H * b) num T, ← Int.mul_assoc H a den]

private theorem endpoint_rhs_expand (H a b x T den : Int) :
    den * (H * (b * x - a * T)) = (H * b) * (x * den) - H * a * den * T := by
  have hl : den * (H * (b * x)) = (H * b) * (x * den) := by
    calc
      den * (H * (b * x)) = (H * (b * x)) * den := Int.mul_comm _ _
      _ = ((H * b) * x) * den := by rw [← Int.mul_assoc H b x]
      _ = (H * b) * (x * den) := Int.mul_assoc (H * b) x den
  have hr : den * (H * (a * T)) = H * a * den * T := by
    calc
      den * (H * (a * T)) = den * ((H * a) * T) := by rw [← Int.mul_assoc H a T]
      _ = (H * a) * (den * T) := Int.mul_left_comm den (H * a) T
      _ = ((H * a) * den) * T := (Int.mul_assoc (H * a) den T).symm
  calc
    den * (H * (b * x - a * T))
      = den * (H * (b * x) - H * (a * T)) := by rw [Int.mul_sub]
    _ = den * (H * (b * x)) - den * (H * (a * T)) := Int.mul_sub _ _ _
    _ = (H * b) * (x * den) - H * a * den * T := by rw [hl, hr]

/-- Left-endpoint monotonicity transfer:
If the left endpoint `Ln / Ld` satisfies the lower inequality `-Ld < H * (b * Ln - a * Ld)`,
then every rational `x / T ≥ Ln / Ld` (i.e. `Ln * T ≤ x * Ld`) satisfies `-T < H * (b * x - a * T)`. -/
theorem lower_bound_of_left_endpoint {H a b Ln Ld x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hLd : 0 < Ld) (hT : 0 < T)
    (hLeft : -Ld < H * (b * Ln - a * Ld))
    (hL : Ln * T ≤ x * Ld) :
    -T < H * (b * x - a * T) := by
  have hHb_nonneg : 0 ≤ H * b := Int.mul_nonneg (by omega) (by omega)
  have h1 : (H * b) * (Ln * T) ≤ (H * b) * (x * Ld) :=
    mul_le_mul_nonneg_left hL hHb_nonneg
  have h2 : (-Ld) * T < (H * (b * Ln - a * Ld)) * T :=
    mul_lt_mul_pos_right hLeft hT
  have hneg : Ld * (-T) = (-Ld) * T := by rw [Int.mul_neg, Int.neg_mul]
  have hA := endpoint_lhs_expand H a b Ln Ld T
  have hB := endpoint_rhs_expand H a b x T Ld
  have hscaled : Ld * (-T) < Ld * (H * (b * x - a * T)) := by omega
  exact Int.lt_of_mul_lt_mul_left hscaled (by omega)

/-- Right-endpoint monotonicity transfer:
If the right endpoint `Rn / Rd` satisfies the upper inequality `H * (b * Rn - a * Rd) < Rd`,
then every rational `x / T ≤ Rn / Rd` (i.e. `x * Rd ≤ Rn * T`) satisfies `H * (b * x - a * T) < T`. -/
theorem upper_bound_of_right_endpoint {H a b Rn Rd x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hRd : 0 < Rd) (hT : 0 < T)
    (hRight : H * (b * Rn - a * Rd) < Rd)
    (hR : x * Rd ≤ Rn * T) :
    H * (b * x - a * T) < T := by
  have hHb_nonneg : 0 ≤ H * b := Int.mul_nonneg (by omega) (by omega)
  have h1 : (H * b) * (x * Rd) ≤ (H * b) * (Rn * T) :=
    mul_le_mul_nonneg_left hR hHb_nonneg
  have h2 : (H * (b * Rn - a * Rd)) * T < Rd * T :=
    mul_lt_mul_pos_right hRight hT
  have hA := endpoint_lhs_expand H a b Rn Rd T
  have hB := endpoint_rhs_expand H a b x T Rd
  have hscaled : Rd * (H * (b * x - a * T)) < Rd * T := by omega
  exact Int.lt_of_mul_lt_mul_left hscaled (by omega)

/-- Endpoint coverage (two-sided to `intAbs`):
Testing the left endpoint lower bound and right endpoint upper bound covers every rational
`x / T ∈ [Ln / Ld, Rn / Rd]`. -/
theorem interval_abs_bound_of_endpoints {H a b Ln Ld Rn Rd x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hLd : 0 < Ld) (hRd : 0 < Rd) (hT : 0 < T)
    (hLeft : -Ld < H * (b * Ln - a * Ld))
    (hRight : H * (b * Rn - a * Rd) < Rd)
    (hL : Ln * T ≤ x * Ld) (hR : x * Rd ≤ Rn * T) :
    H * intAbs (b * x - a * T) < T := by
  have hlow := lower_bound_of_left_endpoint hH hb hLd hT hLeft hL
  have hhigh := upper_bound_of_right_endpoint hH hb hRd hT hRight hR
  exact (mul_intAbs_lt_iff_two_sided (by omega)).2 ⟨hlow, hhigh⟩

/-- Endpoint coverage (symmetric `intAbs` hypothesis on both endpoints):
If both endpoints `Ln / Ld` and `Rn / Rd` satisfy `H * |b * num - a * den| < den`,
then every rational `x / T ∈ [Ln / Ld, Rn / Rd]` satisfies `H * |b * x - a * T| < T`. -/
theorem interval_abs_bound_of_endpoints_abs {H a b Ln Ld Rn Rd x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hLd : 0 < Ld) (hRd : 0 < Rd) (hT : 0 < T)
    (hLeft : H * intAbs (b * Ln - a * Ld) < Ld)
    (hRight : H * intAbs (b * Rn - a * Rd) < Rd)
    (hL : Ln * T ≤ x * Ld) (hR : x * Rd ≤ Rn * T) :
    H * intAbs (b * x - a * T) < T := by
  have hLeft' : -Ld < H * (b * Ln - a * Ld) :=
    ((mul_intAbs_lt_iff_two_sided (by omega)).1 hLeft).1
  have hRight' : H * (b * Rn - a * Rd) < Rd :=
    ((mul_intAbs_lt_iff_two_sided (by omega)).1 hRight).2
  exact interval_abs_bound_of_endpoints hH hb hLd hRd hT hLeft' hRight' hL hR

/-- Interval denominator exclusion (one-sided endpoint checks):
If `0 < H < b`, `a * s + b * t = 1`, the left endpoint passes `-Ld < H * (b * Ln - a * Ld)`,
and the right endpoint passes `H * (b * Rn - a * Rd) < Rd`, then every rational
`x / T ∈ [Ln / Ld, Rn / Rd]` is excluded from having any denominator `1 ≤ v ≤ H`. -/
theorem exclude_denominators_on_interval {a b s t H Ln Ld Rn Rd : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1)
    (hLd : 0 < Ld) (hRd : 0 < Rd)
    (hLeft : -Ld < H * (b * Ln - a * Ld))
    (hRight : H * (b * Rn - a * Rd) < Rd) :
    ∀ x T : Int, 0 < T → Ln * T ≤ x * Ld → x * Rd ≤ Rn * T →
      ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T := by
  intro x T hT hL hR v z hv hvH
  have hb : 0 < b := by omega
  have happrox : H * intAbs (b * x - a * T) < T :=
    interval_abs_bound_of_endpoints hH hb hLd hRd hT hLeft hRight hL hR
  exact exclude_denominator_abs hv hvH hHb hT hbez happrox z

/-- Interval denominator exclusion (`intAbs` endpoint checks). -/
theorem exclude_denominators_on_interval_abs {a b s t H Ln Ld Rn Rd : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1)
    (hLd : 0 < Ld) (hRd : 0 < Rd)
    (hLeft : H * intAbs (b * Ln - a * Ld) < Ld)
    (hRight : H * intAbs (b * Rn - a * Rd) < Rd) :
    ∀ x T : Int, 0 < T → Ln * T ≤ x * Ld → x * Rd ≤ Rn * T →
      ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T := by
  have hLeft' : -Ld < H * (b * Ln - a * Ld) :=
    ((mul_intAbs_lt_iff_two_sided (by omega)).1 hLeft).1
  have hRight' : H * (b * Rn - a * Rd) < Rd :=
    ((mul_intAbs_lt_iff_two_sided (by omega)).1 hRight).2
  exact exclude_denominators_on_interval hH hHb hbez hLd hRd hLeft' hRight'

/-- Interval denominator exclusion (cross-multiplied endpoint checks):
Only checks `(H * a - 1) * Ld < H * b * Ln` at the left endpoint and
`H * b * Rn < (H * a + 1) * Rd` at the right endpoint. -/
theorem exclude_denominators_on_interval_cross {a b s t H Ln Ld Rn Rd : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1)
    (hLd : 0 < Ld) (hRd : 0 < Rd)
    (hLeft : (H * a - 1) * Ld < H * b * Ln)
    (hRight : H * b * Rn < (H * a + 1) * Rd) :
    ∀ x T : Int, 0 < T → Ln * T ≤ x * Ld → x * Rd ≤ Rn * T →
      ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T := by
  have hLeft' : -Ld < H * (b * Ln - a * Ld) := by
    have h1 : H * (b * Ln - a * Ld) = H * b * Ln - H * a * Ld := by
      calc
        H * (b * Ln - a * Ld) = H * (b * Ln) - H * (a * Ld) := Int.mul_sub _ _ _
        _ = H * b * Ln - H * a * Ld := by rw [← Int.mul_assoc H b Ln, ← Int.mul_assoc H a Ld]
    have h2 : (H * a - 1) * Ld = H * a * Ld - Ld := by
      calc
        (H * a - 1) * Ld = (H * a) * Ld - 1 * Ld := Int.sub_mul _ _ _
        _ = H * a * Ld - Ld := by rw [Int.one_mul]
    omega
  have hRight' : H * (b * Rn - a * Rd) < Rd := by
    have h1 : H * (b * Rn - a * Rd) = H * b * Rn - H * a * Rd := by
      calc
        H * (b * Rn - a * Rd) = H * (b * Rn) - H * (a * Rd) := Int.mul_sub _ _ _
        _ = H * b * Rn - H * a * Rd := by rw [← Int.mul_assoc H b Rn, ← Int.mul_assoc H a Rd]
    have h2 : (H * a + 1) * Rd = H * a * Rd + Rd := by
      calc
        (H * a + 1) * Rd = (H * a) * Rd + 1 * Rd := Int.add_mul _ _ _
        _ = H * a * Rd + Rd := by rw [Int.one_mul]
    omega
  exact exclude_denominators_on_interval hH hHb hbez hLd hRd hLeft' hRight'

/-- Direct interval exclusion: no rational `z / v` with `0 < v ≤ H` lies in `[Ln / Ld, Rn / Rd]`. -/
theorem no_small_denominator_in_interval {a b s t H Ln Ld Rn Rd : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1)
    (hLd : 0 < Ld) (hRd : 0 < Rd)
    (hLeft : -Ld < H * (b * Ln - a * Ld))
    (hRight : H * (b * Rn - a * Rd) < Rd) :
    ∀ v z : Int, 0 < v → v ≤ H → ¬ (Ln * v ≤ z * Ld ∧ z * Rd ≤ Rn * v) := by
  intro v z hv hvH ⟨hL, hR⟩
  have hne := exclude_denominators_on_interval hH hHb hbez hLd hRd hLeft hRight z v hv hL hR v z hv hvH
  exact hne (Int.mul_comm v z)

/-- Common-denominator specialization for fixed-scale certificates `[L / D, R / D]` (`D > 0`):
excludes all denominators `1 ≤ v ≤ H` for every rational `x / T` in `[L / D, R / D]`. -/
theorem exclude_denominators_on_common_scale_interval {a b s t H L R D : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1) (hD : 0 < D)
    (hLeft : -D < H * (b * L - a * D))
    (hRight : H * (b * R - a * D) < D) :
    ∀ x T : Int, 0 < T → L * T ≤ x * D → x * D ≤ R * T →
      ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T :=
  exclude_denominators_on_interval hH hHb hbez hD hD hLeft hRight

/-- Direct common-denominator specialization: no rational `z / v` with `0 < v ≤ H` lies in `[L / D, R / D]`. -/
theorem no_small_denominator_in_common_scale_interval {a b s t H L R D : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1) (hD : 0 < D)
    (hLeft : -D < H * (b * L - a * D))
    (hRight : H * (b * R - a * D) < D) :
    ∀ v z : Int, 0 < v → v ≤ H → ¬ (L * v ≤ z * D ∧ z * D ≤ R * v) :=
  no_small_denominator_in_interval hH hHb hbez hD hD hLeft hRight

/-- Open-interval left-endpoint transfer: non-strict left endpoint test `-Ld ≤ H * (b * Ln - a * Ld)`
suffices for every strictly interior rational `Ln / Ld < x / T` (`Ln * T < x * Ld`). -/
theorem lower_bound_of_left_endpoint_strict {H a b Ln Ld x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hLd : 0 < Ld) (hT : 0 < T)
    (hLeft : -Ld ≤ H * (b * Ln - a * Ld))
    (hL : Ln * T < x * Ld) :
    -T < H * (b * x - a * T) := by
  have hHb_pos : 0 < H * b := Int.mul_pos hH hb
  have h1 : (H * b) * (Ln * T) < (H * b) * (x * Ld) :=
    mul_lt_mul_pos_left hL hHb_pos
  have h2 : (-Ld) * T ≤ (H * (b * Ln - a * Ld)) * T :=
    mul_le_mul_nonneg_right hLeft (by omega)
  have hneg : Ld * (-T) = (-Ld) * T := by rw [Int.mul_neg, Int.neg_mul]
  have hA := endpoint_lhs_expand H a b Ln Ld T
  have hB := endpoint_rhs_expand H a b x T Ld
  have hscaled : Ld * (-T) < Ld * (H * (b * x - a * T)) := by omega
  exact Int.lt_of_mul_lt_mul_left hscaled (by omega)

/-- Open-interval right-endpoint transfer: non-strict right endpoint test `H * (b * Rn - a * Rd) ≤ Rd`
suffices for every strictly interior rational `x / T < Rn / Rd` (`x * Rd < Rn * T`). -/
theorem upper_bound_of_right_endpoint_strict {H a b Rn Rd x T : Int}
    (hH : 0 < H) (hb : 0 < b) (hRd : 0 < Rd) (hT : 0 < T)
    (hRight : H * (b * Rn - a * Rd) ≤ Rd)
    (hR : x * Rd < Rn * T) :
    H * (b * x - a * T) < T := by
  have hHb_pos : 0 < H * b := Int.mul_pos hH hb
  have h1 : (H * b) * (x * Rd) < (H * b) * (Rn * T) :=
    mul_lt_mul_pos_left hR hHb_pos
  have h2 : (H * (b * Rn - a * Rd)) * T ≤ Rd * T :=
    mul_le_mul_nonneg_right hRight (by omega)
  have hA := endpoint_lhs_expand H a b Rn Rd T
  have hB := endpoint_rhs_expand H a b x T Rd
  have hscaled : Rd * (H * (b * x - a * T)) < Rd * T := by omega
  exact Int.lt_of_mul_lt_mul_left hscaled (by omega)

/-- Open-interval denominator exclusion: non-strict endpoint bounds `-Ld ≤ H * (b * Ln - a * Ld)`
and `H * (b * Rn - a * Rd) ≤ Rd` still exclude all denominators `1 ≤ v ≤ H` for every strictly
interior rational `x / T ∈ (Ln / Ld, Rn / Rd)`. -/
theorem exclude_denominators_on_open_interval {a b s t H Ln Ld Rn Rd : Int}
    (hH : 0 < H) (hHb : H < b) (hbez : a * s + b * t = 1)
    (hLd : 0 < Ld) (hRd : 0 < Rd)
    (hLeft : -Ld ≤ H * (b * Ln - a * Ld))
    (hRight : H * (b * Rn - a * Rd) ≤ Rd) :
    ∀ x T : Int, 0 < T → Ln * T < x * Ld → x * Rd < Rn * T →
      ∀ v z : Int, 0 < v → v ≤ H → v * x ≠ z * T := by
  intro x T hT hL hR v z hv hvH
  have hb : 0 < b := by omega
  have hlow := lower_bound_of_left_endpoint_strict hH hb hLd hT hLeft hL
  have hhigh := upper_bound_of_right_endpoint_strict hH hb hRd hT hRight hR
  exact exclude_denominator_two_sided hv hvH hHb hT hbez hlow hhigh z


/-!
## 5. Concrete Certificate Sanity Check for an Interval Enclosing `π + e`

Using `π + e = 5.859874482048838... ∈ [5859874 / 1000000, 5859875 / 1000000]`
and its continued-fraction convergent `a / b = 920 / 157` with Bézout identity
`920 * (-50) + 157 * 293 = 1`, we immediately exclude all denominators `1 ≤ v ≤ 156`
for every rational number inside `[5859874 / 1000000, 5859875 / 1000000]`.
-/

theorem example_pi_add_e_interval_denom_gt_156 :
    ∀ v z : Int, 0 < v → v ≤ 156 →
      ¬ (5859874 * v ≤ z * 1000000 ∧ z * 1000000 ≤ 5859875 * v) :=
  no_small_denominator_in_common_scale_interval
    (a := 920) (b := 157) (s := -50) (t := 293) (H := 156)
    (L := 5859874) (R := 5859875) (D := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Paie.Denominator
