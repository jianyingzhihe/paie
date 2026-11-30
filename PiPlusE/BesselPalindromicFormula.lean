/-
Copyright (c) 2026. All rights reserved.
Module 7: `PiPlusE.BesselPalindromicFormula`

Formalizes Theorem 15 (Exact Bivariate Grid / Frobenius Coin Identity) &
Fixed Theorem 16 Part A (Palindromic Falling-Product Formula + Mod `lcm(j-2, j+3)` Congruence):
1. Palindromic falling-product identity for ALL `j : Nat` and `k ≤ j`:
   - `palProd j k = ∏_{m=0}^{k-1} (j * (j + 1) - m * (m + 1))`
   - `palProd j k = fact (j + k) / fact (j - k)` and `fact k ∣ palProd j k`
   - `besselP j = ∑_{k=0}^j (palProd j k / fact k)`
   - `(-1)^j * besselQ j = ∑_{k=0}^j (-1)^k * (palProd j k / fact k)`
2. **Fixed Theorem 16 Congruence** (resolving the `j ≡ 2 (mod 5)` obstruction where
   `gcd(j - 2, j + 3) = 5`): for ALL `j ≥ 3`:
   - `((j - 2 : Nat) : Int) ∣ (besselQ j - (-1 : Int)^j * 7)`
   - `((j + 3 : Nat) : Int) ∣ (besselQ j - (-1 : Int)^j * 7)`
   - `((Nat.lcm (j - 2) (j + 3) : Nat) : Int) ∣ (besselQ j - (-1 : Int)^j * 7)`
3. **Theorem 15 Exact Bivariate Grid Identity**:
   With `bivarR j B A a b := B * (b * besselP j - a * besselQ j) + b * besselQ j * A`,
   for ALL `j : Nat` and ALL `B, A, a, b : Int`:
   `(-1 : Int)^j * bivarR (j + 1) B A a b * besselQ j
     + (-1 : Int)^(j + 1) * bivarR j B A a b * besselQ (j + 1) = 2 * b * B`.
-/

import PiPlusE.BesselMonodromy
import PiPlusE.HermiteDivisibility

namespace PiPlusE.BesselPalindromicFormula

open PiPlusE.BesselMonodromy
open PiPlusE.HermiteDivisibility (fact_dvd_fact)

/-! ### 1. Exact Palindromic Falling-Product Formula -/

/-- Palindromic product `palProd j k = ∏_{m=0}^{k-1} (j * (j + 1) - m * (m + 1))`. -/
def palProd (j : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => palProd j k * (j * (j + 1) - k * (k + 1))

private theorem sq_diff_factor (j k : Nat) (hk : k < j) :
    j * (j + 1) - k * (k + 1) = (j - k) * (j + k + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, j = k + d + 1 := ⟨j - k - 1, by omega⟩
  subst hd
  have h1 : (k + d + 1) * (k + d + 1 + 1) = k * (k + 1) + (d + 1) * (2 * k + d + 2) := by
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : d * k = k * d := Nat.mul_comm d k
    have t2 : d * (2 * k) = 2 * (k * d) := by ac_rfl
    have t3 : k * d + d * k = 2 * (k * d) := by rw [t1]; omega
    rw [t1, t2]
    omega
  have h2 : k + d + 1 - k = d + 1 := by omega
  have h3 : k + d + 1 + k + 1 = 2 * k + d + 2 := by omega
  rw [h1, h2, h3, Nat.add_sub_cancel_left]

/-- Core identity: `palProd j k * fact (j - k) = fact (j + k)` for all `k ≤ j`. -/
theorem palProd_mul_fact (j k : Nat) (hk : k ≤ j) :
    palProd j k * fact (j - k) = fact (j + k) := by
  induction k with
  | zero => simp [palProd]
  | succ k ih =>
    simp only [palProd]
    rw [sq_diff_factor j k (by omega)]
    have hsub : j - k = (j - (k + 1)) + 1 := by omega
    have hfact_sub : fact (j - k) = (j - k) * fact (j - (k + 1)) := by
      conv => lhs; rw [hsub]
      simp only [fact]
      rw [← hsub]
    have hfact_add : fact (j + (k + 1)) = (j + k + 1) * fact (j + k) := rfl
    rw [hfact_add, ← ih (by omega), hfact_sub]
    ac_rfl

/-- Exact factorial quotient identity: `palProd j k = (j + k)! / (j - k)!` for all `k ≤ j`. -/
theorem palProd_eq_fact_div (j k : Nat) (hk : k ≤ j) :
    palProd j k = fact (j + k) / fact (j - k) := by
  rw [← palProd_mul_fact j k hk]
  exact (Nat.mul_div_cancel _ (fact_pos _)).symm

/-- Exact divisibility: `k! ∣ palProd j k` and `palProd j k / k! = besselCoeff j k` for `k ≤ j`. -/
theorem palProd_eq_besselCoeff_mul_fact (j k : Nat) (hk : k ≤ j) :
    palProd j k = besselCoeff j k * fact k := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos (j - k))
  rw [palProd_mul_fact j k hk]
  have hb := besselCoeff_mul_fact j k hk
  rw [← hb]; ac_rfl

theorem fact_dvd_palProd (j k : Nat) (hk : k ≤ j) : fact k ∣ palProd j k :=
  ⟨besselCoeff j k, by rw [palProd_eq_besselCoeff_mul_fact j k hk, Nat.mul_comm]⟩

theorem palProd_div_fact_eq_besselCoeff (j k : Nat) (hk : k ≤ j) :
    palProd j k / fact k = besselCoeff j k := by
  rw [palProd_eq_besselCoeff_mul_fact j k hk]
  exact Nat.mul_div_cancel _ (fact_pos k)

private theorem sumUpTo_congr' {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k ≤ n → f k = g k) : sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]

/-- Palindromic closed-form formula for `besselP`:
    `besselP j = ∑_{k=0}^j (∏_{m < k} (j*(j+1) - m*(m+1))) / k!`. -/
theorem besselP_palindromic_formula (j : Nat) :
    besselP j = sumUpTo j (fun k => ((palProd j k / fact k : Nat) : Int)) := by
  rw [besselP_eq_sum]
  unfold besselPSum
  apply sumUpTo_congr'
  intro k hk
  rw [palProd_div_fact_eq_besselCoeff j k hk]

private theorem neg_one_pow_mul_sub (j k : Nat) (hk : k ≤ j) :
    (-1 : Int) ^ j * (-1 : Int) ^ (j - k) = (-1 : Int) ^ k := by
  have heven : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, ih]; decide
  have hpow_add : ∀ a b : Nat, (-1 : Int) ^ (a + b) = (-1 : Int) ^ a * (-1 : Int) ^ b := by
    intro a b
    induction b with
    | zero => simp [Int.pow_zero]
    | succ b ih =>
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]
  have hsum : j + (j - k) + k = 2 * j := by omega
  have h1 : ((-1 : Int) ^ j * (-1 : Int) ^ (j - k)) * (-1 : Int) ^ k = 1 := by
    rw [← hpow_add, ← hpow_add, hsum, heven j]
  rcases neg_one_pow_cases j with h | h <;>
    rcases neg_one_pow_cases (j - k) with h2 | h2 <;>
    rcases neg_one_pow_cases k with h3 | h3 <;>
    simp_all

/-- Palindromic closed-form formula for `besselQ`:
    `(-1)^j * besselQ j = ∑_{k=0}^j (-1)^k * (∏_{m < k} (j*(j+1) - m*(m+1))) / k!`. -/
theorem besselQ_palindromic_formula (j : Nat) :
    (-1 : Int) ^ j * besselQ j
    = sumUpTo j (fun k => (-1 : Int) ^ k * ((palProd j k / fact k : Nat) : Int)) := by
  rw [besselQ_eq_sum]
  unfold besselQSum
  rw [← sumUpTo_mul_left]
  apply sumUpTo_congr'
  intro k hk
  rw [palProd_div_fact_eq_besselCoeff j k hk, ← Int.mul_assoc, neg_one_pow_mul_sub j k hk]

/-! ### 2. Fixed Theorem 16 Part A: Congruences mod `j - 2`, `j + 3`, and `lcm(j - 2, j + 3)` -/

private theorem dvd_besselCoeff_sub_two (j k : Nat) (hk : 3 ≤ k) : (j - 2) ∣ besselCoeff j k := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k2 =>
      cases k2 with
      | zero => omega
      | succ k3 =>
        simp only [besselCoeff, fallFact]
        have hsub : j - 1 - 1 = j - 2 := by omega
        rw [hsub]
        exact ⟨choose (j + (k3 + 3)) (k3 + 3) * j * (j - 1) * fallFact (j - 2 - 1) k3, by ac_rfl⟩

private theorem dvd_besselCoeff_add_three (j k : Nat) (hk : 3 ≤ k) : (j + 3) ∣ besselCoeff j k := by
  by_cases hkj : k ≤ j
  · rw [besselCoeff_eq_choose_rise j k hkj]
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        cases k2 with
        | zero => omega
        | succ k3 =>
          simp only [riseFact]
          exact ⟨choose j (k3 + 3) * (j + 1) * (j + 2) * riseFact (j + 4) k3, by ac_rfl⟩
  · rw [besselCoeff_eq_zero_of_lt (by omega)]
    exact Nat.dvd_zero _

private theorem besselCoeff_two_right (j : Nat) (hj : 2 ≤ j) :
    2 * besselCoeff j 2 = j * (j + 1) * (j * (j + 1) - 2) := by
  have h := palProd_eq_besselCoeff_mul_fact j 2 hj
  have hf2 : fact 2 = 2 := rfl
  have hp2 : palProd j 2 = j * (j + 1) * (j * (j + 1) - 2) := by
    simp [palProd]
  rw [hf2, hp2] at h
  omega

/-- Exact identity for the first three terms (`k = 0, 1, 2`) of `(-1)^j * besselQ j - 7`:
    `1 - c(j, 1) + c(j, 2) - 7 = (j - 2) * (j + 3) * (j * (j + 1) / 2 + 1)`. -/
private theorem first_three_terms_factor (j : Nat) (hj : 3 ≤ j) :
    (1 : Int) - (besselCoeff j 1 : Int) + (besselCoeff j 2 : Int) - 7
    = ((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1) := by
  have h2 := besselCoeff_two_right j (by omega)
  have h1 := besselCoeff_one_right j
  -- Prove the doubled equality in Int and cancel 2!
  have heven : 2 ∣ j * (j + 1) := by
    by_cases hmod : j % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨t, ht⟩
      exact ⟨t * (j + 1), by rw [ht]; ac_rfl⟩
    · have hmod1 : (j + 1) % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hmod1 with ⟨t, ht⟩
      exact ⟨j * t, by rw [ht]; ac_rfl⟩
  have hhalf : 2 * (j * (j + 1) / 2) = j * (j + 1) := Nat.mul_div_cancel' heven
  have hnat_id :
      2 * (besselCoeff j 2)
      = 2 * (besselCoeff j 1) + 12 + (j - 2) * (j + 3) * (j * (j + 1) + 2) := by
    obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    subst hm
    rw [h2, h1]
    have hsub1 : (m + 3) * (m + 3 + 1) - 2 = m * m + 7 * m + 10 := by
      have : (m + 3) * (m + 3 + 1) = m * m + 7 * m + 12 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    rw [hsub1, hsub2]
    -- Both sides are degree-4 polynomials in m; verify by expansion!
    have hL : (m + 3) * (m + 4) * (m * m + 7 * m + 10)
        = (m * m) * (m * m) + 14 * (m * m * m) + 71 * (m * m) + 154 * m + 120 := by
      have e1 : (m + 3) * (m + 4) = m * m + 7 * m + 12 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      rw [e1]
      simp only [Nat.add_mul, Nat.mul_add]
      have c1 : m * m * (7 * m) = 7 * (m * m * m) := by ac_rfl
      have c2 : 7 * m * (m * m) = 7 * (m * m * m) := by ac_rfl
      have c3 : 7 * m * (7 * m) = 49 * (m * m) := by
        calc 7 * m * (7 * m) = (7 * 7) * (m * m) := by ac_rfl
          _ = 49 * (m * m) := rfl
      have c4 : m * m * 10 = 10 * (m * m) := Nat.mul_comm _ _
      have c5 : 12 * (m * m) = 12 * (m * m) := rfl
      rw [c1, c2, c3, c4]; omega
    have hR : 2 * ((m + 3 + 1) * (m + 3)) + 12 + (m + 1) * (m + 3 + 3) * ((m + 3) * (m + 3 + 1) + 2)
        = (m * m) * (m * m) + 14 * (m * m * m) + 71 * (m * m) + 154 * m + 120 := by
      have e1 : (m + 3 + 1) * (m + 3) = m * m + 7 * m + 12 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      have e2 : (m + 1) * (m + 3 + 3) = m * m + 7 * m + 6 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      have e3 : (m + 3) * (m + 3 + 1) + 2 = m * m + 7 * m + 14 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      rw [e1, e2, e3]
      simp only [Nat.add_mul, Nat.mul_add]
      have c1 : m * m * (7 * m) = 7 * (m * m * m) := by ac_rfl
      have c2 : 7 * m * (m * m) = 7 * (m * m * m) := by ac_rfl
      have c3 : 7 * m * (7 * m) = 49 * (m * m) := by
        calc 7 * m * (7 * m) = (7 * 7) * (m * m) := by ac_rfl
          _ = 49 * (m * m) := rfl
      have c4 : m * m * 14 = 14 * (m * m) := Nat.mul_comm _ _
      rw [c1, c2, c3, c4]; omega
    rw [hL, hR]
  -- Now cancel the factor of 2 in Int!
  have hcast :
      (2 : Int) * ((1 : Int) - (besselCoeff j 1 : Int) + (besselCoeff j 2 : Int) - 7)
      = (2 : Int) * (((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1)) := by
    have hnat_int :
        (2 : Int) * (besselCoeff j 2 : Int)
        = (2 : Int) * (besselCoeff j 1 : Int) + 12
          + ((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) : Nat) : Int) + 2) := by
      have := congrArg (fun x : Nat => (x : Int)) hnat_id
      simpa [Int.ofNat_add, Int.ofNat_mul] using this
    have hhalf_int : (2 : Int) * ((j * (j + 1) / 2 : Nat) : Int) = ((j * (j + 1) : Nat) : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hhalf
      simpa [Int.ofNat_mul] using this
    have hR2 :
        (2 : Int) * (((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1))
        = ((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) : Nat) : Int) + 2) := by
      rw [← hhalf_int, Int.mul_comm (2 : Int), Int.mul_assoc, Int.mul_comm _ (2 : Int),
          Int.mul_add, Int.mul_one]
    rw [hR2]
    omega
  omega

private theorem besselQ_split_three (j : Nat) (hj : 3 ≤ j) :
    (-1 : Int) ^ j * besselQ j - 7
    = ((j - 2 : Nat) : Int) * ((j + 3 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1)
      + sumUpTo (j - 3) (fun t => (-1 : Int) ^ (t + 3) * (besselCoeff j (t + 3) : Int)) := by
  have hj_eq : j = (j - 3) + 3 := by omega
  rw [besselQ_palindromic_formula j]
  have hsum :
      sumUpTo j (fun k => (-1 : Int) ^ k * ((palProd j k / fact k : Nat) : Int))
      = sumUpTo j (fun k => (-1 : Int) ^ k * (besselCoeff j k : Int)) :=
    sumUpTo_congr' (fun k hk => by rw [palProd_div_fact_eq_besselCoeff j k hk])
  rw [hsum]
  have hshift3 : ∀ (f : Nat → Int),
      sumUpTo j f = f 0 + f 1 + f 2 + sumUpTo (j - 3) (fun t => f (t + 3)) := by
    intro f
    have h1 : sumUpTo j f = sumUpTo ((j - 3) + 3) f := by rw [← hj_eq]
    rw [h1, sumUpTo_shift ((j - 3) + 2), sumUpTo_shift ((j - 3) + 1), sumUpTo_shift (j - 3)]
    have htail :
        sumUpTo (j - 3) (fun k => f (k + 1 + 1 + 1)) = sumUpTo (j - 3) (fun t => f (t + 3)) := rfl
    rw [htail]
    have h01 : (0 : Nat) + 1 = 1 := rfl
    have h11 : (0 : Nat) + 1 + 1 = 2 := rfl
    rw [h11, h01]
    omega
  rw [hshift3]
  have h0 : (-1 : Int) ^ 0 * (besselCoeff j 0 : Int) = 1 := by simp [besselCoeff_zero_right]
  have h1 : (-1 : Int) ^ 1 * (besselCoeff j 1 : Int) = -(besselCoeff j 1 : Int) := by
    have : (-1 : Int) ^ 1 = -1 := rfl
    rw [this]; omega
  have h2 : (-1 : Int) ^ 2 * (besselCoeff j 2 : Int) = (besselCoeff j 2 : Int) := by
    have : (-1 : Int) ^ 2 = 1 := rfl
    rw [this, Int.one_mul]
  rw [h0, h1, h2]
  have hfirst := first_three_terms_factor j hj
  omega

private theorem dvd_signed_of_dvd_mul_sign {d x c : Int} {j : Nat}
    (h : d ∣ ((-1 : Int) ^ j * x - c)) : d ∣ (x - (-1 : Int) ^ j * c) := by
  have h1 := int_dvd_mul_right ((-1 : Int) ^ j) h
  have hrew : (-1 : Int) ^ j * ((-1 : Int) ^ j * x - c) = x - (-1 : Int) ^ j * c := by
    rw [Int.mul_sub, ← Int.mul_assoc, neg_one_pow_sq, Int.one_mul]
  rw [hrew] at h1
  exact h1

/-- **Fixed Theorem 16 Part A (Factor `j - 2`)**:
    For ALL `j ≥ 3`, `(j - 2) ∣ (besselQ j - (-1)^j * 7)`. -/
theorem besselQ_congr_seven_mod_sub_two (j : Nat) (hj : 3 ≤ j) :
    ((j - 2 : Nat) : Int) ∣ (besselQ j - (-1 : Int) ^ j * 7) := by
  apply dvd_signed_of_dvd_mul_sign
  rw [besselQ_split_three j hj]
  apply Int.dvd_add
  · exact ⟨((j + 3 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1), by rw [Int.mul_assoc]⟩
  · apply sumUpTo_dvd
    intro t _
    exact int_dvd_mul_right _ (Int.ofNat_dvd.mpr (dvd_besselCoeff_sub_two j (t + 3) (by omega)))

/-- **Fixed Theorem 16 Part A (Factor `j + 3`)**:
    For ALL `j ≥ 3`, `(j + 3) ∣ (besselQ j - (-1)^j * 7)`. -/
theorem besselQ_congr_seven_mod_add_three (j : Nat) (hj : 3 ≤ j) :
    ((j + 3 : Nat) : Int) ∣ (besselQ j - (-1 : Int) ^ j * 7) := by
  apply dvd_signed_of_dvd_mul_sign
  rw [besselQ_split_three j hj]
  apply Int.dvd_add
  · refine ⟨((j - 2 : Nat) : Int) * (((j * (j + 1) / 2 : Nat) : Int) + 1), ?_⟩
    rw [← Int.mul_assoc, Int.mul_comm ((j + 3 : Nat) : Int) ((j - 2 : Nat) : Int), Int.mul_assoc]
  · apply sumUpTo_dvd
    intro t _
    exact int_dvd_mul_right _ (Int.ofNat_dvd.mpr (dvd_besselCoeff_add_three j (t + 3) (by omega)))

/-- **Fixed Theorem 16 Part A (Exact LCM Congruence)**:
    For ALL `j ≥ 3`, `lcm(j - 2, j + 3) ∣ (besselQ j - (-1)^j * 7)`.
    (Resolving the `j ≡ 2 (mod 5)` obstruction where `gcd(j - 2, j + 3) = 5` and
    `(j - 2) * (j + 3)` fails, e.g. at `j = 7` where `lcm(5, 10) = 10 ∣ 10391030` while `50 ∤ 10391030`.) -/
theorem besselQ_congr_seven_mod_lcm (j : Nat) (hj : 3 ≤ j) :
    ((Nat.lcm (j - 2) (j + 3) : Nat) : Int) ∣ (besselQ j - (-1 : Int) ^ j * 7) := by
  have h1 : (j - 2) ∣ (besselQ j - (-1 : Int) ^ j * 7).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (besselQ_congr_seven_mod_sub_two j hj)
    simpa only [Int.natAbs_ofNat] using this
  have h2 : (j + 3) ∣ (besselQ j - (-1 : Int) ^ j * 7).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (besselQ_congr_seven_mod_add_three j hj)
    simpa only [Int.natAbs_ofNat] using this
  have hlcm : Nat.lcm (j - 2) (j + 3) ∣ (besselQ j - (-1 : Int) ^ j * 7).natAbs :=
    Nat.lcm_dvd h1 h2
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_ofNat] using hlcm)

/-! ### 3. Theorem 15: Exact Bivariate Grid / Frobenius Coin Identity -/

/-- Bivariate grid linear form `R_j(B, A, a, b) = B * (b * P_j - a * Q_j) + b * Q_j * A`. -/
def bivarR (j : Nat) (B A a b : Int) : Int :=
  B * (b * besselP j - a * besselQ j) + b * besselQ j * A

/-- **Theorem 15 (Exact Bivariate Grid / Frobenius Coin Identity)**:
    For ALL `j : Nat` and ALL `B, A, a, b : Int`:
    `(-1)^j * R_{j+1} * Q_j + (-1)^{j+1} * R_j * Q_{j+1} = 2 * b * B`. -/
theorem bivarR_frobenius_identity (j : Nat) (B A a b : Int) :
    (-1 : Int) ^ j * bivarR (j + 1) B A a b * besselQ j
    + (-1 : Int) ^ (j + 1) * bivarR j B A a b * besselQ (j + 1)
    = 2 * b * B := by
  have hpow : (-1 : Int) ^ (j + 1) = -((-1 : Int) ^ j) := by
    rw [Int.pow_succ]; omega
  rw [hpow]
  have hfactor :
      (-1 : Int) ^ j * bivarR (j + 1) B A a b * besselQ j
      + -((-1 : Int) ^ j) * bivarR j B A a b * besselQ (j + 1)
      = (-1 : Int) ^ j * (bivarR (j + 1) B A a b * besselQ j - bivarR j B A a b * besselQ (j + 1)) := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
    omega
  rw [hfactor]
  have hdiff :
      bivarR (j + 1) B A a b * besselQ j - bivarR j B A a b * besselQ (j + 1)
      = b * B * (besselP (j + 1) * besselQ j - besselP j * besselQ (j + 1)) := by
    unfold bivarR
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have c1 : B * (b * besselP (j + 1)) * besselQ j = b * B * (besselP (j + 1) * besselQ j) := by
      rw [← Int.mul_assoc, Int.mul_comm B b, Int.mul_assoc (b * B)]
    have c2 : B * (b * besselP j) * besselQ (j + 1) = b * B * (besselP j * besselQ (j + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm B b, Int.mul_assoc (b * B)]
    have c3 : B * (a * besselQ (j + 1)) * besselQ j = B * (a * besselQ j) * besselQ (j + 1) := by
      rw [Int.mul_assoc B, Int.mul_assoc B, Int.mul_assoc a, Int.mul_assoc a, Int.mul_comm (besselQ (j + 1))]
    have c4 : b * besselQ (j + 1) * A * besselQ j = b * besselQ j * A * besselQ (j + 1) := by
      simp only [Int.mul_assoc]
      congr 1
      calc besselQ (j + 1) * (A * besselQ j)
          = besselQ (j + 1) * (besselQ j * A) := by rw [Int.mul_comm A (besselQ j)]
        _ = besselQ j * (besselQ (j + 1) * A) := by
              rw [← Int.mul_assoc, Int.mul_comm (besselQ (j + 1)) (besselQ j), Int.mul_assoc]
        _ = besselQ j * (A * besselQ (j + 1)) := by rw [Int.mul_comm (besselQ (j + 1)) A]
    rw [c1, c2, c3, c4]
    omega
  rw [hdiff, bessel_det j]
  have hfin : (-1 : Int) ^ j * (b * B * (2 * (-1 : Int) ^ j))
      = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * b * B) := by
    calc (-1 : Int) ^ j * (b * B * (2 * (-1 : Int) ^ j))
        = (-1 : Int) ^ j * (2 * (-1 : Int) ^ j * (b * B)) := by rw [Int.mul_comm (b * B)]
      _ = (-1 : Int) ^ j * ((-1 : Int) ^ j * (2 * (b * B))) := by
            congr 1; rw [Int.mul_comm 2, Int.mul_assoc]
      _ = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * b * B) := by
            rw [← Int.mul_assoc ((-1 : Int) ^ j), Int.mul_assoc 2 b B]
  rw [hfin, neg_one_pow_sq, Int.one_mul]

end PiPlusE.BesselPalindromicFormula
