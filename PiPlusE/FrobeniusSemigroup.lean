/-
Copyright (c) 2026. All rights reserved.
Module 2: `PiPlusE.FrobeniusSemigroup`

Formalizes:
- Theorem 4 Core:
  1. Exact Cramer identity and uniqueness solving `x * Q_j + y * Q_{j+1} = 2 * B` and
     `x * P_j + y * P_{j+1} = 2 * z` uniquely in `Int`.
  2. Parity cancellation: `x' * Q_j + y' * Q_{j+1} = 2 * B` implies `2 ∣ (x' + y')` and
     `2 ∣ (x' * P_j + y' * P_{j+1})`.
  3. Nested Frobenius Coin Semigroup `InSemigroup j M`: monotonicity `InSemigroup (j+1) M → InSemigroup j M`,
     exact membership characterization `InSemigroup j M ↔ 0 ≤ y0` (for `0 ≤ x0 < Q_{j+1}`),
     and the single-bit non-membership criterion `x0 * Q_j > M → ¬ InSemigroup j M`.
- Fixed Record 154 Theorem 1:
  Pure integer modular recovery theorem for consecutive convergents `(p_k, q_k), (p_{k+1}, q_{k+1})`
  of `N / L`, proved uniformly for BOTH `q_k = 1` (resolving the `2 * d_{k+1} > 1/2` gap at
  `q_k = 1, q_{k+1} = 2`, e.g. `N = 101, L = 302`) and `q_k ≥ 2` via exact cross-multiplication.
-/

import PiPlusE.BesselMonodromy

namespace PiPlusE.FrobeniusSemigroup

open PiPlusE.BesselMonodromy

/-! ### 1. Exact Cramer Identity & Uniqueness -/

/-- Exact Cramer `x`-solution for `x * Q_j + y * Q_{j+1} = 2 * B`, `x * P_j + y * P_{j+1} = 2 * z`. -/
def cramerX (j : Nat) (B z : Int) : Int :=
  (-1 : Int) ^ j * (B * besselP (j + 1) - z * besselQ (j + 1))

/-- Exact Cramer `y`-solution for `x * Q_j + y * Q_{j+1} = 2 * B`, `x * P_j + y * P_{j+1} = 2 * z`. -/
def cramerY (j : Nat) (B z : Int) : Int :=
  (-1 : Int) ^ j * (z * besselQ j - B * besselP j)

theorem cramer_eq_Q (j : Nat) (B z : Int) :
    cramerX j B z * besselQ j + cramerY j B z * besselQ (j + 1) = 2 * B := by
  unfold cramerX cramerY
  have h1 :
      ((-1 : Int) ^ j * (B * besselP (j + 1) - z * besselQ (j + 1))) * besselQ j
        + ((-1 : Int) ^ j * (z * besselQ j - B * besselP j)) * besselQ (j + 1)
      = (-1 : Int) ^ j * (B * (besselP (j + 1) * besselQ j - besselP j * besselQ (j + 1))) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
    congr 1
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have c1 : B * besselP (j + 1) * besselQ j = B * (besselP (j + 1) * besselQ j) := Int.mul_assoc _ _ _
    have c2 : B * besselP j * besselQ (j + 1) = B * (besselP j * besselQ (j + 1)) := Int.mul_assoc _ _ _
    have c3 : z * besselQ (j + 1) * besselQ j = z * besselQ j * besselQ (j + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (besselQ (j + 1)), ← Int.mul_assoc]
    rw [c1, c2, c3]
    omega
  rw [h1, bessel_det j]
  have h2 : (-1 : Int) ^ j * (B * (2 * (-1 : Int) ^ j))
      = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * B) := by
    calc (-1 : Int) ^ j * (B * (2 * (-1 : Int) ^ j))
        = (-1 : Int) ^ j * (2 * (-1 : Int) ^ j * B) := by rw [Int.mul_comm B]
      _ = (-1 : Int) ^ j * ((-1 : Int) ^ j * (2 * B)) := by
            congr 1; rw [Int.mul_comm 2, Int.mul_assoc]
      _ = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * B) := by rw [Int.mul_assoc]
  rw [h2, neg_one_pow_sq, Int.one_mul]

theorem cramer_eq_P (j : Nat) (B z : Int) :
    cramerX j B z * besselP j + cramerY j B z * besselP (j + 1) = 2 * z := by
  unfold cramerX cramerY
  have h1 :
      ((-1 : Int) ^ j * (B * besselP (j + 1) - z * besselQ (j + 1))) * besselP j
        + ((-1 : Int) ^ j * (z * besselQ j - B * besselP j)) * besselP (j + 1)
      = (-1 : Int) ^ j * (z * (besselP (j + 1) * besselQ j - besselP j * besselQ (j + 1))) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
    congr 1
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have c1 : B * besselP (j + 1) * besselP j = B * besselP j * besselP (j + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (besselP (j + 1)), ← Int.mul_assoc]
    have c2 : z * besselQ (j + 1) * besselP j = z * (besselP j * besselQ (j + 1)) := by
      rw [Int.mul_assoc, Int.mul_comm (besselQ (j + 1))]
    have c3 : z * besselQ j * besselP (j + 1) = z * (besselP (j + 1) * besselQ j) := by
      rw [Int.mul_assoc, Int.mul_comm (besselQ j)]
    rw [c1, c2, c3]
    omega
  rw [h1, bessel_det j]
  have h2 : (-1 : Int) ^ j * (z * (2 * (-1 : Int) ^ j))
      = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * z) := by
    calc (-1 : Int) ^ j * (z * (2 * (-1 : Int) ^ j))
        = (-1 : Int) ^ j * (2 * (-1 : Int) ^ j * z) := by rw [Int.mul_comm z]
      _ = (-1 : Int) ^ j * ((-1 : Int) ^ j * (2 * z)) := by
            congr 1; rw [Int.mul_comm 2, Int.mul_assoc]
      _ = ((-1 : Int) ^ j * (-1 : Int) ^ j) * (2 * z) := by rw [Int.mul_assoc]
  rw [h2, neg_one_pow_sq, Int.one_mul]

/-- Uniqueness of the integer Cramer solution `(x, y)`. -/
theorem cramer_unique (j : Nat) (B z x y : Int)
    (hQ : x * besselQ j + y * besselQ (j + 1) = 2 * B)
    (hP : x * besselP j + y * besselP (j + 1) = 2 * z) :
    x = cramerX j B z ∧ y = cramerY j B z := by
  have hxQ : (x - cramerX j B z) * besselQ j + (y - cramerY j B z) * besselQ (j + 1) = 0 := by
    rw [Int.sub_mul, Int.sub_mul]
    have := cramer_eq_Q j B z
    omega
  have hxP : (x - cramerX j B z) * besselP j + (y - cramerY j B z) * besselP (j + 1) = 0 := by
    rw [Int.sub_mul, Int.sub_mul]
    have := cramer_eq_P j B z
    omega
  let dx := x - cramerX j B z
  let dy := y - cramerY j B z
  have hdx_det : dx * (besselP (j + 1) * besselQ j - besselP j * besselQ (j + 1)) = 0 := by
    have e1 : (dx * besselQ j + dy * besselQ (j + 1)) * besselP (j + 1) = 0 := by
      rw [hxQ, Int.zero_mul]
    have e2 : (dx * besselP j + dy * besselP (j + 1)) * besselQ (j + 1) = 0 := by
      rw [hxP, Int.zero_mul]
    rw [Int.add_mul] at e1 e2
    have hc : dy * besselQ (j + 1) * besselP (j + 1) = dy * besselP (j + 1) * besselQ (j + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (besselQ (j + 1)), ← Int.mul_assoc]
    have hdiff : dx * besselQ j * besselP (j + 1) - dx * besselP j * besselQ (j + 1) = 0 := by
      rw [hc] at e1; omega
    rw [Int.mul_sub]
    have c1 : dx * (besselP (j + 1) * besselQ j) = dx * besselQ j * besselP (j + 1) := by
      rw [Int.mul_comm (besselP (j + 1)), ← Int.mul_assoc]
    have c2 : dx * (besselP j * besselQ (j + 1)) = dx * besselP j * besselQ (j + 1) := by
      rw [← Int.mul_assoc]
    rw [c1, c2]
    exact hdiff
  have hdy_det : dy * (besselP (j + 1) * besselQ j - besselP j * besselQ (j + 1)) = 0 := by
    have e1 : (dx * besselP j + dy * besselP (j + 1)) * besselQ j = 0 := by
      rw [hxP, Int.zero_mul]
    have e2 : (dx * besselQ j + dy * besselQ (j + 1)) * besselP j = 0 := by
      rw [hxQ, Int.zero_mul]
    rw [Int.add_mul] at e1 e2
    have hc : dx * besselP j * besselQ j = dx * besselQ j * besselP j := by
      rw [Int.mul_assoc, Int.mul_comm (besselP j), ← Int.mul_assoc]
    have hdiff : dy * besselP (j + 1) * besselQ j - dy * besselQ (j + 1) * besselP j = 0 := by
      rw [hc] at e1; omega
    rw [Int.mul_sub]
    have c1 : dy * (besselP (j + 1) * besselQ j) = dy * besselP (j + 1) * besselQ j := by
      rw [← Int.mul_assoc]
    have c2 : dy * (besselP j * besselQ (j + 1)) = dy * besselQ (j + 1) * besselP j := by
      rw [Int.mul_comm (besselP j), ← Int.mul_assoc]
    rw [c1, c2]
    exact hdiff
  rw [bessel_det j] at hdx_det hdy_det
  have hdet_ne : 2 * (-1 : Int) ^ j ≠ 0 := by
    rcases neg_one_pow_cases j with h | h <;> simp [h]
  have hdx0 : dx = 0 := by
    rcases Int.mul_eq_zero.mp hdx_det with h | h
    · exact h
    · exact absurd h hdet_ne
  have hdy0 : dy = 0 := by
    rcases Int.mul_eq_zero.mp hdy_det with h | h
    · exact h
    · exact absurd h hdet_ne
  exact ⟨by omega, by omega⟩

/-! ### 2. Parity Cancellation -/

private theorem int_mod_two_mul_odd {a b : Int} (hb : b % 2 = 1) : (a * b) % 2 = a % 2 := by
  have hb_eq : b = 2 * (b / 2) + 1 := by
    have := Int.ediv_add_emod b 2
    omega
  conv => lhs; rw [hb_eq]
  rw [Int.mul_add, Int.mul_one]
  have h2 : a * (2 * (b / 2)) = 2 * (a * (b / 2)) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  rw [h2]
  omega

/-- Parity cancellation: if `x' * Q_j + y' * Q_{j+1} = 2 * B`, then `2 ∣ (x' + y')` and
    `2 ∣ (x' * P_j + y' * P_{j+1})`. -/
theorem parity_cancellation (j : Nat) (B x' y' : Int)
    (hQ : x' * besselQ j + y' * besselQ (j + 1) = 2 * B) :
    (2 : Int) ∣ (x' + y') ∧ (2 : Int) ∣ (x' * besselP j + y' * besselP (j + 1)) := by
  have hQ1 := int_mod_two_mul_odd (a := x') (besselQ_mod_two j)
  have hQ2 := int_mod_two_mul_odd (a := y') (besselQ_mod_two (j + 1))
  have hP1 := int_mod_two_mul_odd (a := x') (besselP_mod_two j)
  have hP2 := int_mod_two_mul_odd (a := y') (besselP_mod_two (j + 1))
  have hsum_mod : (x' + y') % 2 = 0 := by
    have h2B : (x' * besselQ j + y' * besselQ (j + 1)) % 2 = 0 := by
      rw [hQ]; omega
    omega
  have hP_mod : (x' * besselP j + y' * besselP (j + 1)) % 2 = 0 := by
    omega
  exact ⟨Int.dvd_of_emod_eq_zero hsum_mod, Int.dvd_of_emod_eq_zero hP_mod⟩

theorem cramer_parity (j : Nat) (B z : Int) :
    (2 : Int) ∣ (cramerX j B z + cramerY j B z) :=
  (parity_cancellation j B (cramerX j B z) (cramerY j B z) (cramer_eq_Q j B z)).1

/-! ### 3. Nested Frobenius Coin Semigroup -/

/-- The Frobenius coin semigroup generated by `besselQ j` and `besselQ (j + 1)`. -/
def InSemigroup (j : Nat) (M : Int) : Prop :=
  ∃ x y : Nat, (x : Int) * besselQ j + (y : Int) * besselQ (j + 1) = M

/-- Nested semigroup inclusion: `S_{j+1} ⊆ S_j` for all `j : Nat`. -/
theorem inSemigroup_nested (j : Nat) (M : Int) :
    InSemigroup (j + 1) M → InSemigroup j M := by
  rintro ⟨x, y, hxy⟩
  refine ⟨y, x + (4 * j + 6) * y, ?_⟩
  have hrec : besselQ (j + 2) = (4 * (j : Int) + 6) * besselQ (j + 1) + besselQ j := rfl
  rw [hrec] at hxy
  have hcast : ((x + (4 * j + 6) * y : Nat) : Int) = (x : Int) + (4 * (j : Int) + 6) * (y : Int) := by
    rw [Int.ofNat_add, Int.ofNat_mul]
    have : ((4 * j + 6 : Nat) : Int) = 4 * (j : Int) + 6 := by omega
    rw [this]
  rw [hcast, Int.add_mul]
  rw [Int.mul_add] at hxy
  have hcomm : (4 * (j : Int) + 6) * (y : Int) * besselQ (j + 1)
      = (y : Int) * ((4 * (j : Int) + 6) * besselQ (j + 1)) := by
    rw [Int.mul_assoc, Int.mul_comm (4 * (j : Int) + 6), Int.mul_assoc, Int.mul_comm (besselQ (j + 1))]
  rw [hcomm]
  omega

private theorem int_coprime_dvd_of_dvd_mul_left {a b x : Int}
    (hcop : Int.gcd a b = 1) (hdvd : b ∣ a * x) : b ∣ x := by
  have hnat_cop : Nat.gcd a.natAbs b.natAbs = 1 := hcop
  have hnat_dvd : b.natAbs ∣ a.natAbs * x.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr hdvd
  have hx : b.natAbs ∣ x.natAbs := nat_coprime_dvd_of_dvd_mul_left hnat_cop hnat_dvd
  exact Int.natAbs_dvd_natAbs.mp hx

/-- Exact Frobenius membership characterization:
    if `x0 * Q_j + y0 * Q_{j+1} = M` with `0 ≤ x0 < Q_{j+1}`, then `InSemigroup j M ↔ 0 ≤ y0`. -/
theorem frobenius_mem_iff (j : Nat) (M x0 y0 : Int)
    (h_eq : x0 * besselQ j + y0 * besselQ (j + 1) = M)
    (hx0_nonneg : 0 ≤ x0) (hx0_lt : x0 < besselQ (j + 1)) :
    InSemigroup j M ↔ 0 ≤ y0 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hdiff : ((x : Int) - x0) * besselQ j = (y0 - (y : Int)) * besselQ (j + 1) := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    have hdvd_mul : besselQ (j + 1) ∣ besselQ j * ((x : Int) - x0) := by
      refine ⟨y0 - (y : Int), ?_⟩
      rw [Int.mul_comm (besselQ j), hdiff, Int.mul_comm]
    have hdvd : besselQ (j + 1) ∣ ((x : Int) - x0) :=
      int_coprime_dvd_of_dvd_mul_left (besselQ_coprime_consecutive j) hdvd_mul
    rcases hdvd with ⟨t, ht⟩
    have hQ1_pos : 0 < besselQ (j + 1) := besselQ_pos (j + 1)
    have ht_nonneg : 0 ≤ t := by
      by_cases hge : 0 ≤ t
      · exact hge
      · have htle : t ≤ -1 := by omega
        have hmul : besselQ (j + 1) * t ≤ besselQ (j + 1) * (-1) :=
          Int.mul_le_mul_of_nonneg_left htle (by omega)
        have hmul' : besselQ (j + 1) * t ≤ -besselQ (j + 1) := by
          simpa using hmul
        omega
    have hy_eq : (y0 - (y : Int)) * besselQ (j + 1) = (t * besselQ j) * besselQ (j + 1) := by
      rw [← hdiff, ht]
      rw [Int.mul_comm (besselQ (j + 1)) t, Int.mul_assoc, Int.mul_comm (besselQ (j + 1)), ← Int.mul_assoc]
    have hy_diff : y0 - (y : Int) = t * besselQ j := by
      have hsub : (y0 - (y : Int) - t * besselQ j) * besselQ (j + 1) = 0 := by
        rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp hsub with h | h
      · omega
      · omega
    have hQj_pos : 0 < besselQ j := besselQ_pos j
    have hprod_nonneg : 0 ≤ t * besselQ j := Int.mul_nonneg ht_nonneg (by omega)
    omega
  · intro hy0
    refine ⟨x0.toNat, y0.toNat, ?_⟩
    have hx_eq : (x0.toNat : Int) = x0 := Int.toNat_of_nonneg hx0_nonneg
    have hy_eq : (y0.toNat : Int) = y0 := Int.toNat_of_nonneg hy0
    rw [hx_eq, hy_eq, h_eq]

/-- Single-bit non-membership criterion: if `x0 * Q_j + y0 * Q_{j+1} = M` with
    `0 ≤ x0 < Q_{j+1}` and `x0 * Q_j > M`, then `M ∉ S_j`. -/
theorem frobenius_single_bit_nonmem (j : Nat) (M x0 y0 : Int)
    (h_eq : x0 * besselQ j + y0 * besselQ (j + 1) = M)
    (hx0_nonneg : 0 ≤ x0) (hx0_lt : x0 < besselQ (j + 1))
    (hgt : M < x0 * besselQ j) :
    ¬ InSemigroup j M := by
  rw [frobenius_mem_iff j M x0 y0 h_eq hx0_nonneg hx0_lt]
  intro hy0
  have hQ1_pos : 0 < besselQ (j + 1) := besselQ_pos (j + 1)
  have hprod : 0 ≤ y0 * besselQ (j + 1) := Int.mul_nonneg hy0 (by omega)
  omega

/-! ### 4. Fixed Record 154 Theorem 1 (Pure Integer Modular Recovery) -/

/-- Distance to the nearest multiple of `L` (for `L > 0`). -/
def distMod (L x : Int) : Int :=
  let r := x % L
  min r (L - r)

private theorem dvd_sub_or_add_of_distMod_eq {L x d : Int} (_hL : 0 < L)
    (h : distMod L x = d) : L ∣ (x - d) ∨ L ∣ (x + d) := by
  unfold distMod at h
  have hdiv : L * (x / L) + x % L = x := Int.ediv_add_emod x L
  by_cases hle : x % L ≤ L - x % L
  · have hmin : min (x % L) (L - x % L) = x % L := Int.min_eq_left hle
    rw [hmin] at h
    left
    refine ⟨x / L, ?_⟩
    omega
  · have hmin : min (x % L) (L - x % L) = L - x % L := Int.min_eq_right (by omega)
    rw [hmin] at h
    right
    refine ⟨x / L + 1, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    omega

/-- Auxiliary lemma: `qk * |rk1| + qk1 * |rk| = L` follows automatically from
    `qk * pk1 - pk * qk1 = ±1` and opposite signs of `rk, rk1`. -/
theorem convergent_remainder_sum
    (L qk qk1 pk pk1 N rk rk1 : Int)
    (_hL : 0 < L) (hqk : 0 < qk) (hqk1 : 0 < qk1)
    (hdet : qk * pk1 - pk * qk1 = 1 ∨ qk * pk1 - pk * qk1 = -1)
    (hrk_def : rk = qk * N - pk * L)
    (hrk1_def : rk1 = qk1 * N - pk1 * L)
    (hopp : (0 < rk ∧ rk1 < 0) ∨ (rk < 0 ∧ 0 < rk1)) :
    qk * (Int.natAbs rk1 : Int) + qk1 * (Int.natAbs rk : Int) = L := by
  have hcross : qk * rk1 - qk1 * rk = -(qk * pk1 - pk * qk1) * L := by
    rw [hrk_def, hrk1_def, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.sub_mul]
    have c1 : qk * (qk1 * N) = qk1 * (qk * N) := by
      rw [← Int.mul_assoc, Int.mul_comm qk qk1, Int.mul_assoc]
    have c2 : qk * (pk1 * L) = qk * pk1 * L := (Int.mul_assoc _ _ _).symm
    have c3 : qk1 * (pk * L) = pk * qk1 * L := by
      rw [← Int.mul_assoc, Int.mul_comm qk1 pk]
    rw [c1, c2, c3]
    omega
  rcases hopp with ⟨hrk_pos, hrk1_neg⟩ | ⟨hrk_neg, hrk1_pos⟩
  · have hu : (Int.natAbs rk : Int) = rk := by omega
    have hv : (Int.natAbs rk1 : Int) = -rk1 := by omega
    rw [hu, hv]
    have hpos : 0 < qk * (-rk1) + qk1 * rk := by
      have p1 : 0 < qk * (-rk1) := Int.mul_pos hqk (by omega)
      have p2 : 0 < qk1 * rk := Int.mul_pos hqk1 hrk_pos
      omega
    have hneg_cross : qk * (-rk1) + qk1 * rk = -(qk * rk1 - qk1 * rk) := by
      rw [Int.mul_neg]; omega
    rw [hneg_cross, hcross]
    rcases hdet with hd | hd
    · rw [hd]; omega
    · rw [hd] at hcross
      have : qk * (-rk1) + qk1 * rk = -L := by omega
      omega
  · have hu : (Int.natAbs rk : Int) = -rk := by omega
    have hv : (Int.natAbs rk1 : Int) = rk1 := by omega
    rw [hu, hv]
    have hpos : 0 < qk * rk1 + qk1 * (-rk) := by
      have p1 : 0 < qk * rk1 := Int.mul_pos hqk hrk1_pos
      have p2 : 0 < qk1 * (-rk) := Int.mul_pos hqk1 (by omega)
      omega
    have heq_cross : qk * rk1 + qk1 * (-rk) = qk * rk1 - qk1 * rk := by
      rw [Int.mul_neg]; omega
    rw [heq_cross, hcross]
    rcases hdet with hd | hd
    · rw [hd] at hcross
      have : qk * rk1 + qk1 * (-rk) = -L := by omega
      omega
    · rw [hd]; omega

/-- Core impossibility lemma for same-sign modular matching:
    If `0 < qk < qk1`, `0 < v < u`, `qk * v + qk1 * u = L`, and `s ∈ {1, -1}`,
    it is IMPOSSIBLE that `L ∣ (qk * A - s * u)` and `L ∣ (qk1 * A - s * v)`.
    Note: this works uniformly for BOTH `qk = 1` (including `qk = 1, qk1 = 2`) and `qk ≥ 2`,
    completely resolving the `2 * d_{k+1} > 1/2` gap in the original Record 154 proof. -/
private theorem impossible_same_sign
    {L qk qk1 A u v s : Int}
    (hqk : 0 < qk) (hqlt : qk < qk1)
    (hv_pos : 0 < v) (hv_lt_u : v < u)
    (hsum : qk * v + qk1 * u = L)
    (hs : s = 1 ∨ s = -1)
    (h1 : L ∣ (qk * A - s * u))
    (h2 : L ∣ (qk1 * A - s * v)) : False := by
  have hdvd_comb : L ∣ (qk1 * (qk * A - s * u) - qk * (qk1 * A - s * v)) :=
    Int.dvd_sub (int_dvd_mul_right qk1 h1) (int_dvd_mul_right qk h2)
  have hsimp : qk1 * (qk * A - s * u) - qk * (qk1 * A - s * v) = s * (qk * v - qk1 * u) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : qk1 * (qk * A) = qk * (qk1 * A) := by
      rw [← Int.mul_assoc, Int.mul_comm qk1 qk, Int.mul_assoc]
    have c2 : qk1 * (s * u) = s * (qk1 * u) := by
      rw [← Int.mul_assoc, Int.mul_comm qk1 s, Int.mul_assoc]
    have c3 : qk * (s * v) = s * (qk * v) := by
      rw [← Int.mul_assoc, Int.mul_comm qk s, Int.mul_assoc]
    rw [c1, c2, c3]
    omega
  rw [hsimp] at hdvd_comb
  have hdvd_diff : L ∣ (qk * v - qk1 * u) := by
    rcases hs with rfl | rfl
    · simpa using hdvd_comb
    · rcases hdvd_comb with ⟨k, hk⟩
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have hdvd_2qkv : L ∣ (2 * (qk * v)) := by
    have hL_dvd : L ∣ L := ⟨1, by omega⟩
    have hadd := Int.dvd_add hdvd_diff hL_dvd
    have heq : qk * v - qk1 * u + L = 2 * (qk * v) := by omega
    rw [heq] at hadd
    exact hadd
  -- Now 0 < 2 * (qk * v) < qk * v + qk1 * u = L, contradicting L ∣ 2 * (qk * v)!
  have hp1 : 0 < qk * v := Int.mul_pos hqk hv_pos
  have hlt1 : qk * v < qk1 * v := by
    have := Int.mul_pos (by omega : 0 < qk1 - qk) hv_pos
    rw [Int.sub_mul] at this
    omega
  have hlt2 : qk1 * v < qk1 * u := by
    have := Int.mul_pos (by omega : 0 < qk1) (by omega : 0 < u - v)
    rw [Int.mul_sub] at this
    omega
  have hltL : 2 * (qk * v) < L := by omega
  rcases hdvd_2qkv with ⟨k, hk⟩
  have hL_pos : 0 < L := by omega
  have hk_pos : 1 ≤ k := by
    by_cases hge : 1 ≤ k
    · exact hge
    · have hk0 : k ≤ 0 := by omega
      have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ L) hk0
      omega
  have hk_ge : L * 1 ≤ L * k := Int.mul_le_mul_of_nonneg_left hk_pos (by omega)
  omega

/-- Helper: if `qk * pk1 - pk * qk1 = ±1`, `L ∣ qk * D`, and `L ∣ qk1 * D`, then `L ∣ D`. -/
private theorem dvd_of_bezout_pair {L qk qk1 pk pk1 D : Int}
    (hdet : qk * pk1 - pk * qk1 = 1 ∨ qk * pk1 - pk * qk1 = -1)
    (h1 : L ∣ (qk * D)) (h2 : L ∣ (qk1 * D)) : L ∣ D := by
  have hc : L ∣ (pk1 * (qk * D) - pk * (qk1 * D)) :=
    Int.dvd_sub (int_dvd_mul_right pk1 h1) (int_dvd_mul_right pk h2)
  have hsimp : pk1 * (qk * D) - pk * (qk1 * D) = (qk * pk1 - pk * qk1) * D := by
    rw [Int.sub_mul]
    have c1 : pk1 * (qk * D) = qk * pk1 * D := by rw [← Int.mul_assoc, Int.mul_comm pk1 qk]
    have c2 : pk * (qk1 * D) = pk * qk1 * D := (Int.mul_assoc _ _ _).symm
    rw [c1, c2]
  rw [hsimp] at hc
  rcases hdet with hd | hd
  · rw [hd, Int.one_mul] at hc; exact hc
  · rw [hd] at hc
    rcases hc with ⟨k, hk⟩
    exact ⟨-k, by rw [Int.mul_neg]; omega⟩

/-- **Fixed Record 154 Theorem 1** (Pure Integer Modular Formulation):
    Given `L ≥ 2`, consecutive convergents `(pk, qk), (pk1, qk1)` (`0 < qk < qk1`,
    `qk * pk1 - pk * qk1 = ±1`) with opposite-sign remainders `rk = qk * N - pk * L`,
    `rk1 = qk1 * N - pk1 * L` satisfying `0 < |rk1| < |rk| ≤ L / 2` and
    `qk * |rk1| + qk1 * |rk| = L`, any integer `A` with `distMod L (qk * A) = |rk|`
    and `distMod L (qk1 * A) = |rk1|` must satisfy `A ≡ N [ZMOD L]` or `A ≡ -N [ZMOD L]`.
    Valid uniformly for both `qk = 1` and `qk ≥ 2`. -/
theorem record154_thm1_fixed
    (L qk qk1 pk pk1 N A : Int)
    (hL : 2 ≤ L) (hqk : 0 < qk) (hqlt : qk < qk1)
    (hdet : qk * pk1 - pk * qk1 = 1 ∨ qk * pk1 - pk * qk1 = -1)
    (rk rk1 : Int)
    (hrk_def : rk = qk * N - pk * L)
    (hrk1_def : rk1 = qk1 * N - pk1 * L)
    (hopp : (0 < rk ∧ rk1 < 0) ∨ (rk < 0 ∧ 0 < rk1))
    (hv_pos : 0 < (Int.natAbs rk1 : Int))
    (hv_lt_u : (Int.natAbs rk1 : Int) < (Int.natAbs rk : Int))
    (_hu_le : 2 * (Int.natAbs rk : Int) ≤ L)
    (hsum : qk * (Int.natAbs rk1 : Int) + qk1 * (Int.natAbs rk : Int) = L)
    (hA_qk : distMod L (qk * A) = (Int.natAbs rk : Int))
    (hA_qk1 : distMod L (qk1 * A) = (Int.natAbs rk1 : Int)) :
    L ∣ (A - N) ∨ L ∣ (A + N) := by
  let u : Int := (Int.natAbs rk : Int)
  let v : Int := (Int.natAbs rk1 : Int)
  have h1 := dvd_sub_or_add_of_distMod_eq (by omega : 0 < L) hA_qk
  have h2 := dvd_sub_or_add_of_distMod_eq (by omega : 0 < L) hA_qk1
  -- Express N congruences in terms of u and v
  have hNk : L ∣ (qk * N - rk) := ⟨pk, by rw [Int.mul_comm L pk]; omega⟩
  have hNk1 : L ∣ (qk1 * N - rk1) := ⟨pk1, by rw [Int.mul_comm L pk1]; omega⟩
  rcases h1 with hA1_pos | hA1_neg <;> rcases h2 with hA2_pos | hA2_neg
  · -- Case (+u, +v): impossible!
    exact False.elim (impossible_same_sign hqk hqlt hv_pos hv_lt_u hsum (Or.inl rfl)
      (by simpa using hA1_pos) (by simpa using hA2_pos))
  · -- Case (+u, -v): matches N if rk > 0, matches -N if rk < 0
    rcases hopp with ⟨hrk_pos, hrk1_neg⟩ | ⟨hrk_neg, hrk1_pos⟩
    · left
      have hurk : u = rk := by omega
      have hvrk1 : v = -rk1 := by omega
      have d1 : L ∣ (qk * (A - N)) := by
        have := Int.dvd_sub hA1_pos hNk
        rw [Int.mul_sub]
        have heq : qk * A - u - (qk * N - rk) = qk * A - qk * N := by omega
        rw [heq] at this; exact this
      have d2 : L ∣ (qk1 * (A - N)) := by
        have := Int.dvd_sub hA2_neg hNk1
        rw [Int.mul_sub]
        have heq : qk1 * A + v - (qk1 * N - rk1) = qk1 * A - qk1 * N := by omega
        rw [heq] at this; exact this
      exact dvd_of_bezout_pair hdet d1 d2
    · right
      have hurk : u = -rk := by omega
      have hvrk1 : v = rk1 := by omega
      have d1 : L ∣ (qk * (A + N)) := by
        have := Int.dvd_add hA1_pos hNk
        rw [Int.mul_add]
        have heq : qk * A - u + (qk * N - rk) = qk * A + qk * N := by omega
        rw [heq] at this; exact this
      have d2 : L ∣ (qk1 * (A + N)) := by
        have := Int.dvd_add hA2_neg hNk1
        rw [Int.mul_add]
        have heq : qk1 * A + v + (qk1 * N - rk1) = qk1 * A + qk1 * N := by omega
        rw [heq] at this; exact this
      exact dvd_of_bezout_pair hdet d1 d2
  · -- Case (-u, +v): matches -N if rk > 0, matches N if rk < 0
    rcases hopp with ⟨hrk_pos, hrk1_neg⟩ | ⟨hrk_neg, hrk1_pos⟩
    · right
      have hurk : u = rk := by omega
      have hvrk1 : v = -rk1 := by omega
      have d1 : L ∣ (qk * (A + N)) := by
        have := Int.dvd_add hA1_neg hNk
        rw [Int.mul_add]
        have heq : qk * A + u + (qk * N - rk) = qk * A + qk * N := by omega
        rw [heq] at this; exact this
      have d2 : L ∣ (qk1 * (A + N)) := by
        have := Int.dvd_add hA2_pos hNk1
        rw [Int.mul_add]
        have heq : qk1 * A - v + (qk1 * N - rk1) = qk1 * A + qk1 * N := by omega
        rw [heq] at this; exact this
      exact dvd_of_bezout_pair hdet d1 d2
    · left
      have hurk : u = -rk := by omega
      have hvrk1 : v = rk1 := by omega
      have d1 : L ∣ (qk * (A - N)) := by
        have := Int.dvd_sub hA1_neg hNk
        rw [Int.mul_sub]
        have heq : qk * A + u - (qk * N - rk) = qk * A - qk * N := by omega
        rw [heq] at this; exact this
      have d2 : L ∣ (qk1 * (A - N)) := by
        have := Int.dvd_sub hA2_pos hNk1
        rw [Int.mul_sub]
        have heq : qk1 * A - v - (qk1 * N - rk1) = qk1 * A - qk1 * N := by omega
        rw [heq] at this; exact this
      exact dvd_of_bezout_pair hdet d1 d2
  · -- Case (-u, -v): impossible!
    have hA1' : L ∣ (qk * A - (-1) * u) := by
      have heq : qk * A - (-1) * u = qk * A + u := by omega
      rw [heq]; exact hA1_neg
    have hA2' : L ∣ (qk1 * A - (-1) * v) := by
      have heq : qk1 * A - (-1) * v = qk1 * A + v := by omega
      rw [heq]; exact hA2_neg
    exact False.elim (impossible_same_sign hqk hqlt hv_pos hv_lt_u hsum (Or.inr rfl) hA1' hA2')

end PiPlusE.FrobeniusSemigroup
