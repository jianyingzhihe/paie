/-
Copyright (c) 2026. All rights reserved.
Module 1: `PiPlusE.BesselMonodromy`

Formalizes:
- Euler/Bessel convergent sequences `besselP` and `besselQ` (`1, 3, 19, 193, ...` and `1, 1, 7, 71, ...`)
- Exact determinant identity `besselP (n + 1) * besselQ n - besselP n * besselQ (n + 1) = 2 * (-1)^n`
- Theorem A Parity (`besselP n % 2 = 1`, `besselQ n % 2 = 1`) and consecutive coprimality
- Exact closed-form binomial / falling-factorial sum formulas for `besselP` and `besselQ`
- Exact congruences modulo `n * (n + 1)`, `n - 1`, and `n + 2`, plus Theorem 16 coprimality
  `Int.gcd (besselQ n) ((n - 1) * n * (n + 1) * (n + 2)) = 1`
- Theorem 7: Universal Composite Monodromy & Palindrome Theorem for ALL `M ≥ 1` and ALL `n : Nat`
-/

namespace PiPlusE.BesselMonodromy

/-! ### 0. Self-Contained Divisibility & GCD Helpers -/

theorem int_dvd_mul_right {a b : Int} (c : Int) (h : a ∣ b) : a ∣ c * b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨c * k, by rw [← Int.mul_assoc, Int.mul_comm c a, Int.mul_assoc]⟩

theorem nat_coprime_dvd_of_dvd_mul_left {a b x : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : b ∣ a * x) : b ∣ x := by
  have h1 : b ∣ b * x := ⟨x, rfl⟩
  have h2 : b ∣ Nat.gcd (a * x) (b * x) := Nat.dvd_gcd hdvd h1
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem nat_coprime_mul_right {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  have hga : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb : Nat.gcd b (Nat.gcd a (b * c)) = 1 := by
    have d1 : Nat.gcd b (Nat.gcd a (b * c)) ∣ b := Nat.gcd_dvd_left _ _
    have d2 : Nat.gcd b (Nat.gcd a (b * c)) ∣ a := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hga
    exact Nat.eq_one_of_dvd_one (by rw [← hb]; exact Nat.dvd_gcd d2 d1)
  have hgc : Nat.gcd a (b * c) ∣ c := nat_coprime_dvd_of_dvd_mul_left hgb hgbc
  exact Nat.eq_one_of_dvd_one (by rw [← hc]; exact Nat.dvd_gcd hga hgc)

/-! ### 1. Elementary Factorial, Binomial, Falling/Rising Factorial & Finite Sums -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | 0, 0, h => by omega
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (n := n) (k := k) (by omega),
        choose_eq_zero_of_lt (n := n) (k := k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose]
    rw [choose_self n, choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega)]

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n → choose n k * (fact k * fact (n - k)) = fact n
  | 0, 0, _ => by rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [choose_zero_right, fact]
  | n + 1, k + 1, h => by
    by_cases hkn : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      have ih1 := choose_mul_fact n k hk
      have ih2 := choose_mul_fact n (k + 1) hkn
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        conv => lhs; rw [hsub]
        simp only [fact]
        rw [← hsub]
      simp only [choose, Nat.succ_sub_succ_eq_sub, fact]
      calc (choose n k + choose n (k + 1)) * ((k + 1) * fact k * fact (n - k))
          = (k + 1) * (choose n k * (fact k * fact (n - k)))
            + choose n (k + 1) * ((k + 1) * fact k * fact (n - k)) := by
              rw [Nat.add_mul]; congr 1; ac_rfl
        _ = (k + 1) * fact n
            + (n - k) * (choose n (k + 1) * ((k + 1) * fact k * fact (n - (k + 1)))) := by
              rw [ih1, hfact_sub]; congr 1; ac_rfl
        _ = (k + 1) * fact n + (n - k) * fact n := by
              have ih2' : choose n (k + 1) * ((k + 1) * fact k * fact (n - (k + 1))) = fact n := by
                simpa [fact, Nat.mul_assoc] using ih2
              rw [ih2']
        _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by
              have : (k + 1) + (n - k) = n + 1 := by omega
              rw [this]
    · have hEq : k = n := by omega
      subst hEq
      simp [choose_self, fact]

def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallFact (n - 1) k

theorem fallFact_eq_zero_of_lt : ∀ {n k : Nat}, n < k → fallFact n k = 0
  | 0, k + 1, _ => by simp [fallFact]
  | 0, 0, h => by omega
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [fallFact, Nat.add_sub_cancel]
    rw [fallFact_eq_zero_of_lt (n := n) (k := k) (by omega), Nat.mul_zero]

theorem fallFact_mul_fact : ∀ (k n : Nat), k ≤ n → fallFact n k * fact (n - k) = fact n
  | 0, n, _ => by simp [fallFact]
  | k + 1, 0, h => by omega
  | k + 1, n + 1, h => by
    simp only [fallFact, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, fact]
    rw [Nat.mul_assoc, fallFact_mul_fact k n (by omega)]

def riseFact : Nat → Nat → Nat
  | _, 0 => 1
  | a, k + 1 => a * riseFact (a + 1) k

theorem riseFact_mul_fact : ∀ (k n : Nat), riseFact (n + 1) k * fact n = fact (n + k)
  | 0, n => by simp [riseFact]
  | k + 1, n => by
    simp only [riseFact]
    have h1 : (n + 1) * riseFact (n + 2) k * fact n = riseFact (n + 2) k * ((n + 1) * fact n) := by
      ac_rfl
    rw [h1]
    have h2 : (n + 1) * fact n = fact (n + 1) := rfl
    rw [h2, riseFact_mul_fact k (n + 1)]
    congr 1
    omega

/-- Inclusive finite integer sum `∑_{k=0}^{n} f k`. -/
def sumUpTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumUpTo n f + f (n + 1)

theorem sumUpTo_add (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun k => f k + g k) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_sub (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun k => f k - g k) = sumUpTo n f - sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumUpTo n (fun k => c * f k) = c * sumUpTo n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih, Int.mul_add]

theorem sumUpTo_shift (n : Nat) (f : Nat → Int) :
    sumUpTo (n + 1) f = f 0 + sumUpTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    conv => lhs; rw [sumUpTo]
    rw [ih]
    conv => rhs; rw [sumUpTo]
    omega

theorem sumUpTo_dvd (n : Nat) (d : Int) (f : Nat → Int)
    (h : ∀ k, k ≤ n → d ∣ f k) : d ∣ sumUpTo n f := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    exact Int.dvd_add (ih (fun k hk => h k (by omega))) (h (n + 1) (Nat.le_refl _))

/-! ### 2. Bessel Convergent Sequences `besselP` and `besselQ` -/

/-- Numerators of the 3rd-order convergents to `e`: `1, 3, 19, 193, 2721, ...` -/
def besselP : Nat → Int
  | 0 => 1
  | 1 => 3
  | n + 2 => (4 * (n : Int) + 6) * besselP (n + 1) + besselP n

/-- Denominators of the 3rd-order convergents to `e`: `1, 1, 7, 71, 1001, ...` -/
def besselQ : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => (4 * (n : Int) + 6) * besselQ (n + 1) + besselQ n

theorem besselP_pos : ∀ n : Nat, 0 < besselP n := by
  suffices h : ∀ n : Nat, 0 < besselP n ∧ 0 < besselP (n + 1) from fun n => (h n).1
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [besselP]
    have h1 : 0 < (4 * (n : Int) + 6) * besselP (n + 1) :=
      Int.mul_pos (by omega) ih.2
    omega

theorem besselQ_pos : ∀ n : Nat, 0 < besselQ n := by
  suffices h : ∀ n : Nat, 0 < besselQ n ∧ 0 < besselQ (n + 1) from fun n => (h n).1
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [besselQ]
    have h1 : 0 < (4 * (n : Int) + 6) * besselQ (n + 1) :=
      Int.mul_pos (by omega) ih.2
    omega

theorem besselQ_le_succ : ∀ n : Nat, besselQ n ≤ besselQ (n + 1) := by
  intro n
  cases n with
  | zero => decide
  | succ n =>
    simp only [besselQ]
    have h1 : 0 < besselQ n := besselQ_pos n
    have h2 : 0 < besselQ (n + 1) := besselQ_pos (n + 1)
    have h3 : 1 ≤ 4 * (n : Int) + 6 := by omega
    have h4 : besselQ (n + 1) ≤ (4 * (n : Int) + 6) * besselQ (n + 1) := by
      have := Int.mul_le_mul_of_nonneg_right h3 (by omega : 0 ≤ besselQ (n + 1))
      simpa using this
    omega

/-! ### 3. Determinant Identity, Theorem A Parity & Consecutive Coprimality -/

/-- Exact determinant identity: `P_{n+1} Q_n - P_n Q_{n+1} = 2 * (-1)^n`. -/
theorem bessel_det (n : Nat) :
    besselP (n + 1) * besselQ n - besselP n * besselQ (n + 1) = 2 * (-1 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [besselP, besselQ]
    have hpow : (-1 : Int) ^ (n + 1) = -((-1 : Int) ^ n) := by
      rw [Int.pow_succ]
      omega
    rw [hpow]
    have halg :
        ((4 * (n : Int) + 6) * besselP (n + 1) + besselP n) * besselQ (n + 1)
          - besselP (n + 1) * ((4 * (n : Int) + 6) * besselQ (n + 1) + besselQ n)
        = -(besselP (n + 1) * besselQ n - besselP n * besselQ (n + 1)) := by
      rw [Int.add_mul, Int.mul_add]
      have hc : (4 * (n : Int) + 6) * besselP (n + 1) * besselQ (n + 1)
          = besselP (n + 1) * ((4 * (n : Int) + 6) * besselQ (n + 1)) := by
        rw [Int.mul_assoc, Int.mul_comm (4 * (n : Int) + 6), Int.mul_assoc,
            Int.mul_comm (besselQ (n + 1))]
      rw [hc]
      omega
    rw [halg, ih]
    omega

/-- Theorem A Parity: `besselP n` is always odd. -/
theorem besselP_mod_two (n : Nat) : besselP n % 2 = 1 := by
  suffices h : ∀ k : Nat, besselP k % 2 = 1 ∧ besselP (k + 1) % 2 = 1 from (h n).1
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [besselP]
    have h4 : (4 * (k : Int) + 6) * besselP (k + 1) = 2 * ((2 * (k : Int) + 3) * besselP (k + 1)) := by
      rw [← Int.mul_assoc]
      congr 1
      omega
    rw [h4]
    have := ih.1
    omega

/-- Theorem A Parity: `besselQ n` is always odd. -/
theorem besselQ_mod_two (n : Nat) : besselQ n % 2 = 1 := by
  suffices h : ∀ k : Nat, besselQ k % 2 = 1 ∧ besselQ (k + 1) % 2 = 1 from (h n).1
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [besselQ]
    have h4 : (4 * (k : Int) + 6) * besselQ (k + 1) = 2 * ((2 * (k : Int) + 3) * besselQ (k + 1)) := by
      rw [← Int.mul_assoc]
      congr 1
      omega
    rw [h4]
    have := ih.1
    omega

theorem neg_one_pow_cases (n : Nat) : (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Int.pow_succ]
    rcases ih with h | h <;> simp [h]

theorem neg_one_pow_sq (n : Nat) : (-1 : Int) ^ n * (-1 : Int) ^ n = 1 := by
  rcases neg_one_pow_cases n with h | h <;> simp [h]

private theorem dvd_two_of_dvd_two_mul_sign {d : Int} {n : Nat}
    (h : d ∣ 2 * (-1 : Int) ^ n) : d ∣ 2 := by
  rcases h with ⟨k, hk⟩
  rcases neg_one_pow_cases n with hs | hs
  · rw [hs] at hk
    exact ⟨k, by omega⟩
  · rw [hs] at hk
    exact ⟨-k, by rw [Int.mul_neg]; omega⟩

/-- Consecutive denominators `besselQ n` and `besselQ (n + 1)` are always coprime. -/
theorem besselQ_coprime_consecutive (n : Nat) :
    Int.gcd (besselQ n) (besselQ (n + 1)) = 1 := by
  generalize hg : Int.gcd (besselQ n) (besselQ (n + 1)) = g
  have hg1 : (g : Int) ∣ besselQ n := by
    rw [← hg]; exact Int.gcd_dvd_left
  have hg2 : (g : Int) ∣ besselQ (n + 1) := by
    rw [← hg]; exact Int.gcd_dvd_right
  have hdet_dvd : (g : Int) ∣ besselP (n + 1) * besselQ n - besselP n * besselQ (n + 1) :=
    Int.dvd_sub (int_dvd_mul_right _ hg1) (int_dvd_mul_right _ hg2)
  rw [bessel_det n] at hdet_dvd
  have hg_dvd2 : (g : Int) ∣ 2 := dvd_two_of_dvd_two_mul_sign hdet_dvd
  have hg_nat_dvd2 : g ∣ 2 := Int.ofNat_dvd.mp hg_dvd2
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg_nat_dvd2
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_nat_dvd2 (by decide)
  have hne2 : g ≠ 2 := by
    intro h2
    rw [h2] at hg1
    have hmod := besselQ_mod_two n
    rcases hg1 with ⟨k, hk⟩
    omega
  omega

/-! ### 4. Closed-Form Binomial / Falling-Factorial Equivalence -/

/-- Exact integer Bessel polynomial coefficient `c(n, k) = (n + k)! / ((n - k)! * k!)`. -/
def besselCoeff (n k : Nat) : Nat :=
  choose (n + k) k * fallFact n k

theorem besselCoeff_zero_right (n : Nat) : besselCoeff n 0 = 1 := by
  simp [besselCoeff, choose_zero_right, fallFact]

theorem besselCoeff_one_right (n : Nat) : besselCoeff n 1 = (n + 1) * n := by
  simp only [besselCoeff, fallFact, Nat.mul_one]
  have hch : choose (n + 1) 1 = n + 1 := by
    induction n with
    | zero => rfl
    | succ m ih =>
      show choose (m + 1) 0 + choose (m + 1) 1 = m + 2
      rw [choose_zero_right, ih]
      omega
  rw [hch]

theorem besselCoeff_eq_zero_of_lt {n k : Nat} (h : n < k) : besselCoeff n k = 0 := by
  simp [besselCoeff, fallFact_eq_zero_of_lt h]

theorem besselCoeff_mul_fact (n k : Nat) (h : k ≤ n) :
    besselCoeff n k * (fact (n - k) * fact k) = fact (n + k) := by
  have hf_pos : 0 < fact n := fact_pos n
  apply Nat.eq_of_mul_eq_mul_right hf_pos
  have h1 : choose (n + k) k * (fact k * fact n) = fact (n + k) := by
    have := choose_mul_fact (n + k) k (by omega)
    simpa [Nat.add_sub_cancel] using this
  have h2 : fallFact n k * fact (n - k) = fact n := fallFact_mul_fact k n h
  calc besselCoeff n k * (fact (n - k) * fact k) * fact n
      = (choose (n + k) k * (fact k * fact n)) * (fallFact n k * fact (n - k)) := by
          simp only [besselCoeff]; ac_rfl
    _ = fact (n + k) * fact n := by rw [h1, h2]

theorem besselCoeff_eq_div (n k : Nat) (h : k ≤ n) :
    besselCoeff n k = fact (n + k) / (fact (n - k) * fact k) := by
  rw [← besselCoeff_mul_fact n k h]
  exact (Nat.mul_div_cancel _ (Nat.mul_pos (fact_pos _) (fact_pos _))).symm

theorem besselCoeff_eq_choose_rise (n k : Nat) (h : k ≤ n) :
    besselCoeff n k = choose n k * riseFact (n + 1) k := by
  have hd_pos : 0 < fact (n - k) * fact k * fact n :=
    Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  have h1 := besselCoeff_mul_fact n k h
  have h2 := choose_mul_fact n k h
  have h3 := riseFact_mul_fact k n
  calc besselCoeff n k * (fact (n - k) * fact k * fact n)
      = besselCoeff n k * (fact (n - k) * fact k) * fact n := by ac_rfl
    _ = fact (n + k) * fact n := by rw [h1]
    _ = (choose n k * (fact k * fact (n - k))) * (riseFact (n + 1) k * fact n) := by
          rw [h2, h3]; ac_rfl
    _ = choose n k * riseFact (n + 1) k * (fact (n - k) * fact k * fact n) := by ac_rfl

private theorem poly_id_step (m k : Nat) :
    (m + 2 * k + 4) * (m + 2 * k + 3)
    = (4 * (m + k + 1) + 6) * (k + 1) + (m + 2) * (m + 1) := by
  have h1 : (m + 2 * k + 4) * (m + 2 * k + 3)
      = m * m + 4 * (m * k) + 4 * (k * k) + 7 * m + 14 * k + 12 := by
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : m * (2 * k) = 2 * (m * k) := by ac_rfl
    have t2 : 2 * k * m = 2 * (m * k) := by ac_rfl
    have t3 : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
        _ = 4 * (k * k) := rfl
    rw [t1, t2, t3]
    omega
  have h2 : (4 * (m + k + 1) + 6) * (k + 1) + (m + 2) * (m + 1)
      = m * m + 4 * (m * k) + 4 * (k * k) + 7 * m + 14 * k + 12 := by
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : 4 * m * k = 4 * (m * k) := by ac_rfl
    have t2 : 4 * k * k = 4 * (k * k) := by ac_rfl
    rw [t1, t2]
    omega
  rw [h1, h2]

/-- Term-by-term recurrence for Bessel coefficients:
    `c(n+2, k+1) = (4n + 6) * c(n+1, k) + c(n, k+1)` for ALL `n, k : Nat`. -/
theorem besselCoeff_step (n k : Nat) :
    besselCoeff (n + 2) (k + 1) = (4 * n + 6) * besselCoeff (n + 1) k + besselCoeff n (k + 1) := by
  by_cases hgt : n + 1 < k
  · rw [besselCoeff_eq_zero_of_lt (by omega), besselCoeff_eq_zero_of_lt (by omega),
        besselCoeff_eq_zero_of_lt (by omega)]
    simp
  · by_cases heq1 : k = n + 1
    · rcases heq1 with rfl
      rw [besselCoeff_eq_zero_of_lt (n := n) (k := n + 2) (by omega), Nat.add_zero]
      have hd_pos : 0 < fact (n + 2) := fact_pos (n + 2)
      apply Nat.eq_of_mul_eq_mul_right hd_pos
      have hL : besselCoeff (n + 2) (n + 2) * fact (n + 2) = fact (2 * n + 4) := by
        have := besselCoeff_mul_fact (n + 2) (n + 2) (Nat.le_refl _)
        have hsub : (n + 2) - (n + 2) = 0 := Nat.sub_self _
        have hadd : (n + 2) + (n + 2) = 2 * n + 4 := by omega
        rw [hsub, hadd] at this
        simpa [fact] using this
      have hR : besselCoeff (n + 1) (n + 1) * fact (n + 1) = fact (2 * n + 2) := by
        have := besselCoeff_mul_fact (n + 1) (n + 1) (Nat.le_refl _)
        have hsub : (n + 1) - (n + 1) = 0 := Nat.sub_self _
        have hadd : (n + 1) + (n + 1) = 2 * n + 2 := by omega
        rw [hsub, hadd] at this
        simpa [fact] using this
      rw [hL]
      have hf24 : fact (2 * n + 4) = (2 * n + 4) * ((2 * n + 3) * fact (2 * n + 2)) := rfl
      have hfn2 : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
      rw [hf24, hfn2]
      calc (2 * n + 4) * ((2 * n + 3) * fact (2 * n + 2))
          = (4 * n + 6) * (n + 2) * fact (2 * n + 2) := by
              have : (2 * n + 4) * (2 * n + 3) = (4 * n + 6) * (n + 2) := by
                have h24 : 2 * n + 4 = 2 * (n + 2) := by omega
                have h46 : 4 * n + 6 = 2 * (2 * n + 3) := by omega
                rw [h24, h46]; ac_rfl
              rw [← Nat.mul_assoc, this]
        _ = (4 * n + 6) * (n + 2) * (besselCoeff (n + 1) (n + 1) * fact (n + 1)) := by rw [hR]
        _ = (4 * n + 6) * besselCoeff (n + 1) (n + 1) * ((n + 2) * fact (n + 1)) := by ac_rfl
    · by_cases heq2 : k = n
      · rcases heq2 with rfl
        rw [besselCoeff_eq_zero_of_lt (n := k) (k := k + 1) (by omega), Nat.add_zero]
        have hd_pos : 0 < fact (k + 1) := fact_pos (k + 1)
        apply Nat.eq_of_mul_eq_mul_right hd_pos
        have hL : besselCoeff (k + 2) (k + 1) * fact (k + 1) = fact (2 * k + 3) := by
          have := besselCoeff_mul_fact (k + 2) (k + 1) (by omega)
          have hsub : (k + 2) - (k + 1) = 1 := by omega
          have hadd : (k + 2) + (k + 1) = 2 * k + 3 := by omega
          rw [hsub, hadd] at this
          simpa [fact] using this
        have hR : besselCoeff (k + 1) k * fact k = fact (2 * k + 1) := by
          have := besselCoeff_mul_fact (k + 1) k (by omega)
          have hsub : (k + 1) - k = 1 := by omega
          have hadd : (k + 1) + k = 2 * k + 1 := by omega
          rw [hsub, hadd] at this
          simpa [fact] using this
        rw [hL]
        have hf23 : fact (2 * k + 3) = (2 * k + 3) * ((2 * k + 2) * fact (2 * k + 1)) := rfl
        have hfn1 : fact (k + 1) = (k + 1) * fact k := rfl
        rw [hf23, hfn1]
        calc (2 * k + 3) * ((2 * k + 2) * fact (2 * k + 1))
            = (4 * k + 6) * (k + 1) * fact (2 * k + 1) := by
                have : (2 * k + 3) * (2 * k + 2) = (4 * k + 6) * (k + 1) := by
                  have h22 : 2 * k + 2 = 2 * (k + 1) := by omega
                  have h46 : 4 * k + 6 = 2 * (2 * k + 3) := by omega
                  rw [h22, h46]; ac_rfl
                rw [← Nat.mul_assoc, this]
          _ = (4 * k + 6) * (k + 1) * (besselCoeff (k + 1) k * fact k) := by rw [hR]
          _ = (4 * k + 6) * besselCoeff (k + 1) k * ((k + 1) * fact k) := by ac_rfl
      · -- Main case: k + 1 ≤ n, write n = m + k + 1
        obtain ⟨m, hm⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
        subst hm
        have hd_pos : 0 < fact (m + 2) * fact (k + 1) := Nat.mul_pos (fact_pos _) (fact_pos _)
        apply Nat.eq_of_mul_eq_mul_right hd_pos
        have hL : besselCoeff (m + k + 1 + 2) (k + 1) * (fact (m + 2) * fact (k + 1))
            = fact (m + 2 * k + 4) := by
          have := besselCoeff_mul_fact (m + k + 1 + 2) (k + 1) (by omega)
          have hsub : (m + k + 1 + 2) - (k + 1) = m + 2 := by omega
          have hadd : (m + k + 1 + 2) + (k + 1) = m + 2 * k + 4 := by omega
          rw [hsub, hadd] at this
          exact this
        have hM : besselCoeff (m + k + 1 + 1) k * (fact (m + 2) * fact k)
            = fact (m + 2 * k + 2) := by
          have := besselCoeff_mul_fact (m + k + 1 + 1) k (by omega)
          have hsub : (m + k + 1 + 1) - k = m + 2 := by omega
          have hadd : (m + k + 1 + 1) + k = m + 2 * k + 2 := by omega
          rw [hsub, hadd] at this
          exact this
        have hN : besselCoeff (m + k + 1) (k + 1) * (fact m * fact (k + 1))
            = fact (m + 2 * k + 2) := by
          have := besselCoeff_mul_fact (m + k + 1) (k + 1) (by omega)
          have hsub : (m + k + 1) - (k + 1) = m := by omega
          have hadd : (m + k + 1) + (k + 1) = m + 2 * k + 2 := by omega
          rw [hsub, hadd] at this
          exact this
        rw [hL, Nat.add_mul]
        have hfL : fact (m + 2 * k + 4) = (m + 2 * k + 4) * ((m + 2 * k + 3) * fact (m + 2 * k + 2)) := rfl
        have hfk : fact (k + 1) = (k + 1) * fact k := rfl
        have hfm : fact (m + 2) = (m + 2) * ((m + 1) * fact m) := rfl
        have hterm1 : (4 * (m + k + 1) + 6) * besselCoeff (m + k + 1 + 1) k * (fact (m + 2) * fact (k + 1))
            = (4 * (m + k + 1) + 6) * (k + 1) * fact (m + 2 * k + 2) := by
          rw [hfk]
          calc (4 * (m + k + 1) + 6) * besselCoeff (m + k + 1 + 1) k * (fact (m + 2) * ((k + 1) * fact k))
              = (4 * (m + k + 1) + 6) * (k + 1) * (besselCoeff (m + k + 1 + 1) k * (fact (m + 2) * fact k)) := by
                  ac_rfl
            _ = (4 * (m + k + 1) + 6) * (k + 1) * fact (m + 2 * k + 2) := by rw [hM]
        have hterm2 : besselCoeff (m + k + 1) (k + 1) * (fact (m + 2) * fact (k + 1))
            = (m + 2) * (m + 1) * fact (m + 2 * k + 2) := by
          rw [hfm]
          calc besselCoeff (m + k + 1) (k + 1) * ((m + 2) * ((m + 1) * fact m) * fact (k + 1))
              = (m + 2) * (m + 1) * (besselCoeff (m + k + 1) (k + 1) * (fact m * fact (k + 1))) := by
                  ac_rfl
            _ = (m + 2) * (m + 1) * fact (m + 2 * k + 2) := by rw [hN]
        rw [hfL, hterm1, hterm2, ← Nat.add_mul, ← Nat.mul_assoc]
        congr 1
        exact poly_id_step m k

/-- Closed-form sum for `besselP n`: `∑_{k=0}^n (n+k)! / ((n-k)! * k!)`. -/
def besselPSum (n : Nat) : Int :=
  sumUpTo n (fun k => (besselCoeff n k : Int))

/-- Closed-form sum for `besselQ n`: `∑_{k=0}^n (-1)^(n-k) * (n+k)! / ((n-k)! * k!)`. -/
def besselQSum (n : Nat) : Int :=
  sumUpTo n (fun k => (-1 : Int) ^ (n - k) * (besselCoeff n k : Int))

theorem besselPSum_rec (n : Nat) :
    besselPSum (n + 2) = (4 * (n : Int) + 6) * besselPSum (n + 1) + besselPSum n := by
  unfold besselPSum
  rw [sumUpTo_shift (n + 1)]
  have hzero : (besselCoeff (n + 2) 0 : Int) = 1 := by simp [besselCoeff_zero_right]
  rw [hzero]
  have hstep : sumUpTo (n + 1) (fun k => (besselCoeff (n + 2) (k + 1) : Int))
      = sumUpTo (n + 1) (fun k => (4 * (n : Int) + 6) * (besselCoeff (n + 1) k : Int)
          + (besselCoeff n (k + 1) : Int)) := by
    congr 1
    funext k
    have hs := besselCoeff_step n k
    rw [hs, Int.ofNat_add, Int.ofNat_mul]
    have h4 : ((4 * n + 6 : Nat) : Int) = 4 * (n : Int) + 6 := by omega
    rw [h4]
  rw [hstep, sumUpTo_add, sumUpTo_mul_left]
  have htail : 1 + sumUpTo (n + 1) (fun k => (besselCoeff n (k + 1) : Int))
      = sumUpTo n (fun k => (besselCoeff n k : Int)) := by
    cases n with
    | zero =>
      simp [sumUpTo, besselCoeff_zero_right,
            besselCoeff_eq_zero_of_lt (n := 0) (k := 1) (by omega),
            besselCoeff_eq_zero_of_lt (n := 0) (k := 2) (by omega)]
    | succ m =>
      have hsh := sumUpTo_shift m (fun k => (besselCoeff (m + 1) k : Int))
      have hz0 : (besselCoeff (m + 1) 0 : Int) = 1 := by simp [besselCoeff_zero_right]
      rw [hz0] at hsh
      rw [hsh]
      conv => lhs; rhs; rw [sumUpTo, sumUpTo]
      have hz2 : (besselCoeff (m + 1) (m + 1 + 1) : Int) = 0 := by
        rw [besselCoeff_eq_zero_of_lt (by omega)]; rfl
      have hz3 : (besselCoeff (m + 1) (m + 1 + 1 + 1) : Int) = 0 := by
        rw [besselCoeff_eq_zero_of_lt (by omega)]; rfl
      rw [hz2, hz3]
      omega
  omega

theorem besselQSum_rec (n : Nat) :
    besselQSum (n + 2) = (4 * (n : Int) + 6) * besselQSum (n + 1) + besselQSum n := by
  unfold besselQSum
  rw [sumUpTo_shift (n + 1)]
  have h0 : (-1 : Int) ^ (n + 2 - 0) * (besselCoeff (n + 2) 0 : Int) = (-1 : Int) ^ n := by
    simp only [Nat.sub_zero, besselCoeff_zero_right, Int.ofNat_one, Int.mul_one]
    rw [Int.pow_succ, Int.pow_succ]
    omega
  rw [h0]
  have hstep : sumUpTo (n + 1) (fun k => (-1 : Int) ^ (n + 2 - (k + 1)) * (besselCoeff (n + 2) (k + 1) : Int))
      = sumUpTo (n + 1) (fun k => (4 * (n : Int) + 6) * ((-1 : Int) ^ (n + 1 - k) * (besselCoeff (n + 1) k : Int))
          + (-1 : Int) ^ (n - (k + 1)) * (besselCoeff n (k + 1) : Int)) := by
    congr 1
    funext k
    have hs := besselCoeff_step n k
    have hsub1 : n + 2 - (k + 1) = n + 1 - k := by omega
    rw [hsub1]
    have h4 : ((4 * n + 6 : Nat) : Int) = 4 * (n : Int) + 6 := by omega
    by_cases hkn : k + 1 ≤ n
    · have hpow : (-1 : Int) ^ (n + 1 - k) = (-1 : Int) ^ (n - (k + 1)) := by
        have : n + 1 - k = (n - (k + 1)) + 2 := by omega
        rw [this, Int.pow_succ, Int.pow_succ]
        omega
      rw [hs, Int.ofNat_add, Int.ofNat_mul, h4, Int.mul_add, ← hpow]
      have hc : (-1 : Int) ^ (n + 1 - k) * ((4 * (n : Int) + 6) * (besselCoeff (n + 1) k : Int))
          = (4 * (n : Int) + 6) * ((-1 : Int) ^ (n + 1 - k) * (besselCoeff (n + 1) k : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ (n + 1 - k)), Int.mul_assoc]
      rw [hc]
    · have hz : besselCoeff n (k + 1) = 0 := besselCoeff_eq_zero_of_lt (by omega)
      rw [hs, hz]
      simp only [Nat.add_zero, Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.ofNat_mul, h4]
      rw [← Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ (n + 1 - k)), Int.mul_assoc]
  rw [hstep, sumUpTo_add, sumUpTo_mul_left]
  have htail : (-1 : Int) ^ n + sumUpTo (n + 1) (fun k => (-1 : Int) ^ (n - (k + 1)) * (besselCoeff n (k + 1) : Int))
      = sumUpTo n (fun k => (-1 : Int) ^ (n - k) * (besselCoeff n k : Int)) := by
    cases n with
    | zero =>
      simp [sumUpTo, besselCoeff_zero_right,
            besselCoeff_eq_zero_of_lt (n := 0) (k := 1) (by omega),
            besselCoeff_eq_zero_of_lt (n := 0) (k := 2) (by omega)]
    | succ m =>
      have hsh := sumUpTo_shift m (fun k => (-1 : Int) ^ (m + 1 - k) * (besselCoeff (m + 1) k : Int))
      simp only [Nat.sub_zero, besselCoeff_zero_right, Int.ofNat_one, Int.mul_one] at hsh
      rw [hsh]
      conv => lhs; rhs; rw [sumUpTo, sumUpTo]
      have hz2 : (besselCoeff (m + 1) (m + 1 + 1) : Int) = 0 := by
        rw [besselCoeff_eq_zero_of_lt (by omega)]; rfl
      have hz3 : (besselCoeff (m + 1) (m + 1 + 1 + 1) : Int) = 0 := by
        rw [besselCoeff_eq_zero_of_lt (by omega)]; rfl
      rw [hz2, hz3]
      simp only [Int.mul_zero, Int.add_zero]
  omega

/-- Exact closed-form formula: `besselP n = ∑_{k=0}^n (n+k)! / ((n-k)! * k!)`. -/
theorem besselP_eq_sum (n : Nat) : besselP n = besselPSum n := by
  suffices h : ∀ k : Nat, besselP k = besselPSum k ∧ besselP (k + 1) = besselPSum (k + 1) from (h n).1
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [besselP, besselPSum_rec, ih.1, ih.2]

/-- Exact closed-form formula: `besselQ n = ∑_{k=0}^n (-1)^(n-k) * (n+k)! / ((n-k)! * k!)`. -/
theorem besselQ_eq_sum (n : Nat) : besselQ n = besselQSum n := by
  suffices h : ∀ k : Nat, besselQ k = besselQSum k ∧ besselQ (k + 1) = besselQSum (k + 1) from (h n).1
  intro k
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [besselQ, besselQSum_rec, ih.1, ih.2]

/-! ### 5. Exact Congruences mod `n(n+1)`, `n-1`, `n+2` and Theorem 16 Coprimality -/

private theorem dvd_besselCoeff_n (n k : Nat) (hk : 1 ≤ k) : n ∣ besselCoeff n k := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [besselCoeff, fallFact]
    exact ⟨choose (n + (k' + 1)) (k' + 1) * fallFact (n - 1) k', by ac_rfl⟩

private theorem dvd_besselCoeff_succ (n k : Nat) (hk : 1 ≤ k) : (n + 1) ∣ besselCoeff n k := by
  by_cases hkn : k ≤ n
  · rw [besselCoeff_eq_choose_rise n k hkn]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [riseFact]
      exact ⟨choose n (k' + 1) * riseFact (n + 2) k', by ac_rfl⟩
  · rw [besselCoeff_eq_zero_of_lt (by omega)]
    exact Nat.dvd_zero _

private theorem nat_coprime_self_succ (n : Nat) : Nat.gcd n (n + 1) = 1 := by
  have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left n (n + 1)
  have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right n (n + 1)
  have h3 : Nat.gcd n (n + 1) ∣ 1 := by
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  exact Nat.eq_one_of_dvd_one h3

private theorem nat_mul_dvd_of_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨x, hx⟩
  rw [hx] at hb
  have hbx : b ∣ x := nat_coprime_dvd_of_dvd_mul_left hcop hb
  rcases hbx with ⟨y, hy⟩
  exact ⟨y, by rw [hx, hy]; ac_rfl⟩

private theorem dvd_besselCoeff_mul (n k : Nat) (hk : 1 ≤ k) : n * (n + 1) ∣ besselCoeff n k :=
  nat_mul_dvd_of_coprime (nat_coprime_self_succ n) (dvd_besselCoeff_n n k hk) (dvd_besselCoeff_succ n k hk)

private theorem dvd_besselCoeff_pred (n k : Nat) (hk : 2 ≤ k) : (n - 1) ∣ besselCoeff n k := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k2 =>
      simp only [besselCoeff, fallFact]
      exact ⟨choose (n + (k2 + 2)) (k2 + 2) * n * fallFact (n - 1 - 1) k2, by ac_rfl⟩

private theorem dvd_besselCoeff_add_two (n k : Nat) (hk : 2 ≤ k) : (n + 2) ∣ besselCoeff n k := by
  by_cases hkn : k ≤ n
  · rw [besselCoeff_eq_choose_rise n k hkn]
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        simp only [riseFact]
        exact ⟨choose n (k2 + 2) * (n + 1) * riseFact (n + 3) k2, by ac_rfl⟩
  · rw [besselCoeff_eq_zero_of_lt (by omega)]
    exact Nat.dvd_zero _

/-- Exact congruence: `besselP n ≡ 1 [ZMOD n * (n + 1)]` for ALL `n : Nat`. -/
theorem besselP_congr_one_mod_mul (n : Nat) :
    ((n * (n + 1) : Nat) : Int) ∣ (besselP n - 1) := by
  rw [besselP_eq_sum]
  cases n with
  | zero => decide
  | succ m =>
    unfold besselPSum
    rw [sumUpTo_shift m]
    have h0 : (besselCoeff (m + 1) 0 : Int) = 1 := by simp [besselCoeff_zero_right]
    rw [h0]
    have hsub : 1 + sumUpTo m (fun k => (besselCoeff (m + 1) (k + 1) : Int)) - 1
        = sumUpTo m (fun k => (besselCoeff (m + 1) (k + 1) : Int)) := by omega
    rw [hsub]
    apply sumUpTo_dvd
    intro k _
    exact Int.ofNat_dvd.mpr (dvd_besselCoeff_mul (m + 1) (k + 1) (by omega))

/-- Exact congruence: `besselQ n ≡ (-1)^n [ZMOD n * (n + 1)]` for ALL `n : Nat`. -/
theorem besselQ_congr_sign_mod_mul (n : Nat) :
    ((n * (n + 1) : Nat) : Int) ∣ (besselQ n - (-1 : Int) ^ n) := by
  rw [besselQ_eq_sum]
  cases n with
  | zero => decide
  | succ m =>
    unfold besselQSum
    rw [sumUpTo_shift m]
    have h0 : (-1 : Int) ^ (m + 1 - 0) * (besselCoeff (m + 1) 0 : Int) = (-1 : Int) ^ (m + 1) := by
      simp [besselCoeff_zero_right]
    rw [h0]
    have hsub : (-1 : Int) ^ (m + 1) + sumUpTo m (fun k => (-1 : Int) ^ (m + 1 - (k + 1)) * (besselCoeff (m + 1) (k + 1) : Int))
          - (-1 : Int) ^ (m + 1)
        = sumUpTo m (fun k => (-1 : Int) ^ (m + 1 - (k + 1)) * (besselCoeff (m + 1) (k + 1) : Int)) := by omega
    rw [hsub]
    apply sumUpTo_dvd
    intro k _
    exact int_dvd_mul_right _ (Int.ofNat_dvd.mpr (dvd_besselCoeff_mul (m + 1) (k + 1) (by omega)))

private theorem int_quad_factor (m : Nat) :
    (((m + 3) * (m + 2) : Nat) : Int) - 2 = ((m : Int) + 1) * ((m : Int) + 4) := by
  have h1 : (((m + 3) * (m + 2) : Nat) : Int) = ((m : Int) + 3) * ((m : Int) + 2) := by
    rw [Int.ofNat_mul, Int.ofNat_add, Int.ofNat_add]; rfl
  rw [h1]
  simp only [Int.mul_add, Int.add_mul]
  omega

/-- Exact congruence: `besselP n ≡ 3 [ZMOD (n - 1)]` for all `n ≥ 1`. -/
theorem besselP_congr_three_mod_pred (n : Nat) (hn : 1 ≤ n) :
    ((n - 1 : Nat) : Int) ∣ (besselP n - 3) := by
  rw [besselP_eq_sum]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ m' =>
      unfold besselPSum
      rw [sumUpTo_shift (m' + 1), sumUpTo_shift m']
      have h0 : (besselCoeff (m' + 2) 0 : Int) = 1 := by simp [besselCoeff_zero_right]
      have h1 : (besselCoeff (m' + 2) 1 : Int) = ((m' + 3) * (m' + 2) : Nat) := by
        rw [besselCoeff_one_right]
      rw [h0, h1]
      have hsplit : 1 + ((((m' + 3) * (m' + 2) : Nat) : Int) +
          sumUpTo m' (fun k => (besselCoeff (m' + 2) (k + 2) : Int))) - 3
          = ((((m' + 3) * (m' + 2) : Nat) : Int) - 2) +
            sumUpTo m' (fun k => (besselCoeff (m' + 2) (k + 2) : Int)) := by omega
      rw [hsplit]
      apply Int.dvd_add
      · refine ⟨(m' : Int) + 4, ?_⟩
        have hsub : ((m' + 2 - 1 : Nat) : Int) = (m' : Int) + 1 := by omega
        rw [hsub]
        exact int_quad_factor m'
      · apply sumUpTo_dvd
        intro k _
        exact Int.ofNat_dvd.mpr (dvd_besselCoeff_pred (m' + 2) (k + 2) (by omega))

/-- Exact congruence: `besselQ n ≡ (-1)^(n - 1) [ZMOD (n - 1)]` for all `n ≥ 1`. -/
theorem besselQ_congr_sign_mod_pred (n : Nat) (hn : 1 ≤ n) :
    ((n - 1 : Nat) : Int) ∣ (besselQ n - (-1 : Int) ^ (n - 1)) := by
  rw [besselQ_eq_sum]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ m' =>
      unfold besselQSum
      rw [sumUpTo_shift (m' + 1), sumUpTo_shift m']
      have h0 : (-1 : Int) ^ (m' + 2 - 0) * (besselCoeff (m' + 2) 0 : Int) = -((-1 : Int) ^ (m' + 1)) := by
        simp only [Nat.sub_zero, besselCoeff_zero_right, Int.ofNat_one, Int.mul_one]
        rw [Int.pow_succ]; omega
      have h1 : (-1 : Int) ^ (m' + 2 - 1) * (besselCoeff (m' + 2) 1 : Int)
          = (-1 : Int) ^ (m' + 1) * (((m' + 3) * (m' + 2) : Nat) : Int) := by
        rw [besselCoeff_one_right]; rfl
      rw [h0, h1]
      have hsplit : -((-1 : Int) ^ (m' + 1)) + ((-1 : Int) ^ (m' + 1) * (((m' + 3) * (m' + 2) : Nat) : Int)
            + sumUpTo m' (fun k => (-1 : Int) ^ (m' + 2 - (k + 2)) * (besselCoeff (m' + 2) (k + 2) : Int)))
            - (-1 : Int) ^ (m' + 2 - 1)
          = (-1 : Int) ^ (m' + 1) * ((((m' + 3) * (m' + 2) : Nat) : Int) - 2)
            + sumUpTo m' (fun k => (-1 : Int) ^ (m' + 2 - (k + 2)) * (besselCoeff (m' + 2) (k + 2) : Int)) := by
        have hsub : m' + 2 - 1 = m' + 1 := by omega
        rw [hsub, Int.mul_sub]
        omega
      rw [hsplit]
      apply Int.dvd_add
      · apply int_dvd_mul_right
        refine ⟨(m' : Int) + 4, ?_⟩
        have hsub : ((m' + 2 - 1 : Nat) : Int) = (m' : Int) + 1 := by omega
        rw [hsub]
        exact int_quad_factor m'
      · apply sumUpTo_dvd
        intro k _
        exact int_dvd_mul_right _ (Int.ofNat_dvd.mpr (dvd_besselCoeff_pred (m' + 2) (k + 2) (by omega)))

/-- Exact congruence: `besselP n ≡ 3 [ZMOD (n + 2)]` for ALL `n : Nat`. -/
theorem besselP_congr_three_mod_add_two (n : Nat) :
    ((n + 2 : Nat) : Int) ∣ (besselP n - 3) := by
  rw [besselP_eq_sum]
  cases n with
  | zero => exact ⟨-1, by decide⟩
  | succ m =>
    cases m with
    | zero => exact ⟨0, by decide⟩
    | succ m' =>
      unfold besselPSum
      rw [sumUpTo_shift (m' + 1), sumUpTo_shift m']
      have h0 : (besselCoeff (m' + 2) 0 : Int) = 1 := by simp [besselCoeff_zero_right]
      have h1 : (besselCoeff (m' + 2) 1 : Int) = ((m' + 3) * (m' + 2) : Nat) := by
        rw [besselCoeff_one_right]
      rw [h0, h1]
      have hsplit : 1 + ((((m' + 3) * (m' + 2) : Nat) : Int) +
          sumUpTo m' (fun k => (besselCoeff (m' + 2) (k + 2) : Int))) - 3
          = ((((m' + 3) * (m' + 2) : Nat) : Int) - 2) +
            sumUpTo m' (fun k => (besselCoeff (m' + 2) (k + 2) : Int)) := by omega
      rw [hsplit]
      apply Int.dvd_add
      · refine ⟨(m' : Int) + 1, ?_⟩
        have hadd : ((m' + 2 + 2 : Nat) : Int) = (m' : Int) + 4 := by omega
        rw [hadd, int_quad_factor m', Int.mul_comm]
      · apply sumUpTo_dvd
        intro k _
        exact Int.ofNat_dvd.mpr (dvd_besselCoeff_add_two (m' + 2) (k + 2) (by omega))

/-- Exact congruence: `besselQ n ≡ (-1)^(n + 1) [ZMOD (n + 2)]` for ALL `n : Nat`.
    (Note: for `n ≥ 1`, `(-1)^(n + 1) = (-1)^(n - 1)`.) -/
theorem besselQ_congr_sign_mod_add_two (n : Nat) :
    ((n + 2 : Nat) : Int) ∣ (besselQ n - (-1 : Int) ^ (n + 1)) := by
  rw [besselQ_eq_sum]
  cases n with
  | zero => exact ⟨1, by decide⟩
  | succ m =>
    cases m with
    | zero => exact ⟨0, by decide⟩
    | succ m' =>
      unfold besselQSum
      rw [sumUpTo_shift (m' + 1), sumUpTo_shift m']
      have h0 : (-1 : Int) ^ (m' + 2 - 0) * (besselCoeff (m' + 2) 0 : Int) = -((-1 : Int) ^ (m' + 3)) := by
        simp only [Nat.sub_zero, besselCoeff_zero_right, Int.ofNat_one, Int.mul_one]
        have h3 : (-1 : Int) ^ (m' + 3) = (-1 : Int) ^ (m' + 2) * (-1) := Int.pow_succ (-1) (m' + 2)
        omega
      have h1 : (-1 : Int) ^ (m' + 2 - 1) * (besselCoeff (m' + 2) 1 : Int)
          = (-1 : Int) ^ (m' + 3) * (((m' + 3) * (m' + 2) : Nat) : Int) := by
        rw [besselCoeff_one_right]
        have hpow : (-1 : Int) ^ (m' + 2 - 1) = (-1 : Int) ^ (m' + 3) := by
          have : m' + 2 - 1 = m' + 1 := by omega
          rw [this]
          have h2 : (-1 : Int) ^ (m' + 3) = (-1 : Int) ^ (m' + 1) * (-1) * (-1) := by
            rw [Int.pow_succ, Int.pow_succ]
          omega
        rw [hpow]
      rw [h0, h1]
      have hsplit : -((-1 : Int) ^ (m' + 3)) + ((-1 : Int) ^ (m' + 3) * (((m' + 3) * (m' + 2) : Nat) : Int)
            + sumUpTo m' (fun k => (-1 : Int) ^ (m' + 2 - (k + 2)) * (besselCoeff (m' + 2) (k + 2) : Int)))
            - (-1 : Int) ^ (m' + 2 + 1)
          = (-1 : Int) ^ (m' + 3) * ((((m' + 3) * (m' + 2) : Nat) : Int) - 2)
            + sumUpTo m' (fun k => (-1 : Int) ^ (m' + 2 - (k + 2)) * (besselCoeff (m' + 2) (k + 2) : Int)) := by
        have hidx : m' + 2 + 1 = m' + 3 := by omega
        rw [hidx, Int.mul_sub]; omega
      rw [hsplit]
      apply Int.dvd_add
      · apply int_dvd_mul_right
        refine ⟨(m' : Int) + 1, ?_⟩
        have hadd : ((m' + 2 + 2 : Nat) : Int) = (m' : Int) + 4 := by omega
        rw [hadd, int_quad_factor m', Int.mul_comm]
      · apply sumUpTo_dvd
        intro k _
        exact int_dvd_mul_right _ (Int.ofNat_dvd.mpr (dvd_besselCoeff_add_two (m' + 2) (k + 2) (by omega)))

private theorem int_gcd_one_of_dvd_sub_unit {a : Int} {m : Nat} {u : Int}
    (hu : u = 1 ∨ u = -1) (hdvd : (m : Int) ∣ (a - u)) : Int.gcd a (m : Int) = 1 := by
  generalize hg : Int.gcd a (m : Int) = g
  have hga : (g : Int) ∣ a := by rw [← hg]; exact Int.gcd_dvd_left
  have hgm : (g : Int) ∣ (m : Int) := by rw [← hg]; exact Int.gcd_dvd_right
  have hgsub : (g : Int) ∣ (a - u) := Int.dvd_trans hgm hdvd
  have hgu : (g : Int) ∣ u := by
    have := Int.dvd_sub hga hgsub
    have heq : a - (a - u) = u := by omega
    rw [heq] at this
    exact this
  have hg1 : (g : Int) ∣ 1 := by
    rcases hu with rfl | rfl
    · exact hgu
    · rcases hgu with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)

private theorem int_gcd_mul_one {a : Int} {b c : Nat}
    (hb : Int.gcd a (b : Int) = 1) (hc : Int.gcd a (c : Int) = 1) :
    Int.gcd a ((b * c : Nat) : Int) = 1 := by
  unfold Int.gcd at hb hc ⊢
  simp only [Int.natAbs_ofNat] at hb hc ⊢
  exact nat_coprime_mul_right hb hc

/-- Theorem 16 Coprimality: `besselQ n` is coprime to `(n - 1) * n * (n + 1) * (n + 2)` for all `n ≥ 2`. -/
theorem besselQ_coprime_four_factors (n : Nat) (hn : 2 ≤ n) :
    Int.gcd (besselQ n) (((n - 1) * n * (n + 1) * (n + 2) : Nat) : Int) = 1 := by
  have h1 : Int.gcd (besselQ n) ((n - 1 : Nat) : Int) = 1 :=
    int_gcd_one_of_dvd_sub_unit (neg_one_pow_cases (n - 1)) (besselQ_congr_sign_mod_pred n (by omega))
  have h23 : Int.gcd (besselQ n) ((n * (n + 1) : Nat) : Int) = 1 :=
    int_gcd_one_of_dvd_sub_unit (neg_one_pow_cases n) (besselQ_congr_sign_mod_mul n)
  have h4 : Int.gcd (besselQ n) ((n + 2 : Nat) : Int) = 1 :=
    int_gcd_one_of_dvd_sub_unit (neg_one_pow_cases (n + 1)) (besselQ_congr_sign_mod_add_two n)
  have hassoc : (n - 1) * n * (n + 1) * (n + 2) = (n - 1) * (n * (n + 1)) * (n + 2) := by ac_rfl
  rw [hassoc]
  exact int_gcd_mul_one (int_gcd_mul_one h1 h23) h4

/-! ### 6. Theorem 7: Universal Composite Monodromy & Palindrome Theorem -/

private theorem emod_eq_of_dvd_sub {a b m : Int} (h : m ∣ (a - b)) : a % m = b % m := by
  rcases h with ⟨k, hk⟩
  have hab : a = b + m * k := by omega
  rw [hab, Int.add_mul_emod_self_left]

/-- Universal Composite Monodromy for `besselP` (Theorem 7, Part 1):
    For ALL composite or prime `M ≥ 1` and ALL `n : Nat`, `besselP (n + M) ≡ besselP n [ZMOD M]`. -/
theorem besselP_monodromy_dvd (M : Nat) (hM : 1 ≤ M) (n : Nat) :
    (M : Int) ∣ (besselP (n + M) - besselP n) := by
  suffices h : ∀ k : Nat, (M : Int) ∣ (besselP (k + M) - besselP k)
      ∧ (M : Int) ∣ (besselP (k + 1 + M) - besselP (k + 1)) from (h n).1
  intro k
  induction k with
  | zero =>
    constructor
    · have hm := besselP_congr_one_mod_mul M
      have hdiv : (M : Int) ∣ ((M * (M + 1) : Nat) : Int) :=
        Int.ofNat_dvd.mpr ⟨M + 1, rfl⟩
      simpa [besselP] using Int.dvd_trans hdiv hm
    · have hm := besselP_congr_three_mod_pred (1 + M) (by omega)
      have hsub : 1 + M - 1 = M := by omega
      rw [hsub] at hm
      simpa [besselP] using hm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hidx : k + 1 + 1 + M = (k + M) + 2 := by omega
    rw [hidx]
    simp only [besselP]
    have hrew :
        (4 * ((k + M : Nat) : Int) + 6) * besselP (k + M + 1) + besselP (k + M)
          - ((4 * (k : Int) + 6) * besselP (k + 1) + besselP k)
        = (M : Int) * (4 * besselP (k + M + 1))
          + (4 * (k : Int) + 6) * (besselP (k + 1 + M) - besselP (k + 1))
          + (besselP (k + M) - besselP k) := by
      have h1 : k + M + 1 = k + 1 + M := by omega
      have h2 : 4 * ((k + M : Nat) : Int) + 6 = 4 * (M : Int) + (4 * (k : Int) + 6) := by omega
      rw [h1, h2, Int.add_mul, Int.mul_sub]
      have h3 : 4 * (M : Int) * besselP (k + 1 + M) = (M : Int) * (4 * besselP (k + 1 + M)) := by
        rw [← Int.mul_assoc, Int.mul_comm 4 (M : Int), Int.mul_assoc]
      rw [h3]
      omega
    rw [hrew]
    exact Int.dvd_add (Int.dvd_add ⟨4 * besselP (k + M + 1), rfl⟩ (int_dvd_mul_right _ ih.2)) ih.1

theorem besselP_monodromy (M : Nat) (hM : 1 ≤ M) (n : Nat) :
    besselP (n + M) % (M : Int) = besselP n % (M : Int) :=
  emod_eq_of_dvd_sub (besselP_monodromy_dvd M hM n)

/-- Universal Composite Monodromy for `besselQ` (Theorem 7, Part 2):
    For ALL `M ≥ 1` and ALL `n : Nat`, `besselQ (n + M) ≡ (-1)^M * besselQ n [ZMOD M]`. -/
theorem besselQ_monodromy_dvd (M : Nat) (hM : 1 ≤ M) (n : Nat) :
    (M : Int) ∣ (besselQ (n + M) - (-1 : Int) ^ M * besselQ n) := by
  suffices h : ∀ k : Nat, (M : Int) ∣ (besselQ (k + M) - (-1 : Int) ^ M * besselQ k)
      ∧ (M : Int) ∣ (besselQ (k + 1 + M) - (-1 : Int) ^ M * besselQ (k + 1)) from (h n).1
  intro k
  induction k with
  | zero =>
    constructor
    · have hm := besselQ_congr_sign_mod_mul M
      have hdiv : (M : Int) ∣ ((M * (M + 1) : Nat) : Int) :=
        Int.ofNat_dvd.mpr ⟨M + 1, rfl⟩
      simpa [besselQ] using Int.dvd_trans hdiv hm
    · have hm := besselQ_congr_sign_mod_pred (1 + M) (by omega)
      have hsub : 1 + M - 1 = M := by omega
      rw [hsub] at hm
      simpa [besselQ] using hm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hidx : k + 1 + 1 + M = (k + M) + 2 := by omega
    rw [hidx]
    simp only [besselQ]
    have hrew :
        (4 * ((k + M : Nat) : Int) + 6) * besselQ (k + M + 1) + besselQ (k + M)
          - (-1 : Int) ^ M * ((4 * (k : Int) + 6) * besselQ (k + 1) + besselQ k)
        = (M : Int) * (4 * besselQ (k + M + 1))
          + (4 * (k : Int) + 6) * (besselQ (k + 1 + M) - (-1 : Int) ^ M * besselQ (k + 1))
          + (besselQ (k + M) - (-1 : Int) ^ M * besselQ k) := by
      have h1 : k + M + 1 = k + 1 + M := by omega
      have h2 : 4 * ((k + M : Nat) : Int) + 6 = 4 * (M : Int) + (4 * (k : Int) + 6) := by omega
      rw [h1, h2, Int.add_mul, Int.mul_sub, Int.mul_add]
      have h3 : (4 * (k : Int) + 6) * ((-1 : Int) ^ M * besselQ (k + 1))
          = (-1 : Int) ^ M * ((4 * (k : Int) + 6) * besselQ (k + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (4 * (k : Int) + 6), Int.mul_assoc]
      have h4 : 4 * (M : Int) * besselQ (k + 1 + M) = (M : Int) * (4 * besselQ (k + 1 + M)) := by
        rw [← Int.mul_assoc, Int.mul_comm 4 (M : Int), Int.mul_assoc]
      rw [h3, h4]
      omega
    rw [hrew]
    exact Int.dvd_add (Int.dvd_add ⟨4 * besselQ (k + M + 1), rfl⟩ (int_dvd_mul_right _ ih.2)) ih.1

theorem besselQ_monodromy (M : Nat) (hM : 1 ≤ M) (n : Nat) :
    (besselQ (n + M) - (-1 : Int) ^ M * besselQ n) % (M : Int) = 0 :=
  Int.emod_eq_zero_of_dvd (besselQ_monodromy_dvd M hM n)

/-- Universal Composite Palindrome for `besselP` (Theorem 7, Part 3):
    For ALL `M ≥ 1` and ALL `j < M`, `besselP (M - 1 - j) ≡ besselP j [ZMOD M]`. -/
theorem besselP_palindrome_dvd (M : Nat) (hM : 1 ≤ M) (j : Nat) (hj : j < M) :
    (M : Int) ∣ (besselP (M - 1 - j) - besselP j) := by
  suffices h : ∀ k : Nat, (k < M → (M : Int) ∣ (besselP (M - 1 - k) - besselP k))
      ∧ (k + 1 < M → (M : Int) ∣ (besselP (M - 1 - (k + 1)) - besselP (k + 1))) from (h j).1 hj
  intro k
  induction k with
  | zero =>
    constructor
    · intro _
      have hm := besselP_congr_one_mod_mul (M - 1)
      have hdiv : (M : Int) ∣ (((M - 1) * ((M - 1) + 1) : Nat) : Int) := by
        have : (M - 1) + 1 = M := by omega
        rw [this]
        exact Int.ofNat_dvd.mpr ⟨M - 1, Nat.mul_comm _ _⟩
      simpa [besselP] using Int.dvd_trans hdiv hm
    · intro h1M
      have hm := besselP_congr_three_mod_add_two (M - 2)
      have hadd : (M - 2) + 2 = M := by omega
      have hsub : M - 1 - 1 = M - 2 := by omega
      rw [hadd] at hm
      rw [hsub]
      simpa [besselP] using hm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    intro hk2M
    have ih1 := ih.1 (by omega)
    have ih2 := ih.2 (by omega)
    let r := M - 1 - (k + 2)
    have hr_def : M - 1 - (k + 1 + 1) = r := rfl
    have hr1 : M - 1 - (k + 1) = r + 1 := by omega
    have hr2 : M - 1 - k = r + 2 := by omega
    rw [hr1] at ih2
    rw [hr2] at ih1
    rw [hr_def]
    have hrec : besselP (r + 2) = (4 * (r : Int) + 6) * besselP (r + 1) + besselP r := rfl
    have hP2 : besselP (k + 1 + 1) = (4 * (k : Int) + 6) * besselP (k + 1) + besselP k := rfl
    have hrew : besselP r - besselP (k + 1 + 1)
        = (besselP (r + 2) - besselP k)
          + (4 * (k : Int) + 6) * (besselP (r + 1) - besselP (k + 1))
          - (M : Int) * (4 * besselP (r + 1)) := by
      have h4r : 4 * (r : Int) + 6 = 4 * (M : Int) - (4 * (k : Int) + 6) := by omega
      rw [h4r] at hrec
      have hmul : (4 * (M : Int) - (4 * (k : Int) + 6)) * besselP (r + 1)
          = (M : Int) * (4 * besselP (r + 1)) - (4 * (k : Int) + 6) * besselP (r + 1) := by
        rw [Int.sub_mul]
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm 4 (M : Int), Int.mul_assoc]
      rw [hmul] at hrec
      rw [hP2, Int.mul_sub]
      omega
    rw [hrew]
    exact Int.dvd_sub (Int.dvd_add ih1 (int_dvd_mul_right _ ih2)) ⟨4 * besselP (r + 1), rfl⟩

theorem besselP_palindrome (M : Nat) (hM : 1 ≤ M) (j : Nat) (hj : j < M) :
    besselP (M - 1 - j) % (M : Int) = besselP j % (M : Int) :=
  emod_eq_of_dvd_sub (besselP_palindrome_dvd M hM j hj)

/-- Universal Composite Palindrome for `besselQ` (Theorem 7, Part 4):
    For ALL `M ≥ 1` and ALL `j < M`, `besselQ (M - 1 - j) ≡ (-1)^(M - 1) * besselQ j [ZMOD M]`. -/
theorem besselQ_palindrome_dvd (M : Nat) (hM : 1 ≤ M) (j : Nat) (hj : j < M) :
    (M : Int) ∣ (besselQ (M - 1 - j) - (-1 : Int) ^ (M - 1) * besselQ j) := by
  suffices h : ∀ k : Nat, (k < M → (M : Int) ∣ (besselQ (M - 1 - k) - (-1 : Int) ^ (M - 1) * besselQ k))
      ∧ (k + 1 < M → (M : Int) ∣ (besselQ (M - 1 - (k + 1)) - (-1 : Int) ^ (M - 1) * besselQ (k + 1))) from
    (h j).1 hj
  intro k
  induction k with
  | zero =>
    constructor
    · intro _
      have hm := besselQ_congr_sign_mod_mul (M - 1)
      have hdiv : (M : Int) ∣ (((M - 1) * ((M - 1) + 1) : Nat) : Int) := by
        have : (M - 1) + 1 = M := by omega
        rw [this]
        exact Int.ofNat_dvd.mpr ⟨M - 1, Nat.mul_comm _ _⟩
      simpa [besselQ] using Int.dvd_trans hdiv hm
    · intro h1M
      have hm := besselQ_congr_sign_mod_add_two (M - 2)
      have hadd : (M - 2) + 2 = M := by omega
      have hsub1 : M - 1 - 1 = M - 2 := by omega
      have hsub2 : (M - 2) + 1 = M - 1 := by omega
      rw [hadd, hsub2] at hm
      rw [hsub1]
      simpa [besselQ] using hm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    intro hk2M
    have ih1 := ih.1 (by omega)
    have ih2 := ih.2 (by omega)
    let r := M - 1 - (k + 2)
    have hr_def : M - 1 - (k + 1 + 1) = r := rfl
    have hr1 : M - 1 - (k + 1) = r + 1 := by omega
    have hr2 : M - 1 - k = r + 2 := by omega
    rw [hr1] at ih2
    rw [hr2] at ih1
    rw [hr_def]
    have hrec : besselQ (r + 2) = (4 * (r : Int) + 6) * besselQ (r + 1) + besselQ r := rfl
    have hQ2 : besselQ (k + 1 + 1) = (4 * (k : Int) + 6) * besselQ (k + 1) + besselQ k := rfl
    have hrew : besselQ r - (-1 : Int) ^ (M - 1) * besselQ (k + 1 + 1)
        = (besselQ (r + 2) - (-1 : Int) ^ (M - 1) * besselQ k)
          + (4 * (k : Int) + 6) * (besselQ (r + 1) - (-1 : Int) ^ (M - 1) * besselQ (k + 1))
          - (M : Int) * (4 * besselQ (r + 1)) := by
      have h4r : 4 * (r : Int) + 6 = 4 * (M : Int) - (4 * (k : Int) + 6) := by omega
      rw [h4r] at hrec
      have hmul : (4 * (M : Int) - (4 * (k : Int) + 6)) * besselQ (r + 1)
          = (M : Int) * (4 * besselQ (r + 1)) - (4 * (k : Int) + 6) * besselQ (r + 1) := by
        rw [Int.sub_mul]
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm 4 (M : Int), Int.mul_assoc]
      rw [hmul] at hrec
      have hcomm : (4 * (k : Int) + 6) * ((-1 : Int) ^ (M - 1) * besselQ (k + 1))
          = (-1 : Int) ^ (M - 1) * ((4 * (k : Int) + 6) * besselQ (k + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (4 * (k : Int) + 6), Int.mul_assoc]
      rw [hQ2, Int.mul_sub, Int.mul_add, hcomm]
      omega
    rw [hrew]
    exact Int.dvd_sub (Int.dvd_add ih1 (int_dvd_mul_right _ ih2)) ⟨4 * besselQ (r + 1), rfl⟩

theorem besselQ_palindrome (M : Nat) (hM : 1 ≤ M) (j : Nat) (hj : j < M) :
    (besselQ (M - 1 - j) - (-1 : Int) ^ (M - 1) * besselQ j) % (M : Int) = 0 :=
  Int.emod_eq_zero_of_dvd (besselQ_palindrome_dvd M hM j hj)

end PiPlusE.BesselMonodromy
