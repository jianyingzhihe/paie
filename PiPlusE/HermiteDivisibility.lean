/-
Copyright (c) 2026. All rights reserved.
Module 3: `PiPlusE.HermiteDivisibility`

Formalizes Theorem 3A.1 Part 2 — Exact `2^(n - 1)` Divisibility of the 4×4 Hermite Cubic Matrix:
1. Odd double-factorial identity: `(2 * r)! = 2 ^ r * r! * oddDoubleFact r` for all `r : Nat`.
2. Exact binomial-factorial identity for all `m, r, s : Nat` with `r ≤ m`:
   `choose m r * 2^(m - r) * ((m + r + s)! / m!) = 2^m * choose (m + r) (2 * r) * oddDoubleFact r * ((m + r + s)! / (m + r)!)`
   and immediate divisibility `2^m ∣ choose m r * 2^(m - r) * ((m + r + s)! / m!)`.
3. Formal Hermite polynomial evaluation operator `hermiteEval (m : Nat) (p : List Int) : Int`
   computing `∑_t c_t * ((m + t)! / m!)`, proving `(2 : Int)^m ∣ hermiteEval m ((u + σ)^m * Q(u))`
   for ANY `Q : List Int` and `σ ∈ {2, -2}`.
4. Exact 4×4 Hermite cubic matrix `hermite4Entry (n : Nat) (i j : Fin 4) : Int` (matching
   `round4_target3A_cubic.py`), proving:
   - For ALL `n ≥ 1` and ALL `i, j : Fin 4`: `(2 : Int)^(n - 1) ∣ hermite4Entry n i j`
   - Concrete determinant verifications: `det4 (hermite4Entry n) = 144^n` for `n = 1, 2, 3`.
-/

import PiPlusE.BesselMonodromy

namespace PiPlusE.HermiteDivisibility

open PiPlusE.BesselMonodromy

/-! ### 1. Odd Double Factorial & Core Binomial-Factorial Identity -/

/-- Odd double factorial: `oddDoubleFact r = (2r - 1)!! = 1 * 3 * 5 * ... * (2r - 1)`. -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | r + 1 => (2 * r + 1) * oddDoubleFact r

/-- Exact identity: `(2 * r)! = 2 ^ r * r! * (2r - 1)!!` for all `r : Nat`. -/
theorem fact_two_mul (r : Nat) : fact (2 * r) = 2 ^ r * fact r * oddDoubleFact r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h1]
    simp only [fact, oddDoubleFact]
    rw [ih, Nat.pow_succ]
    have h2 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    rw [h2]
    ac_rfl

theorem fact_dvd_fact {m n : Nat} (h : m ≤ n) : fact m ∣ fact n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact ⟨1, rfl⟩
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rcases ih hmn with ⟨k, hk⟩
      exact ⟨(n + 1) * k, by simp only [fact, hk]; ac_rfl⟩
    · have hm : m = n + 1 := by omega
      subst hm
      exact ⟨1, (Nat.mul_one _).symm⟩

/-- Exact closed-form binomial-factorial identity (Theorem 3A.1 Part 2 core):
    `choose m r * 2^(m - r) * ((m + r + s)! / m!)
     = 2^m * choose (m + r) (2 * r) * oddDoubleFact r * ((m + r + s)! / (m + r)!)`. -/
theorem hermite_binom_identity (m r s : Nat) (hrm : r ≤ m) :
    choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m)
    = 2 ^ m * choose (m + r) (2 * r) * oddDoubleFact r * (fact (m + r + s) / fact (m + r)) := by
  have hden_pos : 0 < fact (2 * r) * fact (m - r) * fact m * fact (m + r) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hden_pos
  have hdiv1 : (fact (m + r + s) / fact m) * fact m = fact (m + r + s) :=
    Nat.div_mul_cancel (fact_dvd_fact (by omega))
  have hdiv2 : (fact (m + r + s) / fact (m + r)) * fact (m + r) = fact (m + r + s) :=
    Nat.div_mul_cancel (fact_dvd_fact (by omega))
  have hch1 : choose m r * (fact r * fact (m - r)) = fact m := choose_mul_fact m r hrm
  have hch2 : choose (m + r) (2 * r) * (fact (2 * r) * fact (m - r)) = fact (m + r) := by
    have := choose_mul_fact (m + r) (2 * r) (by omega)
    have hsub : (m + r) - 2 * r = m - r := by omega
    rw [hsub] at this
    exact this
  have hpow : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hL :
      choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m)
        * (fact (2 * r) * fact (m - r) * fact m * fact (m + r))
      = 2 ^ m * fact m * oddDoubleFact r * fact (m + r + s) * fact (m + r) := by
    rw [fact_two_mul r]
    calc choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m)
            * (2 ^ r * fact r * oddDoubleFact r * fact (m - r) * fact m * fact (m + r))
        = (2 ^ (m - r) * 2 ^ r) * (choose m r * (fact r * fact (m - r)))
            * oddDoubleFact r * ((fact (m + r + s) / fact m) * fact m) * fact (m + r) := by ac_rfl
      _ = 2 ^ m * fact m * oddDoubleFact r * fact (m + r + s) * fact (m + r) := by
            rw [hpow, hch1, hdiv1]
  have hR :
      2 ^ m * choose (m + r) (2 * r) * oddDoubleFact r * (fact (m + r + s) / fact (m + r))
        * (fact (2 * r) * fact (m - r) * fact m * fact (m + r))
      = 2 ^ m * fact m * oddDoubleFact r * fact (m + r + s) * fact (m + r) := by
    calc 2 ^ m * choose (m + r) (2 * r) * oddDoubleFact r * (fact (m + r + s) / fact (m + r))
            * (fact (2 * r) * fact (m - r) * fact m * fact (m + r))
        = 2 ^ m * fact m * oddDoubleFact r * ((fact (m + r + s) / fact (m + r)) * fact (m + r))
            * (choose (m + r) (2 * r) * (fact (2 * r) * fact (m - r))) := by ac_rfl
      _ = 2 ^ m * fact m * oddDoubleFact r * fact (m + r + s) * fact (m + r) := by
            rw [hdiv2, hch2]
  rw [hL, hR]

/-- Direct corollary: `2 ^ m` divides `choose m r * 2^(m - r) * ((m + r + s)! / m!)`. -/
theorem two_pow_dvd_hermite_binom (m r s : Nat) (hrm : r ≤ m) :
    2 ^ m ∣ choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m) := by
  rw [hermite_binom_identity m r s hrm]
  exact ⟨choose (m + r) (2 * r) * oddDoubleFact r * (fact (m + r + s) / fact (m + r)), by ac_rfl⟩

/-! ### 2. Polynomial Arithmetic & Formal Hermite Evaluation Operator -/

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

/-- Auxiliary Hermite linear functional at shifted exponent `m + offset`:
    maps `∑_t c_t u^t` to `∑_t c_t * ((m + offset + t)! / m!)`. -/
def hermiteEvalAux (m offset : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * ((fact (m + offset) / fact m : Nat) : Int) + hermiteEvalAux m (offset + 1) cs

/-- Formal Hermite polynomial evaluation operator:
    for `f(u) = u^m * p(u)`, computes `(1 / m!) * ∫_0^∞ e^{-u} f(u) du = ∑_t c_t * ((m + t)! / m!)`. -/
def hermiteEval (m : Nat) (p : List Int) : Int :=
  hermiteEvalAux m 0 p

theorem hermiteEvalAux_add (m offset : Nat) (p q : List Int) :
    hermiteEvalAux m offset (polyAdd p q) = hermiteEvalAux m offset p + hermiteEvalAux m offset q := by
  induction p generalizing q offset with
  | nil =>
    cases q <;> simp [polyAdd, hermiteEvalAux]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, hermiteEvalAux]
    | cons b q =>
      simp only [polyAdd, hermiteEvalAux, Int.add_mul]
      rw [ih (offset + 1) q]
      omega

theorem hermiteEvalAux_scale (m offset : Nat) (c : Int) (p : List Int) :
    hermiteEvalAux m offset (polyScale c p) = c * hermiteEvalAux m offset p := by
  induction p generalizing offset with
  | nil => simp [polyScale, hermiteEvalAux]
  | cons a p ih =>
    simp only [polyScale, hermiteEvalAux, Int.mul_add, Int.mul_assoc]
    rw [ih (offset + 1)]

theorem hermiteEvalAux_cons_zero (m offset : Nat) (p : List Int) :
    hermiteEvalAux m offset (0 :: p) = hermiteEvalAux m (offset + 1) p := by
  simp [hermiteEvalAux]

theorem hermiteEvalAux_mul_nil_right (m offset : Nat) (p : List Int) :
    hermiteEvalAux m offset (polyMul p []) = 0 := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, polyScale, polyAdd, hermiteEvalAux_cons_zero]
    exact ih (offset + 1)

theorem hermiteEvalAux_mul_cons_zero_right (m offset : Nat) (p q : List Int) :
    hermiteEvalAux m offset (polyMul p (0 :: q)) = hermiteEvalAux m (offset + 1) (polyMul p q) := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, polyScale, Int.mul_zero]
    rw [hermiteEvalAux_add, hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero,
        hermiteEvalAux_scale, hermiteEvalAux_add, hermiteEvalAux_scale,
        hermiteEvalAux_cons_zero, ih (offset + 1)]

theorem hermiteEvalAux_mul_add_right (m offset : Nat) (p q1 q2 : List Int) :
    hermiteEvalAux m offset (polyMul p (polyAdd q1 q2))
    = hermiteEvalAux m offset (polyMul p q1) + hermiteEvalAux m offset (polyMul p q2) := by
  induction p generalizing offset with
  | nil => simp [polyMul, hermiteEvalAux]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_add, hermiteEvalAux_add,
        hermiteEvalAux_scale, hermiteEvalAux_scale, hermiteEvalAux_scale,
        hermiteEvalAux_add, Int.mul_add,
        hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero,
        ih (offset + 1)]
    omega

theorem hermiteEvalAux_mul_scale_right (m offset : Nat) (c : Int) (p q : List Int) :
    hermiteEvalAux m offset (polyMul p (polyScale c q)) = c * hermiteEvalAux m offset (polyMul p q) := by
  induction p generalizing offset with
  | nil => simp [polyMul, hermiteEvalAux]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_add,
        hermiteEvalAux_scale, hermiteEvalAux_scale, hermiteEvalAux_scale,
        hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero,
        ih (offset + 1), Int.mul_add]
    have hc : a * (c * hermiteEvalAux m offset q) = c * (a * hermiteEvalAux m offset q) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    rw [hc]

theorem hermiteEvalAux_mul_comm (m offset : Nat) (p q : List Int) :
    hermiteEvalAux m offset (polyMul p q) = hermiteEvalAux m offset (polyMul q p) := by
  induction p generalizing offset with
  | nil =>
    simp only [polyMul, hermiteEvalAux]
    rw [hermiteEvalAux_mul_nil_right]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_cons_zero, ih (offset + 1)]
    have hdecomp : polyAdd (polyScale a [1]) (0 :: p) = a :: p := by
      cases p <;> simp [polyScale, polyAdd]
    have hsplit : hermiteEvalAux m offset (polyMul q (a :: p))
        = hermiteEvalAux m offset (polyMul q (polyAdd (polyScale a [1]) (0 :: p))) := by
      rw [hdecomp]
    rw [hsplit, hermiteEvalAux_mul_add_right, hermiteEvalAux_mul_scale_right,
        hermiteEvalAux_mul_cons_zero_right]
    have hone : hermiteEvalAux m offset (polyMul q [1]) = hermiteEvalAux m offset q := by
      clear ih hdecomp hsplit
      induction q generalizing offset with
      | nil => rfl
      | cons b q ihq =>
        simp only [polyMul, polyScale, Int.mul_one, polyAdd, Int.add_zero, hermiteEvalAux]
        rw [ihq (offset + 1)]
    rw [hone]

theorem hermiteEvalAux_mul_assoc (m offset : Nat) (p q r : List Int) :
    hermiteEvalAux m offset (polyMul (polyMul p q) r)
    = hermiteEvalAux m offset (polyMul p (polyMul q r)) := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_cons_zero]
    rw [hermiteEvalAux_mul_comm m offset (polyAdd (polyScale a q) (0 :: polyMul p q)) r]
    rw [hermiteEvalAux_mul_add_right, hermiteEvalAux_mul_scale_right,
        hermiteEvalAux_mul_cons_zero_right]
    rw [hermiteEvalAux_mul_comm m offset r q, hermiteEvalAux_mul_comm m (offset + 1) r (polyMul p q)]
    rw [ih (offset + 1)]

theorem hermiteEvalAux_dvd_mul_right (m : Nat) (d : Int) (p : List Int)
    (hp : ∀ offset : Nat, d ∣ hermiteEvalAux m offset p) :
    ∀ (q : List Int) (offset : Nat), d ∣ hermiteEvalAux m offset (polyMul p q) := by
  intro q
  induction q with
  | nil =>
    intro offset
    rw [hermiteEvalAux_mul_nil_right]
    exact Int.dvd_zero d
  | cons b q ih =>
    intro offset
    rw [hermiteEvalAux_mul_comm]
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_cons_zero, hermiteEvalAux_mul_comm]
    exact Int.dvd_add (int_dvd_mul_right b (hp offset)) (ih (offset + 1))

/-! ### 3. Binomial Expansion of `(u + σ)^k` under `hermiteEvalAux` & `2^m` Divisibility -/

private def binomEvalSum (m s k : Nat) (σ : Int) : Int :=
  sumUpTo k (fun r => (choose k r : Int) * σ ^ (k - r) * ((fact (m + r + s) / fact m : Nat) : Int))

private theorem hermiteEvalAux_pow_lin (m : Nat) (σ : Int) (k : Nat) :
    ∀ s : Nat, hermiteEvalAux m s (polyPow [σ, 1] k) = binomEvalSum m s k σ := by
  induction k with
  | zero =>
    intro s
    simp [polyPow, hermiteEvalAux, binomEvalSum, sumUpTo, choose, Int.pow_zero]
  | succ k ih =>
    intro s
    simp only [polyPow, polyMul, polyScale, Int.one_mul, polyAdd]
    have hlin : ∀ (P : List Int),
        hermiteEvalAux m s (polyAdd (polyScale σ P) (0 :: polyAdd (polyScale 1 P) [0]))
        = σ * hermiteEvalAux m s P + hermiteEvalAux m (s + 1) P := by
      intro P
      rw [hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_cons_zero,
          hermiteEvalAux_add, hermiteEvalAux_scale, Int.one_mul]
      simp [hermiteEvalAux]
    rw [hlin, ih s, ih (s + 1)]
    unfold binomEvalSum
    rw [← sumUpTo_mul_left]
    cases k with
    | zero =>
      simp only [sumUpTo, choose, Nat.sub_self, Int.pow_zero, Nat.add_zero]
      have h1 : σ ^ 1 = σ := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h2 : m + 1 + s = m + (s + 1) := by omega
      rw [h1, h2]
      simp only [Int.ofNat_one, Int.one_mul]
    | succ k' =>
      let fR : Nat → Int := fun r =>
        (choose (k' + 2) r : Int) * σ ^ (k' + 2 - r) * ((fact (m + r + s) / fact m : Nat) : Int)
      let fL1 : Nat → Int := fun r =>
        σ * ((choose (k' + 1) r : Int) * σ ^ (k' + 1 - r) * ((fact (m + r + s) / fact m : Nat) : Int))
      let fL2 : Nat → Int := fun r =>
        (choose (k' + 1) r : Int) * σ ^ (k' + 1 - r) * ((fact (m + r + (s + 1)) / fact m : Nat) : Int)
      change sumUpTo (k' + 1) fL1 + sumUpTo (k' + 1) fL2 = sumUpTo (k' + 2) fR
      have hR_split : sumUpTo (k' + 2) fR = fR 0 + sumUpTo k' (fun r => fR (r + 1)) + fR (k' + 2) := by
        have h1 : sumUpTo (k' + 2) fR = sumUpTo (k' + 1) fR + fR (k' + 2) := rfl
        rw [h1, sumUpTo_shift k' fR]
      have hL1_split : sumUpTo (k' + 1) fL1 = fL1 0 + sumUpTo k' (fun r => fL1 (r + 1)) :=
        sumUpTo_shift k' fL1
      have hL2_split : sumUpTo (k' + 1) fL2 = sumUpTo k' fL2 + fL2 (k' + 1) := rfl
      rw [hR_split, hL1_split, hL2_split]
      have ht0 : fL1 0 = fR 0 := by
        dsimp only [fL1, fR]
        simp only [choose_zero_right, Nat.sub_zero, Int.ofNat_one, Int.one_mul]
        rw [← Int.mul_assoc]
        congr 1
        rw [Int.pow_succ σ (k' + 1), Int.mul_comm]
      have htl : fL2 (k' + 1) = fR (k' + 2) := by
        dsimp only [fL2, fR]
        simp only [choose_self, Nat.sub_self, Int.pow_zero]
        have hidx : m + (k' + 1) + (s + 1) = m + (k' + 2) + s := by omega
        rw [hidx]
      have hmid : sumUpTo k' (fun r => fL1 (r + 1)) + sumUpTo k' fL2
          = sumUpTo k' (fun r => fR (r + 1)) := by
        rw [← sumUpTo_add]
        suffices hcongr : ∀ (N : Nat) (f g : Nat → Int),
            (∀ r, r ≤ N → f r = g r) → sumUpTo N f = sumUpTo N g by
          apply hcongr
          intro r hr
          dsimp only [fL1, fL2, fR]
          have hsub1 : k' + 2 - (r + 1) = (k' + 1 - (r + 1)) + 1 := by omega
          have hsub2 : k' + 1 - r = k' + 2 - (r + 1) := by omega
          have hidx : m + r + (s + 1) = m + (r + 1) + s := by omega
          have hch : (choose (k' + 2) (r + 1) : Int)
              = (choose (k' + 1) r : Int) + (choose (k' + 1) (r + 1) : Int) := by
            simp only [choose, Int.ofNat_add]
          rw [hidx, hsub2, hch]
          have hpow : σ * ((choose (k' + 1) (r + 1) : Int) * σ ^ (k' + 1 - (r + 1)))
              = (choose (k' + 1) (r + 1) : Int) * σ ^ (k' + 2 - (r + 1)) := by
            rw [hsub1, Int.pow_succ]
            rw [← Int.mul_assoc, Int.mul_comm σ (choose (k' + 1) (r + 1) : Int), Int.mul_assoc,
                Int.mul_comm σ (σ ^ (k' + 1 - (r + 1)))]
          rw [← Int.mul_assoc σ, hpow]
          rw [Int.add_mul, Int.add_mul]
          omega
        intro N f g hfg
        induction N with
        | zero => exact hfg 0 (Nat.le_refl 0)
        | succ N ihN =>
          simp only [sumUpTo]
          rw [ihN (fun r hr => hfg r (by omega)), hfg (N + 1) (Nat.le_refl _)]
      rw [ht0, htl]
      omega

private theorem ofNat_two_pow : ∀ k : Nat, ((2 ^ k : Nat) : Int) = (2 : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.pow_succ, ofNat_two_pow k]
    rfl

private theorem neg_two_pow : ∀ k : Nat, (-2 : Int) ^ k = (-1 : Int) ^ k * ((2 ^ k : Nat) : Int)
  | 0 => by decide
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Nat.pow_succ, Int.ofNat_mul, neg_two_pow k]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    have hneg2 : (-2 : Int) = (-1 : Int) * 2 := rfl
    rw [hneg2]
    calc (-1 : Int) ^ k * ((2 ^ k : Nat) : Int) * ((-1 : Int) * 2)
        = (-1 : Int) ^ k * (((2 ^ k : Nat) : Int) * (-1 : Int) * 2) := by
            rw [Int.mul_assoc, Int.mul_assoc]
      _ = (-1 : Int) ^ k * ((-1 : Int) * ((2 ^ k : Nat) : Int) * 2) := by
            rw [Int.mul_comm (((2 ^ k : Nat) : Int)) (-1 : Int)]
      _ = (-1 : Int) ^ k * (-1 : Int) * (((2 ^ k : Nat) : Int) * 2) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc ((-1 : Int) ^ k * (-1 : Int))]

private theorem two_pow_dvd_binomEvalSum (m s : Nat) (σ : Int) (hσ : σ = 2 ∨ σ = -2) :
    (2 : Int) ^ m ∣ binomEvalSum m s m σ := by
  unfold binomEvalSum
  apply sumUpTo_dvd
  intro r hrm
  have hnat := two_pow_dvd_hermite_binom m r s hrm
  have hint : ((2 ^ m : Nat) : Int) ∣ ((choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m) : Nat) : Int) :=
    Int.ofNat_dvd.mpr hnat
  rw [ofNat_two_pow m] at hint
  have hsig : σ ^ (m - r) = (if σ = 2 then 1 else (-1 : Int) ^ (m - r)) * ((2 ^ (m - r) : Nat) : Int) := by
    rcases hσ with rfl | rfl
    · simp only [↓reduceIte, Int.one_mul, ofNat_two_pow]
    · have hne : ¬((-2 : Int) = 2) := by decide
      simp only [hne, ↓reduceIte, neg_two_pow]
  rw [hsig]
  have hrew :
      (choose m r : Int) * ((if σ = 2 then 1 else (-1 : Int) ^ (m - r)) * ((2 ^ (m - r) : Nat) : Int))
        * ((fact (m + r + s) / fact m : Nat) : Int)
      = (if σ = 2 then 1 else (-1 : Int) ^ (m - r))
        * ((choose m r * 2 ^ (m - r) * (fact (m + r + s) / fact m) : Nat) : Int) := by
    rw [Int.ofNat_mul, Int.ofNat_mul]
    let u : Int := if σ = 2 then 1 else (-1 : Int) ^ (m - r)
    change (choose m r : Int) * (u * ((2 ^ (m - r) : Nat) : Int)) * ((fact (m + r + s) / fact m : Nat) : Int)
      = u * ((choose m r : Int) * ((2 ^ (m - r) : Nat) : Int) * ((fact (m + r + s) / fact m : Nat) : Int))
    rw [← Int.mul_assoc (choose m r : Int) u, Int.mul_comm (choose m r : Int) u,
        Int.mul_assoc u, Int.mul_assoc u]
  rw [hrew]
  exact int_dvd_mul_right _ hint

/-- Master divisibility theorem for the formal Hermite operator:
    for ANY `m : Nat`, ANY `Q : List Int`, and `σ ∈ {2, -2}`,
    `(2 : Int) ^ m ∣ hermiteEval m ((u + σ)^m * Q(u))`. -/
theorem two_pow_dvd_hermiteEval_mul_pow (m : Nat) (σ : Int) (hσ : σ = 2 ∨ σ = -2) (Q : List Int) :
    (2 : Int) ^ m ∣ hermiteEval m (polyMul (polyPow [σ, 1] m) Q) := by
  unfold hermiteEval
  apply hermiteEvalAux_dvd_mul_right
  intro offset
  rw [hermiteEvalAux_pow_lin m σ m offset]
  exact two_pow_dvd_binomEvalSum m offset σ hσ

/-! ### 4. The 4×4 Hermite Cubic Matrix & Exact `2^(n - 1)` Divisibility -/

/-- Exponent vector for row `i` of the 4×4 Hermite cubic system: `e_k = n - 1` if `k = i`, else `n`. -/
def hermite4Exp (n : Nat) (i k : Fin 4) : Nat :=
  if k = i then n - 1 else n

/-- Polynomial factor `∏_{k ≠ j} (u + (j - k))^{e_k}` for entry `(i, j)`. -/
def hermite4FactorPoly (n : Nat) (i j : Fin 4) : List Int :=
  let ks : List (Fin 4) := ([0, 1, 2, 3] : List (Fin 4)).filter (fun k => k != j)
  ks.foldl (fun acc k => polyMul acc (polyPow [(j.val : Int) - (k.val : Int), 1] (hermite4Exp n i k))) [1]

/-- Exact integer `(i, j)` entry of the 4×4 Hermite cubic matrix (matching `round4_target3A_cubic.py`):
    `(1 / (n - 1)!) * ∫_0^∞ e^{-u} f_i(j + u) du`. -/
def hermite4Entry (n : Nat) (i j : Fin 4) : Int :=
  let p := hermite4FactorPoly n i j
  if j = i then hermiteEval (n - 1) p else hermiteEval (n - 1) (0 :: p)

private theorem hermiteEvalAux_mul_congr_right (m : Nat) (p r1 r2 : List Int)
    (hr : ∀ off, hermiteEvalAux m off r1 = hermiteEvalAux m off r2) :
    ∀ off, hermiteEvalAux m off (polyMul p r1) = hermiteEvalAux m off (polyMul p r2) := by
  induction p with
  | nil => intro _; rfl
  | cons c ps ihp =>
    intro off
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_scale,
        hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero, hr off, ihp (off + 1)]

private theorem hermiteEvalAux_polyPow_add (m offset : Nat) (p q : List Int) (a b : Nat) :
    hermiteEvalAux m offset (polyMul (polyPow p (a + b)) q)
    = hermiteEvalAux m offset (polyMul (polyPow p a) (polyMul (polyPow p b) q)) := by
  induction a generalizing offset with
  | zero =>
    simp only [Nat.zero_add, polyPow]
    have h1 : ∀ r : List Int, hermiteEvalAux m offset (polyMul [1] r) = hermiteEvalAux m offset r := by
      intro r
      simp only [polyMul, polyScale, polyAdd]
      rw [hermiteEvalAux_add, hermiteEvalAux_scale, Int.one_mul]
      simp [hermiteEvalAux]
    rw [h1]
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [polyPow]
    rw [hermiteEvalAux_mul_assoc, hermiteEvalAux_mul_assoc]
    exact hermiteEvalAux_mul_congr_right m p _ _ (fun off => ih off) offset

private theorem hermiteEvalAux_mul_one_left (m offset : Nat) (p : List Int) :
    hermiteEvalAux m offset (polyMul [1] p) = hermiteEvalAux m offset p := by
  simp only [polyMul, polyScale, polyAdd]
  rw [hermiteEvalAux_add, hermiteEvalAux_scale, Int.one_mul]
  simp [hermiteEvalAux]

private theorem hermiteEvalAux_dvd_three_factors (m offset : Nat) (σ : Int) (hσ : σ = 2 ∨ σ = -2)
    (p1 p2 p3 : List Int) (e1 e2 e3 : Nat)
    (hcase : (p1 = [σ, 1] ∧ m ≤ e1) ∨ (p2 = [σ, 1] ∧ m ≤ e2) ∨ (p3 = [σ, 1] ∧ m ≤ e3)) :
    (2 : Int) ^ m ∣ hermiteEvalAux m offset
      (polyMul (polyMul (polyMul [1] (polyPow p1 e1)) (polyPow p2 e2)) (polyPow p3 e3)) := by
  have hcongr : ∀ (a b c : List Int),
      (∀ off, hermiteEvalAux m off a = hermiteEvalAux m off b) →
      ∀ off, hermiteEvalAux m off (polyMul a c) = hermiteEvalAux m off (polyMul b c) := by
    intro a b c hab off
    rw [hermiteEvalAux_mul_comm m off a c, hermiteEvalAux_mul_comm m off b c]
    induction c generalizing off with
    | nil => rfl
    | cons x cs ihc =>
      simp only [polyMul]
      rw [hermiteEvalAux_add, hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_scale,
          hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero, hab off, ihc (off + 1)]
  have h1 : hermiteEvalAux m offset
      (polyMul (polyMul (polyMul [1] (polyPow p1 e1)) (polyPow p2 e2)) (polyPow p3 e3))
      = hermiteEvalAux m offset (polyMul (polyPow p1 e1) (polyMul (polyPow p2 e2) (polyPow p3 e3))) := by
    rw [hermiteEvalAux_mul_assoc, hermiteEvalAux_mul_assoc, hermiteEvalAux_mul_one_left]
  rw [h1]
  have hpow_dvd : ∀ (e : Nat) (Q : List Int), m ≤ e →
      (2 : Int) ^ m ∣ hermiteEvalAux m offset (polyMul (polyPow [σ, 1] e) Q) := by
    intro e Q hme
    have he : e = m + (e - m) := by omega
    rw [he, hermiteEvalAux_polyPow_add]
    exact hermiteEvalAux_dvd_mul_right m ((2 : Int) ^ m) (polyPow [σ, 1] m)
      (fun off => by rw [hermiteEvalAux_pow_lin m σ m off]; exact two_pow_dvd_binomEvalSum m off σ hσ)
      _ offset
  rcases hcase with ⟨rfl, hme⟩ | ⟨rfl, hme⟩ | ⟨rfl, hme⟩
  · exact hpow_dvd e1 _ hme
  · rw [← hermiteEvalAux_mul_assoc, hcongr _ _ _ (fun off => hermiteEvalAux_mul_comm m off _ _),
        hermiteEvalAux_mul_assoc]
    exact hpow_dvd e2 _ hme
  · rw [hermiteEvalAux_mul_comm m offset (polyPow p1 e1) (polyMul (polyPow p2 e2) (polyPow [σ, 1] e3))]
    rw [hcongr _ _ _ (fun off => hermiteEvalAux_mul_comm m off (polyPow p2 e2) (polyPow [σ, 1] e3))]
    rw [hermiteEvalAux_mul_assoc]
    exact hpow_dvd e3 _ hme

/-- **Theorem 3A.1 Part 2**: For ALL `n ≥ 1` and ALL `i, j : Fin 4`,
    `(2 : Int) ^ (n - 1)` divides every entry `hermite4Entry n i j` of the 4×4 Hermite matrix! -/
theorem hermite4Entry_div (n : Nat) (hn : 1 ≤ n) (i j : Fin 4) :
    (2 : Int) ^ (n - 1) ∣ hermite4Entry n i j := by
  have hexp : ∀ k : Fin 4, n - 1 ≤ hermite4Exp n i k := by
    intro k; unfold hermite4Exp; split <;> omega
  unfold hermite4Entry
  have hcore : ∀ off : Nat, (2 : Int) ^ (n - 1) ∣ hermiteEvalAux (n - 1) off (hermite4FactorPoly n i j) := by
    intro off
    match j with
    | ⟨0, _⟩ =>
      exact hermiteEvalAux_dvd_three_factors (n - 1) off (-2) (Or.inr rfl)
        [-1, 1] [-2, 1] [-3, 1] (hermite4Exp n i 1) (hermite4Exp n i 2) (hermite4Exp n i 3)
        (Or.inr (Or.inl ⟨rfl, hexp 2⟩))
    | ⟨1, _⟩ =>
      exact hermiteEvalAux_dvd_three_factors (n - 1) off (-2) (Or.inr rfl)
        [1, 1] [-1, 1] [-2, 1] (hermite4Exp n i 0) (hermite4Exp n i 2) (hermite4Exp n i 3)
        (Or.inr (Or.inr ⟨rfl, hexp 3⟩))
    | ⟨2, _⟩ =>
      exact hermiteEvalAux_dvd_three_factors (n - 1) off 2 (Or.inl rfl)
        [2, 1] [1, 1] [-1, 1] (hermite4Exp n i 0) (hermite4Exp n i 1) (hermite4Exp n i 3)
        (Or.inl ⟨rfl, hexp 0⟩)
    | ⟨3, _⟩ =>
      exact hermiteEvalAux_dvd_three_factors (n - 1) off 2 (Or.inl rfl)
        [3, 1] [2, 1] [1, 1] (hermite4Exp n i 0) (hermite4Exp n i 1) (hermite4Exp n i 2)
        (Or.inr (Or.inl ⟨rfl, hexp 1⟩))
  split
  · exact hcore 0
  · unfold hermiteEval
    rw [hermiteEvalAux_cons_zero]
    exact hcore 1

/-! ### 5. Exact 4×4 Determinant & Concrete Sanity Checks (`det = 144^n` for `n = 1, 2, 3`) -/

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  let a00 := M 0 0; let a01 := M 0 1; let a02 := M 0 2; let a03 := M 0 3
  let a10 := M 1 0; let a11 := M 1 1; let a12 := M 1 2; let a13 := M 1 3
  let a20 := M 2 0; let a21 := M 2 1; let a22 := M 2 2; let a23 := M 2 3
  let a30 := M 3 0; let a31 := M 3 1; let a32 := M 3 2; let a33 := M 3 3
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
  - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
  + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
  - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

theorem det4_hermite_1 : det4 (hermite4Entry 1) = 144 ^ 1 := by decide
theorem det4_hermite_2 : det4 (hermite4Entry 2) = 144 ^ 2 := by decide
theorem det4_hermite_3 : det4 (hermite4Entry 3) = 144 ^ 3 := by decide

end PiPlusE.HermiteDivisibility
