/-
Copyright (c) 2026. All rights reserved.
Module 6: `PiPlusE.UniversalHermiteDivisibility`

Formalizes Theorem 6.5 — Universal `(d + 1) × (d + 1)` Hermite `p`-adic Divisibility
for ALL `d ≥ 1`, ALL `n ≥ 1`, and ALL primes `p ≥ 2`:
1. Primality `IsPrime p` and exact `p`-adic valuation `vp p n`, proving:
   - `vp_mul`: `vp p (a * b) = vp p a + vp p b` for prime `p` and `a, b > 0`
   - `vp_pow_dvd`: `p ^ (vp p n) ∣ n` for `n > 0`
   - `vp_fact_rec`: Legendre's recursion `vp p (fact q) = q / p + vp p (fact (q / p))`
   - `vp_fact_mul_le` & `vp_fact_le`: `(p - 1) * vp p (fact q) ≤ q` and `vp p (fact q) ≤ q`
   - `vp_p_pow_mul_fact_div`: `vp p (fact m) ≤ vp p (p ^ q * (fact e / fact q))` for `m ≤ e`, `q ≤ e`
2. General `(d + 1) × (d + 1)` Hermite matrix `hermiteEntry d n i j`.
3. **Theorem 6.5 (Multinomial Decoupling)**: For EVERY prime `p`, EVERY `d ≥ 1`,
   EVERY `n ≥ 1`, and EVERY `i, j : Fin (d + 1)`, with `t := (d + 1) / p - 1`:
   `((p : Int) ^ (t * vp p (fact (n - 1)))) ∣ hermiteEntry d n i j`.
4. Concrete 5×5 determinant checks: `det5 (hermiteEntry 4 1) = 82944` and
   `det5 (hermiteEntry 4 2) = 82944 ^ 2`.
-/

import PiPlusE.BesselMonodromy
import PiPlusE.HermiteDivisibility

namespace PiPlusE.UniversalHermiteDivisibility

open PiPlusE.BesselMonodromy
open PiPlusE.HermiteDivisibility (polyAdd polyScale polyMul polyPow
  hermiteEvalAux hermiteEval hermiteEvalAux_add hermiteEvalAux_scale
  hermiteEvalAux_cons_zero hermiteEvalAux_mul_comm hermiteEvalAux_mul_assoc
  hermiteEvalAux_dvd_mul_right fact_dvd_fact det4)

/-! ### 1. Primality & Exact `p`-adic Valuation `vp` -/

/-- Standard primality predicate on `Nat`: `p ≥ 2` and only trivial divisors `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma for `IsPrime`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg_dvd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hg_dvd_p with h1 | h2
  · right
    exact nat_coprime_dvd_of_dvd_mul_left h1 h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_left a p

/-- Fuel-bounded computation of the exact `p`-adic valuation. -/
def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if p ≤ 1 ∨ n = 0 then 0
    else if n % p = 0 then 1 + vpAux p fuel (n / p)
    else 0

/-- Exact exponent of `p` dividing `n` (returns `0` if `p ≤ 1` or `n = 0`). -/
def vp (p n : Nat) : Nat :=
  vpAux p n n

private theorem vpAux_eq_of_le (p : Nat) :
    ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 → vpAux p fuel1 n = vpAux p fuel2 n := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 <;> simp [vpAux]
  | succ f1 ih =>
    intro fuel2 n h1 h2
    cases fuel2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [vpAux]
    | succ f2 =>
      simp only [vpAux]
      by_cases hcond : p ≤ 1 ∨ n = 0
      · simp [hcond]
      · simp only [hcond, ↓reduceIte]
        by_cases hmod : n % p = 0
        · simp only [hmod, ↓reduceIte]
          have hp2 : 2 ≤ p := by omega
          have hn1 : 1 ≤ n := by omega
          have hdiv_lt : n / p < n := Nat.div_lt_self hn1 hp2
          rw [ih f2 (n / p) (by omega) (by omega)]
        · simp [hmod]

theorem vp_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : vp p n = 0 := by
  unfold vp
  cases n with
  | zero => exact False.elim (hnd (Nat.dvd_zero p))
  | succ n' =>
    simp only [vpAux]
    have hcond : ¬(p ≤ 1 ∨ n' + 1 = 0) := by omega
    have hmod : (n' + 1) % p ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
    simp [hcond, hmod]

theorem vp_mul_p {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : vp p (p * n) = 1 + vp p n := by
  unfold vp
  have hpn_pos : 1 ≤ p * n := Nat.mul_pos (by omega) hn
  obtain ⟨m, hm⟩ : ∃ m, p * n = m + 1 := ⟨p * n - 1, by omega⟩
  conv => lhs; rw [hm]
  simp only [vpAux]
  rw [← hm]
  have hcond : ¬(p ≤ 1 ∨ p * n = 0) := by omega
  have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
  have hdiv : (p * n) / p = n := Nat.mul_div_right n (by omega)
  simp only [hcond, ↓reduceIte, hmod, hdiv]
  have hle : n ≤ m := by
    have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
    omega
  rw [vpAux_eq_of_le p m n n hle (Nat.le_refl n)]

/-- Helper: `0 < a / b` whenever `b ≤ a` and `0 < b`. -/
private theorem nat_div_pos {a b : Nat} (hba : b ≤ a) (hb : 0 < b) : 0 < a / b := by
  by_cases h0 : a / b = 0
  · have hdm := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  · exact Nat.pos_of_ne_zero h0

private theorem vpAux_pow_dvd (p : Nat) :
    ∀ fuel n, 0 < n → n ≤ fuel → p ^ (vpAux p fuel n) ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [vpAux]
    by_cases hcond : p ≤ 1 ∨ n = 0
    · simp only [hcond, ↓reduceIte, Nat.pow_zero]
      exact Nat.one_dvd n
    · simp only [hcond, ↓reduceIte]
      by_cases hmod : n % p = 0
      · simp only [hmod, ↓reduceIte]
        have hp2 : 2 ≤ p := by omega
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hdiv_pos : 0 < n / p := nat_div_pos (Nat.le_of_dvd hn hdvd) (by omega)
        have hdiv_lt : n / p < n := Nat.div_lt_self hn hp2
        have ih' := ih (n / p) hdiv_pos (by omega)
        rcases ih' with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (p ^ vpAux p f (n / p)) p, Nat.mul_assoc, ← hk]
        exact (Nat.mul_div_cancel' hdvd).symm
      · simp only [hmod, ↓reduceIte, Nat.pow_zero]
        exact Nat.one_dvd n

/-- `p ^ (vp p n) ∣ n` for every `n > 0`. -/
theorem vp_pow_dvd (p n : Nat) (hn : 0 < n) : p ^ (vp p n) ∣ n :=
  vpAux_pow_dvd p n n hn (Nat.le_refl n)

private theorem vpAux_not_pow_succ_dvd (p : Nat) (hp : 2 ≤ p) :
    ∀ fuel n, 0 < n → n ≤ fuel → ¬ (p ^ (vpAux p fuel n + 1) ∣ n) := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [vpAux]
    have hcond : ¬(p ≤ 1 ∨ n = 0) := by omega
    simp only [hcond, ↓reduceIte]
    by_cases hmod : n % p = 0
    · simp only [hmod, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := nat_div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp
      have ih' := ih (n / p) hdiv_pos (by omega)
      intro hbig
      apply ih'
      rcases hbig with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : p ^ (1 + vpAux p f (n / p) + 1) = p * p ^ (vpAux p f (n / p) + 1) := by
        have : 1 + vpAux p f (n / p) + 1 = (vpAux p f (n / p) + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc] at hk
      have hmul : p * (n / p) = p * (p ^ (vpAux p f (n / p) + 1) * k) :=
        (Nat.mul_div_cancel' hdvd).trans hk
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
    · simp only [hmod, ↓reduceIte, Nat.zero_add, Nat.pow_one]
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

theorem not_pow_succ_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : ¬ (p ^ (vp p n + 1) ∣ n) :=
  vpAux_not_pow_succ_dvd p hp n n hn (Nat.le_refl n)

theorem vp_unique {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (h1 : p ^ k ∣ n) (h2 : ¬ (p ^ (k + 1) ∣ n)) : vp p n = k := by
  have hpow_le : ∀ {a b : Nat}, a ≤ b → p ^ a ∣ p ^ b := by
    intro a b hab
    refine ⟨p ^ (b - a), ?_⟩
    rw [← Nat.pow_add]
    congr 1; omega
  have hle1 : vp p n ≤ k := by
    by_cases h : vp p n ≤ k
    · exact h
    · exact False.elim (h2 (Nat.dvd_trans (hpow_le (by omega)) (vp_pow_dvd p n hn)))
  have hle2 : k ≤ vp p n := by
    by_cases h : k ≤ vp p n
    · exact h
    · exact False.elim (not_pow_succ_dvd hp hn (Nat.dvd_trans (hpow_le (by omega)) h1))
  omega

/-- Multiplicativity of `vp`: for prime `p` and `a, b > 0`, `vp p (a * b) = vp p a + vp p b`. -/
theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 : 2 ≤ p := hp.1
  have hda := vp_pow_dvd p a ha
  have hdb := vp_pow_dvd p b hb
  have hna := not_pow_succ_dvd hp2 ha
  have hnb := not_pow_succ_dvd hp2 hb
  generalize hka : vp p a = ka at hda hna ⊢
  generalize hkb : vp p b = kb at hdb hnb ⊢
  rcases hda with ⟨a', ha'⟩
  rcases hdb with ⟨b', hb'⟩
  have ha'_nd : ¬ (p ∣ a') := by
    intro hpa
    rcases hpa with ⟨c, hc⟩
    apply hna
    refine ⟨c, ?_⟩
    rw [ha', hc, Nat.pow_succ]
    ac_rfl
  have hb'_nd : ¬ (p ∣ b') := by
    intro hpb
    rcases hpb with ⟨c, hc⟩
    apply hnb
    refine ⟨c, ?_⟩
    rw [hb', hc, Nat.pow_succ]
    ac_rfl
  apply vp_unique hp2 (Nat.mul_pos ha hb)
  · refine ⟨a' * b', ?_⟩
    rw [ha', hb', Nat.pow_add]
    ac_rfl
  · intro hbig
    rcases hbig with ⟨c, hc⟩
    have hpow_pos : 0 < p ^ (ka + kb) := Nat.pow_pos (by omega : 0 < p)
    have hmul : p ^ (ka + kb) * (a' * b') = p ^ (ka + kb) * (p * c) := by
      calc p ^ (ka + kb) * (a' * b')
          = (p ^ ka * a') * (p ^ kb * b') := by rw [Nat.pow_add]; ac_rfl
        _ = a * b := by rw [← ha', ← hb']
        _ = p ^ (ka + kb + 1) * c := hc
        _ = p ^ (ka + kb) * (p * c) := by rw [Nat.pow_succ]; ac_rfl
    have hab' : a' * b' = p * c := Nat.eq_of_mul_eq_mul_left hpow_pos hmul
    rcases hp.dvd_mul ⟨c, hab'⟩ with hpa | hpb
    · exact ha'_nd hpa
    · exact hb'_nd hpb

theorem vp_pow {p : Nat} (hp : IsPrime p) (k : Nat) : vp p (p ^ k) = k := by
  have hp2 : 2 ≤ p := hp.1
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact vp_eq_zero_of_not_dvd hp2 (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, vp_mul_p hp2 (Nat.pow_pos (by omega : 0 < p)), ih]
    omega

theorem vp_le_of_dvd {p a b : Nat} (hp : IsPrime p) (hb : 0 < b) (h : a ∣ b) :
    vp p a ≤ vp p b := by
  rcases h with ⟨c, hc⟩
  have ha : 0 < a := by
    by_cases h0 : a = 0
    · subst h0; simp at hc; omega
    · omega
  have hc_pos : 0 < c := by
    by_cases h0 : c = 0
    · subst h0; simp at hc; omega
    · omega
  rw [hc, vp_mul hp ha hc_pos]
  omega

theorem vp_div {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (h : b ∣ a) :
    vp p (a / b) + vp p b = vp p a := by
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos h ha
  have hdiv_pos : 0 < a / b := nat_div_pos (Nat.le_of_dvd ha h) hb_pos
  have heq : (a / b) * b = a := Nat.div_mul_cancel h
  rw [← vp_mul hp hdiv_pos hb_pos, heq]

/-- Legendre's recursion for `v_p(q!)`: `vp p (fact q) = q / p + vp p (fact (q / p))`. -/
theorem vp_fact_rec {p : Nat} (hp : IsPrime p) (q : Nat) :
    vp p (fact q) = q / p + vp p (fact (q / p)) := by
  have hp2 : 2 ≤ p := hp.1
  induction q with
  | zero =>
    have h0 : 0 / p = 0 := Nat.zero_div p
    rw [h0, Nat.zero_add]
  | succ q ih =>
    have hf : fact (q + 1) = (q + 1) * fact q := rfl
    rw [hf, vp_mul hp (Nat.succ_pos q) (fact_pos q), ih]
    by_cases hdvd : p ∣ q + 1
    · rcases hdvd with ⟨r, hr⟩
      have hr_pos : 1 ≤ r := by
        by_cases h0 : r = 0
        · subst h0; simp at hr
        · omega
      have hdiv1 : (q + 1) / p = r := by
        rw [hr]; exact Nat.mul_div_right r (by omega)
      have hdiv0 : q / p = r - 1 := by
        have hq : q = p * (r - 1) + (p - 1) := by
          have : p * r = p * (r - 1) + p := by
            conv => lhs; rw [show r = (r - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hq, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : p - 1 < p)]
        omega
      rw [hdiv0, hdiv1]
      have hvpq : vp p (q + 1) = 1 + vp p r := by
        rw [hr]; exact vp_mul_p hp2 hr_pos
      have hfr : fact r = r * fact (r - 1) := by
        conv => lhs; rw [show r = (r - 1) + 1 by omega]
        simp only [fact]
        congr 1; omega
      rw [hvpq, hfr, vp_mul hp hr_pos (fact_pos (r - 1))]
      omega
    · rw [vp_eq_zero_of_not_dvd hp2 hdvd, Nat.zero_add]
      have hdiv_eq : (q + 1) / p = q / p := by
        have hmod_lt : q % p < p - 1 := by
          have hlt : q % p < p := Nat.mod_lt q (by omega)
          have hne : q % p ≠ p - 1 := by
            intro heq
            apply hdvd
            refine ⟨q / p + 1, ?_⟩
            have hdm := Nat.div_add_mod q p
            rw [Nat.mul_add, Nat.mul_one]
            omega
          omega
        have hq : q + 1 = p * (q / p) + (q % p + 1) := by
          have hdm := Nat.div_add_mod q p
          omega
        rw [hq, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : q % p + 1 < p), Nat.add_zero]
      rw [hdiv_eq]

/-- Sharp Legendre upper bound: `(p - 1) * vp p (fact q) ≤ q` for all prime `p` and all `q : Nat`. -/
theorem vp_fact_mul_le {p : Nat} (hp : IsPrime p) (q : Nat) :
    (p - 1) * vp p (fact q) ≤ q := by
  have hp2 : 2 ≤ p := hp.1
  suffices h : ∀ N q, q ≤ N → (p - 1) * vp p (fact q) ≤ q from h q q (Nat.le_refl q)
  intro N
  induction N with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have hvp0 : vp p (fact 0) = 0 :=
      vp_eq_zero_of_not_dvd hp2 (fun h => by
        have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
        omega)
    rw [hvp0, Nat.mul_zero]
    exact Nat.le_refl 0
  | succ N ih =>
    intro q hq
    by_cases hq0 : q = 0
    · subst hq0
      have hvp0 : vp p (fact 0) = 0 :=
        vp_eq_zero_of_not_dvd hp2 (fun h => by
          have h1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
          omega)
      rw [hvp0, Nat.mul_zero]
      exact Nat.le_refl 0
    · have hlt : q / p < q := Nat.div_lt_self (by omega) hp2
      have ih' := ih (q / p) (by omega)
      rw [vp_fact_rec hp q, Nat.mul_add]
      have hmul : (p - 1) * (q / p) + q / p = p * (q / p) := by
        have h1 : (p - 1) + 1 = p := by omega
        calc (p - 1) * (q / p) + q / p
            = (p - 1) * (q / p) + 1 * (q / p) := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * (q / p) := (Nat.add_mul _ _ _).symm
          _ = p * (q / p) := by rw [h1]
      have hle_q : p * (q / p) ≤ q := Nat.mul_div_le q p
      omega

/-- Corollary: `vp p (fact q) ≤ q` for all prime `p` and all `q : Nat`. -/
theorem vp_fact_le {p : Nat} (hp : IsPrime p) (q : Nat) : vp p (fact q) ≤ q := by
  have h := vp_fact_mul_le hp q
  have hp1 : 1 ≤ p - 1 := by have := hp.1; omega
  have hle : vp p (fact q) ≤ (p - 1) * vp p (fact q) := by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right (vp p (fact q)) hp1
  omega

/-- Key `p`-adic inequality for Hermite binomial coefficients:
    for prime `p`, `m ≤ e`, and `q ≤ e`, `vp p (fact m) ≤ vp p (p ^ q * (fact e / fact q))`. -/
theorem vp_p_pow_mul_fact_div {p m e q : Nat} (hp : IsPrime p) (hme : m ≤ e) (hqe : q ≤ e) :
    vp p (fact m) ≤ vp p (p ^ q * (fact e / fact q)) := by
  have hp2 : 2 ≤ p := hp.1
  have hfq_dvd : fact q ∣ fact e := fact_dvd_fact hqe
  have hdiv_pos : 0 < fact e / fact q := nat_div_pos (Nat.le_of_dvd (fact_pos e) hfq_dvd) (fact_pos q)
  rw [vp_mul hp (Nat.pow_pos (by omega : 0 < p)) hdiv_pos, vp_pow hp q]
  have hdiv := vp_div hp (fact_pos e) hfq_dvd
  have hq_le := vp_fact_le hp q
  have hm_le : vp p (fact m) ≤ vp p (fact e) := vp_le_of_dvd hp (fact_pos e) (fact_dvd_fact hme)
  omega

/-! ### 2. Scaled Hermite Operator `hermiteEvalDiv` & Multinomial Decoupling Induction -/

/-- Scaled Hermite evaluation operator dividing by `fact m * D` (valid when `fact m * D ∣ fact (m + offset)`). -/
def hermiteEvalDiv (m D offset : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * ((fact (m + offset) / (fact m * D) : Nat) : Int) + hermiteEvalDiv m D (offset + 1) cs

theorem hermiteEvalDiv_one (m offset : Nat) (p : List Int) :
    hermiteEvalDiv m 1 offset p = hermiteEvalAux m offset p := by
  induction p generalizing offset with
  | nil => rfl
  | cons c cs ih =>
    simp only [hermiteEvalDiv, hermiteEvalAux, Nat.mul_one, ih (offset + 1)]

theorem hermiteEvalDiv_add (m D offset : Nat) (p q : List Int) :
    hermiteEvalDiv m D offset (polyAdd p q)
    = hermiteEvalDiv m D offset p + hermiteEvalDiv m D offset q := by
  induction p generalizing q offset with
  | nil => cases q <;> simp [polyAdd, hermiteEvalDiv]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, hermiteEvalDiv]
    | cons b q =>
      simp only [polyAdd, hermiteEvalDiv, Int.add_mul, ih (offset + 1) q]
      omega

theorem hermiteEvalDiv_scale (m D offset : Nat) (c : Int) (p : List Int) :
    hermiteEvalDiv m D offset (polyScale c p) = c * hermiteEvalDiv m D offset p := by
  induction p generalizing offset with
  | nil => simp [polyScale, hermiteEvalDiv]
  | cons a p ih =>
    simp only [polyScale, hermiteEvalDiv, Int.mul_add, Int.mul_assoc, ih (offset + 1)]

theorem hermiteEvalDiv_cons_zero (m D offset : Nat) (p : List Int) :
    hermiteEvalDiv m D offset (0 :: p) = hermiteEvalDiv m D (offset + 1) p := by
  simp [hermiteEvalDiv]

private theorem hermiteEvalDiv_mul_nil_right (m D offset : Nat) (p : List Int) :
    hermiteEvalDiv m D offset (polyMul p []) = 0 := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, polyScale, polyAdd, hermiteEvalDiv_cons_zero]
    exact ih (offset + 1)

private theorem hermiteEvalDiv_mul_cons_zero_right (m D offset : Nat) (p q : List Int) :
    hermiteEvalDiv m D offset (polyMul p (0 :: q)) = hermiteEvalDiv m D (offset + 1) (polyMul p q) := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul, polyScale, Int.mul_zero]
    rw [hermiteEvalDiv_add, hermiteEvalDiv_cons_zero, hermiteEvalDiv_cons_zero,
        hermiteEvalDiv_scale, hermiteEvalDiv_add, hermiteEvalDiv_scale,
        hermiteEvalDiv_cons_zero, ih (offset + 1)]

private theorem hermiteEvalDiv_mul_add_right (m D offset : Nat) (p q1 q2 : List Int) :
    hermiteEvalDiv m D offset (polyMul p (polyAdd q1 q2))
    = hermiteEvalDiv m D offset (polyMul p q1) + hermiteEvalDiv m D offset (polyMul p q2) := by
  induction p generalizing offset with
  | nil => simp [polyMul, hermiteEvalDiv]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalDiv_add, hermiteEvalDiv_add, hermiteEvalDiv_add,
        hermiteEvalDiv_scale, hermiteEvalDiv_scale, hermiteEvalDiv_scale,
        hermiteEvalDiv_add, Int.mul_add,
        hermiteEvalDiv_cons_zero, hermiteEvalDiv_cons_zero, hermiteEvalDiv_cons_zero,
        ih (offset + 1)]
    omega

private theorem hermiteEvalDiv_mul_scale_right (m D offset : Nat) (c : Int) (p q : List Int) :
    hermiteEvalDiv m D offset (polyMul p (polyScale c q)) = c * hermiteEvalDiv m D offset (polyMul p q) := by
  induction p generalizing offset with
  | nil => simp [polyMul, hermiteEvalDiv]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalDiv_add, hermiteEvalDiv_add,
        hermiteEvalDiv_scale, hermiteEvalDiv_scale, hermiteEvalDiv_scale,
        hermiteEvalDiv_cons_zero, hermiteEvalDiv_cons_zero,
        ih (offset + 1), Int.mul_add]
    have hc : a * (c * hermiteEvalDiv m D offset q) = c * (a * hermiteEvalDiv m D offset q) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    rw [hc]

private theorem hermiteEvalDiv_mul_comm (m D offset : Nat) (p q : List Int) :
    hermiteEvalDiv m D offset (polyMul p q) = hermiteEvalDiv m D offset (polyMul q p) := by
  induction p generalizing offset with
  | nil =>
    simp only [polyMul, hermiteEvalDiv]
    rw [hermiteEvalDiv_mul_nil_right]
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalDiv_add, hermiteEvalDiv_scale, hermiteEvalDiv_cons_zero, ih (offset + 1)]
    have hdecomp : polyAdd (polyScale a [1]) (0 :: p) = a :: p := by
      cases p <;> simp [polyScale, polyAdd]
    have hsplit : hermiteEvalDiv m D offset (polyMul q (a :: p))
        = hermiteEvalDiv m D offset (polyMul q (polyAdd (polyScale a [1]) (0 :: p))) := by
      rw [hdecomp]
    rw [hsplit, hermiteEvalDiv_mul_add_right, hermiteEvalDiv_mul_scale_right,
        hermiteEvalDiv_mul_cons_zero_right]
    have hone : hermiteEvalDiv m D offset (polyMul q [1]) = hermiteEvalDiv m D offset q := by
      clear ih hdecomp hsplit
      induction q generalizing offset with
      | nil => rfl
      | cons b q ihq =>
        simp only [polyMul, polyScale, Int.mul_one, polyAdd, Int.add_zero, hermiteEvalDiv]
        rw [ihq (offset + 1)]
    rw [hone]

private theorem hermiteEvalDiv_mul_assoc (m D offset : Nat) (p q r : List Int) :
    hermiteEvalDiv m D offset (polyMul (polyMul p q) r)
    = hermiteEvalDiv m D offset (polyMul p (polyMul q r)) := by
  induction p generalizing offset with
  | nil => rfl
  | cons a p ih =>
    simp only [polyMul]
    rw [hermiteEvalDiv_add, hermiteEvalDiv_scale, hermiteEvalDiv_cons_zero]
    rw [hermiteEvalDiv_mul_comm m D offset (polyAdd (polyScale a q) (0 :: polyMul p q)) r]
    rw [hermiteEvalDiv_mul_add_right, hermiteEvalDiv_mul_scale_right,
        hermiteEvalDiv_mul_cons_zero_right]
    rw [hermiteEvalDiv_mul_comm m D offset r q, hermiteEvalDiv_mul_comm m D (offset + 1) r (polyMul p q)]
    rw [ih (offset + 1)]

private theorem hermiteEvalDiv_mul_one_left (m D offset : Nat) (p : List Int) :
    hermiteEvalDiv m D offset (polyMul [1] p) = hermiteEvalDiv m D offset p := by
  simp only [polyMul, polyScale, polyAdd]
  rw [hermiteEvalDiv_add, hermiteEvalDiv_scale, Int.one_mul]
  simp [hermiteEvalDiv]

private theorem hermiteEvalDiv_mul_lin_left (m D offset : Nat) (c : Int) (p : List Int) :
    hermiteEvalDiv m D offset (polyMul [c, 1] p)
    = c * hermiteEvalDiv m D offset p + hermiteEvalDiv m D (offset + 1) p := by
  simp only [polyMul, polyScale, polyAdd]
  rw [hermiteEvalDiv_add, hermiteEvalDiv_scale, hermiteEvalDiv_cons_zero,
      hermiteEvalDiv_add, hermiteEvalDiv_scale, Int.one_mul]
  simp [hermiteEvalDiv]

private theorem sumUpTo_congr' {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k ≤ n → f k = g k) : sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]

/-- Binomial expansion of `(u + c)^e * P` under `hermiteEvalDiv`. -/
private theorem hermiteEvalDiv_mul_pow_lin (m D : Nat) (c : Int) (P : List Int) (e : Nat) :
    ∀ s : Nat,
      hermiteEvalDiv m D s (polyMul (polyPow [c, 1] e) P)
      = sumUpTo e (fun r => (choose e r : Int) * c ^ (e - r) * hermiteEvalDiv m D (r + s) P) := by
  induction e with
  | zero =>
    intro s
    simp [polyPow, hermiteEvalDiv_mul_one_left, sumUpTo, choose, Int.pow_zero]
  | succ e ih =>
    intro s
    simp only [polyPow]
    rw [hermiteEvalDiv_mul_assoc, hermiteEvalDiv_mul_lin_left, ih s, ih (s + 1)]
    rw [← sumUpTo_mul_left]
    cases e with
    | zero =>
      simp only [sumUpTo, choose, Nat.sub_self, Int.pow_zero, Nat.zero_add, Nat.add_zero]
      have h1 : c ^ 1 = c := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h2 : 1 + s = s + 1 := by omega
      rw [h1, h2]
      simp only [Int.ofNat_one, Int.one_mul]
    | succ e' =>
      let fR : Nat → Int := fun r => (choose (e' + 2) r : Int) * c ^ (e' + 2 - r) * hermiteEvalDiv m D (r + s) P
      let fL1 : Nat → Int := fun r => c * ((choose (e' + 1) r : Int) * c ^ (e' + 1 - r) * hermiteEvalDiv m D (r + s) P)
      let fL2 : Nat → Int := fun r => (choose (e' + 1) r : Int) * c ^ (e' + 1 - r) * hermiteEvalDiv m D (r + (s + 1)) P
      change sumUpTo (e' + 1) fL1 + sumUpTo (e' + 1) fL2 = sumUpTo (e' + 2) fR
      have hR_split : sumUpTo (e' + 2) fR = fR 0 + sumUpTo e' (fun r => fR (r + 1)) + fR (e' + 2) := by
        have h1 : sumUpTo (e' + 2) fR = sumUpTo (e' + 1) fR + fR (e' + 2) := rfl
        rw [h1, sumUpTo_shift e' fR]
      have hL1_split : sumUpTo (e' + 1) fL1 = fL1 0 + sumUpTo e' (fun r => fL1 (r + 1)) :=
        sumUpTo_shift e' fL1
      have hL2_split : sumUpTo (e' + 1) fL2 = sumUpTo e' fL2 + fL2 (e' + 1) := rfl
      rw [hR_split, hL1_split, hL2_split]
      have ht0 : fL1 0 = fR 0 := by
        dsimp only [fL1, fR]
        simp only [choose_zero_right, Nat.sub_zero, Int.ofNat_one, Int.one_mul]
        rw [← Int.mul_assoc]
        congr 1
        rw [Int.pow_succ c (e' + 1), Int.mul_comm]
      have htl : fL2 (e' + 1) = fR (e' + 2) := by
        dsimp only [fL2, fR]
        simp only [choose_self, Nat.sub_self, Int.pow_zero]
        have hidx : e' + 1 + (s + 1) = e' + 2 + s := by omega
        rw [hidx]
      have hmid : sumUpTo e' (fun r => fL1 (r + 1)) + sumUpTo e' fL2
          = sumUpTo e' (fun r => fR (r + 1)) := by
        rw [← sumUpTo_add]
        apply sumUpTo_congr'
        intro r hr
        dsimp only [fL1, fL2, fR]
        have hsub1 : e' + 2 - (r + 1) = (e' + 1 - (r + 1)) + 1 := by omega
        have hsub2 : e' + 1 - r = e' + 2 - (r + 1) := by omega
        have hidx : r + (s + 1) = (r + 1) + s := by omega
        have hch : (choose (e' + 2) (r + 1) : Int)
            = (choose (e' + 1) r : Int) + (choose (e' + 1) (r + 1) : Int) := by
          simp only [choose, Int.ofNat_add]
        rw [hidx, hsub2, hch]
        have hpow : c * ((choose (e' + 1) (r + 1) : Int) * c ^ (e' + 1 - (r + 1)))
            = (choose (e' + 1) (r + 1) : Int) * c ^ (e' + 2 - (r + 1)) := by
          rw [hsub1, Int.pow_succ]
          rw [← Int.mul_assoc, Int.mul_comm c (choose (e' + 1) (r + 1) : Int), Int.mul_assoc,
              Int.mul_comm c (c ^ (e' + 1 - (r + 1)))]
        rw [← Int.mul_assoc c, hpow, Int.add_mul, Int.add_mul]
        omega
      rw [ht0, htl]
      omega

/-- Exact factorial absorption: if `fact m * D ∣ fact (m + s)`, then for every `r : Nat`,
    `fact m * (D * fact r) ∣ fact (m + (r + s))`. -/
private theorem fact_mul_dvd_shift {m D s : Nat} (h : fact m * D ∣ fact (m + s)) (r : Nat) :
    fact m * (D * fact r) ∣ fact (m + (r + s)) := by
  rcases h with ⟨K, hK⟩
  have hch := choose_mul_fact (m + (r + s)) r (by omega)
  have hsub : m + (r + s) - r = m + s := by omega
  rw [hsub, hK] at hch
  refine ⟨K * choose (m + (r + s)) r, ?_⟩
  rw [← hch]
  ac_rfl

/-- Key factoring identity: if `fact m * D ∣ fact (m + s)`, then `fact r` pulls out of
    `hermiteEvalDiv m D (r + s) P` cleanly for EVERY polynomial `P`! -/
private theorem hermiteEvalDiv_pull_fact (m D r : Nat) (P : List Int) :
    ∀ s, fact m * D ∣ fact (m + s) →
      hermiteEvalDiv m D (r + s) P = (fact r : Int) * hermiteEvalDiv m (D * fact r) (r + s) P := by
  induction P with
  | nil => intro _ _; simp [hermiteEvalDiv]
  | cons a P ih =>
    intro s hdiv
    simp only [hermiteEvalDiv, Int.mul_add]
    have hdiv_next : fact m * D ∣ fact (m + (s + 1)) :=
      Nat.dvd_trans hdiv (fact_dvd_fact (by omega))
    have ih' := ih (s + 1) hdiv_next
    have hidx : r + (s + 1) = r + s + 1 := by omega
    rw [hidx] at ih'
    rw [ih']
    congr 1
    -- Show a * (fact (m + (r + s)) / (fact m * D)) = fact r * (a * (fact (m + (r + s)) / (fact m * (D * fact r))))
    have hdiv_r : fact m * (D * fact r) ∣ fact (m + (r + s)) := fact_mul_dvd_shift hdiv r
    have hD_pos : 0 < fact m * D := by
      by_cases h0 : D = 0
      · subst h0; simp at hdiv
        exact False.elim (Nat.ne_of_gt (fact_pos (m + s)) hdiv)
      · exact Nat.mul_pos (fact_pos m) (by omega)
    have hnat : fact (m + (r + s)) / (fact m * D)
        = fact r * (fact (m + (r + s)) / (fact m * (D * fact r))) := by
      apply Nat.eq_of_mul_eq_mul_right hD_pos
      have h1 : (fact (m + (r + s)) / (fact m * D)) * (fact m * D) = fact (m + (r + s)) :=
        Nat.div_mul_cancel (Nat.dvd_trans hdiv (fact_dvd_fact (by omega)))
      have h2 : (fact (m + (r + s)) / (fact m * (D * fact r))) * (fact m * (D * fact r)) = fact (m + (r + s)) :=
        Nat.div_mul_cancel hdiv_r
      rw [h1]
      symm
      calc fact r * (fact (m + (r + s)) / (fact m * (D * fact r))) * (fact m * D)
          = (fact (m + (r + s)) / (fact m * (D * fact r))) * (fact m * (D * fact r)) := by ac_rfl
        _ = fact (m + (r + s)) := h2
    rw [hnat, Int.ofNat_mul, ← Int.mul_assoc, Int.mul_comm a (fact r : Int), Int.mul_assoc]

/-- Product of linear powers `∏_{(c, e) ∈ fs} (u + c)^e`. -/
def prodFactors : List (Int × Nat) → List Int
  | [] => [1]
  | (c, e) :: rest => polyMul (polyPow [c, 1] e) (prodFactors rest)

private theorem ofNat_pow (p k : Nat) : ((p ^ k : Nat) : Int) = (p : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.ofNat_mul, Int.pow_succ, ih]

private theorem int_pow_mul (a b : Int) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    calc a ^ k * b ^ k * (a * b)
        = a ^ k * (b ^ k * a * b) := by rw [Int.mul_assoc, Int.mul_assoc]
      _ = a ^ k * (a * b ^ k * b) := by rw [Int.mul_comm (b ^ k) a]
      _ = a ^ k * a * (b ^ k * b) := by rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (a ^ k * a)]

private theorem int_pow_add' (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

/-- **Multinomial Decoupling Core Induction**:
    For ANY prime `p`, ANY `m : Nat`, and ANY list `fs : List (Int × Nat)` where every
    `(c, e) ∈ fs` satisfies `(p : Int) ∣ c` and `m ≤ e`, and ANY `D, s` with `fact m * D ∣ fact (m + s)`:
    `(p : Int) ^ (fs.length * vp p (fact m)) ∣ hermiteEvalDiv m D s (prodFactors fs)`. -/
theorem hermiteEvalDiv_prodFactors_dvd {p : Nat} (hp : IsPrime p) (m : Nat)
    (fs : List (Int × Nat))
    (hfs : ∀ ce, ce ∈ fs → (p : Int) ∣ ce.1 ∧ m ≤ ce.2) :
    ∀ (D s : Nat), fact m * D ∣ fact (m + s) →
      (p : Int) ^ (fs.length * vp p (fact m)) ∣ hermiteEvalDiv m D s (prodFactors fs) := by
  induction fs with
  | nil =>
    intro D s _
    simp only [List.length_nil, Nat.zero_mul, Int.pow_zero]
    exact Int.one_dvd _
  | cons ce rest ih =>
    rcases ce with ⟨c, e⟩
    intro D s hdiv
    have hhead : (p : Int) ∣ c ∧ m ≤ e := hfs (c, e) (List.mem_cons_self _ _)
    have hrest : ∀ x, x ∈ rest → (p : Int) ∣ x.1 ∧ m ≤ x.2 :=
      fun x hx => hfs x (List.mem_cons_of_mem _ hx)
    simp only [prodFactors, List.length_cons]
    rw [hermiteEvalDiv_mul_pow_lin]
    apply sumUpTo_dvd
    intro r hre
    rw [hermiteEvalDiv_pull_fact m D r (prodFactors rest) s hdiv]
    -- Term is: (choose e r) * c^(e - r) * (fact r * hermiteEvalDiv m (D * fact r) (r + s) (prodFactors rest))
    have hchoose_fact : choose e r * fact r = fact e / fact (e - r) := by
      have hpos : 0 < fact (e - r) := fact_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [Nat.div_mul_cancel (fact_dvd_fact (by omega))]
      have hch := choose_mul_fact e r hre
      rw [← hch]; ac_rfl
    rcases hhead.1 with ⟨c', hc'⟩
    have hc_pow : c ^ (e - r) = (p : Int) ^ (e - r) * c' ^ (e - r) := by
      rw [hc', int_pow_mul]
    -- Factor 1: (p : Int) ^ vp p (fact m) divides (p^(e - r) * (fact e / fact (e - r)))
    have hp2 : 2 ≤ p := hp.1
    have hvp_ineq := vp_p_pow_mul_fact_div hp hhead.2 (by omega : e - r ≤ e)
    have hterm_pos : 0 < p ^ (e - r) * (fact e / fact (e - r)) :=
      Nat.mul_pos (Nat.pow_pos (by omega : 0 < p))
        (nat_div_pos (Nat.le_of_dvd (fact_pos e) (fact_dvd_fact (by omega))) (fact_pos _))
    have hnat_dvd1 : p ^ (vp p (fact m)) ∣ p ^ (e - r) * (fact e / fact (e - r)) := by
      have hpow_le : p ^ (vp p (fact m)) ∣ p ^ (vp p (p ^ (e - r) * (fact e / fact (e - r)))) := by
        refine ⟨p ^ (vp p (p ^ (e - r) * (fact e / fact (e - r))) - vp p (fact m)), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      exact Nat.dvd_trans hpow_le (vp_pow_dvd p _ hterm_pos)
    have hdvd1 : (p : Int) ^ (vp p (fact m)) ∣
        ((choose e r : Int) * c ^ (e - r) * (fact r : Int)) := by
      have hint1 : (p : Int) ^ (vp p (fact m)) ∣ ((p ^ (e - r) * (fact e / fact (e - r)) : Nat) : Int) := by
        rw [← ofNat_pow]; exact Int.ofNat_dvd.mpr hnat_dvd1
      have hrew1 : (choose e r : Int) * c ^ (e - r) * (fact r : Int)
          = c' ^ (e - r) * ((p ^ (e - r) * (fact e / fact (e - r)) : Nat) : Int) := by
        rw [hc_pow, Int.ofNat_mul, ofNat_pow, ← hchoose_fact, Int.ofNat_mul]
        let a1 : Int := (choose e r : Int)
        let a2 : Int := (p : Int) ^ (e - r)
        let a3 : Int := c' ^ (e - r)
        let a4 : Int := (fact r : Int)
        change a1 * (a2 * a3) * a4 = a3 * (a2 * (a1 * a4))
        calc a1 * (a2 * a3) * a4
            = a1 * (a3 * a2) * a4 := by rw [Int.mul_comm a2 a3]
          _ = (a1 * a3) * (a2 * a4) := by rw [← Int.mul_assoc a1 a3 a2, Int.mul_assoc (a1 * a3)]
          _ = (a3 * a1) * (a2 * a4) := by rw [Int.mul_comm a1 a3]
          _ = a3 * (a1 * (a2 * a4)) := Int.mul_assoc _ _ _
          _ = a3 * (a2 * (a1 * a4)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm a1 a2, Int.mul_assoc]
      rw [hrew1]
      exact int_dvd_mul_right _ hint1
    -- Factor 2: IH on rest with D * fact r and r + s
    have hdvd2 : (p : Int) ^ (rest.length * vp p (fact m))
        ∣ hermiteEvalDiv m (D * fact r) (r + s) (prodFactors rest) :=
      ih hrest (D * fact r) (r + s) (fact_mul_dvd_shift hdiv r)
    -- Combine Factor 1 and Factor 2
    have hcomb : (p : Int) ^ ((rest.length + 1) * vp p (fact m))
        = (p : Int) ^ (vp p (fact m)) * (p : Int) ^ (rest.length * vp p (fact m)) := by
      have hexp : (rest.length + 1) * vp p (fact m) = vp p (fact m) + rest.length * vp p (fact m) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hexp, int_pow_add']
    rw [hcomb]
    have hregroup :
        (choose e r : Int) * c ^ (e - r) * ((fact r : Int) * hermiteEvalDiv m (D * fact r) (r + s) (prodFactors rest))
        = ((choose e r : Int) * c ^ (e - r) * (fact r : Int))
          * hermiteEvalDiv m (D * fact r) (r + s) (prodFactors rest) := by
      rw [← Int.mul_assoc]
    rw [hregroup]
    rcases hdvd1 with ⟨k1, hk1⟩
    rcases hdvd2 with ⟨k2, hk2⟩
    refine ⟨k1 * k2, ?_⟩
    rw [hk1, hk2]
    calc (p : Int) ^ vp p (fact m) * k1 * ((p : Int) ^ (rest.length * vp p (fact m)) * k2)
        = (p : Int) ^ vp p (fact m) * (k1 * (p : Int) ^ (rest.length * vp p (fact m)) * k2) := by
            rw [Int.mul_assoc, Int.mul_assoc]
      _ = (p : Int) ^ vp p (fact m) * ((p : Int) ^ (rest.length * vp p (fact m)) * k1 * k2) := by
            rw [Int.mul_comm k1 ((p : Int) ^ (rest.length * vp p (fact m)))]
      _ = (p : Int) ^ vp p (fact m) * (p : Int) ^ (rest.length * vp p (fact m)) * (k1 * k2) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc ((p : Int) ^ vp p (fact m) * _)]

/-! ### 3. General `(d + 1) × (d + 1)` Hermite Matrix & Theorem 6.5 -/

/-- Exponent `e_k` for row `i` of the `(d + 1) × (d + 1)` Hermite matrix: `n - 1` if `k = i`, else `n`. -/
def hermiteExp (n i k : Nat) : Nat :=
  if k = i then n - 1 else n

/-- List of `(j - k, e_k)` pairs for `k ∈ {0, ..., d} \ {j}`. -/
def hermiteFactorList (d n i j : Nat) : List (Int × Nat) :=
  ((List.range (d + 1)).filter (fun k => k != j)).map (fun (k : Nat) => ((j : Int) - (k : Int), hermiteExp n i k))

/-- Exact `(i, j)` entry of the `(d + 1) × (d + 1)` Hermite matrix for `(1, e, e^2, ..., e^d)`. -/
def hermiteEntry (d n : Nat) (i j : Fin (d + 1)) : Int :=
  let p := prodFactors (hermiteFactorList d n i.val j.val)
  if j = i then hermiteEval (n - 1) p else hermiteEval (n - 1) (0 :: p)

private theorem hermiteEvalAux_mul_congr_right' (m : Nat) (p r1 r2 : List Int)
    (hr : ∀ off, hermiteEvalAux m off r1 = hermiteEvalAux m off r2) :
    ∀ off, hermiteEvalAux m off (polyMul p r1) = hermiteEvalAux m off (polyMul p r2) := by
  induction p with
  | nil => intro _; rfl
  | cons c ps ihp =>
    intro off
    simp only [polyMul]
    rw [hermiteEvalAux_add, hermiteEvalAux_add, hermiteEvalAux_scale, hermiteEvalAux_scale,
        hermiteEvalAux_cons_zero, hermiteEvalAux_cons_zero, hr off, ihp (off + 1)]

private theorem hermiteEvalAux_mul_congr_left' (m : Nat) (p1 p2 r : List Int)
    (hp : ∀ off, hermiteEvalAux m off p1 = hermiteEvalAux m off p2) :
    ∀ off, hermiteEvalAux m off (polyMul p1 r) = hermiteEvalAux m off (polyMul p2 r) := by
  intro off
  rw [hermiteEvalAux_mul_comm m off p1 r, hermiteEvalAux_mul_comm m off p2 r]
  exact hermiteEvalAux_mul_congr_right' m r p1 p2 hp off

private theorem hermiteEvalAux_mul_one_left' (m off : Nat) (p : List Int) :
    hermiteEvalAux m off (polyMul [1] p) = hermiteEvalAux m off p := by
  rw [← hermiteEvalDiv_one, hermiteEvalDiv_mul_one_left, hermiteEvalDiv_one]

/-- Partitioning `prodFactors xs` by any boolean predicate preserves `hermiteEvalAux`. -/
private theorem hermiteEvalAux_prodFactors_partition (m : Nat) (pred : Int × Nat → Bool)
    (xs : List (Int × Nat)) :
    ∀ off, hermiteEvalAux m off (prodFactors xs)
      = hermiteEvalAux m off (polyMul (prodFactors (xs.filter pred))
          (prodFactors (xs.filter (fun x => !pred x)))) := by
  induction xs with
  | nil =>
    intro off
    simp only [List.filter, prodFactors]
    rw [hermiteEvalAux_mul_one_left']
  | cons x rest ih =>
    intro off
    rcases x with ⟨c, e⟩
    simp only [prodFactors, List.filter]
    cases hp : pred (c, e)
    · -- pred (c, e) = false: goes to second list
      simp only [Bool.not_false, prodFactors]
      rw [hermiteEvalAux_mul_congr_right' m (polyPow [c, 1] e) _ _ ih off]
      rw [← hermiteEvalAux_mul_assoc,
          hermiteEvalAux_mul_congr_left' m _ _ _ (fun o => hermiteEvalAux_mul_comm m o _ _) off,
          hermiteEvalAux_mul_assoc]
    · -- pred (c, e) = true: goes to first list
      simp only [Bool.not_true, prodFactors]
      rw [hermiteEvalAux_mul_congr_right' m (polyPow [c, 1] e) _ _ ih off]
      rw [hermiteEvalAux_mul_assoc]

/-! ### 4. Residue-Class Counting Lemma (Zero Mathlib) -/

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro l2 hnd hsub
    have ha_not_in : a ∉ rest := by
      cases hnd with | cons h1 _ => exact fun hmem => h1 a hmem rfl
    have hrest_nd : rest.Nodup := by
      cases hnd with | cons _ h2 => exact h2
    have ha_in_l2 : a ∈ l2 := hsub a (List.mem_cons_self a rest)
    -- Erase one copy of `a` from `l2`:
    have herase : ∀ (l : List α), a ∈ l →
        ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ x, x ∈ l → x ≠ a → x ∈ l' := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons b bs ihb =>
        intro hmem
        by_cases hba : b = a
        · subst hba
          refine ⟨bs, by simp, fun x hx hne => ?_⟩
          cases hx with
          | head => exact absurd rfl hne
          | tail _ h => exact h
        · have ha_bs : a ∈ bs := by
            cases hmem with
            | head => exact absurd rfl hba
            | tail _ h => exact h
          rcases ihb ha_bs with ⟨bs', hlen, hmem'⟩
          refine ⟨b :: bs', by simp [hlen], fun x hx hne => ?_⟩
          cases hx with
          | head => exact List.mem_cons_self b bs'
          | tail _ h => exact List.mem_cons_of_mem b (hmem' x h hne)
    rcases herase l2 ha_in_l2 with ⟨l2', hlen', hmem'⟩
    have hsub' : ∀ x, x ∈ rest → x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not_in (heq ▸ hx)
      exact hmem' x (hsub x (List.mem_cons_of_mem a hx)) hne
    have hle := ih l2' hrest_nd hsub'
    simp only [List.length_cons]
    omega

private theorem nodup_filter_ne_length {α : Type} [DecidableEq α] (j : α) :
    ∀ (l : List α), l.Nodup → l.length - 1 ≤ (l.filter (fun x => x != j)).length := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl 0
  | cons a rest ih =>
    intro hnd
    have ha_not_in : a ∉ rest := by
      cases hnd with | cons h1 _ => exact fun hmem => h1 a hmem rfl
    have hrest_nd : rest.Nodup := by
      cases hnd with | cons _ h2 => exact h2
    simp only [List.filter, List.length_cons]
    by_cases haj : a = j
    · subst haj
      have hbeq : (a != a) = false := by simp
      rw [hbeq]
      dsimp only
      have hfix : rest.filter (fun x => x != a) = rest := by
        clear ih hnd hrest_nd hbeq
        induction rest with
        | nil => rfl
        | cons b bs ihb =>
          have hba : b ≠ a := fun heq => ha_not_in (heq ▸ List.mem_cons_self b bs)
          have hnot_bs : a ∉ bs := fun hmem => ha_not_in (List.mem_cons_of_mem b hmem)
          have hne : (b != a) = true := by simp [hba]
          simp only [List.filter, hne, ihb hnot_bs]
      rw [hfix]
      omega
    · have hne : (a != j) = true := by simp [haj]
      rw [hne]
      dsimp only
      rw [List.length_cons]
      have ih' := ih hrest_nd
      omega

private theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    -- Append element n which is not in List.range n
    have hnot : n ∉ List.range n := by
      rw [List.mem_range]; omega
    exact List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by
      have hb' : b = n := List.mem_singleton.mp hb
      rw [hb']
      intro heq
      rw [heq] at ha
      exact hnot ha⟩

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup := by
  intro l hnd
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases hnd with
    | cons h1 h2 =>
      refine List.Pairwise.cons ?_ (ih h2)
      intro b hb heq
      rcases List.mem_map.mp hb with ⟨x, hx, hfx⟩
      exact h1 x hx (hinj a x (heq.trans hfx.symm))

private theorem residue_class_count (p d n i j : Nat) (hp : 2 ≤ p) :
    (d + 1) / p - 1 ≤
      ((hermiteFactorList d n i j).filter (fun ce => ce.1 % (p : Int) == 0)).length := by
  unfold hermiteFactorList
  have hmap_len :
      (((List.range (d + 1)).filter (fun k => k != j)).map (fun (k : Nat) => ((j : Int) - (k : Int), hermiteExp n i k))).filter
        (fun ce => ce.1 % (p : Int) == 0)
      = (((List.range (d + 1)).filter (fun k => k != j)).filter
        (fun (k : Nat) => ((j : Int) - (k : Int)) % (p : Int) == 0)).map
        (fun (k : Nat) => ((j : Int) - (k : Int), hermiteExp n i k)) := by
    induction ((List.range (d + 1)).filter (fun k => k != j)) with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map, List.filter]
      cases (((j : Int) - (k : Int)) % (p : Int) == 0) <;> simp [ih]
  rw [hmap_len, List.length_map]
  let q := (d + 1) / p
  let r := j % p
  let f : Nat → Nat := fun a => r + a * p
  let ws := (List.range q).map f
  have hf_inj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    dsimp only [f] at hab
    have hmul : a * p = b * p := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) hmul
  have hws_nd : ws.Nodup := nodup_map_inj f hf_inj (List.range q) (range_nodup q)
  have hws_len : ws.length = q := by simp [ws]
  have hfilt_nd : (ws.filter (fun k => k != j)).Nodup := by
    exact List.Pairwise.filter _ hws_nd
  have hfilt_len : q - 1 ≤ (ws.filter (fun k => k != j)).length := by
    rw [← hws_len]
    exact nodup_filter_ne_length j ws hws_nd
  have hsub : ∀ k, k ∈ ws.filter (fun k => k != j) →
      k ∈ ((List.range (d + 1)).filter (fun k => k != j)).filter
        (fun (k : Nat) => ((j : Int) - (k : Int)) % (p : Int) == 0) := by
    intro k hk
    rw [List.mem_filter] at hk ⊢
    rw [List.mem_filter]
    rcases hk with ⟨hk_ws, hk_ne⟩
    rcases List.mem_map.mp hk_ws with ⟨a, ha_range, rfl⟩
    rw [List.mem_range] at ha_range
    have hr_lt : r < p := Nat.mod_lt j (by omega)
    have hfa_lt : f a < d + 1 := by
      dsimp only [f]
      have h1 : (a + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega : a + 1 ≤ q)
      have h2 : q * p ≤ d + 1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (d + 1) p
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hmod_zero : (((j : Int) - (f a : Int)) % (p : Int)) = 0 := by
      dsimp only [f, r]
      have hdiv_j : p * (j / p) + j % p = j := Nat.div_add_mod j p
      have hdiff : (j : Int) - ((j % p + a * p : Nat) : Int)
          = (p : Int) * (((j / p : Nat) : Int) - (a : Int)) := by
        rw [Int.mul_sub]
        have h1 : ((p * (j / p) : Nat) : Int) = (p : Int) * ((j / p : Nat) : Int) := Int.ofNat_mul _ _
        have h2 : ((a * p : Nat) : Int) = (p : Int) * (a : Int) := by rw [Int.ofNat_mul, Int.mul_comm]
        omega
      rw [hdiff]
      exact Int.mul_emod_right (p : Int) _
    refine ⟨⟨List.mem_range.mpr hfa_lt, hk_ne⟩, ?_⟩
    simp [hmod_zero]
  exact Nat.le_trans hfilt_len (nodup_length_le _ _ hfilt_nd hsub)

/-- **Theorem 6.5 (Universal `(d + 1) × (d + 1)` Hermite `p`-adic Divisibility)**:
    For EVERY prime `p`, EVERY `d ≥ 1`, EVERY `n ≥ 1`, and EVERY `i, j : Fin (d + 1)`,
    letting `t := (d + 1) / p - 1`:
    `((p : Int) ^ (t * vp p (fact (n - 1)))) ∣ hermiteEntry d n i j`. -/
theorem universal_hermite_padic_div (p d n : Nat) (hp : IsPrime p) (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    (i j : Fin (d + 1)) :
    ((p : Int) ^ (((d + 1) / p - 1) * vp p (fact (n - 1)))) ∣ hermiteEntry d n i j := by
  let m := n - 1
  let fs := hermiteFactorList d n i.val j.val
  let pred : Int × Nat → Bool := fun ce => ce.1 % (p : Int) == 0
  let good := fs.filter pred
  let bad := fs.filter (fun x => !pred x)
  have hgood_prop : ∀ ce, ce ∈ good → (p : Int) ∣ ce.1 ∧ m ≤ ce.2 := by
    intro ce hce
    rw [List.mem_filter] at hce
    rcases hce with ⟨hmem, hpred⟩
    constructor
    · have hmod : ce.1 % (p : Int) = 0 := by
        dsimp only [pred] at hpred
        exact beq_iff_eq.mp hpred
      exact Int.dvd_of_emod_eq_zero hmod
    · unfold fs hermiteFactorList at hmem
      rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
      unfold hermiteExp
      split <;> omega
  have hcore : ∀ off : Nat,
      (p : Int) ^ (good.length * vp p (fact m)) ∣ hermiteEvalAux m off (prodFactors fs) := by
    intro off
    rw [hermiteEvalAux_prodFactors_partition m pred fs off]
    apply hermiteEvalAux_dvd_mul_right m ((p : Int) ^ (good.length * vp p (fact m))) (prodFactors good)
    intro s
    rw [← hermiteEvalDiv_one m s (prodFactors good)]
    have hdiv1 : fact m * 1 ∣ fact (m + s) := by
      rw [Nat.mul_one]; exact fact_dvd_fact (by omega)
    exact hermiteEvalDiv_prodFactors_dvd hp m good hgood_prop 1 s hdiv1
  have hcount : (d + 1) / p - 1 ≤ good.length := residue_class_count p d n i.val j.val hp.1
  have hexp_le : ((d + 1) / p - 1) * vp p (fact m) ≤ good.length * vp p (fact m) :=
    Nat.mul_le_mul_right (vp p (fact m)) hcount
  have hpow_dvd : (p : Int) ^ (((d + 1) / p - 1) * vp p (fact m))
      ∣ (p : Int) ^ (good.length * vp p (fact m)) := by
    refine ⟨(p : Int) ^ (good.length * vp p (fact m) - ((d + 1) / p - 1) * vp p (fact m)), ?_⟩
    rw [← int_pow_add']
    congr 1; omega
  unfold hermiteEntry
  split
  · exact Int.dvd_trans hpow_dvd (hcore 0)
  · unfold hermiteEval
    rw [hermiteEvalAux_cons_zero]
    exact Int.dvd_trans hpow_dvd (hcore 1)

/-! ### 5. Exact 5×5 Determinant Verification (`det5 (hermiteEntry 4 n) = 82944^n`) -/

def minor4 (M : Fin 5 → Fin 5 → Int) (skipCol : Fin 5) (r c : Fin 4) : Int :=
  let col : Fin 5 := if c.val < skipCol.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩
  M ⟨r.val + 1, by omega⟩ col

def det5 (M : Fin 5 → Fin 5 → Int) : Int :=
  M 0 0 * det4 (minor4 M 0)
  - M 0 1 * det4 (minor4 M 1)
  + M 0 2 * det4 (minor4 M 2)
  - M 0 3 * det4 (minor4 M 3)
  + M 0 4 * det4 (minor4 M 4)

theorem det5_hermite_1 : det5 (hermiteEntry 4 1) = 82944 := by decide
theorem det5_hermite_2 : det5 (hermiteEntry 4 2) = 82944 ^ 2 := by decide

end PiPlusE.UniversalHermiteDivisibility
