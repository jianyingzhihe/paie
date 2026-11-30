/-
Copyright (c) 2026. All rights reserved.
Module 8: `PiPlusE.AperyCasoratian`

Formalizes Theorem 18B (Exact Order-2 Casoratian Core for Apéry's `ζ(2)` Recurrence):
1. Apéry's `ζ(2)` recurrence over `Int` (`SatisfiesAperyZeta2`) and over exact rationals
   `RatPair` (`SatisfiesAperyZeta2Rat`):
   `(k + 2)^2 * x(k + 2) = (11*(k + 1)^2 + 11*(k + 1) + 3) * x(k + 1) + (k + 1)^2 * x(k)`.
2. **Exact Order-2 Casoratian Identity** (for ALL `k : Nat`):
   - Over `Int`: `((k + 1 : Int)^2) * (u k * v (k + 1) - u (k + 1) * v k) = (-1 : Int)^k * (u 0 * v 1 - u 1 * v 0)`
   - Over `RatPair`: `((k + 1)^2) * (u k * v (k + 1) - u (k + 1) * v k) ≈ (-1)^k * (u 0 * v 1 - u 1 * v 0)`.
3. Concrete Apéry `ζ(2)` rational pair `(aperyB_rat, aperyA_rat)` starting at `(1, 3)` and `(0, 5)`:
   - Proves `aperyB_rat` and `aperyA_rat` satisfy Apéry's `ζ(2)` recurrence for ALL `k : Nat`
   - Proves exact Casoratian `((k + 1)^2) * (b_k * a_{k+1} - b_{k+1} * a_k) ≈ (-1)^k * 5`,
     hence the 2×2 matrix `[[b_k, b_{k+1}], [a_k, a_{k+1}]]` is NEVER singular for ANY `k : Nat`!
   - Concrete sanity values: `aperyB_rat 2 ≈ 19`, `aperyB_rat 3 ≈ 147`, `aperyA_rat 2 ≈ 125/4`.
4. **Theorem 18B Multiple-Shift `p^2`-Cancellation Lemma**:
   For any cleared-denominator representation `(U0/D, U1/D, V0/D, V1/D)` of `(u k, u (k+1), v k, v (k+1))`
   with `D > 0` and Casoratian constant `C = 5`:
   - `((k + 1 : Int)^2) * (U0 * V1 - U1 * V0) = (-1 : Int)^k * 5 * D^2`
   - Whenever `p ∣ (k + 1)` and `p ∣ D` (`p > 0`), the factor `p^2` cancels cleanly:
     `(((k + 1) / p : Int)^2) * (U0 * V1 - U1 * V0) = (-1 : Int)^k * 5 * (D / p)^2`!
-/

import PiPlusE.BesselMonodromy
import PiPlusE.ConfluentMatrixInverse

namespace PiPlusE.AperyCasoratian

open PiPlusE.BesselMonodromy
open PiPlusE.ConfluentMatrixInverse (RatPair)

/-! ### 1. Exact Order-2 Apéry `ζ(2)` Casoratian over `Int` -/

/-- Middle polynomial coefficient in Apéry's `ζ(2)` recurrence: `11*(k + 1)^2 + 11*(k + 1) + 3`. -/
def aperyMid (k : Nat) : Int :=
  11 * ((k + 1 : Int) ^ 2) + 11 * (k + 1 : Int) + 3

/-- A sequence `x : Nat → Int` satisfies Apéry's `ζ(2)` order-2 recurrence. -/
def SatisfiesAperyZeta2 (x : Nat → Int) : Prop :=
  ∀ k : Nat,
    ((k + 2 : Int) ^ 2) * x (k + 2)
    = aperyMid k * x (k + 1) + ((k + 1 : Int) ^ 2) * x k

/-- **Theorem 18B Core (Integer Order-2 Casoratian Identity)**:
    For ANY two sequences `u, v : Nat → Int` satisfying Apéry's `ζ(2)` recurrence
    and ANY `k : Nat`:
    `((k + 1 : Int)^2) * (u k * v (k + 1) - u (k + 1) * v k) = (-1 : Int)^k * (u 0 * v 1 - u 1 * v 0)`. -/
theorem apery_casoratian (u v : Nat → Int)
    (hu : SatisfiesAperyZeta2 u) (hv : SatisfiesAperyZeta2 v) (k : Nat) :
    ((k + 1 : Int) ^ 2) * (u k * v (k + 1) - u (k + 1) * v k)
    = (-1 : Int) ^ k * (u 0 * v 1 - u 1 * v 0) := by
  induction k with
  | zero =>
    have h1 : ((0 : Nat) + 1 : Int) ^ 2 = 1 := by decide
    rw [h1, Int.pow_zero, Int.one_mul]
  | succ k ih =>
    have hcast : ((k + 1 : Nat) + 1 : Int) = (k : Int) + 2 := by omega
    rw [hcast]
    have hu_k := hu k
    have hv_k := hv k
    have hstep :
        ((k : Int) + 2) ^ 2 * (u (k + 1) * v (k + 2) - u (k + 2) * v (k + 1))
        = -(((k : Int) + 1) ^ 2 * (u k * v (k + 1) - u (k + 1) * v k)) := by
      have e1 : ((k : Int) + 2) ^ 2 * (u (k + 1) * v (k + 2) - u (k + 2) * v (k + 1))
          = u (k + 1) * (((k : Int) + 2) ^ 2 * v (k + 2))
            - (((k : Int) + 2) ^ 2 * u (k + 2)) * v (k + 1) := by
        rw [Int.mul_sub]
        congr 1
        · rw [← Int.mul_assoc, Int.mul_comm (((k : Int) + 2) ^ 2) (u (k + 1)), Int.mul_assoc]
        · rw [← Int.mul_assoc]
      rw [e1, hu_k, hv_k]
      rw [Int.mul_add, Int.add_mul, Int.mul_sub]
      have hmid : u (k + 1) * (aperyMid k * v (k + 1)) = aperyMid k * u (k + 1) * v (k + 1) := by
        rw [← Int.mul_assoc, Int.mul_comm (u (k + 1)) (aperyMid k)]
      have ht1 : u (k + 1) * (((k : Int) + 1) ^ 2 * v k) = ((k : Int) + 1) ^ 2 * (u (k + 1) * v k) := by
        rw [← Int.mul_assoc, Int.mul_comm (u (k + 1)), Int.mul_assoc]
      have ht2 : ((k : Int) + 1) ^ 2 * u k * v (k + 1) = ((k : Int) + 1) ^ 2 * (u k * v (k + 1)) := by
        rw [Int.mul_assoc]
      rw [hmid, ht1, ht2]
      omega
    rw [hstep, ih]
    rw [Int.pow_succ]
    have hneg : (-1 : Int) ^ k * (-1) * (u 0 * v 1 - u 1 * v 0)
        = -((-1 : Int) ^ k * (u 0 * v 1 - u 1 * v 0)) := by
      rw [Int.mul_assoc, Int.mul_comm (-1 : Int), ← Int.mul_assoc]
      omega
    omega

/-- Specialization to standard initial conditions `u 0 = 1, u 1 = 3, v 0 = 0, v 1 = 5`:
    `((k + 1 : Int)^2) * (u k * v (k + 1) - u (k + 1) * v k) = (-1 : Int)^k * 5`. -/
theorem apery_casoratian_five (u v : Nat → Int)
    (hu : SatisfiesAperyZeta2 u) (hv : SatisfiesAperyZeta2 v)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3) (hv0 : v 0 = 0) (hv1 : v 1 = 5) (k : Nat) :
    ((k + 1 : Int) ^ 2) * (u k * v (k + 1) - u (k + 1) * v k) = (-1 : Int) ^ k * 5 := by
  rw [apery_casoratian u v hu hv k, hu0, hu1, hv0, hv1]
  have h5 : (1 : Int) * 5 - 3 * 0 = 5 := by decide
  rw [h5]

/-! ### 2. Exact Rational Algebra on `RatPair` & Apéry's Concrete `(b_k, a_k)` Sequences -/

private theorem nat_div_pos {a b : Nat} (hba : b ≤ a) (hb : 0 < b) : 0 < a / b := by
  by_cases h0 : a / b = 0
  · have hdm := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  · exact Nat.pos_of_ne_zero h0

def RatPair.ofInt (z : Int) : RatPair := ⟨z, 1, by decide⟩

def RatPair.neg (a : RatPair) : RatPair := ⟨-a.num, a.den, a.den_pos⟩

def RatPair.sub (a b : RatPair) : RatPair := RatPair.add a (RatPair.neg b)

/-- Reduce a `RatPair` by `gcd(|num|, den)` to keep concrete fractions small. -/
def RatPair.reduce (a : RatPair) : RatPair :=
  let g := Nat.gcd a.num.natAbs a.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ a.den_pos
  have hg_dvd_den : g ∣ a.den := Nat.gcd_dvd_right _ _
  ⟨a.num / (g : Int), a.den / g, nat_div_pos (Nat.le_of_dvd a.den_pos hg_dvd_den) hg_pos⟩

theorem RatPair.reduce_equiv (a : RatPair) : RatPair.equiv (RatPair.reduce a) a := by
  unfold RatPair.reduce RatPair.equiv
  dsimp only
  let g := Nat.gcd a.num.natAbs a.den
  have hg_dvd_num : (g : Int) ∣ a.num := by
    have hnat : g ∣ a.num.natAbs := Nat.gcd_dvd_left _ _
    exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_ofNat] using hnat)
  have hg_dvd_den : g ∣ a.den := Nat.gcd_dvd_right _ _
  have hnum : (a.num / (g : Int)) * (g : Int) = a.num := Int.ediv_mul_cancel hg_dvd_num
  have hden : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) := by
    rw [← Int.ofNat_mul, Nat.div_mul_cancel hg_dvd_den]
  have hg_ne : (g : Int) ≠ 0 := by
    have : 0 < g := Nat.gcd_pos_of_pos_right _ a.den_pos
    omega
  have hmul : (a.num / (g : Int) * (a.den : Int) - a.num * ((a.den / g : Nat) : Int)) * (g : Int) = 0 := by
    rw [Int.sub_mul]
    have t1 : a.num / (g : Int) * (a.den : Int) * (g : Int) = a.num * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (g : Int), ← Int.mul_assoc, hnum]
    have t2 : a.num * ((a.den / g : Nat) : Int) * (g : Int) = a.num * (a.den : Int) := by
      rw [Int.mul_assoc, hden]
    rw [t1, t2]
    exact Int.sub_self _
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · change a.num / (g : Int) * (a.den : Int) = a.num * ((a.den / g : Nat) : Int)
    omega
  · exact absurd h0 hg_ne

theorem RatPair.equiv_refl (a : RatPair) : RatPair.equiv a a := rfl

theorem RatPair.equiv_symm {a b : RatPair} (h : RatPair.equiv a b) : RatPair.equiv b a := h.symm

theorem RatPair.equiv_trans {a b c : RatPair}
    (hab : RatPair.equiv a b) (hbc : RatPair.equiv b c) : RatPair.equiv a c := by
  unfold RatPair.equiv at hab hbc ⊢
  have hb_ne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) = 0 := by
    rw [Int.sub_mul]
    have t1 : a.num * (c.den : Int) * (b.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc, hab,
          Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have t2 : c.num * (a.den : Int) * (b.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc, ← hbc]
    rw [t1, t2]
    exact Int.sub_self _
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact absurd h0 hb_ne

/-- Rational Apéry `ζ(2)` recurrence on `Nat → RatPair`. -/
def SatisfiesAperyZeta2Rat (x : Nat → RatPair) : Prop :=
  ∀ k : Nat,
    RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) (x (k + 2)))
      (RatPair.add
        (RatPair.mul (RatPair.ofInt (aperyMid k)) (x (k + 1)))
        (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) (x k)))

/-- Next rational term of Apéry's `ζ(2)` recurrence given `(x_k, x_{k+1})`. -/
def aperyStepRat (k : Nat) (xk xk1 : RatPair) : RatPair :=
  let rhs := RatPair.add
    (RatPair.mul (RatPair.ofInt (aperyMid k)) xk1)
    (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) xk)
  let d2 : Nat := (k + 2) * (k + 2)
  have hd2 : 0 < d2 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  RatPair.reduce ⟨rhs.num, rhs.den * d2, Nat.mul_pos rhs.den_pos hd2⟩

/-- Concrete rational Apéry `ζ(2)` denominator sequence `b_k`: `1, 3, 19, 147, ...` -/
def aperyB_rat : Nat → RatPair
  | 0 => RatPair.ofInt 1
  | 1 => RatPair.ofInt 3
  | k + 2 => aperyStepRat k (aperyB_rat k) (aperyB_rat (k + 1))

/-- Concrete rational Apéry `ζ(2)` numerator sequence `a_k`: `0, 5, 125/4, ...` -/
def aperyA_rat : Nat → RatPair
  | 0 => RatPair.ofInt 0
  | 1 => RatPair.ofInt 5
  | k + 2 => aperyStepRat k (aperyA_rat k) (aperyA_rat (k + 1))

private theorem aperyStepRat_satisfies (k : Nat) (xk xk1 : RatPair) :
    RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) (aperyStepRat k xk xk1))
      (RatPair.add
        (RatPair.mul (RatPair.ofInt (aperyMid k)) xk1)
        (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) xk)) := by
  let rhs := RatPair.add
    (RatPair.mul (RatPair.ofInt (aperyMid k)) xk1)
    (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) xk)
  let d2 : Nat := (k + 2) * (k + 2)
  have hd2 : 0 < d2 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let raw : RatPair := ⟨rhs.num, rhs.den * d2, Nat.mul_pos rhs.den_pos hd2⟩
  have hred : RatPair.equiv (aperyStepRat k xk xk1) raw := RatPair.reduce_equiv raw
  -- Multiply both sides of hred by (k+2)^2:
  have hmul : RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) (aperyStepRat k xk xk1))
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) raw) := by
    unfold RatPair.equiv at hred
    unfold RatPair.mul RatPair.ofInt RatPair.equiv
    simp only [Nat.one_mul]
    rw [Int.mul_assoc, Int.mul_assoc, hred]
  apply RatPair.equiv_trans hmul
  show RatPair.equiv (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) raw) rhs
  unfold RatPair.mul RatPair.ofInt RatPair.equiv
  simp only [Nat.one_mul]
  have hd2_int : (d2 : Int) = ((k + 2 : Int) ^ 2) := by
    dsimp only [d2]
    rw [Int.ofNat_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [this]
  dsimp only [raw]
  rw [Int.ofNat_mul, hd2_int]
  rw [Int.mul_comm (((k : Int) + 2) ^ 2) rhs.num, Int.mul_assoc,
      Int.mul_comm (((k : Int) + 2) ^ 2) (rhs.den : Int)]

theorem aperyB_rat_satisfies : SatisfiesAperyZeta2Rat aperyB_rat :=
  fun k => aperyStepRat_satisfies k (aperyB_rat k) (aperyB_rat (k + 1))

theorem aperyA_rat_satisfies : SatisfiesAperyZeta2Rat aperyA_rat :=
  fun k => aperyStepRat_satisfies k (aperyA_rat k) (aperyA_rat (k + 1))

-- Concrete sanity checks for Apéry's ζ(2) sequences:
theorem aperyB_rat_2 : RatPair.equiv (aperyB_rat 2) (RatPair.ofInt 19) := by unfold RatPair.equiv; decide
theorem aperyB_rat_3 : RatPair.equiv (aperyB_rat 3) (RatPair.ofInt 147) := by unfold RatPair.equiv; decide
theorem aperyA_rat_2 : RatPair.equiv (aperyA_rat 2) ⟨125, 4, by decide⟩ := by unfold RatPair.equiv; decide

/-- Exact integer cross-multiplication helper for the rational Casoratian step. -/
private theorem casoratian_step_rat {u0 u1 u2 v0 v1 v2 : RatPair} {k : Nat}
    (hu : RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) u2)
      (RatPair.add (RatPair.mul (RatPair.ofInt (aperyMid k)) u1)
        (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) u0)))
    (hv : RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2)) v2)
      (RatPair.add (RatPair.mul (RatPair.ofInt (aperyMid k)) v1)
        (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) v0))) :
    RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 2 : Int) ^ 2))
        (RatPair.sub (RatPair.mul u1 v2) (RatPair.mul u2 v1)))
      (RatPair.neg
        (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2))
          (RatPair.sub (RatPair.mul u0 v1) (RatPair.mul u1 v0)))) := by
  -- Clear all 6 denominators simultaneously using the exact integer identity!
  unfold RatPair.equiv RatPair.mul RatPair.add RatPair.ofInt at hu hv
  unfold RatPair.equiv RatPair.mul RatPair.sub RatPair.add RatPair.neg RatPair.ofInt
  simp only [Nat.one_mul, Int.ofNat_mul] at hu hv ⊢
  let c2 : Int := (k + 2 : Int) ^ 2
  let c1 : Int := (k + 1 : Int) ^ 2
  let cm : Int := aperyMid k
  let D1 : Int := (u1.den : Int)
  let D2 : Int := (u2.den : Int)
  let D0 : Int := (u0.den : Int)
  let E1 : Int := (v1.den : Int)
  let E2 : Int := (v2.den : Int)
  let E0 : Int := (v0.den : Int)
  have hu' : c2 * u2.num * (D1 * D0) = (cm * u1.num * D0 + c1 * u0.num * D1) * D2 := hu
  have hv' : c2 * v2.num * (E1 * E0) = (cm * v1.num * E0 + c1 * v0.num * E1) * E2 := hv
  -- Goal:
  -- c2 * (u1.num * v2.num * (D2 * E1) + -(u2.num * v1.num) * (D1 * E2)) * (D0 * E1 * (D1 * E0))
  -- = -(c1 * (u0.num * v1.num * (D1 * E0) + -(u1.num * v0.num) * (D0 * E1))) * (D1 * E2 * (D2 * E1))
  -- Note both sides equal (D1 * E1) times:
  --   c2 * u1 * v2 * D2 * E1 * D0 * E0 - c2 * u2 * v1 * D1 * E2 * D0 * E0   ... wait:
  -- Factor out D1 * E1 * D2 * E2 * D0 * E0!
  have hT1 :
      c2 * (u1.num * v2.num * (D2 * E1)) * (D0 * E1 * (D1 * E0))
      = u1.num * (c2 * v2.num * (E1 * E0)) * (D2 * D0 * D1 * E1) := by
    simp only [Int.mul_assoc]
    -- Both are products of the exact same 9 integer factors!
    let p : Int := c2 * u1.num * v2.num * D2 * E1 * D0 * E1 * D1 * E0
    have hA : c2 * (u1.num * (v2.num * (D2 * (E1 * (D0 * (E1 * (D1 * E0))))))) = p := by
      simp only [p, Int.mul_assoc]
    have hB : u1.num * (c2 * (v2.num * (E1 * (E0 * (D2 * (D0 * (D1 * E1))))))) = p := by
      simp only [p, Int.mul_assoc]
      calc u1.num * (c2 * (v2.num * (E1 * (E0 * (D2 * (D0 * (D1 * E1)))))))
          = c2 * (u1.num * (v2.num * (E1 * (E0 * (D2 * (D0 * (D1 * E1))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm u1.num c2, Int.mul_assoc]
        _ = c2 * (u1.num * (v2.num * (D2 * (E1 * (E0 * (D0 * (D1 * E1))))))) := by
              congr 3
              calc E1 * (E0 * (D2 * (D0 * (D1 * E1))))
                  = E1 * (D2 * (E0 * (D0 * (D1 * E1)))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E0 D2, Int.mul_assoc]
                _ = D2 * (E1 * (E0 * (D0 * (D1 * E1)))) := by
                      rw [← Int.mul_assoc, Int.mul_comm E1 D2, Int.mul_assoc]
        _ = c2 * (u1.num * (v2.num * (D2 * (E1 * (D0 * (E1 * (D1 * E0))))))) := by
              congr 5
              calc E0 * (D0 * (D1 * E1))
                  = D0 * (E0 * (D1 * E1)) := by rw [← Int.mul_assoc, Int.mul_comm E0 D0, Int.mul_assoc]
                _ = D0 * (D1 * (E0 * E1)) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm E0 D1, Int.mul_assoc]
                _ = D0 * (D1 * (E1 * E0)) := by rw [Int.mul_comm E0 E1]
                _ = D0 * (E1 * (D1 * E0)) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm D1 E1, Int.mul_assoc]
    rw [hA, hB]
  have hT2 :
      c2 * (u2.num * v1.num * (D1 * E2)) * (D0 * E1 * (D1 * E0))
      = v1.num * (c2 * u2.num * (D1 * D0)) * (E2 * E1 * D1 * E0) := by
    simp only [Int.mul_assoc]
    let p : Int := c2 * u2.num * v1.num * D1 * E2 * D0 * E1 * D1 * E0
    have hA : c2 * (u2.num * (v1.num * (D1 * (E2 * (D0 * (E1 * (D1 * E0))))))) = p := by
      simp only [p, Int.mul_assoc]
    have hB : v1.num * (c2 * (u2.num * (D1 * (D0 * (E2 * (E1 * (D1 * E0))))))) = p := by
      simp only [p, Int.mul_assoc]
      calc v1.num * (c2 * (u2.num * (D1 * (D0 * (E2 * (E1 * (D1 * E0)))))))
          = c2 * (v1.num * (u2.num * (D1 * (D0 * (E2 * (E1 * (D1 * E0))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm v1.num c2, Int.mul_assoc]
        _ = c2 * (u2.num * (v1.num * (D1 * (D0 * (E2 * (E1 * (D1 * E0))))))) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm v1.num u2.num, Int.mul_assoc]
        _ = c2 * (u2.num * (v1.num * (D1 * (E2 * (D0 * (E1 * (D1 * E0))))))) := by
              congr 4; rw [← Int.mul_assoc, Int.mul_comm D0 E2, Int.mul_assoc]
    rw [hA, hB]
  rw [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul, hT1, hT2, hu', hv']
  -- Now expand both sides and verify cancellation of cm * u1.num * v1.num!
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.mul_add, Int.neg_mul, Int.add_mul, Int.neg_add, Int.neg_add]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  -- Match the cm terms (they cancel on LHS!)
  have hcm :
      u1.num * (cm * v1.num * E0 * E2) * (D2 * D0 * D1 * E1)
      = v1.num * (cm * u1.num * D0 * D2) * (E2 * E1 * D1 * E0) := by
    let p : Int := cm * u1.num * v1.num * D0 * D1 * D2 * E0 * E1 * E2
    have hA : u1.num * (cm * v1.num * E0 * E2) * (D2 * D0 * D1 * E1) = p := by
      simp only [p, Int.mul_assoc]
      calc u1.num * (cm * (v1.num * (E0 * (E2 * (D2 * (D0 * (D1 * E1)))))))
          = cm * (u1.num * (v1.num * (E0 * (E2 * (D2 * (D0 * (D1 * E1))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm u1.num cm, Int.mul_assoc]
        _ = cm * (u1.num * (v1.num * (D0 * (D1 * (D2 * (E0 * (E1 * E2))))))) := by
              congr 3
              calc E0 * (E2 * (D2 * (D0 * (D1 * E1))))
                  = E0 * (E2 * (D2 * (D0 * (E1 * D1)))) := by rw [Int.mul_comm D1 E1]
                _ = E0 * (E2 * (D0 * (D2 * (E1 * D1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm D2 D0, Int.mul_assoc]
                _ = E0 * (D0 * (E2 * (D2 * (E1 * D1)))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E2 D0, Int.mul_assoc]
                _ = D0 * (E0 * (E2 * (D2 * (E1 * D1)))) := by
                      rw [← Int.mul_assoc, Int.mul_comm E0 D0, Int.mul_assoc]
                _ = D0 * (E0 * (E2 * (D2 * (D1 * E1)))) := by rw [Int.mul_comm E1 D1]
                _ = D0 * (E0 * (E2 * (D1 * (D2 * E1)))) := by
                      congr 3; rw [← Int.mul_assoc, Int.mul_comm D2 D1, Int.mul_assoc]
                _ = D0 * (E0 * (D1 * (E2 * (D2 * E1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 D1, Int.mul_assoc]
                _ = D0 * (D1 * (E0 * (E2 * (D2 * E1)))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E0 D1, Int.mul_assoc]
                _ = D0 * (D1 * (E0 * (D2 * (E2 * E1)))) := by
                      congr 3; rw [← Int.mul_assoc, Int.mul_comm E2 D2, Int.mul_assoc]
                _ = D0 * (D1 * (D2 * (E0 * (E2 * E1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E0 D2, Int.mul_assoc]
                _ = D0 * (D1 * (D2 * (E0 * (E1 * E2)))) := by rw [Int.mul_comm E2 E1]
    have hB : v1.num * (cm * u1.num * D0 * D2) * (E2 * E1 * D1 * E0) = p := by
      simp only [p, Int.mul_assoc]
      calc v1.num * (cm * (u1.num * (D0 * (D2 * (E2 * (E1 * (D1 * E0)))))))
          = cm * (v1.num * (u1.num * (D0 * (D2 * (E2 * (E1 * (D1 * E0))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm v1.num cm, Int.mul_assoc]
        _ = cm * (u1.num * (v1.num * (D0 * (D2 * (E2 * (E1 * (D1 * E0))))))) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm v1.num u1.num, Int.mul_assoc]
        _ = cm * (u1.num * (v1.num * (D0 * (D1 * (D2 * (E0 * (E1 * E2))))))) := by
              congr 4
              calc D2 * (E2 * (E1 * (D1 * E0)))
                  = D2 * (E2 * (D1 * (E1 * E0))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E1 D1, Int.mul_assoc]
                _ = D2 * (D1 * (E2 * (E1 * E0))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E2 D1, Int.mul_assoc]
                _ = D1 * (D2 * (E2 * (E1 * E0))) := by
                      rw [← Int.mul_assoc, Int.mul_comm D2 D1, Int.mul_assoc]
                _ = D1 * (D2 * (E2 * (E0 * E1))) := by rw [Int.mul_comm E1 E0]
                _ = D1 * (D2 * (E0 * (E2 * E1))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 E0, Int.mul_assoc]
                _ = D1 * (D2 * (E0 * (E1 * E2))) := by rw [Int.mul_comm E2 E1]
    rw [hA, hB]
  -- Match the c1 * u1 * v0 term (positive on both sides!)
  have hc1a :
      u1.num * (c1 * v0.num * E1 * E2) * (D2 * D0 * D1 * E1)
      = c1 * (u1.num * v0.num * (D0 * E1)) * (D1 * E2 * (D2 * E1)) := by
    let p : Int := c1 * u1.num * v0.num * D0 * D1 * D2 * E1 * E1 * E2
    have hA : u1.num * (c1 * v0.num * E1 * E2) * (D2 * D0 * D1 * E1) = p := by
      simp only [p, Int.mul_assoc]
      calc u1.num * (c1 * (v0.num * (E1 * (E2 * (D2 * (D0 * (D1 * E1)))))))
          = c1 * (u1.num * (v0.num * (E1 * (E2 * (D2 * (D0 * (D1 * E1))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm u1.num c1, Int.mul_assoc]
        _ = c1 * (u1.num * (v0.num * (D0 * (D1 * (D2 * (E1 * (E1 * E2))))))) := by
              congr 3
              calc E1 * (E2 * (D2 * (D0 * (D1 * E1))))
                  = E1 * (E2 * (D0 * (D2 * (D1 * E1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm D2 D0, Int.mul_assoc]
                _ = E1 * (D0 * (E2 * (D2 * (D1 * E1)))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E2 D0, Int.mul_assoc]
                _ = D0 * (E1 * (E2 * (D2 * (D1 * E1)))) := by
                      rw [← Int.mul_assoc, Int.mul_comm E1 D0, Int.mul_assoc]
                _ = D0 * (E1 * (E2 * (D1 * (D2 * E1)))) := by
                      congr 3; rw [← Int.mul_assoc, Int.mul_comm D2 D1, Int.mul_assoc]
                _ = D0 * (E1 * (D1 * (E2 * (D2 * E1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 D1, Int.mul_assoc]
                _ = D0 * (D1 * (E1 * (E2 * (D2 * E1)))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E1 D1, Int.mul_assoc]
                _ = D0 * (D1 * (E1 * (D2 * (E2 * E1)))) := by
                      congr 3; rw [← Int.mul_assoc, Int.mul_comm E2 D2, Int.mul_assoc]
                _ = D0 * (D1 * (D2 * (E1 * (E2 * E1)))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E1 D2, Int.mul_assoc]
                _ = D0 * (D1 * (D2 * (E1 * (E1 * E2)))) := by rw [Int.mul_comm E2 E1]
    have hB : c1 * (u1.num * v0.num * (D0 * E1)) * (D1 * E2 * (D2 * E1)) = p := by
      simp only [p, Int.mul_assoc]
      congr 4
      calc E1 * (D1 * (E2 * (D2 * E1)))
          = D1 * (E1 * (E2 * (D2 * E1))) := by rw [← Int.mul_assoc, Int.mul_comm E1 D1, Int.mul_assoc]
        _ = D1 * (E1 * (D2 * (E2 * E1))) := by congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 D2, Int.mul_assoc]
        _ = D1 * (D2 * (E1 * (E2 * E1))) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm E1 D2, Int.mul_assoc]
        _ = D1 * (D2 * (E1 * (E1 * E2))) := by rw [Int.mul_comm E2 E1]
    rw [hA, hB]
  -- Match the c1 * u0 * v1 term (negative on both sides!)
  have hc1b :
      v1.num * (c1 * u0.num * D1 * D2) * (E2 * E1 * D1 * E0)
      = c1 * (u0.num * v1.num * (D1 * E0)) * (D1 * E2 * (D2 * E1)) := by
    let p : Int := c1 * u0.num * v1.num * D1 * D1 * D2 * E0 * E1 * E2
    have hA : v1.num * (c1 * u0.num * D1 * D2) * (E2 * E1 * D1 * E0) = p := by
      simp only [p, Int.mul_assoc]
      calc v1.num * (c1 * (u0.num * (D1 * (D2 * (E2 * (E1 * (D1 * E0)))))))
          = c1 * (v1.num * (u0.num * (D1 * (D2 * (E2 * (E1 * (D1 * E0))))))) := by
              rw [← Int.mul_assoc, Int.mul_comm v1.num c1, Int.mul_assoc]
        _ = c1 * (u0.num * (v1.num * (D1 * (D2 * (E2 * (E1 * (D1 * E0))))))) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm v1.num u0.num, Int.mul_assoc]
        _ = c1 * (u0.num * (v1.num * (D1 * (D1 * (D2 * (E0 * (E1 * E2))))))) := by
              congr 4
              calc D2 * (E2 * (E1 * (D1 * E0)))
                  = D2 * (E2 * (D1 * (E1 * E0))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E1 D1, Int.mul_assoc]
                _ = D2 * (D1 * (E2 * (E1 * E0))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm E2 D1, Int.mul_assoc]
                _ = D1 * (D2 * (E2 * (E1 * E0))) := by
                      rw [← Int.mul_assoc, Int.mul_comm D2 D1, Int.mul_assoc]
                _ = D1 * (D2 * (E2 * (E0 * E1))) := by rw [Int.mul_comm E1 E0]
                _ = D1 * (D2 * (E0 * (E2 * E1))) := by
                      congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 E0, Int.mul_assoc]
                _ = D1 * (D2 * (E0 * (E1 * E2))) := by rw [Int.mul_comm E2 E1]
    have hB : c1 * (u0.num * v1.num * (D1 * E0)) * (D1 * E2 * (D2 * E1)) = p := by
      simp only [p, Int.mul_assoc]
      congr 4
      calc E0 * (D1 * (E2 * (D2 * E1)))
          = D1 * (E0 * (E2 * (D2 * E1))) := by rw [← Int.mul_assoc, Int.mul_comm E0 D1, Int.mul_assoc]
        _ = D1 * (E0 * (D2 * (E2 * E1))) := by congr 2; rw [← Int.mul_assoc, Int.mul_comm E2 D2, Int.mul_assoc]
        _ = D1 * (D2 * (E0 * (E2 * E1))) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm E0 D2, Int.mul_assoc]
        _ = D1 * (D2 * (E0 * (E1 * E2))) := by rw [Int.mul_comm E2 E1]
    rw [hA, hB]
  rw [hcm, hc1a, hc1b]
  dsimp only [c1, D0, D1, D2, E0, E1, E2]
  omega

/-- **Theorem 18B Core (Exact Rational Order-2 Casoratian Identity)**:
    For ANY two rational sequences `u, v : Nat → RatPair` satisfying Apéry's `ζ(2)` recurrence
    and ANY `k : Nat`:
    `((k + 1)^2) * (u k * v (k + 1) - u (k + 1) * v k) ≈ (-1)^k * (u 0 * v 1 - u 1 * v 0)`. -/
theorem apery_casoratian_rat (u v : Nat → RatPair)
    (hu : SatisfiesAperyZeta2Rat u) (hv : SatisfiesAperyZeta2Rat v) (k : Nat) :
    RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2))
        (RatPair.sub (RatPair.mul (u k) (v (k + 1))) (RatPair.mul (u (k + 1)) (v k))))
      (RatPair.mul (RatPair.ofInt ((-1 : Int) ^ k))
        (RatPair.sub (RatPair.mul (u 0) (v 1)) (RatPair.mul (u 1) (v 0)))) := by
  induction k with
  | zero =>
    unfold RatPair.equiv RatPair.mul RatPair.ofInt
    simp only [Nat.one_mul, Int.pow_zero, Int.one_mul]
    have h1 : ((0 : Nat) + 1 : Int) ^ 2 = 1 := by decide
    rw [h1, Int.one_mul]
  | succ k ih =>
    have hcast : ((k + 1 : Nat) + 1 : Int) = (k : Int) + 2 := by omega
    rw [hcast]
    apply RatPair.equiv_trans (casoratian_step_rat (hu k) (hv k))
    -- Apply neg to ih
    have hneg_ih : RatPair.equiv
        (RatPair.neg
          (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2))
            (RatPair.sub (RatPair.mul (u k) (v (k + 1))) (RatPair.mul (u (k + 1)) (v k)))))
        (RatPair.neg
          (RatPair.mul (RatPair.ofInt ((-1 : Int) ^ k))
            (RatPair.sub (RatPair.mul (u 0) (v 1)) (RatPair.mul (u 1) (v 0))))) := by
      unfold RatPair.equiv at ih
      unfold RatPair.equiv RatPair.neg
      rw [Int.neg_mul, Int.neg_mul, ih]
    apply RatPair.equiv_trans hneg_ih
    let d0 := RatPair.sub (RatPair.mul (u 0) (v 1)) (RatPair.mul (u 1) (v 0))
    change RatPair.equiv (RatPair.neg (RatPair.mul (RatPair.ofInt ((-1 : Int) ^ k)) d0))
      (RatPair.mul (RatPair.ofInt ((-1 : Int) ^ (k + 1))) d0)
    unfold RatPair.equiv RatPair.neg RatPair.mul RatPair.ofInt
    simp only [Nat.one_mul]
    rw [Int.pow_succ]
    have hsign : -((-1 : Int) ^ k * d0.num) = (-1 : Int) ^ k * (-1) * d0.num := by
      rw [Int.mul_assoc, Int.mul_comm (-1 : Int), ← Int.mul_assoc]; omega
    rw [hsign]

/-- **Concrete Apéry `ζ(2)` Casoratian Identity**:
    For ALL `k : Nat`, `((k + 1)^2) * (b_k * a_{k+1} - b_{k+1} * a_k) ≈ (-1)^k * 5`. -/
theorem aperyBA_casoratian_rat (k : Nat) :
    RatPair.equiv
      (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2))
        (RatPair.sub (RatPair.mul (aperyB_rat k) (aperyA_rat (k + 1)))
          (RatPair.mul (aperyB_rat (k + 1)) (aperyA_rat k))))
      (RatPair.ofInt ((-1 : Int) ^ k * 5)) := by
  apply RatPair.equiv_trans (apery_casoratian_rat aperyB_rat aperyA_rat aperyB_rat_satisfies aperyA_rat_satisfies k)
  unfold RatPair.equiv RatPair.mul RatPair.sub RatPair.add RatPair.neg aperyB_rat aperyA_rat RatPair.ofInt
  simp

/-- Non-singularity of the 2×2 Apéry `ζ(2)` matrix for EVERY `k : Nat`:
    `b_k * a_{k+1} - b_{k+1} * a_k ≠ 0` in `ℚ`. -/
theorem aperyBA_nonsingular (k : Nat) :
    ¬ RatPair.equiv
        (RatPair.sub (RatPair.mul (aperyB_rat k) (aperyA_rat (k + 1)))
          (RatPair.mul (aperyB_rat (k + 1)) (aperyA_rat k)))
        (RatPair.ofInt 0) := by
  intro hzero
  have hcas := aperyBA_casoratian_rat k
  let det := RatPair.sub (RatPair.mul (aperyB_rat k) (aperyA_rat (k + 1)))
    (RatPair.mul (aperyB_rat (k + 1)) (aperyA_rat k))
  change RatPair.equiv det (RatPair.ofInt 0) at hzero
  change RatPair.equiv (RatPair.mul (RatPair.ofInt ((k + 1 : Int) ^ 2)) det)
    (RatPair.ofInt ((-1 : Int) ^ k * 5)) at hcas
  unfold RatPair.equiv RatPair.ofInt at hzero
  unfold RatPair.equiv RatPair.mul RatPair.ofInt at hcas
  simp only [Nat.one_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul] at hcas hzero
  rw [hzero, Int.mul_zero] at hcas
  have hden_pos : 0 < det.den := det.den_pos
  rcases neg_one_pow_cases k with hs | hs
  · rw [hs] at hcas; omega
  · rw [hs] at hcas; omega

/-! ### 3. Theorem 18B: Multiple-Shift Cleared-Denominator & `p^2`-Cancellation Lemma -/

/-- Cleared-denominator integer Casoratian identity:
    if `U0/D ≈ b_k`, `U1/D ≈ b_{k+1}`, `V0/D ≈ a_k`, `V1/D ≈ a_{k+1}` with `D > 0`,
    then `((k + 1 : Int)^2) * (U0 * V1 - U1 * V0) = (-1 : Int)^k * 5 * D^2`. -/
theorem aperyBA_cleared_casoratian (k : Nat) (U0 U1 V0 V1 : Int) (D : Nat) (hD : 0 < D)
    (hU0 : RatPair.equiv ⟨U0, D, hD⟩ (aperyB_rat k))
    (hU1 : RatPair.equiv ⟨U1, D, hD⟩ (aperyB_rat (k + 1)))
    (hV0 : RatPair.equiv ⟨V0, D, hD⟩ (aperyA_rat k))
    (hV1 : RatPair.equiv ⟨V1, D, hD⟩ (aperyA_rat (k + 1))) :
    ((k + 1 : Int) ^ 2) * (U0 * V1 - U1 * V0) = (-1 : Int) ^ k * 5 * ((D : Int) ^ 2) := by
  have hcas := aperyBA_casoratian_rat k
  unfold RatPair.equiv at hU0 hU1 hV0 hV1
  unfold RatPair.equiv RatPair.mul RatPair.sub RatPair.add RatPair.neg RatPair.ofInt at hcas
  simp only [Nat.one_mul, Int.ofNat_one, Int.mul_one, Int.ofNat_mul] at hcas hU0 hU1 hV0 hV1
  let b0 := aperyB_rat k
  let b1 := aperyB_rat (k + 1)
  let a0 := aperyA_rat k
  let a1 := aperyA_rat (k + 1)
  let Pden : Int := (b0.den : Int) * (a1.den : Int) * ((b1.den : Int) * (a0.den : Int))
  have hPden_ne : Pden ≠ 0 := by
    have p1 : 0 < b0.den := b0.den_pos
    have p2 : 0 < a1.den := a1.den_pos
    have p3 : 0 < b1.den := b1.den_pos
    have p4 : 0 < a0.den := a0.den_pos
    have hpos : 0 < Pden :=
      Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega))
    omega
  -- Multiply desired equality by Pden and verify both sides equal the same expression!
  have hmul :
      (((k + 1 : Int) ^ 2) * (U0 * V1 - U1 * V0) - (-1 : Int) ^ k * 5 * ((D : Int) ^ 2)) * Pden = 0 := by
    rw [Int.sub_mul, Int.mul_sub]
    have hD2 : (D : Int) ^ 2 = (D : Int) * (D : Int) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h1 : (U0 * V1) * Pden = (b0.num * a1.num * ((b1.den : Int) * (a0.den : Int))) * ((D : Int) * (D : Int)) := by
      dsimp only [Pden]
      calc U0 * V1 * ((b0.den : Int) * (a1.den : Int) * ((b1.den : Int) * (a0.den : Int)))
          = (U0 * (b0.den : Int)) * (V1 * (a1.den : Int)) * ((b1.den : Int) * (a0.den : Int)) := by
              simp only [Int.mul_assoc]
              congr 1
              rw [← Int.mul_assoc V1, Int.mul_comm V1 (b0.den : Int), Int.mul_assoc (b0.den : Int)]
        _ = (b0.num * (D : Int)) * (a1.num * (D : Int)) * ((b1.den : Int) * (a0.den : Int)) := by
              rw [hU0, hV1]
        _ = b0.num * a1.num * ((b1.den : Int) * (a0.den : Int)) * ((D : Int) * (D : Int)) := by
              simp only [Int.mul_assoc]
              congr 1
              calc (D : Int) * (a1.num * ((D : Int) * ((b1.den : Int) * (a0.den : Int))))
                  = a1.num * ((D : Int) * ((D : Int) * ((b1.den : Int) * (a0.den : Int)))) := by
                      rw [← Int.mul_assoc, Int.mul_comm (D : Int) a1.num, Int.mul_assoc]
                _ = a1.num * (((b1.den : Int) * (a0.den : Int)) * ((D : Int) * (D : Int))) := by
                      congr 1
                      rw [← Int.mul_assoc (D : Int) (D : Int), Int.mul_comm ((D : Int) * (D : Int))]
                _ = a1.num * ((b1.den : Int) * ((a0.den : Int) * ((D : Int) * (D : Int)))) := by
                      simp only [Int.mul_assoc]
    have h2 : (U1 * V0) * Pden = (b1.num * a0.num * ((b0.den : Int) * (a1.den : Int))) * ((D : Int) * (D : Int)) := by
      dsimp only [Pden]
      calc U1 * V0 * ((b0.den : Int) * (a1.den : Int) * ((b1.den : Int) * (a0.den : Int)))
          = (U1 * (b1.den : Int)) * (V0 * (a0.den : Int)) * ((b0.den : Int) * (a1.den : Int)) := by
              rw [Int.mul_comm ((b0.den : Int) * (a1.den : Int)) ((b1.den : Int) * (a0.den : Int))]
              simp only [Int.mul_assoc]
              congr 1
              rw [← Int.mul_assoc V0, Int.mul_comm V0 (b1.den : Int), Int.mul_assoc (b1.den : Int)]
        _ = (b1.num * (D : Int)) * (a0.num * (D : Int)) * ((b0.den : Int) * (a1.den : Int)) := by
              rw [hU1, hV0]
        _ = b1.num * a0.num * ((b0.den : Int) * (a1.den : Int)) * ((D : Int) * (D : Int)) := by
              simp only [Int.mul_assoc]
              congr 1
              calc (D : Int) * (a0.num * ((D : Int) * ((b0.den : Int) * (a1.den : Int))))
                  = a0.num * ((D : Int) * ((D : Int) * ((b0.den : Int) * (a1.den : Int)))) := by
                      rw [← Int.mul_assoc, Int.mul_comm (D : Int) a0.num, Int.mul_assoc]
                _ = a0.num * (((b0.den : Int) * (a1.den : Int)) * ((D : Int) * (D : Int))) := by
                      congr 1
                      rw [← Int.mul_assoc (D : Int) (D : Int), Int.mul_comm ((D : Int) * (D : Int))]
                _ = a0.num * ((b0.den : Int) * ((a1.den : Int) * ((D : Int) * (D : Int)))) := by
                      simp only [Int.mul_assoc]
    have hL :
        (((k + 1 : Int) ^ 2) * (U0 * V1) - ((k + 1 : Int) ^ 2) * (U1 * V0)) * Pden
        = (((k + 1 : Int) ^ 2) *
            (b0.num * a1.num * ((b1.den : Int) * (a0.den : Int))
              + -(b1.num * a0.num) * ((b0.den : Int) * (a1.den : Int)))) * ((D : Int) * (D : Int)) := by
      rw [Int.sub_mul, Int.mul_assoc ((k + 1 : Int) ^ 2) (U0 * V1), Int.mul_assoc ((k + 1 : Int) ^ 2) (U1 * V0),
          h1, h2]
      rw [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul,
          ← Int.mul_assoc ((k + 1 : Int) ^ 2) _ ((D : Int) * (D : Int)),
          ← Int.mul_assoc ((k + 1 : Int) ^ 2) _ ((D : Int) * (D : Int))]
      omega
    rw [hL, hcas, hD2]
    -- Both sides equal (-1)^k * 5 * Pden * (D * D)
    have hR : (-1 : Int) ^ k * 5 * ((D : Int) * (D : Int)) * Pden
        = (-1 : Int) ^ k * 5 * Pden * ((D : Int) * (D : Int)) := by
      rw [Int.mul_assoc ((-1 : Int) ^ k * 5), Int.mul_comm ((D : Int) * (D : Int)) Pden,
          ← Int.mul_assoc]
    rw [hR]
    exact Int.sub_self _
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact absurd h0 hPden_ne

/-- **Theorem 18B (`p^2` Cancellation Corollary)**:
    If `p > 0`, `p ∣ (k + 1)`, and `p ∣ D`, then `p^2` cancels cleanly from the cleared-denominator
    Apéry `ζ(2)` Casoratian:
    `(((k + 1) / p : Nat) : Int)^2 * (U0 * V1 - U1 * V0) = (-1 : Int)^k * 5 * (((D / p : Nat) : Int)^2)`. -/
theorem aperyBA_p_sq_cancel (k p : Nat) (hp : 0 < p) (hpk : p ∣ k + 1)
    (U0 U1 V0 V1 : Int) (D : Nat) (hD : 0 < D) (hpD : p ∣ D)
    (hU0 : RatPair.equiv ⟨U0, D, hD⟩ (aperyB_rat k))
    (hU1 : RatPair.equiv ⟨U1, D, hD⟩ (aperyB_rat (k + 1)))
    (hV0 : RatPair.equiv ⟨V0, D, hD⟩ (aperyA_rat k))
    (hV1 : RatPair.equiv ⟨V1, D, hD⟩ (aperyA_rat (k + 1))) :
    ((((k + 1) / p : Nat) : Int) ^ 2) * (U0 * V1 - U1 * V0)
    = (-1 : Int) ^ k * 5 * ((((D / p : Nat) : Int) ^ 2)) := by
  have hcas := aperyBA_cleared_casoratian k U0 U1 V0 V1 D hD hU0 hU1 hV0 hV1
  have hk_eq : (k + 1 : Int) = (p : Int) * (((k + 1) / p : Nat) : Int) := by
    have := (Nat.mul_div_cancel' hpk).symm
    have := congrArg (fun x : Nat => (x : Int)) this
    simpa [Int.ofNat_mul, Int.ofNat_add] using this
  have hD_eq : (D : Int) = (p : Int) * (((D / p : Nat) : Int)) := by
    have := (Nat.mul_div_cancel' hpD).symm
    have := congrArg (fun x : Nat => (x : Int)) this
    simpa [Int.ofNat_mul] using this
  have hsq : ∀ a b : Int, (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
    intro a b
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc a * b * (a * b) = a * (b * a * b) := by rw [Int.mul_assoc, Int.mul_assoc]
      _ = a * (a * b * b) := by rw [Int.mul_comm b a]
      _ = a * a * (b * b) := by rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (a * a)]
  rw [hk_eq, hD_eq, hsq, hsq] at hcas
  have hp2_ne : ((p : Int) ^ 2) ≠ 0 := by
    have : 0 < (p : Int) ^ 2 := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact Int.mul_pos (by omega) (by omega)
    omega
  have hmul :
      ((p : Int) ^ 2) *
        (((((k + 1) / p : Nat) : Int) ^ 2) * (U0 * V1 - U1 * V0)
          - (-1 : Int) ^ k * 5 * ((((D / p : Nat) : Int) ^ 2))) = 0 := by
    rw [Int.mul_sub, ← Int.mul_assoc, hcas]
    have hR : (-1 : Int) ^ k * 5 * ((p : Int) ^ 2 * (((D / p : Nat) : Int) ^ 2))
        = (p : Int) ^ 2 * ((-1 : Int) ^ k * 5 * (((D / p : Nat) : Int) ^ 2)) := by
      rw [← Int.mul_assoc ((-1 : Int) ^ k * 5), Int.mul_comm ((-1 : Int) ^ k * 5) ((p : Int) ^ 2),
          Int.mul_assoc ((p : Int) ^ 2)]
    rw [hR]
    exact Int.sub_self _
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hp2_ne
  · omega

end PiPlusE.AperyCasoratian
