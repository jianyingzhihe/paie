/-
Audit script for all major theorems across all 8 modules of `PiPlusE`.
Run with: `lake env lean PiPlusE/VerifyAxioms.lean`
Every theorem must depend solely on Lean's core constructive axioms (`propext`, `Quot.sound`)
with no extra or compiler-trusted axioms.
-/

import PiPlusE

-- Module 1: BesselMonodromy
#print axioms PiPlusE.BesselMonodromy.bessel_det
#print axioms PiPlusE.BesselMonodromy.besselP_mod_two
#print axioms PiPlusE.BesselMonodromy.besselQ_mod_two
#print axioms PiPlusE.BesselMonodromy.besselQ_coprime_consecutive
#print axioms PiPlusE.BesselMonodromy.besselP_eq_sum
#print axioms PiPlusE.BesselMonodromy.besselQ_eq_sum
#print axioms PiPlusE.BesselMonodromy.besselP_congr_one_mod_mul
#print axioms PiPlusE.BesselMonodromy.besselQ_congr_sign_mod_mul
#print axioms PiPlusE.BesselMonodromy.besselQ_congr_sign_mod_pred
#print axioms PiPlusE.BesselMonodromy.besselQ_congr_sign_mod_add_two
#print axioms PiPlusE.BesselMonodromy.besselQ_coprime_four_factors
#print axioms PiPlusE.BesselMonodromy.besselP_monodromy
#print axioms PiPlusE.BesselMonodromy.besselQ_monodromy
#print axioms PiPlusE.BesselMonodromy.besselP_palindrome
#print axioms PiPlusE.BesselMonodromy.besselQ_palindrome

-- Module 2: FrobeniusSemigroup
#print axioms PiPlusE.FrobeniusSemigroup.cramer_eq_Q
#print axioms PiPlusE.FrobeniusSemigroup.cramer_eq_P
#print axioms PiPlusE.FrobeniusSemigroup.cramer_unique
#print axioms PiPlusE.FrobeniusSemigroup.parity_cancellation
#print axioms PiPlusE.FrobeniusSemigroup.inSemigroup_nested
#print axioms PiPlusE.FrobeniusSemigroup.frobenius_mem_iff
#print axioms PiPlusE.FrobeniusSemigroup.frobenius_single_bit_nonmem
#print axioms PiPlusE.FrobeniusSemigroup.convergent_remainder_sum
#print axioms PiPlusE.FrobeniusSemigroup.record154_thm1_fixed

-- Module 3: HermiteDivisibility
#print axioms PiPlusE.HermiteDivisibility.fact_two_mul
#print axioms PiPlusE.HermiteDivisibility.hermite_binom_identity
#print axioms PiPlusE.HermiteDivisibility.two_pow_dvd_hermite_binom
#print axioms PiPlusE.HermiteDivisibility.two_pow_dvd_hermiteEval_mul_pow
#print axioms PiPlusE.HermiteDivisibility.hermite4Entry_div
#print axioms PiPlusE.HermiteDivisibility.det4_hermite_1
#print axioms PiPlusE.HermiteDivisibility.det4_hermite_2
#print axioms PiPlusE.HermiteDivisibility.det4_hermite_3

-- Module 4: ZZDesingularization
#print axioms PiPlusE.ZZDesingularization.polyF1_pos
#print axioms PiPlusE.ZZDesingularization.zz_cross_32
#print axioms PiPlusE.ZZDesingularization.zz_cross_21
#print axioms PiPlusE.ZZDesingularization.zz_cross_31
#print axioms PiPlusE.ZZDesingularization.pair0Q4_factored
#print axioms PiPlusE.ZZDesingularization.pair0Q4_deg_eq_five
#print axioms PiPlusE.ZZDesingularization.pair3Q0_factored
#print axioms PiPlusE.ZZDesingularization.pair3Q0_deg_eq_five
#print axioms PiPlusE.ZZDesingularization.zz_desingularize_pair0
#print axioms PiPlusE.ZZDesingularization.zz_desingularize_pair3

-- Module 5: ConfluentMatrixInverse
#print axioms PiPlusE.ConfluentMatrixInverse.binomial_inversion
#print axioms PiPlusE.ConfluentMatrixInverse.binomial_inversion_matrix
#print axioms PiPlusE.ConfluentMatrixInverse.chu_vandermonde
#print axioms PiPlusE.ConfluentMatrixInverse.alt_chu_vandermonde
#print axioms PiPlusE.ConfluentMatrixInverse.matM_mul_matMinv
#print axioms PiPlusE.ConfluentMatrixInverse.W_mul_Winv_cleared
#print axioms PiPlusE.ConfluentMatrixInverse.W_mul_Winv_rat
#print axioms PiPlusE.ConfluentMatrixInverse.elimPoly_error_identity
#print axioms PiPlusE.ConfluentMatrixInverse.elimPoly_nonzero_and_deg

-- Module 6: UniversalHermiteDivisibility (Theorem 6.5)
#print axioms PiPlusE.UniversalHermiteDivisibility.IsPrime.dvd_mul
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_pow_dvd
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_mul
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_fact_rec
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_fact_mul_le
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_fact_le
#print axioms PiPlusE.UniversalHermiteDivisibility.vp_p_pow_mul_fact_div
#print axioms PiPlusE.UniversalHermiteDivisibility.universal_hermite_padic_div
#print axioms PiPlusE.UniversalHermiteDivisibility.det5_hermite_1
#print axioms PiPlusE.UniversalHermiteDivisibility.det5_hermite_2

-- Module 7: BesselPalindromicFormula (Theorem 15 + Fixed Theorem 16 Part A)
#print axioms PiPlusE.BesselPalindromicFormula.palProd_mul_fact
#print axioms PiPlusE.BesselPalindromicFormula.palProd_eq_fact_div
#print axioms PiPlusE.BesselPalindromicFormula.fact_dvd_palProd
#print axioms PiPlusE.BesselPalindromicFormula.besselP_palindromic_formula
#print axioms PiPlusE.BesselPalindromicFormula.besselQ_palindromic_formula
#print axioms PiPlusE.BesselPalindromicFormula.besselQ_congr_seven_mod_sub_two
#print axioms PiPlusE.BesselPalindromicFormula.besselQ_congr_seven_mod_add_three
#print axioms PiPlusE.BesselPalindromicFormula.besselQ_congr_seven_mod_lcm
#print axioms PiPlusE.BesselPalindromicFormula.bivarR_frobenius_identity

-- Module 8: AperyCasoratian (Theorem 18B)
#print axioms PiPlusE.AperyCasoratian.apery_casoratian
#print axioms PiPlusE.AperyCasoratian.apery_casoratian_five
#print axioms PiPlusE.AperyCasoratian.aperyB_rat_satisfies
#print axioms PiPlusE.AperyCasoratian.aperyA_rat_satisfies
#print axioms PiPlusE.AperyCasoratian.aperyB_rat_2
#print axioms PiPlusE.AperyCasoratian.aperyB_rat_3
#print axioms PiPlusE.AperyCasoratian.aperyA_rat_2
#print axioms PiPlusE.AperyCasoratian.apery_casoratian_rat
#print axioms PiPlusE.AperyCasoratian.aperyBA_casoratian_rat
#print axioms PiPlusE.AperyCasoratian.aperyBA_nonsingular
#print axioms PiPlusE.AperyCasoratian.aperyBA_cleared_casoratian
#print axioms PiPlusE.AperyCasoratian.aperyBA_p_sq_cancel
