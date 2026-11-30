import Std

namespace Paie

/-- 在公共分母下，两个整倍数的差若严格落在正负一个单位间隔内，它们相等。 -/
theorem equal_of_common_spacing (s x y : Int)
    (hs : 0 < s) (hx : s ∣ x) (hy : s ∣ y)
    (hlo : -s < x - y) (hhi : x - y < s) : x = y := by
  obtain ⟨k, hk⟩ := Int.dvd_sub hx hy
  by_cases hpos : 1 ≤ k
  · have h := Int.mul_le_mul_of_nonneg_left hpos (Int.le_of_lt hs)
    simp only [Int.mul_one] at h
    omega
  by_cases hneg : k ≤ -1
  · have h := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hs)
    simp only [Int.mul_neg, Int.mul_one] at h
    omega
  have hk0 : k = 0 := by omega
  rw [hk0, Int.mul_zero] at hk
  omega

end Paie
