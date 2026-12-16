import Mathlib

namespace CubeTail

theorem log_scale {a : ℝ} (ha : 1 ≤ a) :
    a^(-(1/3:ℝ))*(Real.log a)^(4/3:ℝ) ≤
      (24:ℝ)^(4/3:ℝ)*a^(-(1/4:ℝ)) := by
  have a0 : 0 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have base : Real.log a ≤ 24*a^(1/24:ℝ) := by
    have h := Real.log_le_rpow_div a0 (show (0:ℝ) < 1/24 by norm_num)
    linarith only [h]
  have p := Real.rpow_le_rpow (Real.log_nonneg ha) base (by norm_num : (0:ℝ) ≤ 4/3)
  have p24 : (0:ℝ) ≤ (24:ℝ)^(4/3:ℝ) := by positivity
  calc
    _ ≤ a^(-(1/3:ℝ))*((24:ℝ)*a^(1/24:ℝ))^(4/3:ℝ) :=
      mul_le_mul_of_nonneg_left p (Real.rpow_nonneg a0 _)
    _ = (24:ℝ)^(4/3:ℝ)*a^(-(5/18:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 24) (Real.rpow_nonneg a0 _),
        ← Real.rpow_mul a0]
      rw [show ((1/24:ℝ)*(4/3:ℝ)) = 1/18 by norm_num,
        show a^(-(1/3:ℝ))*((24:ℝ)^(4/3:ℝ)*a^(1/18:ℝ)) =
           (24:ℝ)^(4/3:ℝ)*(a^(-(1/3:ℝ))*a^(1/18:ℝ)) by ring,
        ← Real.rpow_add ap]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) p24

end CubeTail
