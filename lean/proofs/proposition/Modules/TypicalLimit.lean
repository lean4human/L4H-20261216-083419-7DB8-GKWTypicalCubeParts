import TailScales
import SubsetScales

namespace CubeTypical

open Filter Topology
open scoped Classical

theorem rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => (d:ℝ)^(-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

theorem exp_neg_cube {k : ℝ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => Real.exp (-k*gkwN d*(d:ℝ)^(-(1/4:ℝ)))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simp only [neg_mul]
  change Tendsto (Neg.neg ∘ (fun d : ℕ => k*gkwN d*(d:ℝ)^(-(1/4:ℝ)))) atTop atBot
  apply tendsto_neg_atTop_atBot.comp
  have hd : Tendsto (fun d : ℕ => k*(d:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hk tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hd
  filter_upwards [Filter.eventually_ge_atTop (7:ℕ)] with d hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have n0 : 0 ≤ gkwN d := by unfold gkwN; positivity
  have scale := Real.rpow_le_rpow_of_exponent_le d1
    (show -(1/3:ℝ) ≤ -(1/4:ℝ) by norm_num)
  have b := (SquareCount.cube_scales d hd).1.trans
    (mul_le_mul_of_nonneg_left scale n0)
  change k*(d:ℝ) ≤ k*gkwN d*(d:ℝ)^(-(1/4:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_left b hk.le]

theorem exp_neg_N {k : ℝ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => Real.exp (-k*gkwN d)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => Real.exp_nonneg _)) ?_ (exp_neg_cube hk)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with d hd
  apply Real.exp_le_exp.mpr
  have n0 : 0 ≤ gkwN d := by unfold gkwN; positivity
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : (d:ℝ)^(-(1/4:ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le d1
      (show -(1/4:ℝ) ≤ 0 by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hk.le n0)]

theorem error_ratio {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun d : ℕ => L*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ)) atTop (𝓝 0) := by
  have upper := (rpow_zero (show (0:ℝ) < 1/4 by norm_num)).const_mul (L*(24:ℝ)^(4/3:ℝ))
  rw [mul_zero] at upper
  apply squeeze_zero' ?_ ?_ upper
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with d hd
    have h := CubeTail.log_scale (show (1:ℝ) ≤ d by exact_mod_cast hd)
    linarith only [mul_le_mul_of_nonneg_left h hL]

end CubeTypical
