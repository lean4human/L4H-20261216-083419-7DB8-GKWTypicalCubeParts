import Mathlib

namespace LabeledMatching

open MeasureTheory Set
open scoped Interval

theorem log_regularization (s : ℕ) (hs : 2 ≤ s) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    (∫ u in (0:ℝ)..1, Real.log (u^s + δ)) ≤
      -(s:ℝ) + ((s:ℝ)+2)*δ^(1/(s:ℝ)) := by
  let a : ℝ := δ^(1/(s:ℝ))
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have s2 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have ap : 0 < a := Real.rpow_pos_of_pos hδ _
  have a1 : a ≤ 1 := Real.rpow_le_one hδ.le h1 (by positivity)
  have hap : a^s = δ := by
    unfold a
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hδ.le (by omega)
  let f (u : ℝ) := Real.log (u^s+δ)
  have fcont : ContinuousOn f (Icc 0 1) :=
    ((continuous_id.pow s).add continuous_const).continuousOn.log (fun u hu =>
      (add_pos_of_nonneg_of_pos (pow_nonneg hu.1 _) hδ).ne')
  have fa : IntervalIntegrable f volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ap.le]
    exact fcont.mono (Icc_subset_Icc_right a1)
  have fb : IntervalIntegrable f volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le a1]
    exact fcont.mono (Icc_subset_Icc_left ap.le)
  have small : (∫ u in (0:ℝ)..a, f u) ≤ a*(Real.log 2+(s:ℝ)*Real.log a) := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..a, Real.log 2+(s:ℝ)*Real.log a := by
        apply intervalIntegral.integral_mono_on ap.le fa (intervalIntegrable_const)
        intro u hu
        have pow := pow_le_pow_left₀ hu.1 hu.2 s
        have log := Real.log_le_log (add_pos_of_nonneg_of_pos (pow_nonneg hu.1 _) hδ)
          (show u^s+δ ≤ 2*a^s by linarith)
        rwa [Real.log_mul (by norm_num) (pow_pos ap s).ne',Real.log_pow] at log
      _ = _ := by simp; ring
  let g (u : ℝ) := (s:ℝ)*Real.log u + δ*u^(-(s:ℝ))
  have tilt : IntervalIntegrable (fun u : ℝ => u^(-(s:ℝ))) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le a1]
    exact continuousOn_id.rpow_const (fun u hu => Or.inl (ap.trans_le hu.1).ne')
  have logInt : IntervalIntegrable Real.log volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le a1]
    exact continuousOn_id.log (fun u hu => (ap.trans_le hu.1).ne')
  have logMul : IntervalIntegrable (fun u => (s:ℝ)*Real.log u) volume a 1 := logInt.const_mul _
  have gb : IntervalIntegrable g volume a 1 :=
    logMul.add (tilt.const_mul _)
  have tail_pointwise (u : ℝ) (hu : 0 < u) : f u ≤ g u := by
    have ps := pow_pos hu s
    have qpos : 0 < 1+δ/u^s := by positivity
    have eq : u^s+δ = u^s*(1+δ/u^s) := by field_simp
    unfold f g
    rw [eq,Real.log_mul ps.ne' qpos.ne',Real.log_pow,Real.rpow_neg hu.le,Real.rpow_natCast]
    have h := Real.log_le_sub_one_of_pos qpos
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  have large := intervalIntegral.integral_mono_on a1 fb gb
    (fun u hu => tail_pointwise u (ap.trans_le hu.1))
  have integrand : (∫ u in a..1, u^(-(s:ℝ))) ≤ a / δ := by
    have ha0 : (0:ℝ) ∉ [[a,1]] := by rw [uIcc_of_le a1]; exact fun h => ap.not_ge h.1
    have s' : 1 < (s:ℝ) := by linarith
    rw [integral_rpow (Or.inr ⟨by linarith,ha0⟩)]
    have rewrite : a^(-(s:ℝ)+1) = a/δ := by
      rw [show -(s:ℝ)+1 = 1-(s:ℝ) by ring, Real.rpow_sub ap,
        Real.rpow_one,Real.rpow_natCast,hap]
    rw [Real.one_rpow,rewrite]
    have eq : (1-a/δ)/(-(s:ℝ)+1) = (a/δ-1)/((s:ℝ)-1) := by
      rw [show -(s:ℝ)+1 = -((s:ℝ)-1) by ring,div_neg_eq_neg_div,← neg_div]
      congr 1
      ring
    rw [eq]
    apply (div_le_iff₀ (by linarith : 0 < (s:ℝ)-1)).2
    have u : a/δ ≤ (a/δ)*((s:ℝ)-1) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have tilt_bound := mul_le_mul_of_nonneg_left integrand hδ.le
  rw [show δ*(a/δ) = a by field_simp] at tilt_bound
  change (∫ u in a..1, f u) ≤ ∫ u in a..1, (s:ℝ)*Real.log u + δ*u^(-(s:ℝ)) at large
  rw [intervalIntegral.integral_add logMul (tilt.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_log] at large
  simp only [Real.log_one,mul_zero,zero_sub] at large
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have clog := mul_le_mul_of_nonneg_left log2 ap.le
  change (∫ u in (0:ℝ)..1, f u) ≤ -(s:ℝ)+((s:ℝ)+2)*a
  rw [← intervalIntegral.integral_add_adjacent_intervals fa fb]
  nlinarith only [small,large,tilt_bound,clog]

end LabeledMatching
