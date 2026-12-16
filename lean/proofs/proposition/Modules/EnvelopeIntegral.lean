import VertexEnvelope

namespace LabeledMatching

open Set MeasureTheory
open scoped Interval

theorem scaled_grid_integral (r : ℕ) (hr : 0 < r) (δ : ℝ) (hδ : 0 < δ) :
    (∫ x in (0:ℝ)..1, x^(r-1) * Real.log ((x^r)^(r-1)+δ)) =
      (∫ u in (0:ℝ)..1, Real.log (u^(r-1)+δ))/(r:ℝ) := by
  have g : ContinuousOn (fun u : ℝ => Real.log (u^(r-1)+δ))
      ((fun x : ℝ => x^r) '' [[(0:ℝ),1]]) := by
    apply ((continuous_id.pow _).add continuous_const).continuousOn.log
    rintro _ ⟨x,hx,rfl⟩
    rw [uIcc_of_le zero_le_one] at hx
    exact (add_pos_of_nonneg_of_pos (pow_nonneg (pow_nonneg hx.1 _) _) hδ).ne'
  have h := intervalIntegral.integral_comp_mul_deriv'
    (a := (0:ℝ)) (b := (1:ℝ))
    (f := fun x : ℝ => x^r) (f' := fun x : ℝ => (r:ℝ)*x^(r-1))
    (g := fun u : ℝ => Real.log (u^(r-1)+δ))
    (fun x _ => hasDerivAt_pow r x)
    (continuous_const.mul (continuous_id.pow _)).continuousOn g
  simp only [Function.comp_apply,zero_pow hr.ne',one_pow] at h
  have transform :
      (∫ x in (0:ℝ)..1, Real.log ((x^r)^(r-1)+δ)*((r:ℝ)*x^(r-1))) =
        (r:ℝ)*(∫ x in (0:ℝ)..1, x^(r-1)*Real.log ((x^r)^(r-1)+δ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [transform] at h
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  apply (eq_div_iff rp.ne').2
  rwa [mul_comm]

theorem envelope_bound (r : ℕ) (hr : 3 ≤ r) (K B δ : ℝ)
    (hK : 0 < K) (hB : 0 ≤ B) (hδ : 0 < δ) (h1 : 2*δ ≤ 1)
    (upper : 1+B ≤ K*(2*δ)) :
    (∫ y in (0:ℝ)..1, envelope r K B y) ≤
      (Real.log K - (r-1:ℕ))/(r:ℝ) + (2*((r:ℝ)+1))*δ^(1/((r:ℝ)-1)) := by
  let f (x : ℝ) := x^(r-1)*Real.log (K*((x^r)^(r-1)+2*δ))
  have fcont : ContinuousOn f (Icc 0 1) := by
    apply (continuous_id.pow _).continuousOn.mul
    apply (continuous_const.mul (((continuous_id.pow r).pow _).add continuous_const)).continuousOn.log
    intro y hy
    exact (show 0 < K*((y^r)^(r-1)+2*δ) from by have := hy.1; positivity).ne'
  have fInt : IntervalIntegrable f volume 0 1 :=
    fcont.intervalIntegrable_of_Icc zero_le_one
  have EInt : IntervalIntegrable (envelope r K B) volume 0 1 :=
    (envelope_cont r hK.le hB).intervalIntegrable_of_Icc zero_le_one
  have step := intervalIntegral.integral_mono_on zero_le_one EInt fInt (fun y hy => by
    unfold envelope f
    rw [← pow_mul,mul_comm r (r-1)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy.1 _)
    apply Real.log_le_log (by have := hy.1; positivity)
    linarith only [upper])
  have rNat : 0 < r := by omega
  have rp : 0 < (r:ℝ) := by exact_mod_cast rNat
  have exponent : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  let g (x : ℝ) := x^(r-1)*Real.log ((x^r)^(r-1)+2*δ)
  have gcont : ContinuousOn g (Icc 0 1) := by
    apply (continuous_id.pow _).continuousOn.mul
    apply (((continuous_id.pow r).pow _).add continuous_const).continuousOn.log
    intro y hy
    exact (show 0 < (y^r)^(r-1)+2*δ from by have := hy.1; positivity).ne'
  have sum : (∫ y in (0:ℝ)..1, f y) =
      Real.log K/(r:ℝ)+(∫ y in (0:ℝ)..1, Real.log (y^(r-1)+2*δ))/(r:ℝ) := by
    calc
      _ = ∫ y in (0:ℝ)..1, Real.log K*y^(r-1)+g y := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le zero_le_one] at hx
        unfold f g
        rw [Real.log_mul hK.ne' (show 0 < (x^r)^(r-1)+2*δ from by have := hx.1; positivity).ne']
        ring
      _ = _ := by
        have integ : IntervalIntegrable (fun y : ℝ => Real.log K*y^(r-1)) volume 0 1 :=
          ((continuous_id.pow (r-1)).intervalIntegrable 0 1).const_mul _
        rw [intervalIntegral.integral_add integ
          (gcont.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const_mul,
          integral_pow, scaled_grid_integral r rNat (2*δ) (by positivity)]
        have ex : r-1+1 = r := by omega
        rw [ex]
        simp [rNat.ne',div_eq_mul_inv,exponent]
  have k := log_regularization (r-1) (by omega) (2*δ) (by positivity) h1
  rw [exponent,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hδ.le] at k
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have e : 1/((r:ℝ)-1) ≤ 1 := (div_le_one (by linarith : 0 < (r:ℝ)-1)).mpr (by linarith)
  have factor : (2:ℝ)^(1/((r:ℝ)-1)) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) e
  have h := mul_le_mul_of_nonneg_left factor
    (show 0 ≤ ((r:ℝ)-1+2)*δ^(1/((r:ℝ)-1)) by
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hδ.le _))
  have rd : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  let err := (2*((r:ℝ)+1))*δ^(1/((r:ℝ)-1))
  have errNonneg : 0 ≤ err := by unfold err; positivity
  have errle : err ≤ err*(r:ℝ) := le_mul_of_one_le_right errNonneg rd
  rw [sum] at step
  have last :
      (∫ y in (0:ℝ)..1, Real.log (y^(r-1)+2*δ))/(r:ℝ) ≤
        -((r-1:ℕ):ℝ)/(r:ℝ)+err := by
    apply (div_le_iff₀ rp).2
    have f : (-(↑(r-1:ℕ):ℝ)/(r:ℝ)+err)*(r:ℝ) =
        -((r-1:ℕ):ℝ)+err*(r:ℝ) := by rw [add_mul,div_mul_cancel₀ _ rp.ne']
    rw [f,exponent]
    change err ≤ err*(r:ℝ) at errle
    unfold err at errle
    nlinarith only [k,h,errle]
  unfold err at last
  rw [sub_div]
  rw [neg_div] at last
  exact step.trans (by linarith only [last])

end LabeledMatching
