import Vacancy

namespace SquarePacking

open Set
open scoped Classical

noncomputable def step (s x : ℝ) : ℝ := (1 + s*x^3)⁻¹

theorem activity_cap : gkwC ≤ 1 := by
  have h0 := Real.sqrt_nonneg 3
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 3 := by nlinarith
  have h2 : Real.sqrt 3 ≤ 2 := by nlinarith
  have h4 : (Real.sqrt 3 - 1)^4 = 28 - 16 * Real.sqrt 3 := by
    calc
      (Real.sqrt 3 - 1)^4 =
        (Real.sqrt 3)^4 - 4 * (Real.sqrt 3)^3 + 6 * (Real.sqrt 3)^2 -
        4 * Real.sqrt 3 + 1 := by ring
      _ = 28 - 16 * Real.sqrt 3 := by
        rw [show (Real.sqrt 3)^4 = ((Real.sqrt 3)^2)^2 by ring,
          show (Real.sqrt 3)^3 = (Real.sqrt 3)^2 * Real.sqrt 3 by ring, h3]
        ring
  have h5 : Real.sqrt 3 ≤ 26 / 15 := by nlinarith
  unfold gkwC gkwP
  apply (div_le_iff₀ (pow_pos (sub_pos.mpr h1) 4)).mpr
  rw [one_mul, h4]
  linarith

theorem fixed_point (t : ℝ) (ht : 0 ≤ t) :
    ∃ p ∈ Set.Ioc (0:ℝ) 1, p + t*p^4 = 1 ∧ step t p = p := by
  let f : ℝ → ℝ := fun x => x + t*x^4
  have cont : Continuous f := by unfold f; fun_prop
  have target : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    simpa [f] using (show (0 : ℝ) ≤ 1 ∧ 1 ≤ 1+t from ⟨by norm_num,le_add_of_nonneg_right ht⟩)
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) cont.continuousOn target
  have pos : 0 < p := by
    by_contra! np
    have p0 : p = 0 := le_antisymm np hp.1
    subst p
    norm_num [f] at eq
  have he : p + t*p^4 = 1 := eq
  have base : 0 < 1+t*p^3 := by positivity
  refine ⟨p,⟨pos,hp.2⟩,he,?_⟩
  unfold step
  rw [← one_div, div_eq_iff (ne_of_gt base)]
  linarith only [he, show p * (1+t*p^3) = p+t*p^4 by ring]

private theorem derivative_bound (s x : ℝ) (hs : s ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1) :
    3*s*x^2 ≤ (9/10 : ℝ) * (1+s*x^3)^2 := by
  have cube : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 3
  have other : (1 - s) * (1 - s * (x^3)^2) ≥ 0 := by
    apply mul_nonneg (sub_nonneg.mpr hs.2)
    apply sub_nonneg.mpr
    calc
      s * (x^3)^2 ≤ 1 * (x^3)^2 := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)
      _ ≤ 1 := by simpa using pow_le_pow_left₀ (pow_nonneg hx.1 3) cube 2
  have cmp : s*(1+x^3)^2 ≤ (1+s*x^3)^2 := by linarith only [other,
    show (1+s*x^3)^2 - s*(1+x^3)^2 = (1-s)*(1-s*(x^3)^2) by ring]
  have tangent : 0 ≤ (x^3 - 1/4)^2 := sq_nonneg _
  have factor : 0 ≤ (9/4 : ℝ) * (x - 8/9)^2 * (x + 4/9) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hx.1])
  have localBound : 3*x^2 ≤ (9/10 : ℝ) * (1+x^3)^2 := by nlinarith only [tangent, factor]
  calc
    3*s*x^2 = s*(3*x^2) := by ring
    _ ≤ s*((9/10)*(1+x^3)^2) := mul_le_mul_of_nonneg_left localBound hs.1
    _ = (9/10)*(s*(1+x^3)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cmp (by norm_num)

theorem step_contraction (s x y : ℝ) (hs : s ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |step s x - step s y| ≤ (9/10 : ℝ) * |x-y| := by
  have hder (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (step s) (-(3*s*z^2)/(1+s*z^3)^2) z := by
    have pos : 0 < 1+s*z^3 := by
      have := hz.1
      have := hs.1
      positivity
    have power : HasDerivAt (fun x : ℝ => x^3) (3*z^2) z := by
      have h := (hasDerivAt_id z).pow 3
      change HasDerivAt (fun x : ℝ => x^3) _ z at h
      simpa using h
    unfold step
    convert (HasDerivAt.const_add 1 (power.const_mul s)).inv (ne_of_gt pos) using 1
    congr 2
    ring
  have atMost (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      ‖-(3*s*z^2)/(1+s*z^3)^2‖ ≤ (9/10 : ℝ) := by
    have a : 0 ≤ 3*s*z^2 := by have := hs.1; positivity
    have b : 0 < (1+s*z^3)^2 := by have := hs.1; have := hz.1; positivity
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg a, abs_of_pos b, div_le_iff₀ b]
    exact derivative_bound s z hs hz
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hder z hz).hasDerivWithinAt) atMost hy hx

theorem vacancy_mem_unit (U : Set (V d)) (v : V d) (t : ℝ) (ht : 0 ≤ t) :
    gkwVac t U v ∈ Set.Icc (0:ℝ) 1 := by
  have p := partition_positive U t ht
  have q := partition_positive (insert v U) t ht
  refine ⟨div_nonneg q.le p.le, (div_le_one p).mpr ?_⟩
  rw [partition_deletion U v t]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun F _ =>
    mul_nonneg (div_nonneg ht (Nat.cast_nonneg _)) (partition_positive (U ∪ F) t ht).le

end SquarePacking
