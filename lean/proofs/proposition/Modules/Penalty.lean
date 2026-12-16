import CompanionDefinitions

namespace SquareCount

open Set

theorem binary_parameter :
    0 < gkwP ∧ gkwP ≤ 1 ∧ 1+gkwP/2 = gkwP⁻¹ := by
  have hp : (Real.sqrt (3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt (3:ℝ) := Real.sqrt_nonneg _
  have lo : 1 < Real.sqrt (3:ℝ) := by nlinarith
  have hi : Real.sqrt (3:ℝ) ≤ 2 := by nlinarith
  have pos : 0 < gkwP := by unfold gkwP; linarith
  exact ⟨pos,by unfold gkwP; linarith,by
    rw [← one_div]
    apply (eq_div_iff pos.ne').2
    unfold gkwP
    nlinarith⟩

noncomputable def convexityGap (p u : ℝ) := u*Real.log u-u*Real.log p-u+p-(u-p)^2/2

theorem gap_nonneg {p u : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ convexityGap p u := by
  have cont : Continuous (convexityGap p) := by
    unfold convexityGap
    exact (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
      continuous_id).add continuous_const).sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
  have drv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (convexityGap p) (Real.log (t/p)-(t-p)) t := by
    have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
    unfold convexityGap
    convert (((h.sub ((hasDerivAt_id t).mul_const (Real.log p))).sub
      (hasDerivAt_id t)).add_const p).sub ((((hasDerivAt_id t).sub_const p).pow 2).div_const 2)
      using 1
    · rfl
    · rw [Real.log_div ht.ne' hp.ne']
      simp only [id_eq]
      field_simp
      ring
  have atp : convexityGap p p = 0 := by unfold convexityGap; ring
  by_cases h : u ≤ p
  · have anti : AntitoneOn (convexityGap p) (Icc 0 p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (drv t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(drv t ht.1).deriv]
        have log := Real.log_le_sub_one_of_pos (div_pos ht.1 hp)
        have le : t/p-1 ≤ t-p := by
          have h : t-p ≤ 0 := by linarith [ht.2]
          have mul := mul_nonneg (sub_nonneg.mpr hp1) (neg_nonneg.mpr h)
          have tEq : t/p-1 = (t-p)/p := by field_simp
          rw [tEq]
          apply (div_le_iff₀ hp).mpr
          nlinarith only [mul]
        linarith only [log,le]
    exact atp ▸ anti ⟨hu,h⟩ ⟨hp.le,le_rfl⟩ h
  · have ge : p ≤ u := le_of_not_ge h
    have mo : MonotoneOn (convexityGap p) (Icc p 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (drv t (hp.trans ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have pos := hp.trans ht.1
        rw [(drv t pos).deriv]
        have log := Real.one_sub_inv_le_log_of_pos (div_pos pos hp)
        rw [inv_div] at log
        have le : t-p ≤ 1-p/t := by
          have divEq : 1-p/t = (t-p)/t := by field_simp
          rw [divEq]
          apply (le_div_iff₀ pos).2
          nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)]
        linarith only [log,le]
    exact atp ▸ mo ⟨le_rfl,hp1⟩ ⟨ge,hu1⟩ ge

theorem psi_max {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    gkwPsi gkwP x ≤ gkwGamma - (x-gkwAlpha)^2 := by
  obtain ⟨pos,up,id⟩ := binary_parameter
  have h := gap_nonneg (p := gkwP) (u := 1-2*x) pos up (by linarith) (by linarith)
  unfold gkwPsi gkwGamma gkwAlpha
  rw [id,Real.log_inv]
  unfold convexityGap at h
  nlinarith only [h]

end SquareCount
