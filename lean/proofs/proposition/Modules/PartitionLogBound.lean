import CompanionDefinitions
import LogResidual

theorem SquarePacking.partition_log_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in Filter.atTop,
    |Real.log (gkwI (d := d) ∅ gkwC) -
      gkwN d * (-2 * Real.log gkwP - (3/2)*(1-gkwP))| ≤ C * gkwN d * Real.log d / d := by
  obtain ⟨K,Kpos,eventual⟩ := (SquarePacking.uniform_vacancy :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in Filter.atTop, ∀ t ∈ Set.Icc 0 gkwC,
      ∃ p ∈ Set.Ioc (0:ℝ) 1, p+t*p^4 = 1 ∧
      (∀ U : Set (GKWPoint 2 d), U.ncard ≤ 3 → ∀ v ∉ U,
        |gkwVac t U v-p| ≤ K * Real.log d / d) ∧
      (∀ S : Set (GKWPoint 2 d), 1 ≤ S.ncard → S.ncard ≤ 4 →
        |gkwI S t / gkwI (d := d) ∅ t-p^S.ncard| ≤ K * Real.log d / d))
  refine ⟨64*K, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ),eventual] with d hd estimates
  let ε := K * Real.log (d:ℝ) / d
  have logPositive : 0 ≤ Real.log (d:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have eps : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hb (x) (hx : x ∈ Set.Icc gkwP 1) :=
    SquarePacking.residual_deriv_bound hd ε eps
      (fun t ht => by
        obtain ⟨p,hp,root,_,joint⟩ := estimates t ht
        exact ⟨p,hp,root,joint⟩) x hx
  let der := fun x => if hx : x ∈ Set.Icc gkwP 1 then Classical.choose (hb x hx) else 0
  have deriv (x) (hx : x ∈ Set.Icc gkwP 1) :
      HasDerivWithinAt (SquarePacking.residual d) (der x) (Set.Icc gkwP 1) x := by
    rw [show der x = Classical.choose (hb x hx) by dsimp only [der]; exact dite_eq_left hx]
    exact (Classical.choose_spec (hb x hx)).1.hasDerivWithinAt
  have bound (x) (hx : x ∈ Set.Icc gkwP 1) : ‖der x‖ ≤ 64*gkwN d*ε := by
    rw [show der x = Classical.choose (hb x hx) by dsimp only [der]; exact dite_eq_left hx]
    exact (Classical.choose_spec (hb x hx)).2
  have pBound := SquarePacking.gkwP_bounds
  have result := (convex_Icc gkwP 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    deriv bound (show (1:ℝ) ∈ Set.Icc gkwP 1 from ⟨pBound.2,le_rfl⟩)
      (show gkwP ∈ Set.Icc gkwP 1 from ⟨le_rfl,pBound.2⟩)
  have endpoint : SquarePacking.residual d 1 = 0 := by
    simp [SquarePacking.residual, SquarePacking.param, SquarePacking.primitive,
      SquarePacking.partition_at_zero]
  rw [endpoint, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at result
  have range : |gkwP-1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr pBound.2)]
    linarith only [pBound.1]
  have pos : 0 ≤ 64*gkwN d*ε := by
    unfold gkwN
    positivity
  have up := result.trans (mul_le_mul_of_nonneg_left range pos)
  rw [mul_one] at up
  change |Real.log (gkwI ∅ (SquarePacking.param gkwP)) -
      gkwN d * SquarePacking.primitive gkwP| ≤ 64*gkwN d*ε at up
  change |Real.log (gkwI (d := d) ∅ gkwC) -
      gkwN d * (-2*Real.log gkwP-(3/2)*(1-gkwP))| ≤ _ at up
  exact up.trans_eq (by dsimp [ε]; ring)
