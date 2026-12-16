import LogParam

namespace SquarePacking

open Finset Set Filter
open scoped Classical

variable {d : ℕ}

theorem partition_at_zero (U : Set (V d)) : gkwI U 0 = 1 := by
  rw [partition_as_sum]
  have h0 : gkwPack U (∅ : Packing d) := by
    simp [gkwPack, Set.Pairwise]
  rw [Finset.sum_eq_single (∅ : Packing d)]
  · simp [activity]
  · intro B _ ne
    have pos : B.ncard ≠ 0 := by
      intro h
      apply ne
      rw [Set.ncard_eq_toFinset_card] at h
      have e := Finset.card_eq_zero.mp h
      have coe := congrArg (fun F : Finset (Set (V d)) => (F : Packing d)) e
      simpa [Set.Finite.coe_toFinset] using coe
    simp [activity, zero_pow pos]
  · intro n
    exact (n (mem_packs.mpr h0)).elim

private theorem square_joint_bound (t p ε : ℝ)
    (joint : ∀ S : Set (V d), 1 ≤ S.ncard → S.ncard ≤ 4 →
      |gkwI S t / gkwI (d := d) ∅ t-p^S.ncard| ≤ ε)
    (F : Set (V d)) (f : F ∈ allSquares d) :
    |gkwI F t / gkwI (d := d) ∅ t-p^4| ≤ ε := by
  have cube := mem_allSquares.mp f
  obtain ⟨S,v,hs,eq⟩ := cube
  have c := cube_square_card (mem_allSquares.mp f) (show v ∈ F from by rw [eq]; exact fun _ _ => rfl)
  have h := joint F (by omega) (by omega)
  rwa [c] at h

theorem log_deriv_estimate (hd : 2 ≤ d) (t p ε : ℝ)
    (joint : ∀ S : Set (V d), 1 ≤ S.ncard → S.ncard ≤ 4 →
      |gkwI S t / gkwI (d := d) ∅ t-p^S.ncard| ≤ ε) :
    |((∑ F ∈ allSquares d, gkwI F t / gkwI (d := d) ∅ t) / (d.choose 2:ℝ)) -
      gkwN d / 2 * p^4| ≤ gkwN d / 2 * ε := by
  have Dpos : 0 < (d.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hd
  have card := all_square_card (show 1 ≤ d by omega)
  have scale (b : ℝ) : (∑ _ ∈ allSquares d, b) / (d.choose 2:ℝ) = gkwN d/2*b := by
    rw [Finset.sum_const, nsmul_eq_mul, card]
    field_simp
  rw [← scale (p^4), ← sub_div, abs_div, abs_of_pos Dpos, ← Finset.sum_sub_distrib, ← scale ε]
  apply (div_le_div_iff_of_pos_right Dpos).mpr
  calc
    _ ≤ ∑ F ∈ allSquares d, |gkwI F t / gkwI (d := d) ∅ t-p^4| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (square_joint_bound t p ε joint)

noncomputable def residual (d : ℕ) (x : ℝ) : ℝ :=
  Real.log (gkwI (d := d) ∅ (param x)) - gkwN d * primitive x

theorem residual_deriv_bound (hd : 2 ≤ d) (ε : ℝ) (eps : 0 ≤ ε)
    (uniform : ∀ t ∈ Set.Icc 0 gkwC,
      ∃ p ∈ Set.Ioc (0:ℝ) 1, p+t*p^4 = 1 ∧
      (∀ S : Set (V d), 1 ≤ S.ncard → S.ncard ≤ 4 →
        |gkwI S t / gkwI (d := d) ∅ t-p^S.ncard| ≤ ε))
    (x : ℝ) (hx : x ∈ Set.Icc gkwP 1) :
    ∃ der, HasDerivAt (residual d) der x ∧ ‖der‖ ≤ 64*gkwN d*ε := by
  have xpos : 0 < x := by linarith [gkwP_bounds.1,hx.1]
  have inT := param_range x hx
  obtain ⟨p,hp,root,joint⟩ := uniform (param x) inT
  have eq : p = x := root_unique _ p x inT.1 hp.1.le xpos.le root (param_root x xpos)
  subst p
  let slope := ((∑ F ∈ allSquares d, gkwI F (param x) / gkwI (d := d) ∅ (param x)) /
    (d.choose 2:ℝ))
  let tslope := (3*x-4)/x^5
  have ht := (hasDeriv_partition_log (d := d) (param x) inT.1).comp x (param_deriv x xpos)
  have dh := (primitive_deriv x xpos).const_mul (gkwN d)
  have hp1 : HasDerivAt (residual d) (slope*tslope - gkwN d*((3/2:ℝ)-2/x)) x :=
    ht.sub dh
  have eqDeriv : slope*tslope - gkwN d*((3/2:ℝ)-2/x) = (slope-gkwN d/2*x^4)*tslope := by
    dsimp [tslope]
    field_simp
    ring
  refine ⟨_,hp1,?_⟩
  rw [Real.norm_eq_abs, eqDeriv, abs_mul]
  calc
    _ ≤ (gkwN d/2*ε)*128 := mul_le_mul (log_deriv_estimate hd (param x) x ε joint)
      (param_deriv_bound x hx) (abs_nonneg _) (mul_nonneg (by unfold gkwN; positivity) eps)
    _ = _ := by ring

end SquarePacking
