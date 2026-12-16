import ResidualCounts

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

noncomputable def indicator (P : Prop) : ℝ := if P then 1 else 0

theorem markov_point (x r : ℝ) (hr : 0 ≤ r) :
    r^2 * indicator (r < |x|) ≤ x^2 := by
  by_cases h : r < |x|
  · rw [indicator, ite_eq_left h, mul_one, ← sq_abs x]
    exact pow_le_pow_left₀ hr h.le 2
  · rw [indicator, ite_eq_right h, mul_zero]
    positivity

theorem joint_singleton (v : V d) (B : Packing d) :
    jointInd {v} B = indicator (v ∈ clear B) := by
  simp only [jointInd,indicator,Set.singleton_subset_iff]

theorem joint_empty (B : Packing d) : jointInd ∅ B = 1 := by simp [jointInd]

noncomputable def badDegreeCount (C : ℝ) (B : Packing d) : ℝ :=
  ({v ∈ clear B | C < |(gkwDeg (clear B) v : ℝ) - gkwP*d|}.ncard : ℝ)

theorem bad_degree_sum (r : ℝ) (B : Packing d) :
    badDegreeCount r B =
      ∑ v : V d, jointInd {v} B *
        indicator (r < |vacancyCount (neighbors v) B-d*gkwP|) := by
  unfold badDegreeCount
  rw [Set.ncard_eq_toFinset_card']
  have filt : {v ∈ clear B | r < |(gkwDeg (clear B) v : ℝ)-gkwP*d|}.toFinset =
      Finset.univ.filter (fun v => v ∈ clear B ∧ r < |(gkwDeg (clear B) v : ℝ)-gkwP*d|) := by
    ext v
    simp
  rw [filt, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro v _
  rw [joint_singleton, neighbor_vacancy_eq_degree, mul_comm (d:ℝ) gkwP]
  by_cases h : v ∈ clear B <;> by_cases g : r < |(gkwDeg (clear B) v : ℝ)-gkwP*d| <;>
    simp [h,g,indicator]

theorem degree_bad_expect (d : ℕ) (t ε ρ : ℝ) (ht : 0 ≤ t) (hp : gkwP ∈ Set.Icc 0 1)
    (rho : 0 < ρ) (eps : 0 ≤ ε)
    (joint : ∀ U : Set (V d), U.ncard ≤ 3 → |expect t (jointInd U)-gkwP^U.ncard| ≤ ε)
    (D : ℝ) (err : (d:ℝ)+4*ε*d^2 ≤ D*((d:ℝ)*ρ)^2)
    (hn : 1 ≤ d) :
    expect (d := d) t (badDegreeCount ((d:ℝ)*ρ)) ≤ 2*gkwN d*D := by
  have hr : 0 < (d:ℝ)*ρ := mul_pos (by exact_mod_cast (show 0 < d by omega)) rho
  have equiv : expect (d := d) t (badDegreeCount ((d:ℝ)*ρ)) =
      ∑ v : V d, expect t (fun B => jointInd {v} B *
        indicator ((d:ℝ)*ρ < |vacancyCount (neighbors v) B-d*gkwP|)) := by
    rw [expect_congr t (bad_degree_sum _),expect_sum]
  rw [equiv]
  have each (v : V d) :
      expect t (fun B => jointInd {v} B *
        indicator ((d:ℝ)*ρ < |vacancyCount (neighbors v) B-d*gkwP|)) ≤ D := by
    have m := second_moment t gkwP ε ht hp eps joint {v}
      (by simp) (neighbors v) (by
        intro u hu mem
        have eq := Set.mem_singleton_iff.mp mem
        subst u
        exact self_not_neighbor v hu)
    rw [neighbors_card] at m
    let f := fun B => jointInd {v} B *
      indicator ((d:ℝ)*ρ < |vacancyCount (neighbors v) B-d*gkwP|)
    have h1 : ((d:ℝ)*ρ)^2 * expect t f ≤
        expect t (fun B => jointInd {v} B *
          (vacancyCount (neighbors v) B-d*gkwP)^2) := by
      rw [← expect_scale]
      apply expect_mono t ht
      intro B _
      dsimp [f]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (markov_point _ _ hr.le) (jointInd_unit _ _).1
    exact (le_of_mul_le_mul_left ((h1.trans m).trans (err.trans_eq (mul_comm _ _))) (sq_pos_of_pos hr))
  calc
    _ ≤ ∑ _v : V d, D := Finset.sum_le_sum fun v _ => each v
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,population_card hn]

end SquarePacking
