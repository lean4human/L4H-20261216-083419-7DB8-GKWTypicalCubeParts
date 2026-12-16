import Regularization

namespace LabeledMatching

open Finset Set MeasureTheory
open scoped Interval BigOperators

theorem upper_grid (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (mono : MonotoneOn f (Icc 0 1)) (q : ℕ) (hq : 0 < q) :
    (∑ x : Fin q, f (((x.val:ℝ)+1)/q)/q) ≤ (∫ u in (0:ℝ)..1, f u) + (f 1-f 0)/q := by
  let a (k : ℕ) : ℝ := (k:ℝ)/q
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have inI (i : ℕ) (hi : i ≤ q) : a i ∈ Icc (0:ℝ) 1 :=
    ⟨by dsimp [a]; positivity,(div_le_one qp).mpr (by exact_mod_cast hi)⟩
  have step (i : ℕ) : a i ≤ a (i+1) := by
    apply div_le_div_of_nonneg_right _ qp.le
    exact_mod_cast Nat.le_succ i
  have sub (i : ℕ) (hi : i < q) : Icc (a i) (a (i+1)) ⊆ Icc 0 1 :=
    Icc_subset_Icc (inI i hi.le).1 (inI (i+1) hi).2
  have integrable (i : ℕ) (hi : i < q) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (step i)]
    exact hc.mono (sub i hi)
  have gap (i : ℕ) : a (i+1)-a i = (q:ℝ)⁻¹ := by
    dsimp [a]
    push_cast
    ring
  have below (i : ℕ) (hi : i < q) : f (a i)/q ≤ ∫ u in a i..a (i+1), f u := by
    calc
      _ = ∫ _ in a i..a (i+1), f (a i) := by rw [intervalIntegral.integral_const,gap]; simp [smul_eq_mul,div_eq_inv_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on (step i) intervalIntegrable_const (integrable i hi)
        (fun u hu => mono (inI i hi.le) (sub i hi hu) hu.1)
  have summed := Finset.sum_le_sum (s := Finset.range q) (fun i hi => below i (Finset.mem_range.mp hi))
  rw [intervalIntegral.sum_integral_adjacent_intervals integrable] at summed
  have a0 : a 0 = 0 := by simp [a]
  have aq : a q = 1 := by simp [a,qp.ne']
  rw [a0,aq] at summed
  have telescope : ∑ i ∈ Finset.range q, (f (a (i+1))/q-f (a i)/q) =
      (f 1-f 0)/q := by
    have h := Finset.sum_range_sub' (fun i => f (a i)/q) q
    simp only [a0,aq] at h
    calc
      _ = -(∑ i ∈ Finset.range q, (f (a i)/q - f (a (i+1))/q)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [h,sub_div]; ring
  rw [Finset.sum_sub_distrib] at telescope
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (((i:ℝ)+1)/q)/q) q]
  change (∑ i ∈ Finset.range q, f (((i:ℝ)+1)/q)/q) ≤ _
  simp only [a,Nat.cast_add,Nat.cast_one] at telescope summed
  linarith only [telescope,summed]

theorem remove_grid_error {z c C : ℝ} (h : ∀ q : ℕ, 0 < q → z ≤ c+C/q) : z ≤ c := by
  apply le_of_not_gt
  intro pos
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 (C/(z-c)))
  have qp : 0 < (q:ℝ) := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hq)
  have qn : 0 < q := by exact_mod_cast qp
  have hq' := (le_max_right 1 (C/(z-c))).trans_lt hq
  have p : 0 < z-c := sub_pos.mpr pos
  have right := (div_lt_iff₀ p).mp hq'
  have left := (le_div_iff₀ qp).mp (sub_le_iff_le_add'.mpr (h q qn))
  nlinarith only [right,left]

end LabeledMatching
