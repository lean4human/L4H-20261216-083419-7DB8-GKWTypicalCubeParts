import CompanionDefinitions
import WeightedSingleton

open Filter Topology
open scoped Classical

theorem vertex_subset_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ A : Set (GKWPoint 2 d),
    ((gkwPartitions 2 d {0,1,2} A).ncard : ℝ) ≤
      Real.exp ((A.ncard : ℝ)/2 * (Real.log d - 1 + gkwGamma) +
        C * gkwN d * (d : ℝ)^(-(1/3:ℝ))) := by
  obtain ⟨K,hK,h⟩ := SquareCount.pure_balanced_bound
  let c := Real.exp ((1-gkwGamma)/2)
  refine ⟨K+2*c,by positivity,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (1:ℕ)] with d hd d1 A
  have dp : 0 < (d:ℝ) := by exact_mod_cast d1
  have dge : (1:ℝ) ≤ d := by exact_mod_cast d1
  let w := Real.exp (-(SquareCount.leading d)/2)
  have wc : w = c * (d:ℝ)^(-(1/2:ℝ)) := by
    unfold w c SquareCount.leading
    rw [Real.rpow_def_of_pos dp,← Real.exp_add]
    congr 1
    ring
  have wp : 0 < w := Real.exp_pos _
  have exp_le : Real.log (1+w) ≤ w := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+w by positivity)
    linarith
  have count := SquareCount.count_with_singletons A K hd
  have a : (A.ncard:ℝ) ≤ 2*gkwN d := SquareCount.at_most_twice_N d1 A
  have b := Real.rpow_le_rpow_of_exponent_le dge (show -(1/2:ℝ) ≤ -(1/3:ℝ) by norm_num)
  have bound : (A.ncard:ℝ)*w ≤ 2*c*SquareCount.errScale d := by
    rw [wc]
    unfold SquareCount.errScale
    have q := mul_le_mul_of_nonneg_left b (show 0 ≤ (A.ncard:ℝ)*c by positivity)
    have q' := mul_le_mul_of_nonneg_right a (show 0 ≤ c*(d:ℝ)^(-(1/3:ℝ)) by positivity)
    nlinarith only [q,q']
  refine count.trans ?_
  change Real.exp ((A.ncard:ℝ)/2*SquareCount.leading d+K*SquareCount.errScale d)*(1+w)^A.ncard ≤ _
  have p : (1+w)^A.ncard = Real.exp ((A.ncard:ℝ)*Real.log (1+w)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [p,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have err := (mul_le_mul_of_nonneg_left exp_le (Nat.cast_nonneg (α := ℝ) A.ncard)).trans bound
  unfold SquareCount.errScale at err ⊢
  unfold SquareCount.leading
  nlinarith only [err]
