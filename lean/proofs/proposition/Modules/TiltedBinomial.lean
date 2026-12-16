import Mathlib

namespace CubeTail

open Finset
open scoped BigOperators

theorem tilted_binomial (n m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ t ∈ Finset.Icc m n, (n.choose t:ℝ)*x^t) ≤
      Real.exp (2*(n:ℝ)*x-(m:ℝ)*Real.log 2) := by
  let S := Finset.Icc m n
  have sub : S ⊆ Finset.range (n+1) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2)
  have hScale : ((2:ℝ)^m)*(∑ t ∈ S, (n.choose t:ℝ)*x^t) ≤ (1+2*x)^n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ S, (n.choose t:ℝ)*(2*x)^t := by
        apply Finset.sum_le_sum
        intro t ht
        rw [mul_pow]
        have p : (2:ℝ)^m ≤ (2:ℝ)^t := pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp ht).1
        have mul := mul_le_mul_of_nonneg_right p (show 0 ≤ (n.choose t:ℝ)*x^t by positivity)
        nlinarith only [mul]
      _ ≤ ∑ t ∈ Finset.range (n+1), (n.choose t:ℝ)*(2*x)^t :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by
        rw [add_comm 1 (2*x),add_pow]
        apply Finset.sum_congr rfl
        intro t _
        rw [one_pow,mul_one,mul_comm]
  have log : Real.log (1+2*x) ≤ 2*x := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+2*x by positivity)]
  have hp : 0 < (1+2*x) := by positivity
  have upper : (1+2*x)^n ≤ Real.exp (2*(n:ℝ)*x) := by
    rw [← Real.exp_log (pow_pos hp n),Real.log_pow]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α := ℝ) n)]
  have first : (∑ t ∈ S, (n.choose t:ℝ)*x^t) ≤ (1+2*x)^n / (2:ℝ)^m := by
    apply (le_div_iff₀ (show 0 < (2:ℝ)^m by positivity)).mpr
    rw [mul_comm]
    exact hScale
  have rearrange : Real.exp (2*(n:ℝ)*x) / (2:ℝ)^m =
      Real.exp (2*(n:ℝ)*x-(m:ℝ)*Real.log 2) := by
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact first.trans ((div_le_div_of_nonneg_right upper (by positivity)).trans_eq rearrange)

end CubeTail
