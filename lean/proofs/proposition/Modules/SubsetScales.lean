import BalancedSubset

namespace SquareCount

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

theorem cube_quadratic (d : ℕ) (hd : 7 ≤ d) : d^2 ≤ 2^(d-1) := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : (n+1)^2 ≤ 2*n^2 := by nlinarith [Nat.mul_self_le_mul_self (show 3 ≤ n by omega)]
    have eq : 2^(n+1-1) = 2*2^(n-1) := by rw [show n+1-1 = (n-1)+1 by omega,pow_succ']
    rw [eq]
    exact step.trans (Nat.mul_le_mul_left _ ih)

theorem cube_scales (d : ℕ) (hd : 7 ≤ d) :
    (d:ℝ) ≤ gkwN d*(d:ℝ)^(-(1/3:ℝ)) ∧ Real.log (gkwN d) ≤ d := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have dp := zero_lt_one.trans_le d1
  have dpow := Real.rpow_le_self_of_one_le d1 (by norm_num : (1/3:ℝ) ≤ 1)
  have lp : (d:ℝ)^2 ≤ gkwN d := by unfold gkwN; exact_mod_cast cube_quadratic d hd
  constructor
  · rw [Real.rpow_neg dp.le,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos dp _)).2
    exact (mul_le_mul_of_nonneg_left dpow dp.le).trans_eq (by ring) |>.trans lp
  · unfold gkwN
    rw [Real.log_pow]
    have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : (((d-1:ℕ):ℝ)) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have res := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (d-1))
    linarith

theorem fibers_bounded {α β : Type*} [Fintype α]
    (P : Set α) (g : α → β) (B : Finset β) (inside : Set.MapsTo g P B)
    (R : ℝ) (bound : ∀ j ∈ B, ({x ∈ P | g x = j}.ncard : ℝ) ≤ R) :
    (P.ncard : ℝ) ≤ B.card*R := by
  let U := (Set.toFinite P).toFinset
  have eq : U.card = ∑ j ∈ B, (U.filter fun x => g x = j).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => inside (by simpa [U] using hx))
  have f (j : β) : (U.filter (fun x => g x = j)).card = {x ∈ P | g x = j}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [U]
  simp_rw [f] at eq
  have eq' : (P.ncard:ℝ) = ∑ j ∈ B, ({x ∈ P | g x = j}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card P]
    exact_mod_cast eq
  rw [eq']
  exact (Finset.sum_le_sum bound).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

end SquareCount
