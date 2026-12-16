import Regularize
import CslibFrontier.Foundations.Combinatorics.VanDerWaerden

namespace NearPerfect

open Finset Matrix
open scoped Classical

abbrev Lifted {ι : Type*} (A : Matrix ι ι ℕ) :=
  Σ σ : Equiv.Perm ι, ∀ i, Fin (A (σ i) i)

theorem lifted_card {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) :
    (Fintype.card (Lifted A) : ℝ) = Matrix.permanent (Matrix.of (fun i j => (A i j:ℝ))) := by
  rw [show Fintype.card (Lifted A) = ∑ σ : Equiv.Perm ι, ∏ i, A (σ i) i by
    unfold Lifted
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun σ _ => by rw [Fintype.card_pi]; simp only [Fintype.card_fin]]
  push_cast
  unfold Matrix.permanent
  exact Finset.sum_congr rfl fun σ _ => rfl

private theorem simple_stirling (n : ℕ) : ((n:ℝ)/Real.exp 1)^n ≤ n.factorial := by
  by_cases h : n = 0
  · simp [h]
  · have n1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have pi := Real.pi_gt_three
    have low : (1:ℝ) ≤ 2*Real.pi*(n:ℝ) := by nlinarith only [n1,pi,mul_nonneg (sub_nonneg.mpr n1) (show 0 ≤ Real.pi by linarith)]
    have lo := Real.sqrt_le_sqrt low
    rw [Real.sqrt_one] at lo
    exact (le_mul_of_one_le_left (by positivity) lo).trans (Stirling.le_factorial_stirling n)

theorem count_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ)
    (q : ℕ) (hq : 0 < q) (row : ∀ i, ∑ j, A i j = q) (col : ∀ j, ∑ i, A i j = q) :
    ((q:ℝ)/Real.exp 1)^(Fintype.card ι) ≤ (Fintype.card (Lifted A):ℝ) := by
  let n := Fintype.card ι
  let M : Matrix ι ι ℝ := Matrix.of (fun i j => (A i j : ℝ))
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have stoch : ((q:ℝ)⁻¹ • M) ∈ doublyStochastic ℝ ι := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => mul_nonneg (inv_nonneg.mpr qpos.le) (Nat.cast_nonneg _),?_,?_⟩
    · intro i
      change (∑ j, (q:ℝ)⁻¹ * (A i j : ℝ)) = 1
      rw [← Finset.mul_sum, ← Nat.cast_sum, row, inv_mul_cancel₀ qpos.ne']
    · intro j
      change (∑ i, (q:ℝ)⁻¹ * (A i j : ℝ)) = 1
      rw [← Finset.mul_sum, ← Nat.cast_sum, col, inv_mul_cancel₀ qpos.ne']
  have w := Matrix.factorial_div_pow_le_permanent stoch
  rw [Matrix.permanent_smul, inv_pow] at w
  rw [lifted_card]
  change ((q:ℝ)/Real.exp 1)^n ≤ M.permanent
  by_cases n0 : n = 0
  · change (n.factorial:ℝ) / (n:ℝ)^n ≤ ((q:ℝ)^n)⁻¹*M.permanent at w
    simpa [n0] using w
  · have npos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n0
    have Q := pow_pos qpos n
    have b := (div_le_div_iff_of_pos_right (pow_pos npos n)).mpr (simple_stirling n)
    calc
      _ = (q:ℝ)^n * (((n:ℝ)/Real.exp 1)^n / (n:ℝ)^n) := by
        rw [div_pow, div_pow]
        field_simp
      _ ≤ (q:ℝ)^n * ((n.factorial:ℝ) / (n:ℝ)^n) := mul_le_mul_of_nonneg_left b Q.le
      _ ≤ (q:ℝ)^n * (((q:ℝ)^n)⁻¹ * M.permanent) := mul_le_mul_of_nonneg_left w Q.le
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ Q.ne',one_mul]

end NearPerfect
