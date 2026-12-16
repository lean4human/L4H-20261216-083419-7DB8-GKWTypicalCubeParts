import ResidualGraph

namespace SquarePacking

open Finset Set CubePartitions
open scoped Classical

variable {d b : ℕ}

noncomputable def trimmedEdges (B : Packing d)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) (r : ℝ) :
    Finset (Fin b × Fin b) :=
  (residualEdges B L R).filter fun e =>
    |(gkwDeg (clear B) (L e.1):ℝ)-gkwP*d| ≤ r ∧
      |(gkwDeg (clear B) (R e.2):ℝ)-gkwP*d| ≤ r

theorem trimmed_subset (B : Packing d)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) (r : ℝ) :
    trimmedEdges B L R r ⊆ residualEdges B L R := Finset.filter_subset _ _

theorem trimmed_row (B : Packing d) (L : Fin b ≃ onSide (clear B) 0)
    (R : Fin b ≃ onSide (clear B) 1) (r : ℝ) (q : ℕ) (qbound : gkwP*d+r ≤ q) (i : Fin b) :
    ((trimmedEdges B L R r).filter fun e => e.1=i).card ≤ q := by
  by_cases h : |(gkwDeg (clear B) (L i):ℝ)-gkwP*d| ≤ r
  · have eq := residual_row B L R i
    have same := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin b × Fin b => e.1=i) (trimmed_subset B L R r))
    have le : (gkwDeg (clear B) (L i):ℝ) ≤ q := by linarith only [(abs_le.mp h).2,qbound]
    exact same.trans (eq ▸ (by exact_mod_cast le))
  · have e : (trimmedEdges B L R r).filter (fun e => e.1=i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨member,eq⟩ := Finset.mem_filter.mp he
      exact h (eq ▸ (Finset.mem_filter.mp member).2.1)
    rw [e,Finset.card_empty]
    exact Nat.zero_le _

theorem trimmed_col (B : Packing d) (L : Fin b ≃ onSide (clear B) 0)
    (R : Fin b ≃ onSide (clear B) 1) (r : ℝ) (q : ℕ) (qbound : gkwP*d+r ≤ q) (j : Fin b) :
    ((trimmedEdges B L R r).filter fun e => e.2=j).card ≤ q := by
  by_cases h : |(gkwDeg (clear B) (R j):ℝ)-gkwP*d| ≤ r
  · have eq := residual_col B L R j
    have same := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin b × Fin b => e.2=j) (trimmed_subset B L R r))
    have le : (gkwDeg (clear B) (R j):ℝ) ≤ q := by linarith only [(abs_le.mp h).2,qbound]
    exact same.trans (eq ▸ (by exact_mod_cast le))
  · have e : (trimmedEdges B L R r).filter (fun e => e.2=j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨member,eq⟩ := Finset.mem_filter.mp he
      exact h (eq ▸ (Finset.mem_filter.mp member).2.2)
    rw [e,Finset.card_empty]
    exact Nat.zero_le _

theorem card_sum_rows {E : Finset (Fin b × Fin b)} :
    (∑ i, ((E.filter (fun e => e.1=i)).card)) = E.card := by
  calc
    _ = ∑ i : Fin b, ∑ _e ∈ E with _e.1=i, (1:ℕ) := by simp
    _ = _ := by rw [Finset.sum_fiberwise]; simp

end SquarePacking
