import SizeConcentration

namespace SquarePacking

open Set Finset Filter
open scoped Classical

variable {d : ℕ}

theorem union_tail (d : ℕ) (t C ρ : ℝ) (ht : 0 ≤ t)
    (rho : 0 < ρ) (Cpos : 0 < C)
    (sizeBound : expect (d := d) t (fun B => indicator
      (gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|)) ≤ 1/4)
    (degreeBound : expect (d := d) t (badDegreeCount ((d:ℝ)*ρ)) ≤ C*gkwN d*ρ/4) :
    expect (d := d) t (fun B => indicator
      (|(B.ncard:ℝ)-gkwAlpha*gkwN d| ≤ gkwN d*ρ ∧
        badDegreeCount ((d:ℝ)*ρ) B ≤ C*gkwN d*ρ)) ≥ 1/2 := by
  let sizeBad : Packing d → ℝ := fun B => indicator
    (gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|)
  let degBad : Packing d → ℝ := fun B => indicator (C*gkwN d*ρ < badDegreeCount ((d:ℝ)*ρ) B)
  have threshold : 0 < C*gkwN d*ρ := by unfold gkwN; positivity
  have point (B : Packing d) :
      (C*gkwN d*ρ)*degBad B ≤ badDegreeCount ((d:ℝ)*ρ) B := by
    by_cases bad : C*gkwN d*ρ < badDegreeCount ((d:ℝ)*ρ) B
    · simpa [degBad,indicator,bad] using bad.le
    · dsimp only [degBad,indicator]
      rw [ite_eq_right bad,mul_zero]
      exact Nat.cast_nonneg _
  have hd := expect_mono t ht (fun B _ => point B)
  rw [expect_scale] at hd
  have db : expect t degBad ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ threshold
    exact (hd.trans degreeBound).trans_eq (by ring)
  have eq (B : Packing d) :
      indicator (|(B.ncard:ℝ)-gkwAlpha*gkwN d| ≤ gkwN d*ρ ∧
        badDegreeCount ((d:ℝ)*ρ) B ≤ C*gkwN d*ρ) ≥ 1 - (sizeBad B+degBad B) := by
    by_cases a : |(B.ncard:ℝ)-gkwAlpha*gkwN d| ≤ gkwN d*ρ <;>
      by_cases b : badDegreeCount ((d:ℝ)*ρ) B ≤ C*gkwN d*ρ
    all_goals simp only [sizeBad,degBad,indicator, ← not_le, a,b]
    all_goals norm_num
  have both := expect_mono t ht (fun B _ => eq B)
  rw [expect_sub, expect_add,expect_one t ht] at both
  linarith only [both, sizeBound, db]

theorem expect_good (t : ℝ) (good : Packing d → Prop) :
    expect t (fun B => indicator (good B)) =
      (∑ B : Packing d, if gkwPack ∅ B ∧ good B then activity d t ^ B.ncard else 0) /
      gkwI (d := d) ∅ t := by
  unfold expect packs
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro B _
  by_cases valid : gkwPack ∅ B <;> by_cases h : good B <;> simp [indicator,valid,h]

end SquarePacking
