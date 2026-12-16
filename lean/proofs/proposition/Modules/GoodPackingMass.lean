import GoodPackingCount

open Finset Set
open scoped Classical

theorem SquarePacking.good_packing_mass {d : ℕ} (C : ℝ) (tpos : 0 < gkwC)
    (h : (∑ B : SquarePacking.Packing d, if gkwPack ∅ B ∧
        (|(B.ncard:ℝ) - gkwAlpha*gkwN d| ≤ gkwN d*gkwRho d ∧
          ({v ∈ (⋃₀ B)ᶜ | (d:ℝ)*gkwRho d < |(gkwDeg (⋃₀ B)ᶜ v:ℝ)-gkwP*d|}.ncard : ℝ)
             ≤ C*gkwN d*gkwRho d)
      then (gkwC / Nat.choose d 2)^B.ncard else 0) / gkwI (d := d) ∅ gkwC ≥ 1/2) :
    gkwI (d := d) ∅ gkwC / 2 ≤
      ∑ B ∈ SquarePacking.goodPacks d C, SquarePacking.activity d gkwC^B.ncard := by
  rw [SquarePacking.weight_sum_packs]
  have hp := SquarePacking.partition_positive (∅ : Set (GKWPoint 2 d)) gkwC tpos.le
  have mass := (le_div_iff₀ hp).mp h
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  convert mass using 1
  apply Finset.sum_congr rfl
  intro B _
  unfold SquarePacking.badDegreeCount SquarePacking.clear
  split_ifs <;> first | rfl | contradiction
