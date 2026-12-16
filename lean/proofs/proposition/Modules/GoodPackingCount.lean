import FinishedFamily
import LogResidual

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

theorem weight_sum_packs (t C : ℝ) :
    (∑ B ∈ goodPacks d C, activity d t^B.ncard) =
      ∑ B : Packing d, if gkwPack ∅ B ∧
        (|(B.ncard:ℝ) - gkwAlpha*gkwN d| ≤ gkwN d*gkwRho d ∧
        badDegreeCount ((d:ℝ)*gkwRho d) B ≤ C*gkwN d*gkwRho d)
        then (t / (d.choose 2:ℝ))^B.ncard else 0 := by
  rw [goodPacks,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  unfold qualifies activity
  split_ifs <;> rfl

theorem packing_log_lower (t C : ℝ) (tpos : 0 < t)
    (basePos : 0 < activity d t) (baseLe : activity d t ≤ 1)
    (half : gkwI (d := d) ∅ t / 2 ≤ ∑ B ∈ goodPacks d C, activity d t^B.ncard) :
    0 < ((goodPacks d C).card:ℝ) ∧
    Real.log (gkwI (d := d) ∅ t) - Real.log 2 +
      (gkwAlpha*gkwN d - gkwN d*gkwRho d) * Real.log ((d.choose 2:ℝ)/t) ≤
      Real.log (goodPacks d C).card := by
  let x := gkwAlpha*gkwN d - gkwN d*gkwRho d
  let z := activity d t
  have sumLe : (∑ B ∈ goodPacks d C, activity d t^B.ncard) ≤
      ((goodPacks d C).card:ℝ)*z^x := by
    calc
      _ ≤ ∑ _ ∈ goodPacks d C, z^x := by
        apply Finset.sum_le_sum
        intro B hb
        obtain ⟨_,h,_⟩ := (Finset.mem_filter.mp hb).2
        have lower : x ≤ (B.ncard:ℝ) := by dsimp [x]; linarith only [(abs_le.mp h).1]
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge basePos baseLe lower
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have iPos := partition_positive (∅ : Set (V d)) t tpos.le
  have cnt : 0 < ((goodPacks d C).card:ℝ) := by
    by_contra! h
    have p := Real.rpow_nonneg basePos.le x
    have c := half.trans sumLe
    linarith only [mul_nonpos_of_nonpos_of_nonneg h p,c,iPos]
  refine ⟨cnt,?_⟩
  have hlog := Real.log_le_log (div_pos iPos (by norm_num)) (half.trans sumLe)
  rw [Real.log_div iPos.ne' (by norm_num), Real.log_mul cnt.ne' (Real.rpow_pos_of_pos basePos x).ne',
    Real.log_rpow basePos] at hlog
  have inv : ((d.choose 2:ℝ)/t) = z⁻¹ := by dsimp [z, activity]; rw [inv_div]
  rw [inv,Real.log_inv]
  change Real.log (gkwI ∅ t) - Real.log 2 + x * -Real.log z ≤ Real.log _
  linarith only [hlog]

end SquarePacking
