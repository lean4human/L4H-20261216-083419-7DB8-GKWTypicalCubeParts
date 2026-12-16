import SquareGeometry
import VacancyProductBounds

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

private theorem add_corners_le (U : Set (V d)) (v : V d) (w : Fin 3 → V d) (j : Fin 3) :
    (insert v U ∪ w '' Set.Iio j).ncard ≤ U.ncard + 4 := by
  have num : (Set.Iio j).ncard ≤ 3 := by
    calc
      _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = 3 := by simp
  have images := Set.ncard_image_le (s := Set.Iio j) (f := w)
  have union := Set.ncard_union_le (insert v U) (w '' Set.Iio j)
  have added := Set.ncard_insert_le v U
  omega

private theorem partial_activity (hd : 2 ≤ d) (U : Set (V d)) (v : V d) (hv : v ∉ U)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (N : ℕ) (hU : U.ncard ≤ N) :
    let s := activity d t * (squares U v).card
    0 ≤ s ∧ s ≤ t ∧ t-s ≤ 2*N / (d:ℝ) := by
  obtain ⟨lower, upper⟩ := squares_count U v hv
  have choosePos : 0 < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have dm : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  have countEq : (d.choose 2 : ℝ) * 2 = (d:ℝ) * ((d-1:ℕ):ℝ) := by
    exact_mod_cast (show d.choose 2 * 2 = d * (d-1) by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq d 1)
  let g : ℝ := (squares U v).card
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have gle : g ≤ (d.choose 2:ℝ) := by dsimp [g]; exact_mod_cast lower
  have up : (d.choose 2:ℝ) ≤ g + (N:ℝ) * ((d-1:ℕ):ℝ) := by
    dsimp [g]
    exact_mod_cast upper.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hU) _)
  have hgdiff : 0 ≤ (d.choose 2:ℝ)-g := sub_nonneg.mpr gle
  have same : (N:ℝ) * ((d-1:ℕ):ℝ) / (d.choose 2:ℝ) = 2*N / (d:ℝ) := by
    apply (div_eq_div_iff choosePos.ne' dp.ne').mpr
    linear_combination -(N:ℝ)*countEq
  change 0 ≤ activity d t * g ∧ activity d t * g ≤ t ∧
    t-activity d t*g ≤ 2*N/(d:ℝ)
  unfold activity
  have diff : t - t / (d.choose 2:ℝ) * g =
      t * ((d.choose 2:ℝ)-g) / (d.choose 2:ℝ) := by field_simp
  refine ⟨mul_nonneg (div_nonneg ht.1 choosePos.le) hg, ?_, ?_⟩
  · linarith only [diff, div_nonneg (mul_nonneg ht.1 hgdiff) choosePos.le]
  · rw [diff, ← same]
    apply (div_le_div_iff_of_pos_right choosePos).mpr
    calc
      t * ((d.choose 2:ℝ)-g) ≤ 1 * ((d.choose 2:ℝ)-g) := mul_le_mul_of_nonneg_right ht.2 hgdiff
      _ ≤ (N:ℝ)*((d-1:ℕ):ℝ) := by linarith

theorem vacancy_error_at_depth (hd : 2 ≤ d) (t p : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : p ∈ Set.Icc 0 1) (fixed : step t p = p)
    (N : ℕ) :
    ∀ k : ℕ, ∀ U : Set (V d), U.ncard + 4*k ≤ N → ∀ v ∉ U,
      |gkwVac t U v-p| ≤ (9/10 : ℝ)^k + 10*(2*N/(d:ℝ)) := by
  have err_nonneg : 0 ≤ 2*N/(d:ℝ) := by positivity
  intro k
  induction k with
  | zero =>
    intro U _ v _
    have unit := vacancy_mem_unit U v t ht.1
    rw [pow_zero]
    exact abs_le.mpr ⟨by linarith [unit.1,hp.2], by linarith [unit.2,hp.1]⟩
  | succ k ih =>
    intro U hU v hv
    let s := activity d t * (squares U v).card
    let e := (9/10 : ℝ)^k + 10*(2*N/(d:ℝ))
    let w := squareOrder v
    have sBound : 0 ≤ s ∧ s ≤ t ∧ t-s ≤ 2*N/(d:ℝ) :=
      partial_activity hd U v hv t ht N (by omega)
    have recEq :
        (gkwVac t U v)⁻¹ = 1+activity d t*
          ∑ F ∈ squares U v, ∏ j : Fin 3, gkwVac t (insert v U ∪ w F '' Set.Iio j) (w F j) := by
      rw [vacancy_recursion U v t ht.1 w (fun _ => squareOrder_range), ← Finset.sum_filter]
      rfl
    have bound :=
      bounds_from_products (squares U v) (gkwVac t U v)
        (fun F j => gkwVac t (insert v U ∪ w F '' Set.Iio j) (w F j))
        (activity d t) t s p e (div_nonneg ht.1 (Nat.cast_nonneg _)) sBound.1 sBound.2.1
        ht.2 hp fixed (by dsimp [e]; positivity) rfl recEq ?_
    · dsimp [e] at bound
      rw [pow_succ]
      nlinarith only [bound,sBound.2.2]
    · intro F hF j
      have square := mem_squares.mp hF
      let next := insert v U ∪ w F '' Set.Iio j
      have hNext : next.ncard + 4*k ≤ N := by
        have stepBound := add_corners_le U v (w F) j
        dsimp [next]
        omega
      have hw' := squareOrder_range square.1 square.2.1
      have injective : Function.Injective (w F) := by
        intro a b eq
        have hrange : (Set.range (w F)).ncard = 3 := by
          rw [hw', Set.ncard_sdiff_singleton_of_mem square.2.1,
            cube_square_card square.1 square.2.1]
        by_contra different
        have subset : Set.range (w F) ⊆ w F '' ((Set.univ : Set (Fin 3)) \ {a}) := by
          rintro x ⟨i,rfl⟩
          by_cases hi : i = a
          · subst i
            exact ⟨b,⟨Set.mem_univ _,by simpa using (Ne.symm different)⟩,eq.symm⟩
          · exact ⟨i,⟨Set.mem_univ _,by simpa using hi⟩,rfl⟩
        have hc := Set.ncard_le_ncard subset
        have he := Set.ncard_image_le (s := (Set.univ : Set (Fin 3)) \ {a}) (f := w F)
        rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _)] at he
        have h3 : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
        omega
      have fresh : w F j ∉ next := by
        intro mem
        change w F j ∈ insert v U ∨ w F j ∈ w F '' Set.Iio j at mem
        rcases mem with hit | ⟨i,hi,eq⟩
        · have inSquare : w F j ∈ F \ {v} := hw' ▸ Set.mem_range_self j
          rcases Set.mem_insert_iff.mp hit with eq | inU
          · exact inSquare.2 (Set.mem_singleton_iff.mpr eq)
          · exact Set.disjoint_left.mp square.2.2 inSquare.1 inU
        · exact (ne_of_lt hi) (injective eq)
      exact ⟨vacancy_mem_unit next _ t ht.1,ih next hNext _ fresh⟩

end SquarePacking
