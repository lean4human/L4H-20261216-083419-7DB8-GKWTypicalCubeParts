import PartitionDeletion

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

private theorem range_three {α : Type*} (w : Fin 3 → α) :
    Set.range w = {w 0, w 1, w 2} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem vacancy_telescopes (U F : Set (V d)) (v : V d) (t : ℝ) (ht : 0 ≤ t)
    (w : Fin 3 → V d) (inF : v ∈ F) (hw : Set.range w = F \ {v}) :
    (∏ j : Fin 3, gkwVac t (insert v U ∪ w '' Set.Iio j) (w j)) =
      gkwI (U ∪ F) t / gkwI (insert v U) t := by
  have i0 : Set.Iio (0 : Fin 3) = ∅ := by
    ext i
    fin_cases i <;> decide
  have i1 : Set.Iio (1 : Fin 3) = {0} := by
    ext i
    fin_cases i <;> decide
  have i2 : Set.Iio (2 : Fin 3) = {0,1} := by
    ext i
    fin_cases i <;> decide
  have corners : F = insert v (Set.range w) := by
    rw [hw, Set.insert_sdiff_singleton, Set.insert_eq_of_mem inF]
  let A := insert v U
  have h1 : A ∪ {w 0} = insert (w 0) A := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have h2 : A ∪ {w 0,w 1} = insert (w 1) (insert (w 0) A) := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have h3 : insert (w 2) (insert (w 1) (insert (w 0) A)) = U ∪ F := by
    rw [corners, range_three]
    ext x
    simp only [A, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have imageTwo : w '' ({0,1} : Set (Fin 3)) = {w 0,w 1} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
  rw [Fin.prod_univ_three, i0, i1, i2,
    Set.image_empty, Set.union_empty, Set.image_singleton, imageTwo]
  change gkwVac t A (w 0) * gkwVac t (A ∪ {w 0}) (w 1) *
      gkwVac t (A ∪ {w 0,w 1}) (w 2) = _
  rw [h1, h2]
  simp only [gkwVac, h3]
  have n0 := (partition_positive A t ht).ne'
  have n1 := (partition_positive (insert (w 0) A) t ht).ne'
  have n2 := (partition_positive (insert (w 1) (insert (w 0) A)) t ht).ne'
  change (gkwI (insert (w 0) A) t / gkwI A t) *
    (gkwI (insert (w 1) (insert (w 0) A)) t / gkwI (insert (w 0) A) t) *
    (gkwI (U ∪ F) t / gkwI (insert (w 1) (insert (w 0) A)) t) =
    gkwI (U ∪ F) t / gkwI A t
  field_simp

theorem vacancy_recursion (U : Set (V d)) (v : V d) (t : ℝ) (ht : 0 ≤ t)
    (w : Set (V d) → Fin 3 → V d)
    (hw : ∀ F, gkwCube F 2 → v ∈ F → Set.range (w F) = F \ {v}) :
    (gkwVac t U v)⁻¹ = 1 + activity d t *
      ∑ F : Set (V d), if around U v F then
        ∏ j : Fin 3, gkwVac t (insert v U ∪ w F '' Set.Iio j) (w F j) else 0 := by
  rw [gkwVac, inv_div, partition_deletion U v t, add_div,
    div_self (partition_positive (insert v U) t ht).ne', add_right_inj,
    Finset.sum_div, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro F hp
  have square := mem_squares.mp hp
  rw [vacancy_telescopes U F v t ht (w F) square.2.1 (hw F square.1 square.2.1),
    mul_div_assoc]

end SquarePacking
