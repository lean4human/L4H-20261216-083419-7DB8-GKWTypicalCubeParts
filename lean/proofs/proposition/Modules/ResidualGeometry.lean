import VacancyMoments
import BinaryFlip

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

noncomputable def neighbors (v : V d) : Finset (V d) :=
  Finset.univ.image (CubePartitions.flip v)

theorem neighbors_card (v : V d) : (neighbors v).card = d := by
  rw [neighbors, Finset.card_image_of_injective]
  · simp
  · intro i j eq
    by_contra ne
    have e := congrFun eq i
    rw [CubePartitions.flip_eq, CubePartitions.flip_ne _ ne] at e
    exact CubePartitions.rev_ne _ e

theorem mem_neighbors {u v : V d} : u ∈ neighbors v ↔ {i | u i ≠ v i}.ncard = 1 := by
  change u ∈ Finset.univ.image (CubePartitions.flip v) ↔ _
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have eq : {j | CubePartitions.flip v i j ≠ v j} = {i} := by
      ext j
      change CubePartitions.flip v i j ≠ v j ↔ j ∈ ({i} : Set (Fin d))
      simp only [Set.mem_singleton_iff]
      by_cases ji : j = i
      · subst j
        simp [CubePartitions.flip_eq,CubePartitions.rev_ne]
      · simp [CubePartitions.flip_ne _ ji,ji]
    rw [eq,Set.ncard_singleton]
  · intro h
    rw [Set.ncard_eq_toFinset_card] at h
    obtain ⟨i,eq⟩ := Finset.card_eq_one.mp h
    have shape : {j | u j ≠ v j} = {i} := by
      have coe := congrArg (fun F : Finset (Fin d) => (F : Set (Fin d))) eq
      simpa only [Set.Finite.coe_toFinset,Finset.coe_singleton] using coe
    have back : CubePartitions.flip v i = u := by
      funext j
      by_cases ji : j = i
      · subst j
        rw [CubePartitions.flip_eq]
        apply CubePartitions.rev_eq_of_ne
        have mem : i ∈ {j | u j ≠ v j} := by rw [shape]; exact Set.mem_singleton _
        exact Ne.symm mem
      · rw [CubePartitions.flip_ne _ ji]
        by_contra ne
        have mem : j ∈ {j | u j ≠ v j} := Ne.symm ne
        rw [shape] at mem
        exact ji mem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,back⟩

theorem self_not_neighbor (v : V d) : v ∉ neighbors v := by simp [mem_neighbors]

theorem vacancies_as_card (vertices : Finset (V d)) (B : Packing d) :
    vacancyCount vertices B = ((vertices.filter fun v => v ∈ clear B).card : ℝ) := by
  unfold vacancyCount
  have eq : (∑ _ ∈ vertices.filter (fun v => v ∈ clear B), (1 : ℝ)) =
      ((vertices.filter fun v => v ∈ clear B).card : ℝ) := by simp
  rw [← eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  simp [jointInd,Set.singleton_subset_iff]

end SquarePacking
