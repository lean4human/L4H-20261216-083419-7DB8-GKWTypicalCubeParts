import FinishedPartition

namespace SquarePacking

open Finset Set
open scoped Classical

variable {d b : ℕ} {B : Packing d}

theorem square_member_card (hB : gkwPack ∅ B) {F : Set (V d)} (hF : F ∈ B) : F.ncard = 4 := by
  obtain ⟨S,v,sz,eq⟩ := (hB.2 F hF).1
  exact cube_square_card ⟨S,v,sz,eq⟩ (by rw [eq]; exact fun _ _ => rfl)

theorem finish_square_parts (hB : gkwPack ∅ B)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : {F ∈ finish L R S | F.ncard = 4} = B := by
  ext F
  constructor
  · rintro ⟨(inB | e) | s, sz⟩
    · exact inB
    · obtain ⟨e,_,rfl⟩ := e
      rw [partEdge_ncard] at sz
      omega
    · obtain ⟨v,_,rfl⟩ := s
      rw [Set.ncard_singleton] at sz
      omega
  · intro h
    exact ⟨Or.inl (Or.inl h),square_member_card hB h⟩

theorem finish_edge_parts (hB : gkwPack ∅ B)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : {F ∈ finish L R S | F.ncard = 2} = edgeParts L R S := by
  ext F
  constructor
  · rintro ⟨(inB | e) | s, sz⟩
    · have h := square_member_card hB inB
      omega
    · exact e
    · obtain ⟨v,_,rfl⟩ := s
      rw [Set.ncard_singleton] at sz
      omega
  · rintro ⟨e,he,rfl⟩
    exact ⟨Or.inl (Or.inr ⟨e,he,rfl⟩), partEdge_ncard L R e⟩

theorem finish_singletons (hB : gkwPack ∅ B)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) (v : V d) :
    ({v} : Set (V d)) ∈ finish L R S ↔ v ∈ clear B \ matched L R S := by
  constructor
  · rintro ((inB | e) | s)
    · have h := square_member_card hB inB
      rw [Set.ncard_singleton] at h
      omega
    · obtain ⟨e,_,eq⟩ := e
      have sz := partEdge_ncard L R e
      rw [eq,Set.ncard_singleton] at sz
      omega
    · obtain ⟨u,hu,eq⟩ := s
      exact (Set.singleton_injective eq) ▸ hu
  · intro h
    exact Or.inr ⟨v,h,rfl⟩

theorem matched_sides (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) (matchS : NearPerfect.isMatching S) :
    (onSide (matched L R S) 0).ncard = S.card ∧ (onSide (matched L R S) 1).ncard = S.card := by
  have leftEq : onSide (matched L R S) 0 = (fun e : Fin b × Fin b => (L e.1 : V d)) '' (S : Set _) := by
    ext v
    constructor
    · rintro ⟨mem,side⟩
      obtain ⟨F,⟨e,he,rfl⟩,here⟩ := Set.mem_sUnion.mp mem
      rcases Set.mem_insert_iff.mp here with h | h
      · exact ⟨e,he,h.symm⟩
      · have eq := Set.mem_singleton_iff.mp h
        have other := (R e.2).2.2
        rw [eq,other] at side
        omega
    · rintro ⟨e,he,rfl⟩
      exact ⟨Set.mem_sUnion_of_mem (Set.mem_insert _ _) ⟨e,he,rfl⟩,(L e.1).2.2⟩
  have rightEq : onSide (matched L R S) 1 = (fun e : Fin b × Fin b => (R e.2 : V d)) '' (S : Set _) := by
    ext v
    constructor
    · rintro ⟨mem,side⟩
      obtain ⟨F,⟨e,he,rfl⟩,here⟩ := Set.mem_sUnion.mp mem
      rcases Set.mem_insert_iff.mp here with h | h
      · have other := (L e.1).2.2
        rw [h,other] at side
        omega
      · exact ⟨e,he,(Set.mem_singleton_iff.mp h).symm⟩
    · rintro ⟨e,he,rfl⟩
      exact ⟨Set.mem_sUnion_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ⟨e,he,rfl⟩,(R e.2).2.2⟩
  rw [leftEq,rightEq, ← Finset.coe_image, ← Finset.coe_image,
    Set.ncard_coe_finset,Set.ncard_coe_finset]
  constructor
  · exact Finset.card_image_of_injOn (fun e he f hf eq => matchS e he f hf
      (Or.inl (L.injective (Subtype.ext eq))))
  · exact Finset.card_image_of_injOn (fun e he f hf eq => matchS e he f hf
      (Or.inr (R.injective (Subtype.ext eq))))

theorem singleton_count (hB : gkwPack ∅ B)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) (matchS : NearPerfect.isMatching S)
    (j : ℕ) (hj : j < 2) :
    {v : V d | {v} ∈ finish L R S ∧ gkwSide v = j}.ncard = b-S.card := by
  have bounds : (onSide (clear B) 0).ncard = b ∧ (onSide (clear B) 1).ncard = b := by
    simp only [← Set.fintypeCard_eq_ncard]
    exact ⟨(Fintype.card_congr L).symm.trans (Fintype.card_fin _),
      (Fintype.card_congr R).symm.trans (Fintype.card_fin _)⟩
  have sf := matched_sides L R S matchS
  have h : {v : V d | {v} ∈ finish L R S ∧ gkwSide v = j} =
      onSide (clear B) j \ onSide (matched L R S) j := by
    ext v
    change (({v} : Set (V d)) ∈ finish L R S ∧ gkwSide v = j) ↔ _
    rw [finish_singletons hB]
    change ((v ∈ clear B ∧ v ∉ matched L R S) ∧ gkwSide v = j) ↔
      (v ∈ clear B ∧ gkwSide v = j) ∧ ¬(v ∈ matched L R S ∧ gkwSide v = j)
    tauto
  have sub : onSide (matched L R S) j ⊆ onSide (clear B) j := by
    rintro v ⟨hm,hs⟩
    exact ⟨matched_subset L R S hm,hs⟩
  rw [h,Set.ncard_sdiff sub]
  have cas : j = 0 ∨ j = 1 := by omega
  rcases cas with rfl | rfl
  · rw [bounds.1,sf.1]
  · rw [bounds.2,sf.2]

end SquarePacking
