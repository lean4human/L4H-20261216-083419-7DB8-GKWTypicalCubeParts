import MatchingParts

namespace SquarePacking

open Finset Set
open scoped Classical

variable {d b : ℕ} {B : Packing d}

def edgeParts (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : Packing d :=
  partEdge L R '' (S : Set (Fin b × Fin b))

def matched (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : Set (V d) :=
  ⋃₀ edgeParts L R S

def finish (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : Packing d :=
  B ∪ edgeParts L R S ∪ (fun v : V d => ({v} : Set (V d))) '' (clear B \ matched L R S)

theorem matched_subset (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (S : Finset (Fin b × Fin b)) : matched L R S ⊆ clear B := by
  intro v hv
  obtain ⟨F,⟨e,_,rfl⟩,h⟩ := Set.mem_sUnion.mp hv
  exact partEdge_clear L R e h

theorem finish_partition (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    {S : Finset (Fin b × Fin b)} (valid : gkwPack ∅ B)
    (hSE : S ⊆ residualEdges B L R) (matchS : NearPerfect.isMatching S) :
    finish L R S ∈ gkwPartitions 2 d {0,1,2} Set.univ := by
  refine ⟨?_,?_,?_⟩
  · intro F hf
    rcases hf with (hB | hE) | hP
    · exact ⟨2,by simp,(valid.2 F hB).1⟩
    · obtain ⟨e,he,rfl⟩ := hE
      exact ⟨1,by simp,pair_is_cube (Finset.mem_filter.mp (hSE he)).2⟩
    · obtain ⟨v,_,rfl⟩ := hP
      exact ⟨0,by simp,singleton_is_cube v⟩
  · intro F hf G hg ne
    have leftRight {F G : Set (V d)} (f : F ∈ B) (g : G ⊆ clear B) : Disjoint F G :=
      Set.disjoint_left.mpr fun v hv hw => g hw (Set.mem_sUnion_of_mem hv f)
    have edgePoint {F G : Set (V d)} (f : F ∈ edgeParts L R S)
        (g : G ∈ (fun v : V d => ({v} : Set (V d))) '' (clear B \ matched L R S)) :
        Disjoint F G := by
      obtain ⟨v,hn,rfl⟩ := g
      apply Set.disjoint_left.mpr
      intro w hw he
      have eq := Set.mem_singleton_iff.mp he
      subst w
      exact hn.2 (Set.mem_sUnion_of_mem hw f)
    have edges {F G : Set (V d)} (f : F ∈ edgeParts L R S) (g : G ∈ edgeParts L R S)
        (ne : F ≠ G) : Disjoint F G := by
      obtain ⟨e,he,rfl⟩ := f
      obtain ⟨f,hf,rfl⟩ := g
      exact partEdge_disjoint L R matchS he hf (fun e => ne (congrArg (partEdge L R) e))
    have edgeClear {F : Set (V d)} (f : F ∈ edgeParts L R S) : F ⊆ clear B := by
      obtain ⟨e,_,rfl⟩ := f
      exact partEdge_clear L R e
    have pointClear {F : Set (V d)}
        (f : F ∈ (fun v : V d => ({v} : Set (V d))) '' (clear B \ matched L R S)) : F ⊆ clear B := by
      obtain ⟨v,hv,rfl⟩ := f
      exact Set.singleton_subset_iff.mpr hv.1
    rcases hf with (f | f) | f <;> rcases hg with (g | g) | g
    · exact valid.1 f g ne
    · exact leftRight f (edgeClear g)
    · exact leftRight f (pointClear g)
    · exact (leftRight g (edgeClear f)).symm
    · exact edges f g ne
    · exact edgePoint f g
    · exact (leftRight g (pointClear f)).symm
    · exact (edgePoint g f).symm
    · obtain ⟨u,_,rfl⟩ := f
      obtain ⟨v,_,rfl⟩ := g
      exact Set.disjoint_left.mpr fun x hx hy =>
        ne (congrArg (fun k : V d => ({k} : Set (V d)))
          ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)))
  · ext v
    simp only [Set.mem_univ,iff_true]
    by_cases h : v ∈ clear B
    · by_cases m : v ∈ matched L R S
      · obtain ⟨F,mem,atF⟩ := Set.mem_sUnion.mp m
        exact Set.mem_sUnion_of_mem atF (Or.inl (Or.inr mem))
      · exact Set.mem_sUnion_of_mem (Set.mem_singleton v) (Or.inr ⟨v,⟨h,m⟩,rfl⟩)
    · have past : v ∈ ⋃₀ B := by simpa [clear] using h
      obtain ⟨F,mem,atF⟩ := Set.mem_sUnion.mp past
      exact Set.mem_sUnion_of_mem atF (Or.inl (Or.inl mem))

end SquarePacking
