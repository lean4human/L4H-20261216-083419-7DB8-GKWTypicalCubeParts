import CubeIncidence

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d : ℕ} {A : Set (V d)}

noncomputable def edgePairs (A : Set (V d)) : Finset (Finset (Part d)) :=
  ((cubes A 1).powersetCard 2).filter fun P => (↑P : Set (Part d)).Pairwise Disjoint

theorem pair_shape {P : Finset (Part d)} (h : P ∈ edgePairs A) :
    ∃ e f, e ∈ cubes A 1 ∧ f ∈ cubes A 1 ∧ e ≠ f ∧ Disjoint e f ∧ P = {e,f} := by
  obtain ⟨h,dis⟩ := Finset.mem_filter.mp h
  obtain ⟨sub,two⟩ := Finset.mem_powersetCard.mp h
  obtain ⟨e,f,ne,rfl⟩ := Finset.card_eq_two.mp two
  have he : e ∈ ({e,f} : Finset _) := by simp
  have hf : f ∈ ({e,f} : Finset _) := by simp
  exact ⟨e,f,sub he,sub hf,ne,dis he hf ne,rfl⟩

theorem pair_mem {e f : Part d} (he : e ∈ cubes A 1) (hf : f ∈ cubes A 1)
    (ne : e ≠ f) (dis : Disjoint e f) : ({e,f} : Finset _) ∈ edgePairs A := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,?_⟩
  · intro C hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> assumption
  · intro C hC D hD hne
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · contradiction
    · exact dis
    · exact dis.symm
    · contradiction

def support (P : Finset (Part d)) : Set (V d) := ⋃₀ (↑P : Set (Part d))

theorem support_pair (e f : Part d) : support {e,f} = e ∪ f := by
  ext v
  simp [support]

theorem support_pair_card {P : Finset (Part d)} (h : P ∈ edgePairs A) :
    (support P).ncard = 4 := by
  obtain ⟨e,f,he,hf,_,dis,rfl⟩ := pair_shape h
  have p (B : Part d) (hB : B ∈ cubes A 1) : B.ncard = 2 := by
    obtain ⟨S,a,hS,rfl⟩ := (Finset.mem_filter.mp hB).2.1
    change (cubeAt S a).ncard = 2
    rw [cube_cardinality,hS]
    rfl
  rw [support_pair,Set.ncard_union_eq dis,p e he,p f hf]

theorem support_pair_subset {P : Finset (Part d)} (h : P ∈ edgePairs A) :
    support P ⊆ A := by
  obtain ⟨e,f,he,hf,_,_,rfl⟩ := pair_shape h
  rw [support_pair]
  exact Set.union_subset ((Finset.mem_filter.mp he).2.2) ((Finset.mem_filter.mp hf).2.2)

abbrev labels (A : Set (V d)) (k : ℕ) :=
  (↥(edgePairs A)) ⊕ (↥(cubes A 2) × Fin k)

noncomputable def labelSupport (A : Set (V d)) {k : ℕ} : labels A k → Set (V d)
  | Sum.inl P => support P.1
  | Sum.inr (C,_) => C.1

theorem label_sub (A : Set (V d)) {k : ℕ} (L : labels A k) :
    labelSupport A L ⊆ A := by
  rcases L with P | ⟨C,i⟩
  · exact support_pair_subset P.2
  · exact (Finset.mem_filter.mp C.2).2.2

theorem label_card (A : Set (V d)) {k : ℕ} (L : labels A k) :
    (labelSupport A L).ncard = 4 := by
  rcases L with P | ⟨C,i⟩
  · exact support_pair_card P.2
  · obtain ⟨S,a,hS,rep⟩ := (Finset.mem_filter.mp C.2).2.1
    change C.1.ncard = 4
    have shape : C.1 = cubeAt S a := rep
    rw [shape,cube_cardinality,hS]
    rfl

end SquareCount
