import CoverageTotal
import PartitionBlocks

namespace CubeTypical

open CubePartitions Set Finset
open scoped Classical BigOperators

theorem cube_card {d r : ℕ} {B : Set (Vertex d)} (cube : gkwCube B r) :
    B.ncard = 2^r := by
  obtain ⟨S,a,sz,rfl⟩ := cube
  change (cubeAt S a).ncard = _
  rw [cube_cardinality,sz]

theorem sum_family_card {d : ℕ} {P : Parts d} (pair : P.Pairwise Disjoint) :
    (⋃₀ P).ncard = ∑ C : ↥P, C.1.ncard := by
  rw [← parity_sum,parity_sUnion_card pair,parity_sUnion_card pair,← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun C => parity_sum C.1

theorem sum_dimensions {d : ℕ} {P : Parts d}
    (hasDim : ∀ C ∈ P, ∃ r, gkwCube C r) :
    (∑ C : ↥P, C.1.ncard) =
      gkwCount P 0 + 2*gkwCount P 1 + 4*gkwCount P 2 +
        ∑ C : ↥(largeParts P), C.1.ncard := by
  let U := (Set.toFinite P).toFinset
  have U_eq (C : Set (Vertex d)) : C ∈ U ↔ C ∈ P := by simp [U]
  rw [← Finset.sum_subtype U U_eq]
  have big_eq (C : Set (Vertex d)) :
      C ∈ U.filter (fun C => ∃ r ≥ 3, gkwCube C r) ↔ C ∈ largeParts P := by
    simp only [Finset.mem_filter,U_eq]
    rfl
  rw [← Finset.sum_subtype _ big_eq,Finset.sum_filter]
  have cSum (r : ℕ) :
      (∑ C ∈ U, if gkwCube C r then (2^r:ℕ) else 0) = 2^r*gkwCount P r := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have eq : (↑(U.filter (fun C => gkwCube C r)) : Set (Set (Vertex d))) =
        {C ∈ P | gkwCube C r} := by
      ext C
      simp [U_eq]
    rw [← Set.ncard_coe_finset,eq]
    rfl
  have h0 := cSum 0
  have h1 := cSum 1
  have h2 := cSum 2
  simp only [pow_zero,one_mul] at h0
  norm_num at h1 h2
  rw [← h0,← h1,← h2,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨r,cube⟩ := hasDim C ((U_eq C).mp hC)
  have unique (j : ℕ) : gkwCube C j ↔ r = j := by
    exact ⟨SquareCount.cube_dimension_unique cube,fun h => h ▸ cube⟩
  have big : (∃ j ≥ 3, gkwCube C j) ↔ 3 ≤ r :=
    ⟨fun ⟨j,hj,h⟩ => (unique j).mp h ▸ hj,fun h => ⟨r,h,cube⟩⟩
  simp only [unique,big]
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
  rcases cases with rfl | rfl | rfl | hr
  · simpa using cube_card cube
  · simpa using cube_card cube
  · simpa using cube_card cube
  · simp [hr,show r ≠ 0 by omega,show r ≠ 1 by omega,show r ≠ 2 by omega]

theorem conservation {d : ℕ} (hd : 1 ≤ d) {D : Set ℕ} {P : Parts d}
    (valid : P ∈ gkwPartitions 2 d D Set.univ) :
    2*gkwCount P 1 + 4*gkwCount P 2 + gkwCount P 0 + gkwCovered P (Set.Ici 3) =
      2*2^(d-1) := by
  have card := sum_family_card valid.2.1
  rw [valid.2.2,SquareCount.all_ncard] at card
  rw [sum_dimensions (fun C hC => let ⟨r,_,h⟩ := valid.1 C hC; ⟨r,h⟩)] at card
  have splitCard := sum_family_card (valid.2.1.mono (fun _ h => h.1 : largeParts P ⊆ P))
  have W : gkwCovered P (Set.Ici 3) = (⋃₀ (largeParts P)).ncard := by
    unfold gkwCovered
    rw [← large_cover_eq]
    rfl
  rw [W,splitCard]
  have pow : 2^d = 2*2^(d-1) := by
    nth_rw 1 [show d = d-1+1 by omega]
    rw [pow_succ']
  omega

end CubeTypical
