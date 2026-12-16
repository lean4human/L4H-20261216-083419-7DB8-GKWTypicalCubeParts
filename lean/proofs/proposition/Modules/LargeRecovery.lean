import LargeEncoding

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ}

theorem records_recover_directions {Q : Parts d}
    {large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r} (pairwise : Q.Pairwise Disjoint)
    (C : ↥Q) {S : Finset (Fin d)} (shape : C.1 = cubeAt S (anchor large C))
    (i : Fin d) :
    (flip (anchor large C) i,i) ∈ allRecords Q large ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨D,_,hD⟩ := Finset.mem_biUnion.mp h
    have hi := (Finset.mem_filter.mp hD).2
    have anchor_eq : anchor large C = anchor large D := (flip_involutive i).injective hi.1
    have eq : C = D := by
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (pairwise C.2 D.2 ne) (anchor_mem large C).1
        (anchor_eq.symm ▸ (anchor_mem large D).1)
    subst D
    exact ((records_description large C shape _ _).mp hD).2
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,
      (records_description large C shape _ _).mpr ⟨rfl,hi⟩⟩

theorem records_contain_part {Q R : Parts d}
    {largeQ : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r}
    {largeR : ∀ C ∈ R, ∃ r ≥ 3, gkwCube C r}
    (pairQ : Q.Pairwise Disjoint) (pairR : R.Pairwise Disjoint)
    (eq : allRecords Q largeQ = allRecords R largeR) : Q ⊆ R := by
  intro C hc
  let c : ↥Q := ⟨C,hc⟩
  obtain ⟨S,hS,shape⟩ := shape_with_anchor largeQ c
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hQ := (records_recover_directions pairQ c shape i).mpr hi
  obtain ⟨e,_,eqFlip⟩ := allRecords_mem (eq ▸ hQ)
  have anchor_eq : anchor largeQ c = anchor largeR e :=
    (flip_involutive i).injective eqFlip
  obtain ⟨T,_,shape'⟩ := shape_with_anchor largeR e
  have free : S = T := by
    ext j
    rw [← records_recover_directions pairQ c shape, eq, anchor_eq,
      records_recover_directions pairR e shape']
  have matched : c.1 = e.1 := by rw [shape,shape',free,anchor_eq]
  change c.1 ∈ R
  rw [matched]
  exact e.2

theorem records_injective {Q R : Parts d}
    {largeQ : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r}
    {largeR : ∀ C ∈ R, ∃ r ≥ 3, gkwCube C r}
    (pairQ : Q.Pairwise Disjoint) (pairR : R.Pairwise Disjoint)
    (eq : allRecords Q largeQ = allRecords R largeR) : Q = R :=
  Set.Subset.antisymm (records_contain_part pairQ pairR eq)
    (records_contain_part pairR pairQ eq.symm)

theorem parity_sUnion_card {Q : Parts d} (pair : Q.Pairwise Disjoint) (j : ℕ) :
    (parityPart (⋃₀ Q) j).ncard =
      ∑ C : ↥Q, (parityPart C.1 j).ncard := by
  let toFin (C : ↥Q) := (Set.toFinite (parityPart C.1 j)).toFinset
  have pair' : (↑(Finset.univ : Finset ↥Q) : Set ↥Q).PairwiseDisjoint toFin := by
    intro X _ Y _ ne
    apply Finset.disjoint_left.mpr
    intro v hx hy
    have hx' : v ∈ parityPart X.1 j := by simpa [toFin] using hx
    have hy' : v ∈ parityPart Y.1 j := by simpa [toFin] using hy
    exact Set.disjoint_left.mp (pair X.2 Y.2 (fun h => ne (Subtype.ext h))) hx'.1 hy'.1
  have u : ((Finset.univ.biUnion toFin : Finset (Vertex d)) : Set (Vertex d)) =
      parityPart (⋃₀ Q) j := by
    ext v
    change v ∈ Finset.univ.biUnion toFin ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, toFin, Set.Finite.mem_toFinset]
    change (∃ C : ↥Q, v ∈ C.1 ∧ gkwSide v = j) ↔ (v ∈ ⋃₀ Q ∧ gkwSide v = j)
    constructor
    · rintro ⟨C,hC,side⟩
      exact ⟨Set.mem_sUnion_of_mem hC C.2,side⟩
    · rintro ⟨h,side⟩
      obtain ⟨C,hC,hit⟩ := Set.mem_sUnion.mp h
      exact ⟨⟨C,hC⟩,hit,side⟩
  rw [← u,Set.ncard_coe_finset,Finset.card_biUnion pair']
  exact Finset.sum_congr rfl (fun C _ => (Set.ncard_eq_toFinset_card _).symm)

theorem records_size {Q : Parts d} (pair : Q.Pairwise Disjoint)
    {large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r} :
    4*(allRecords Q large).card ≤ 3*(parityPart (⋃₀ Q) 0).ncard := by
  have pair' : (↑(Finset.univ : Finset ↥Q) : Set ↥Q).PairwiseDisjoint (coordinateRecords large) := by
    intro X _ Y _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨v,i⟩ hx hy
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.2
    exact Set.disjoint_left.mp (pair X.2 Y.2 (fun h => ne (Subtype.ext h))) hx' hy'
  rw [allRecords,Finset.card_biUnion pair',parity_sUnion_card pair,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C _
  obtain ⟨S,hS,shape⟩ := shape_with_anchor large C
  have balanced := parity_cube (r := S.card) (by omega) ⟨S,anchor large C,rfl,shape⟩
  rw [records_card large C shape,show (parityPart C.1 0).ncard = 2^(S.card-1) from balanced 0 (by decide)]
  exact dim_le_parity_card hS

end CubePartitions
