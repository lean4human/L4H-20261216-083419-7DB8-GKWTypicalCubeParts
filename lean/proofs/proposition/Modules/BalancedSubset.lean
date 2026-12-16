import CubeCounts
import LargeGeometry

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

theorem balanced_index {d : ℕ} {A : Set (Vertex d)} {P : Set (Set (Vertex d))}
    (p : P ∈ gkwPartitions 2 d {1,2} A) :
    ∃ b, gkwBalanced A b := by
  let U := (Set.toFinite P).toFinset
  let side (j : ℕ) (B : Set (Vertex d)) := (Set.toFinite (parityPart B j)).toFinset
  have card_side (j : ℕ) :
      (parityPart A j).ncard = ∑ C ∈ U, (parityPart C j).ncard := by
    have pair : (↑U : Set (Set (Vertex d))).PairwiseDisjoint (side j) := by
      intro C hC D hD ne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have cx : x ∈ parityPart C j := by simpa [side] using hx
      have dx : x ∈ parityPart D j := by simpa [side] using hy
      have hC' : C ∈ P := by simpa [U] using hC
      have hD' : D ∈ P := by simpa [U] using hD
      exact Set.disjoint_left.mp (p.2.1 hC' hD' ne) cx.1 dx.1
    have eq : (↑(U.biUnion (side j)) : Set (Vertex d)) = parityPart A j := by
      ext v
      simp only [Finset.mem_coe,Finset.mem_biUnion,U,side,Set.Finite.mem_toFinset]
      change (∃ C ∈ P, v ∈ C ∧ gkwSide v = j) ↔ v ∈ A ∧ gkwSide v = j
      constructor
      · rintro ⟨C,hC,hv,hj⟩
        exact ⟨p.2.2 ▸ Set.mem_sUnion_of_mem hv hC,hj⟩
      · rintro ⟨hv,hj⟩
        obtain ⟨C,hC,hit⟩ := Set.mem_sUnion.mp (p.2.2.symm ▸ hv)
        exact ⟨C,hC,hit,hj⟩
    rw [← eq, Set.ncard_coe_finset, Finset.card_biUnion pair]
    exact Finset.sum_congr rfl (fun _ _ => (Set.ncard_eq_toFinset_card _).symm)
  refine ⟨(parityPart A 0).ncard,fun j hj => ?_⟩
  change (parityPart A j).ncard = _
  rw [card_side j,card_side 0]
  apply Finset.sum_congr rfl
  intro C hC
  have hC' : C ∈ P := by simpa [U] using hC
  obtain ⟨r,hr,cube⟩ := p.1 C hC'
  have options : r = 1 ∨ r = 2 := by simpa using hr
  have pos : 0 < r := by omega
  exact (parity_cube pos cube j hj).trans (parity_cube pos cube 0 (by decide)).symm

theorem total_of_balanced {d b : ℕ} {A : Set (Vertex d)} (bal : gkwBalanced A b) :
    A.ncard = 2*b := by
  rw [← parity_sum A]
  have even : (parityPart A 0).ncard = b := bal 0 (by decide)
  have odd : (parityPart A 1).ncard = b := bal 1 (by decide)
  rw [even,odd]
  omega

theorem balanced_le_N {d b : ℕ} (hd : 1 ≤ d) {A : Set (Vertex d)} (bal : gkwBalanced A b) :
    (b:ℝ) ≤ gkwN d := by
  have h : (parityPart A 0).ncard ≤ (parityPart (Set.univ : Set (Vertex d)) 0).ncard :=
    Set.ncard_le_ncard (fun _ hv => ⟨Set.mem_univ _,hv.2⟩)
  have card : (parityPart A 0).ncard = b := bal 0 (by decide)
  rw [card] at h
  unfold gkwN
  exact_mod_cast h.trans_eq (cube_even_count hd)

theorem all_ncard {d : ℕ} : ((Set.univ : Set (Vertex d))).ncard = 2^d := by
  simp [Set.ncard_univ,Nat.card_eq_fintype_card,Vertex,GKWPoint]

theorem at_most_twice_N {d : ℕ} (hd : 1 ≤ d) (A : Set (Vertex d)) :
    (A.ncard:ℝ) ≤ 2*gkwN d := by
  have h := Set.ncard_le_ncard (Set.subset_univ A)
  rw [all_ncard] at h
  have id : 2^d = 2*2^(d-1) := by
    nth_rw 1 [show d = (d-1)+1 by omega]
    rw [pow_succ']
  rw [id] at h
  unfold gkwN
  exact_mod_cast h

end SquareCount
