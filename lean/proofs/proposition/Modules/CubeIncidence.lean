import LargeGeometry
import CubeEncoding

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

abbrev V := Vertex
abbrev Part (d : ℕ) := Set (V d)

noncomputable def cubes {d : ℕ} (A : Set (V d)) (r : ℕ) : Finset (Part d) :=
  Finset.univ.filter fun C => gkwCube C r ∧ C ⊆ A

noncomputable def through {d : ℕ} (A : Set (V d)) (r : ℕ) (v : V d) : Finset (Part d) :=
  (cubes A r).filter (fun C => v ∈ C)

theorem anchor_cubes {d r : ℕ} {C : Part d} {v : V d} (hC : gkwCube C r) (hv : v ∈ C) :
    ∃ S : Finset (Fin d), S.card = r ∧ C = cubeAt S v := by
  obtain ⟨S,a,hS,rfl⟩ := hC
  exact ⟨S,hS,recenter hv⟩

theorem through_bound {d : ℕ} (A : Set (V d)) (r : ℕ) (v : V d) :
    (through A r v).card ≤ d.choose r := by
  have sub : through A r v ⊆ ((Finset.univ : Finset (Fin d)).powersetCard r).image
      (fun S => cubeAt S v) := by
    intro C hc
    obtain ⟨mem,hv⟩ := Finset.mem_filter.mp hc
    have cube := (Finset.mem_filter.mp mem).2.1
    obtain ⟨S,hS,hC⟩ := anchor_cubes cube hv
    exact Finset.mem_image.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩,hC.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [Finset.card_powersetCard]))

theorem through_pair_bound {d : ℕ} (A : Set (V d)) (r : ℕ) {v w : V d} (ne : v ≠ w) :
    ((through A r v).filter (fun C => w ∈ C)).card ≤ (d-1).choose (r-1) := by
  have diff : ∃ i : Fin d, v i ≠ w i := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := diff
  have sub : (through A r v).filter (fun C => w ∈ C) ⊆
      (((Finset.univ : Finset (Fin d)).erase i).powersetCard (r-1)).image (fun S => cubeAt (insert i S) v) := by
    intro C hc
    obtain ⟨tv,hw⟩ := Finset.mem_filter.mp hc
    obtain ⟨c,hv⟩ := Finset.mem_filter.mp tv
    obtain ⟨S,hS,rep⟩ := anchor_cubes (Finset.mem_filter.mp c).2.1 hv
    have inS : i ∈ S := by
      by_contra not
      have h := rep ▸ hw
      exact hi (h i not).symm
    refine Finset.mem_image.mpr ⟨S.erase i,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.erase_subset_erase _ (Finset.subset_univ _)
    · rw [Finset.card_erase_of_mem inS,hS]
    · rw [Finset.insert_erase inS,rep]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [Finset.card_powersetCard]))

theorem edges_bound {d b : ℕ} {A : Set (V d)} (bal : gkwBalanced A b) :
    (cubes A 1).card ≤ b*d := by
  let S := (Set.toFinite (parityPart A 0)).toFinset
  have sc : S.card = b := (Set.ncard_eq_toFinset_card _).symm.trans (bal 0 (by decide))
  have sub : cubes A 1 ⊆ S.biUnion (through A 1) := by
    intro C hc
    obtain ⟨_,cube,inc⟩ := Finset.mem_filter.mp hc
    obtain ⟨T,a,hT,rep⟩ := cube
    obtain ⟨v,hv,even⟩ := cube_has_even a (Finset.card_pos.mp (by omega : 0 < T.card))
    have hv' : v ∈ C := rep.symm ▸ hv
    refine Finset.mem_biUnion.mpr ⟨v,?_,Finset.mem_filter.mpr ⟨hc,hv'⟩⟩
    have : v ∈ parityPart A 0 := ⟨inc hv',even⟩
    simpa [S] using this
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ S, d := Finset.sum_le_sum fun v _ => by simpa using through_bound A 1 v
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,sc]; rfl

end SquareCount
