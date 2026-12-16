import ResidualCounts

namespace SquarePacking

open Finset Set CubePartitions
open scoped Classical

variable {d : ℕ}

def onSide (S : Set (V d)) (j : ℕ) : Set (V d) :=
  {v ∈ S | gkwSide v = j}

theorem side_complement (S : Set (V d)) (j : ℕ) :
    onSide Sᶜ j = onSide Set.univ j \ onSide S j := by
  ext v
  simp only [onSide, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ, true_and]
  tauto

theorem square_sides {F : Set (V d)} (hF : gkwCube F 2) :
    (onSide F 0).ncard = 2 ∧ (onSide F 1).ncard = 2 := by
  obtain ⟨S,a,hc,hF'⟩ := hF
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have he : ∀ v : V d, v ∈ onSide F 0 ↔ flip v i ∈ onSide F 1 := by
    intro v
    have mem : v ∈ F ↔ flip v i ∈ F := by
      rw [hF']
      constructor
      · intro hv
        exact flip_mem_cube hv hi
      · intro hv
        have h := flip_mem_cube hv hi
        have eq : flip (flip v i) i = v := flip_involutive i v
        exact eq ▸ h
    have different := side_flip v i
    have b := side_lt_two v
    have b' := side_lt_two (flip v i)
    change (v ∈ F ∧ gkwSide v = 0) ↔ (flip v i ∈ F ∧ gkwSide (flip v i) = 1)
    rw [← mem]
    have p : gkwSide v = 0 ↔ gkwSide (flip v i) = 1 := by omega
    rw [p]
  let invol : V d ≃ V d := ⟨(flip · i),(flip · i),flip_involutive i,flip_involutive i⟩
  have eq : (onSide F 0).ncard = (onSide F 1).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquiv invol he)
  have parts : onSide F 0 ∪ onSide F 1 = F := by
    ext v
    change (v ∈ F ∧ gkwSide v = 0) ∨ (v ∈ F ∧ gkwSide v = 1) ↔ v ∈ F
    have b := side_lt_two v
    have side : gkwSide v = 0 ∨ gkwSide v = 1 := by omega
    tauto
  have dis : Disjoint (onSide F 0) (onSide F 1) := Set.disjoint_left.mpr (by rintro _ ⟨_,e⟩ ⟨_,o⟩; omega)
  have plus := Set.ncard_union_eq dis
  have cnt := cube_square_card (F := F) (v := a) ⟨S,a,hc,hF'⟩
    (hF'.symm ▸ (fun _ _ => rfl))
  rw [parts,cnt] at plus
  omega

theorem both_sides_univ (hd : 1 ≤ d) (j : ℕ) (hj : j < 2) :
    (onSide (Set.univ : Set (V d)) j).ncard = 2^(d-1) := by
  let i : Fin d := ⟨0,by omega⟩
  let invol : V d ≃ V d := ⟨(flip · i),(flip · i),flip_involutive i,flip_involutive i⟩
  have he : ∀ v : V d, v ∈ onSide (Set.univ : Set (V d)) 0 ↔
      invol v ∈ onSide (Set.univ : Set (V d)) 1 := by
    intro v
    change (v ∈ Set.univ ∧ gkwSide v = 0) ↔ (flip v i ∈ Set.univ ∧ gkwSide (flip v i) = 1)
    simp only [Set.mem_univ,true_and]
    have a := side_lt_two v
    have b := side_lt_two (flip v i)
    have e := side_flip v i
    omega
  have eq : (onSide (Set.univ : Set (V d)) 0).ncard = (onSide (Set.univ : Set (V d)) 1).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquiv invol he)
  have un : onSide (Set.univ : Set (V d)) 0 ∪ onSide Set.univ 1 = Set.univ := by
    ext v
    have b := side_lt_two v
    simp only [onSide,Set.mem_ofPred_eq,Set.mem_union,Set.mem_univ,true_and,iff_true]
    omega
  have dis : Disjoint (onSide (Set.univ : Set (V d)) 0) (onSide Set.univ 1) :=
    Set.disjoint_left.mpr (by rintro _ ⟨_,e⟩ ⟨_,o⟩; omega)
  have total := Set.ncard_union_eq dis
  rw [un, Set.ncard_univ] at total
  have full : Nat.card (V d) = 2^d := by simp [V,GKWPoint,Nat.card_eq_fintype_card]
  have power : 2^d = 2^(d-1)*2 := by
    nth_rw 1 [show d = (d-1)+1 by omega]
    exact Nat.pow_succ _ _
  rw [full,power] at total
  have cas : j = 0 ∨ j = 1 := by omega
  rcases cas with rfl | rfl <;> omega

theorem residual_balanced (B : Packing d) (valid : gkwPack ∅ B) (hd : 1 ≤ d) :
    gkwBalanced (clear B) (2^(d-1) - 2*B.ncard) := by
  intro j hj
  change (onSide (clear B) j).ncard = _
  let s := (Set.toFinite B).toFinset
  let f := fun F : Set (V d) => (Set.toFinite (onSide F j)).toFinset
  have union : (↑(s.biUnion f) : Set (V d)) = onSide (⋃₀ B) j := by
    ext v
    constructor
    · intro h
      obtain ⟨F,hF,hv⟩ := Finset.mem_biUnion.mp h
      have hv' : v ∈ onSide F j := (Set.Finite.mem_toFinset (Set.toFinite (onSide F j))).mp hv
      obtain ⟨member,side⟩ := hv'
      exact ⟨Set.mem_sUnion_of_mem member ((Set.Finite.mem_toFinset _).mp hF),side⟩
    · rintro ⟨h,side⟩
      obtain ⟨F,hF,hv⟩ := Set.mem_sUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨F,(Set.Finite.mem_toFinset _).mpr hF,
        (Set.Finite.mem_toFinset _).mpr ⟨hv,side⟩⟩
  have pairwise : (↑s : Set (Set (V d))).PairwiseDisjoint f := by
    intro F hF G hG ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Set.disjoint_left.mp
      (valid.1 ((Set.Finite.mem_toFinset _).mp hF) ((Set.Finite.mem_toFinset _).mp hG) ne)
      ((Set.Finite.mem_toFinset _).mp hv).1 ((Set.Finite.mem_toFinset _).mp hw).1
  have covers : (onSide (⋃₀ B) j).ncard = B.ncard*2 := by
    rw [← union,Set.ncard_coe_finset,Finset.card_biUnion pairwise]
    have every (F) (hF : F ∈ s) : (f F).card = 2 := by
      rw [← Set.ncard_eq_toFinset_card]
      have sides := square_sides (valid.2 F ((Set.Finite.mem_toFinset _).mp hF)).1
      have c : j = 0 ∨ j = 1 := by omega
      rcases c with rfl | rfl
      · exact sides.1
      · exact sides.2
    rw [Finset.sum_congr rfl every,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Set.ncard_eq_toFinset_card]
  rw [clear,side_complement,Set.ncard_sdiff]
  · rw [both_sides_univ hd j hj, covers, Nat.mul_comm 2]
  · intro v h
    exact ⟨Set.mem_univ _,h.2⟩

end SquarePacking
