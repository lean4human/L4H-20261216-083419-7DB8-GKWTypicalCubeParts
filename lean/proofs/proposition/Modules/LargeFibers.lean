import CompanionDefinitions
import LargeCount

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d T : ℕ}

def CountingFamily (d T : ℕ) : Set (Parts d) :=
  {P ∈ gkwPartitions 2 d Set.univ Set.univ | gkwBalanced (⋃₀ (largeParts P)) T}

theorem large_cover_eq (P : Parts d) :
    {v | ∃ B ∈ P, v ∈ B ∧ ∃ r ≥ 3, gkwCube B r} = ⋃₀ (largeParts P) := by
  ext v
  change (∃ B, B ∈ P ∧ v ∈ B ∧ ∃ r ≥ 3, gkwCube B r) ↔ _
  simp only [Set.mem_sUnion,largeParts,Set.mem_ofPred_eq]
  tauto

theorem counting_target (d T : ℕ) : gkwFT d T = ((CountingFamily d T).ncard : ℝ) := by
  unfold gkwFT CountingFamily
  simp only [large_cover_eq]

def remainder {d : ℕ} (Q : Parts d) : Set (Vertex d) := (⋃₀ Q)ᶜ

theorem remainder_valid {P : Parts d} (hP : P ∈ gkwPartitions 2 d Set.univ Set.univ) :
    P \ largeParts P ∈ gkwPartitions 2 d {0,1,2} (remainder (largeParts P)) := by
  refine ⟨?_,hP.2.1.mono Set.sdiff_subset,?_⟩
  · intro C hC
    obtain ⟨r,_,hr⟩ := hP.1 C hC.1
    have small : r < 3 := by
      by_contra not
      exact hC.2 ⟨hC.1,r,by omega,hr⟩
    have belong : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    exact ⟨r,by simpa using belong,hr⟩
  · ext v
    constructor
    · rintro ⟨B,hB,hv⟩ h
      obtain ⟨C,hC,hit⟩ := Set.mem_sUnion.mp h
      have ne : B ≠ C := fun eq => hB.2 (eq ▸ hC)
      exact Set.disjoint_left.mp (hP.2.1 hB.1 hC.1 ne) hv hit
    · intro hv
      have inAll : v ∈ ⋃₀ P := hP.2.2.symm ▸ Set.mem_univ v
      obtain ⟨B,hB,hit⟩ := Set.mem_sUnion.mp inAll
      have small : B ∉ largeParts P := fun h => hv (Set.mem_sUnion_of_mem hit h)
      exact Set.mem_sUnion_of_mem hit ⟨hB,small⟩

theorem remainder_card (d T : ℕ) (hd : 1 ≤ d) {Q : Parts d}
    (bal : gkwBalanced (⋃₀ Q) T) :
    (remainder Q).ncard = 2*(2^(d-1)-T) := by
  have full : ((Set.univ : Set (Vertex d))).ncard = 2^d := by
    simp [Set.ncard_univ,Nat.card_eq_fintype_card,Vertex,GKWPoint]
  have split := parity_sum (⋃₀ Q)
  have h0 : (parityPart (⋃₀ Q) 0).ncard = T := bal 0 (by decide)
  have h1 : (parityPart (⋃₀ Q) 1).ncard = T := bal 1 (by decide)
  have compl := Set.ncard_add_ncard_compl (⋃₀ Q)
  have power : 2^d = 2^(d-1)*2 := by
    nth_rw 1 [show d = (d-1)+1 by omega]
    exact Nat.pow_succ _ _
  rw [← Set.ncard_univ,full,power] at compl
  unfold remainder
  omega

theorem fiber_remainder {Q : Parts d} :
    ({P ∈ CountingFamily d T | largeParts P = Q}).ncard ≤
      (gkwPartitions 2 d {0,1,2} (remainder Q)).ncard := by
  apply Set.ncard_le_ncard_of_injOn (fun P => P \ Q)
  · intro P hP
    have h := remainder_valid hP.1.1
    rwa [hP.2] at h
  · intro P hP R hR eq
    have subP : Q ⊆ P := fun C hC => (show C ∈ largeParts P from hP.2.symm ▸ hC).1
    have subR : Q ⊆ R := fun C hC => (show C ∈ largeParts R from hR.2.symm ▸ hC).1
    calc
      P = (P \ Q) ∪ Q := (Set.sdiff_union_of_subset subP).symm
      _ = (R \ Q) ∪ Q := congrArg (fun X => X ∪ Q) eq
      _ = R := Set.sdiff_union_of_subset subR

theorem even_choice_count (hd : 1 ≤ d) (T : ℕ) :
    ({A : Set (Vertex d) | A ⊆ parityPart Set.univ 0 ∧ A.ncard = T}).ncard =
      (2^(d-1)).choose T := by
  let U := (Set.toFinite (parityPart (Set.univ : Set (Vertex d)) 0)).toFinset
  let elem := U.powersetCard T
  have e : {A : Set (Vertex d) | A ⊆ parityPart Set.univ 0 ∧ A.ncard = T} =
      (fun S : Finset (Vertex d) => (S : Set (Vertex d))) '' (↑elem : Set (Finset (Vertex d))) := by
    ext A
    constructor
    · rintro ⟨sub,card⟩
      let W := (Set.toFinite A).toFinset
      have h : W ∈ elem := by
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_,(Set.ncard_eq_toFinset_card A).symm.trans card⟩
        intro v hv
        have h := sub (show v ∈ A from by simpa [W] using hv)
        simpa [U] using h
      exact ⟨W,h,by simp [W]⟩
    · rintro ⟨W,h,rfl⟩
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
      refine ⟨?_,by simpa using card⟩
      intro v hv
      have h' := sub hv
      simpa [U] using h'
  rw [e, Set.ncard_image_of_injective _ Finset.coe_injective,Set.ncard_coe_finset,
    Finset.card_powersetCard,← Set.ncard_eq_toFinset_card]
  have card : (parityPart (Set.univ : Set (Vertex d)) 0).ncard = 2^(d-1) :=
    parity_cube (r := d) (by omega) ⟨Finset.univ,fun _ => 0,by simp, by simp⟩ 0 (by decide)
  rw [card]

end CubePartitions
