import CoverageBound
import BalancedSubset

namespace CubePartitions

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem full_parity {d : ℕ} (hd : 0 < d) :
    gkwBalanced (Set.univ : Set (Vertex d)) (2^(d-1)) := by
  have c : gkwCube (Set.univ : Set (Vertex d)) d :=
    ⟨Finset.univ,fun _ => 0,by simp,by simp⟩
  exact parity_cube hd c

theorem coverage_balanced {d : ℕ} {Q : Parts d} (pair : Q.Pairwise Disjoint)
    (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r) :
    gkwBalanced (⋃₀ Q) (parityPart (⋃₀ Q) 0).ncard := by
  intro j hj
  change (parityPart (⋃₀ Q) j).ncard = _
  rw [parity_sUnion_card pair,parity_sUnion_card pair]
  apply Finset.sum_congr rfl
  intro C _
  obtain ⟨r,hr,cube⟩ := large C.1 C.2
  have bal := parity_cube (by omega : 0 < r) cube
  exact (bal j hj).trans (bal 0 (by decide)).symm

theorem coverage_total {d : ℕ} (hd : 0 < d) :
    gkwF 2 d Set.univ = ∑ T ∈ Finset.range (2^(d-1)+1), gkwFT d T := by
  let P := gkwPartitions 2 d Set.univ (Set.univ : Set (Vertex d))
  let U := (Set.toFinite P).toFinset
  let even (Q : Parts d) := (parityPart (⋃₀ (largeParts Q)) 0).ncard
  let N : ℕ := 2^(d-1)
  have maps : (↑U : Set (Parts d)).MapsTo even (↑(Finset.range (N+1)) : Set ℕ) := by
    intro Q hQ
    apply Finset.mem_range.mpr
    have h : even Q ≤ (parityPart (Set.univ : Set (Vertex d)) 0).ncard :=
      Set.ncard_le_ncard (fun _ hv => ⟨Set.mem_univ _,hv.2⟩)
    have eq : (parityPart (Set.univ : Set (Vertex d)) 0).ncard = N :=
      full_parity hd 0 (by decide)
    exact Nat.lt_succ_of_le (h.trans_eq eq)
  have card := Finset.card_eq_sum_card_fiberwise maps
  have fiber (T : ℕ) :
      (U.filter fun Q => even Q = T).card = (CountingFamily d T).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Q
    simp only [Finset.mem_coe,Finset.mem_filter,U,Set.Finite.mem_toFinset]
    change (Q ∈ P ∧ even Q = T) ↔ Q ∈ CountingFamily d T
    constructor
    · rintro ⟨hQ,e⟩
      have bal := coverage_balanced (hQ.2.1.mono (fun _ hc => hc.1))
        (Q := largeParts Q) (fun _ hc => hc.2)
      exact ⟨hQ,(show gkwBalanced (⋃₀ (largeParts Q)) (even Q) from bal) |> fun h => e ▸ h⟩
    · rintro ⟨hQ,h⟩
      exact ⟨hQ,h 0 (by decide)⟩
  simp_rw [fiber] at card
  simp_rw [counting_target]
  unfold gkwF
  rw [Set.ncard_eq_toFinset_card P]
  exact_mod_cast card

theorem f_partition_mono {d : ℕ} {D E : Set ℕ} (sub : D ⊆ E) :
    gkwF 2 d D ≤ gkwF 2 d E := by
  unfold gkwF
  exact_mod_cast Set.ncard_le_ncard (show gkwPartitions 2 d D Set.univ ⊆
    gkwPartitions 2 d E Set.univ from by
      intro P h
      refine ⟨fun C hC => ?_,h.2⟩
      obtain ⟨r,hr,hc⟩ := h.1 C hC
      exact ⟨r,sub hr,hc⟩)

end CubePartitions
