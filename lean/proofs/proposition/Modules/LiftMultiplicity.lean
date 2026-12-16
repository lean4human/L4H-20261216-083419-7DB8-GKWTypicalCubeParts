import LiftLabels

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d k s b : ℕ} {A : Set (V d)}

theorem union_label_parts {P : Set (Part d)} (h : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) : (↑((lifted h data).biUnion labelParts) : Set (Part d)) = P := by
  ext C
  simp only [Finset.mem_coe,Finset.mem_biUnion]
  exact ⟨fun ⟨L,hL,hC⟩ => parts_lifted_subset h data hL hC,
    fun hC => (lifted_block h data hC).exists⟩

theorem distinct_lifts {P : Set (Part d)} (h : P ∈ gkwPartitions 2 d {1,2} A)
    {D E : liftData P k} (eq : lifted h D = lifted h E) : D = E := by
  have subsets {D E : liftData P k} (eq : lifted h D = lifted h E) : D.1.1 ⊆ E.1.1 := by
    intro B hb
    have hl : pairLabel h D.1 ⟨B,hb⟩ ∈ lifted h E := eq ▸
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨C,_,e⟩ := Finset.mem_image.mp hl
      have hh := Sum.inl.inj e
      have e' : C.1 = B := congrArg Subtype.val hh
      exact e' ▸ C.2
    · obtain ⟨C,_,e⟩ := Finset.mem_image.mp hl
      cases e
  apply Prod.ext
  · exact Subtype.ext (Finset.Subset.antisymm (subsets eq) (subsets eq.symm))
  · funext C
    have hl : squareLabel h D.2 C ∈ lifted h E := eq ▸
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨B,_,e⟩ := Finset.mem_image.mp hl
      cases e
    · obtain ⟨B,_,e⟩ := Finset.mem_image.mp hl
      have p := Sum.inr.inj e
      have u : B = C := Subtype.ext (congrArg (fun x : ↥(cubes A 2) × Fin k => x.1.1) p)
      subst B
      exact (congrArg Prod.snd p).symm

theorem lifting_count (bal : gkwBalanced A b) (t : ℕ) (hs : b = 2*(t+s)) :
    (counted A s).ncard * (Nat.doubleFactorial (2*t-1)*k^s) ≤ (perfectLabels k A).card := by
  let X := Σ P : ↥(counted A s), liftData P.1 k
  let f (x : X) : ↥(perfectLabels k A) :=
    ⟨lifted x.1.2.1 x.2,lifted_perfect x.1.2.1 x.2⟩
  have inj : Function.Injective f := by
    rintro ⟨P,U⟩ ⟨Q,W⟩ eq
    have lifts := congrArg Subtype.val eq
    have pq : P.1 = Q.1 := by
      rw [← union_label_parts P.2.1 U,← union_label_parts Q.2.1 W]
      exact congrArg (fun H => (↑(H.biUnion labelParts) : Set (Part d))) lifts
    have sub : P = Q := Subtype.ext pq
    subst Q
    have ew : U = W := distinct_lifts P.2.1 lifts
    subst W
    rfl
  have card := Fintype.card_le_of_injective f inj
  change Fintype.card (Σ P : ↥(counted A s), liftData P.1 k) ≤ _ at card
  rw [Fintype.card_sigma,Fintype.card_coe] at card
  have each (P : ↥(counted A s)) : Nat.doubleFactorial (2*t-1)*k^s ≤ Fintype.card (liftData P.1 k) := by
    have e := edge_card P.2 bal
    have es : (blocks P.1 1).card = 2*t := by omega
    have sq := square_card P.2
    simp only [liftData,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,sq]
    exact Nat.mul_le_mul_right _ (pairings_bound t _ es)
  refine le_trans ?_ card
  calc
    _ = ∑ _P : ↥(counted A s), Nat.doubleFactorial (2*t-1)*k^s := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Set.fintypeCard_eq_ncard]
      rfl
    _ ≤ _ := Finset.sum_le_sum fun P _ => each P

end SquareCount
