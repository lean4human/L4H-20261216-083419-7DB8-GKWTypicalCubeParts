import LargeFibers

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d T : ℕ}

theorem fiber_sum_card {α β : Type*} [Fintype α] [Fintype β]
    (P : Set α) (f : α → β) (S : Set β) (maps : Set.MapsTo f P S)
    (b : ℝ) (bound : ∀ y ∈ S, ({x ∈ P | f x = y}.ncard : ℝ) ≤ b) :
    (P.ncard : ℝ) ≤ S.ncard * b := by
  let U := (Set.toFinite P).toFinset
  let V := (Set.toFinite S).toFinset
  have mem : (↑U : Set α).MapsTo f (↑V : Set β) := by
    intro x hx
    simpa [V] using maps (show x ∈ P from by simpa [U] using hx)
  have fib (y : β) : (U.filter fun x => f x = y).card = {x ∈ P | f x = y}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [U]
  have eq := Finset.card_eq_sum_card_fiberwise mem
  simp_rw [fib] at eq
  have cast : (P.ncard:ℝ) = ∑ y ∈ V, ({x ∈ P | f x = y}.ncard:ℝ) := by
    rw [Set.ncard_eq_toFinset_card P]
    exact_mod_cast eq
  rw [cast]
  calc
    _ ≤ ∑ _ ∈ V, b := Finset.sum_le_sum fun y hy =>
      bound y (by simpa [V] using hy)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card S]

def LargeFamilies (d T : ℕ) : Set (Parts d) :=
  {Q | (∀ B ∈ Q, ∃ r ≥ 3, gkwCube B r) ∧ Q.Pairwise Disjoint ∧ gkwBalanced (⋃₀ Q) T}

theorem large_families_bound (hd : 1 ≤ d) :
    ((LargeFamilies d T).ncard : ℝ) ≤ (2^(d-1)).choose T * (2^T * (d:ℝ)^(3*T/4:ℕ)) := by
  let S := {A : Set (Vertex d) | A ⊆ parityPart Set.univ 0 ∧ A.ncard = T}
  have maps : Set.MapsTo (fun Q : Parts d => parityPart (⋃₀ Q) 0) (LargeFamilies d T) S := by
    intro Q hQ
    exact ⟨fun v hv => ⟨Set.mem_univ _,hv.2⟩,hQ.2.2 0 (by decide)⟩
  have h := fiber_sum_card (LargeFamilies d T) (fun Q => parityPart (⋃₀ Q) 0) S maps
    (2^T * (d:ℝ)^(3*T/4:ℕ)) (by
      intro A ha
      have sub : {Q ∈ LargeFamilies d T | parityPart (⋃₀ Q) 0 = A} ⊆ LargeCollections A := by
        intro Q hQ
        exact ⟨hQ.1.1,hQ.1.2.1,hQ.2⟩
      have h := (Set.ncard_le_ncard sub).trans (collections_bound (A := A) (by omega))
      rw [ha.2] at h
      exact_mod_cast h)
  rwa [even_choice_count hd T] at h

theorem coverage_count (hd : 1 ≤ d)
    {b : ℝ} (hb : 0 ≤ b)
    (small : ∀ A : Set (Vertex d), A.ncard = 2*(2^(d-1)-T) →
      ((gkwPartitions 2 d {0,1,2} A).ncard : ℝ) ≤ b) :
    gkwFT d T ≤ (2^(d-1)).choose T * (2^T * (d:ℝ)^(3*T/4:ℕ)) * b := by
  have maps : Set.MapsTo largeParts (CountingFamily d T) (LargeFamilies d T) := by
    intro P hp
    exact ⟨fun _ hx => hx.2,hp.1.2.1.mono (fun _ hx => hx.1),hp.2⟩
  have h := fiber_sum_card (CountingFamily d T) largeParts (LargeFamilies d T) maps b (by
    intro Q hQ
    have h := fiber_remainder (d := d) (T := T) (Q := Q)
    exact (show (({P ∈ CountingFamily d T | largeParts P = Q}).ncard:ℝ) ≤
      ((gkwPartitions 2 d {0,1,2} (remainder Q)).ncard:ℝ) by exact_mod_cast h).trans
      (small (remainder Q) (remainder_card d T hd hQ.2.2)))
  rw [counting_target]
  exact h.trans (mul_le_mul_of_nonneg_right (large_families_bound hd) hb)

end CubePartitions
