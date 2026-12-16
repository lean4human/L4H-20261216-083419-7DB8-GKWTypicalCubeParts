import FinishRecovery

namespace SquarePacking

open Set Finset
open scoped Classical

variable {b d : ℕ}

theorem finish_inj {B : Packing d} (hB : gkwPack ∅ B)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) :
    Function.Injective (finish L R) := by
  intro S S' eq
  have same : edgeParts L R S = edgeParts L R S' := by
    calc
      _ = {F ∈ finish L R S | F.ncard = 2} := (finish_edge_parts hB L R S).symm
      _ = {F ∈ finish L R S' | F.ncard = 2} := by rw [eq]
      _ = _ := finish_edge_parts hB L R S'
  ext e
  constructor
  · intro he
    have p : partEdge L R e ∈ edgeParts L R S := ⟨e,he,rfl⟩
    rw [same] at p
    obtain ⟨f,hf,eq⟩ := p
    exact partEdge_injective L R eq ▸ hf
  · intro he
    have p : partEdge L R e ∈ edgeParts L R S' := ⟨e,he,rfl⟩
    rw [← same] at p
    obtain ⟨f,hf,eq⟩ := p
    exact partEdge_injective L R eq ▸ hf

def qualifies (d : ℕ) (C : ℝ) (B : Packing d) : Prop :=
  gkwPack ∅ B ∧
  |(B.ncard:ℝ) - gkwAlpha*gkwN d| ≤ gkwN d*gkwRho d ∧
  badDegreeCount ((d:ℝ)*gkwRho d) B ≤ C*gkwN d*gkwRho d

noncomputable def goodPacks (d : ℕ) (C : ℝ) : Finset (Packing d) :=
  Finset.univ.filter (qualifies d C)

theorem goodPacks_valid {C : ℝ} {B : Packing d} (h : B ∈ goodPacks d C) : gkwPack ∅ B :=
  (Finset.mem_filter.mp h).2.1

theorem union_of_finishes {C J : ℝ} (M : (B : ↥(goodPacks d C)) → Finset (Finset (Fin (2^(d-1)-2*B.1.ncard) ×
      Fin (2^(d-1)-2*B.1.ncard))))
    (Hd : 1 ≤ d)
    (allowed : ∀ B (S), S ∈ M B →
      S ⊆ residualEdges B.1
        (parityIndex B.1 0 _ (residual_balanced B.1 (goodPacks_valid B.2) Hd 0 (by decide)))
        (parityIndex B.1 1 _ (residual_balanced B.1 (goodPacks_valid B.2) Hd 1 (by decide))) ∧
      NearPerfect.isMatching S ∧
      ((2^(d-1)-2*B.1.ncard-S.card:ℕ):ℝ) ≤ J*gkwN d*gkwRho d)
    (lower : ℝ)
    (number : ∀ B, lower ≤ ((M B).card : ℝ)) :
    ∃ A ⊆ gkwPartitions 2 d {0,1,2} Set.univ,
      (∀ P ∈ A, ∀ j : ℕ, j < 2 →
        ({v : V d | {v} ∈ P ∧ gkwSide v = j}.ncard : ℝ) ≤ J*gkwN d*gkwRho d) ∧
      ((goodPacks d C).card:ℝ)*lower ≤ (A.ncard:ℝ) := by
  let L (B : ↥(goodPacks d C)) :=
    parityIndex B.1 0 _ (residual_balanced B.1 (goodPacks_valid B.2) Hd 0 (by decide))
  let R (B : ↥(goodPacks d C)) :=
    parityIndex B.1 1 _ (residual_balanced B.1 (goodPacks_valid B.2) Hd 1 (by decide))
  let I := (goodPacks d C).attach.sigma M
  let make := fun p : Σ B : ↥(goodPacks d C),
      Finset (Fin (2^(d-1)-2*B.1.ncard) × Fin (2^(d-1)-2*B.1.ncard)) =>
    finish (L p.1) (R p.1) p.2
  have inj : Set.InjOn make ↑I := by
    rintro ⟨B,S⟩ _ ⟨B',S'⟩ _ eq
    have left := finish_square_parts (goodPacks_valid B.2) (L B) (R B) S
    have right := finish_square_parts (goodPacks_valid B'.2) (L B') (R B') S'
    change finish (L B) (R B) S = finish (L B') (R B') S' at eq
    rw [eq,right] at left
    have packEq : B' = B := Subtype.ext left
    subst B'
    have ss := finish_inj (goodPacks_valid B.2) (L B) (R B) eq
    cases ss
    rfl
  let F := I.image make
  refine ⟨(F:Set (Packing d)),?_,?_,?_⟩
  · intro P hP
    obtain ⟨⟨B,S⟩,h,rfl⟩ := Finset.mem_image.mp hP
    have ok := (Finset.mem_sigma.mp h).2
    exact finish_partition (L B) (R B) (goodPacks_valid B.2) (allowed B S ok).1 (allowed B S ok).2.1
  · intro P hP j hj
    obtain ⟨⟨B,S⟩,h,rfl⟩ := Finset.mem_image.mp hP
    have ok := allowed B S (Finset.mem_sigma.mp h).2
    rw [singleton_count (goodPacks_valid B.2) (L B) (R B) S ok.2.1 j hj]
    exact ok.2.2
  · rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj]
    dsimp [I]
    rw [Finset.card_sigma,Nat.cast_sum]
    simpa [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := (goodPacks d C).attach) (fun B _ => number B)

end SquarePacking
