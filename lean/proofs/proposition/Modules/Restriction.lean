import LiftedPermanent

namespace NearPerfect

open Finset Matrix
open scoped Classical

def isMatching {b : ℕ} (S : Finset (Fin b × Fin b)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e.1 = f.1 ∨ e.2 = f.2 → e = f

noncomputable def near {b : ℕ} (E : Finset (Fin b × Fin b)) (a : ℕ) : Finset (Finset (Fin b × Fin b)) :=
  E.powerset.filter fun S =>
    (∀ e ∈ S, ∀ f ∈ S, e.1 = f.1 ∨ e.2 = f.2 → e = f) ∧ b ≤ S.card + a

abbrev Side (b a : ℕ) := Fin b ⊕ Fin a

noncomputable def restrictMatching {b a : ℕ} (E : Finset (Fin b × Fin b))
    (σ : Equiv.Perm (Side b a)) : Finset (Fin b × Fin b) :=
  E.filter fun e => σ (Sum.inl e.2) = Sum.inl e.1

theorem usedOld {b a : ℕ} {E : Finset (Fin b × Fin b)}
    {A : Matrix (Side b a) (Side b a) ℕ}
    (old : ∀ i j, A (Sum.inl i) (Sum.inl j) = oldMatrix E i j)
    (p : Lifted A) {i j : Fin b} (eq : p.1 (Sum.inl j) = Sum.inl i) :
    (i,j) ∈ restrictMatching E p.1 := by
  have h : 0 < A (Sum.inl i) (Sum.inl j) := by
    simpa only [eq] using (Nat.zero_le (p.2 (Sum.inl j)).val).trans_lt (p.2 (Sum.inl j)).isLt
  rw [old] at h
  have hE : (i,j) ∈ E := by
    by_contra negative
    simp [oldMatrix,negative] at h
  exact Finset.mem_filter.mpr ⟨hE,eq⟩

theorem restrict_near {b a : ℕ} {E : Finset (Fin b × Fin b)}
    {A : Matrix (Side b a) (Side b a) ℕ}
    (old : ∀ i j, A (Sum.inl i) (Sum.inl j) = oldMatrix E i j)
    (p : Lifted A) : restrictMatching E p.1 ∈ near E a := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,?_⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g (same | same)
    · have hj : j = l := Sum.inl.inj (p.1.injective
        ((Finset.mem_filter.mp h).2.trans (by rw [same]; exact (Finset.mem_filter.mp g).2.symm)))
      exact Prod.ext same hj
    · change j = l at same
      subst l
      exact Prod.ext (Sum.inl.inj ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp g).2)) rfl
  · let kept := (restrictMatching E p.1).image Prod.snd
    have keptLe : kept.card ≤ (restrictMatching E p.1).card := Finset.card_image_le
    let omitted := (Finset.univ : Finset (Fin b)) \ kept
    have om : omitted.card ≤ a := by
      have prop : ∀ j ∈ omitted, ∃ k : Fin a, p.1 (Sum.inl j) = Sum.inr k := by
        intro j hj
        cases eq : p.1 (Sum.inl j) with
        | inl i =>
          have keep : j ∈ kept := Finset.mem_image.mpr ⟨(i,j),usedOld old p eq,rfl⟩
          exact ((Finset.mem_sdiff.mp hj).2 keep).elim
        | inr k => exact ⟨k,rfl⟩
      have inj : Function.Injective (fun j : omitted => Classical.choose (prop j j.2)) := by
        intro j k eq
        apply Subtype.ext
        apply Sum.inl.inj (β := Fin a)
        apply p.1.injective
        exact (Classical.choose_spec (prop j j.2)).trans
          ((congrArg Sum.inr eq).trans (Classical.choose_spec (prop k k.2)).symm)
      have bound := Fintype.card_le_of_injective _ inj
      simpa only [Fintype.card_coe,Fintype.card_fin] using bound
    have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ kept)
    change omitted.card + kept.card = (Finset.univ : Finset (Fin b)).card at count
    rw [Finset.card_univ,Fintype.card_fin] at count
    omega

end NearPerfect
