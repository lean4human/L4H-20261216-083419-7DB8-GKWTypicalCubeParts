import Restriction

namespace NearPerfect

open Finset Matrix
open scoped Classical

abbrev ColChoice {ι : Type*} (A : Matrix ι ι ℕ) (j : ι) := Σ i : ι, Fin (A i j)
abbrev RowChoice {ι : Type*} (A : Matrix ι ι ℕ) (i : ι) := Σ j : ι, Fin (A i j)

abbrev Record {b a : ℕ} (A : Matrix (Side b a) (Side b a) ℕ) :=
  (∀ j : Fin a, ColChoice A (Sum.inr j)) × (∀ i : Fin a, RowChoice A (Sum.inr i))

private def chooseNew {b a : ℕ} {A : Matrix (Side b a) (Side b a) ℕ} (p : Lifted A) :
    Record A :=
  (fun j => ⟨p.1 (Sum.inr j),p.2 (Sum.inr j)⟩,
    fun i => ⟨p.1.symm (Sum.inr i),
      Fin.cast (congrArg (fun u => A u (p.1.symm (Sum.inr i))) (p.1.apply_symm_apply _))
        (p.2 (p.1.symm (Sum.inr i)))⟩)

private theorem record_card {b a : ℕ} (A : Matrix (Side b a) (Side b a) ℕ)
    (q : ℕ) (row : ∀ i, ∑ j, A i j = q) (col : ∀ j, ∑ i, A i j = q) :
    Fintype.card (Record A) = q^(2*a) := by
  have cr (i : Fin a) : Fintype.card (RowChoice A (Sum.inr i)) = q := by
    unfold RowChoice
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using row (Sum.inr i)
  have cc (j : Fin a) : Fintype.card (ColChoice A (Sum.inr j)) = q := by
    unfold ColChoice
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using col (Sum.inr j)
  unfold Record
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_pi]
  simp only [cc,cr,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← pow_add]
  congr 1
  omega

theorem count_upper {b a : ℕ} (E : Finset (Fin b × Fin b))
    (A : Matrix (Side b a) (Side b a) ℕ)
    (old : ∀ i j, A (Sum.inl i) (Sum.inl j) = oldMatrix E i j)
    (q : ℕ) (row : ∀ i, ∑ j, A i j = q) (col : ∀ j, ∑ i, A i j = q) :
    Fintype.card (Lifted A) ≤ (near E a).card * q^(2*a) := by
  let encode (p : Lifted A) : (near E a) × Record A :=
    (⟨restrictMatching E p.1,restrict_near old p⟩,chooseNew p)
  have inj : Function.Injective encode := by
    intro p r eq
    have matchEq : restrictMatching E p.1 = restrictMatching E r.1 :=
      congrArg (fun data : (near E a) × Record A => data.1.val) eq
    have recEq : chooseNew p = chooseNew r := congrArg Prod.snd eq
    have cc (j : Fin a) : (chooseNew p).1 j = (chooseNew r).1 j :=
      congrArg (fun data : Record A => data.1 j) recEq
    have rr (i : Fin a) : (chooseNew p).2 i = (chooseNew r).2 i :=
      congrArg (fun data : Record A => data.2 i) recEq
    have samePerm : p.1 = r.1 := by
      apply Equiv.ext
      intro j
      cases j with
      | inr j => exact congrArg Sigma.fst (cc j)
      | inl j =>
        cases h : p.1 (Sum.inl j) with
        | inr i =>
          have same : p.1.symm (Sum.inr i) = r.1.symm (Sum.inr i) := congrArg Sigma.fst (rr i)
          have eqj : Sum.inl j = r.1.symm (Sum.inr i) := (p.1.symm_apply_eq.mpr h.symm).symm.trans same
          exact (r.1.eq_symm_apply.mp eqj).symm
        | inl i =>
          have mem : (i,j) ∈ restrictMatching E p.1 := usedOld old p h
          have hm := (Finset.mem_filter.mp (matchEq ▸ mem)).2
          exact hm.symm
    obtain ⟨σ,f⟩ := p
    obtain ⟨τ,g⟩ := r
    change σ = τ at samePerm
    subst τ
    congr 1
    funext j
    apply Fin.ext
    cases j with
    | inr j =>
      exact congrArg (fun d : ColChoice A (Sum.inr j) => d.2.val) (cc j)
    | inl j =>
      have alternatives : (∃ i : Fin b, σ (Sum.inl j) = Sum.inl i) ∨
          (∃ i : Fin a, σ (Sum.inl j) = Sum.inr i) := by
        cases σ (Sum.inl j) with
        | inl i => exact Or.inl ⟨i,rfl⟩
        | inr i => exact Or.inr ⟨i,rfl⟩
      rcases alternatives with ⟨i,h⟩ | ⟨i,h⟩
      ·
        have hE := (Finset.mem_filter.mp (usedOld old (⟨σ,f⟩ : Lifted A) h)).1
        have one : A (σ (Sum.inl j)) (Sum.inl j) = 1 := by
          rw [h,old]
          simp [oldMatrix,hE]
        have fLt := (f (Sum.inl j)).isLt
        have gLt := (g (Sum.inl j)).isLt
        omega
      ·
        have same := congrArg (fun d : RowChoice A (Sum.inr i) => d.2.val) (rr i)
        have e : σ.symm (Sum.inr i) = Sum.inl j := σ.symm_apply_eq.mpr h.symm
        change (f (σ.symm (Sum.inr i))).val = (g (σ.symm (Sum.inr i))).val at same
        exact Eq.trans (congrArg (fun k => (f k).val) e).symm
          (same.trans (congrArg (fun k => (g k).val) e))
  have bound := Fintype.card_le_of_injective encode inj
  simpa only [Fintype.card_prod,Fintype.card_coe,record_card A q row col] using bound

end NearPerfect
