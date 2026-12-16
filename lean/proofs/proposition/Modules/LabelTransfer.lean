import LabeledDegree

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d k : ℕ} {A : Set (V d)}

noncomputable def perfectLabels (k : ℕ) (A : Set (V d)) : Finset (Finset (labels A k)) :=
  Finset.univ.filter fun P => ∀ v : ↥A, ∃! L, L ∈ P ∧ v.1 ∈ labelSupport A L

noncomputable def matchingDegree {α β : Type*} [Fintype β] (E : β → Finset α) (v : α) :=
  (Finset.univ.filter fun j => v ∈ E j).card

noncomputable def matchingCodegree {α β : Type*} [Fintype β] (E : β → Finset α) (v w : α) :=
  (Finset.univ.filter fun j => v ∈ E j ∧ w ∈ E j).card

theorem count_on_finite_types {α β : Type*} [Fintype α] [Fintype β]
    (E : β → Finset α) (h : ∀ j, (E j).card = 4) (K : ℝ) (hK : 0 < K) (D : ℕ)
    (degree : ∀ v, (matchingDegree E v:ℝ) ≤ K)
    (codegree : ∀ v w, v ≠ w → matchingCodegree E v w ≤ D)
    (small : (1+6*(D:ℝ))/K ≤ 1/2)
    (quantitative : ∀ (N m : ℕ) (E : Fin m → Finset (Fin N)),
      (∀ i, (E i).card = 4) → ∀ K : ℝ, 0 < K →
      (∀ v, ((Finset.univ.filter fun i => v ∈ E i).card:ℝ) ≤ K) →
      ∀ D : ℕ, (∀ v w, v ≠ w → (Finset.univ.filter fun i => v ∈ E i ∧ w ∈ E i).card ≤ D) →
      (1+6*(D:ℝ))/K ≤ 1/2 →
      ((Finset.univ.filter fun S : Finset (Fin m) =>
        ∀ v, ∃! i, i ∈ S ∧ v ∈ E i).card:ℝ) ≤
        (K/Real.exp 3)^((N:ℝ)/4)*Real.exp (10*N*((1+6*(D:ℝ))/K)^(1/3:ℝ))) :
    ((Finset.univ.filter fun S : Finset β =>
      ∀ v, ∃! j, j ∈ S ∧ v ∈ E j).card:ℝ) ≤
      (K/Real.exp 3)^((Fintype.card α:ℝ)/4)*Real.exp
        (10*Fintype.card α*((1+6*(D:ℝ))/K)^(1/3:ℝ)) := by
  let v := Fintype.equivFin α
  let j := Fintype.equivFin β
  let E' (i : Fin (Fintype.card β)) := (E (j.symm i)).map v.toEmbedding
  have mem (i x) : x ∈ E' i ↔ v.symm x ∈ E (j.symm i) := by
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hx
      have : v y = x := eq
      rwa [← this,v.symm_apply_apply]
    · intro hx
      exact Finset.mem_map.mpr ⟨_,hx,v.apply_symm_apply x⟩
  have filt (P : β → Prop) (Q : Fin (Fintype.card β) → Prop)
      [DecidablePred P] [DecidablePred Q] (eq : ∀ i, Q i ↔ P (j.symm i)) :
      (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
    have same : Finset.univ.filter Q = (Finset.univ.filter P).map j.toEmbedding := by
      ext i
      rw [Finset.mem_filter_univ,eq,Finset.mem_map]
      exact ⟨fun hi => ⟨_,(Finset.mem_filter_univ _).mpr hi,j.apply_symm_apply i⟩,
        fun ⟨y,hy,e⟩ => by
          have e' : j y = i := e
          rw [← e',j.symm_apply_apply]
          exact (Finset.mem_filter_univ _).mp hy⟩
    rw [same,Finset.card_map]
  have deg (x : Fin (Fintype.card α)) :
      ((Finset.univ.filter fun i => x ∈ E' i).card:ℝ) ≤ K := by
    have e := filt (fun i => v.symm x ∈ E i) (fun i => x ∈ E' i) (fun i => mem i x)
    rw [e]
    exact degree (v.symm x)
  have cod (x y : Fin (Fintype.card α)) (ne : x ≠ y) :
      (Finset.univ.filter fun i => x ∈ E' i ∧ y ∈ E' i).card ≤ D := by
    have e := filt (fun i => v.symm x ∈ E i ∧ v.symm y ∈ E i)
      (fun i => x ∈ E' i ∧ y ∈ E' i) (fun i => and_congr (mem i x) (mem i y))
    have different : v.symm x ≠ v.symm y := fun e => ne (v.symm.injective e)
    rw [e]
    exact codegree (v.symm x) (v.symm y) different
  have matchCount :
      (Finset.univ.filter fun S : Finset β => ∀ v, ∃! i, i ∈ S ∧ v ∈ E i).card ≤
      (Finset.univ.filter fun S : Finset (Fin (Fintype.card β)) =>
        ∀ v, ∃! i, i ∈ S ∧ v ∈ E' i).card := by
    apply Finset.card_le_card_of_injOn (fun S => S.map j.toEmbedding)
    · intro S hS
      have cover : ∀ v, ∃! i, i ∈ S ∧ v ∈ E i := (Finset.mem_filter_univ _).mp hS
      apply (Finset.mem_filter_univ _).mpr
      intro x
      obtain ⟨y,hy,unique⟩ := cover (v.symm x)
      refine ⟨j y,⟨Finset.mem_map.mpr ⟨y,hy.1,rfl⟩,(mem _ _).mpr (by simpa using hy.2)⟩,?_⟩
      intro z hz
      obtain ⟨w,hw,weq⟩ := Finset.mem_map.mp hz.1
      have he : j w = z := weq
      have h := (mem _ _).mp hz.2
      rw [← he,j.symm_apply_apply] at h
      rw [← he,unique w ⟨hw,h⟩]
    · exact fun _ _ _ _ eq => (Finset.map_injective j.toEmbedding) eq
  exact (Nat.cast_le.mpr matchCount).trans
    (quantitative _ _ E' (fun i => by change ((E (j.symm i)).map v.toEmbedding).card = 4; rw [Finset.card_map,h]) K hK deg D cod small)

end SquareCount
