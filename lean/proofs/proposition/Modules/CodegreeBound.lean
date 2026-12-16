import PriorityAverage

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N m : ℕ} (E : Fin m → Finset (Fin N))

noncomputable def codegree : ℕ :=
  Finset.univ.sup fun p : Fin N × Fin N =>
    if p.1 ≠ p.2 then (Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i).card else 0

theorem pair_bound {p : Fin N × Fin N} (ne : p.1 ≠ p.2) :
    (Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i).card ≤ codegree E := by
  have h := Finset.le_sup (s := Finset.univ) (f := fun p : Fin N × Fin N =>
    if p.1 ≠ p.2 then (Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i).card else 0)
    (b := p) (Finset.mem_univ _)
  simpa only [codegree,ite_eq_left ne] using h

variable {S : Finset (Fin m)} (hS : Perfect E S)

theorem bad_bounded {r : ℕ} (uniform : ∀ i, (E i).card = r) :
    ∑ v : Fin N, (BadIncident E hS v).card ≤ 2*N*r.choose 2*codegree E := by
  let B : Finset (Fin m) := Finset.univ.filter (exceptional E hS)
  let Q (j : Fin m) : Finset (Fin m) :=
    (E j).offDiag.biUnion fun (p : Fin N × Fin N) =>
      Finset.univ.filter fun i => p.1 ∈ E i ∧ p.2 ∈ E i
  have sub : B ⊆ S.biUnion Q := by
    intro i hi
    obtain ⟨v,hvi,w,hwi,ne,eq⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_biUnion.mpr ⟨matchedLabel E hS v,(matchedLabel_mem E hS v).1,?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨(v,w),Finset.mem_offDiag.mpr ⟨(matchedLabel_mem E hS v).2,
      eq.symm ▸ (matchedLabel_mem E hS w).2,ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvi,hwi⟩⟩
  have qCount (j : Fin m) : (Q j).card ≤ 2*r.choose 2*codegree E := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ (E j).offDiag, codegree E := Finset.sum_le_sum fun p hp =>
        pair_bound E (Finset.mem_offDiag.mp hp).2.2
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.offDiag_card,uniform]
        have h : r*r - r = 2*r.choose 2 := by
          have cast := Nat.cast_choose_two (K := ℝ) r
          by_cases r0 : r = 0
          · subst r
            decide
          · have one : 1 ≤ r := by omega
            have le : r ≤ r*r := by
              simpa using Nat.mul_le_mul_right r one
            apply Nat.cast_injective (R := ℝ)
            rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_mul,cast]
            push_cast
            ring
        rw [h]
        rfl
  have small : B.card ≤ S.card*(2*r.choose 2*codegree E) := by
    apply (Finset.card_le_card sub).trans
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum fun j _ => qCount j).trans_eq (by simp)
  have sum : ∑ v : Fin N, (BadIncident E hS v).card = B.card*r := by
    have hv (v : Fin N) : BadIncident E hS v = B.filter fun i => v ∈ E i := by
      ext i
      simp [BadIncident,Incident,B,and_comm]
    simp_rw [hv,Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,uniform]
    simp
  rw [sum]
  have multiplied := Nat.mul_le_mul_right r small
  rw [show S.card*(2*r.choose 2*codegree E)*r = S.card*r*(2*r.choose 2*codegree E) by ring,
    matching_card E uniform hS] at multiplied
  exact multiplied.trans_eq (by ring)

end LabeledMatching
