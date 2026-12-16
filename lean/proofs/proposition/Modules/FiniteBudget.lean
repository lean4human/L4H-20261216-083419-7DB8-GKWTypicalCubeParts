import Mathlib

namespace LabeledMatching

open Finset
open scoped Classical BigOperators

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

def transcript (obs : ι → α → β) (order : List ι) (a : α) :=
  order.map (fun i => obs i a)

def WeightBudget (obs : ι → α → β) (cap : ι → α → ℝ) :
    List ι → Finset α → Prop
  | [], P => P.card ≤ 1
  | i :: rest, P =>
    (∀ a ∈ P, ((P.image (obs i)).card : ℝ) ≤ cap i a) ∧
    ∀ b ∈ P.image (obs i),
      WeightBudget obs cap rest (P.filter fun a => obs i a = b)

theorem budget_of_prefix (obs : ι → α → β) (cap : ι → α → ℝ) (P : Finset α)
    (order : List ι)
    (injective : Set.InjOn (transcript obs order) (↑P))
    (count : ∀ prior i rest, order = prior ++ i::rest → ∀ a ∈ P,
      (((P.filter fun b => transcript obs prior b = transcript obs prior a).image
        (obs i)).card : ℝ) ≤ cap i a) :
    WeightBudget obs cap order P := by
  have descend (remaining prior : List ι) (split : order = prior ++ remaining)
      (Q : Finset α) (sub : Q ⊆ P)
      (agree : ∀ a ∈ Q, ∀ b ∈ Q, transcript obs prior a = transcript obs prior b) :
      WeightBudget obs cap remaining Q := by
    induction remaining generalizing prior Q with
    | nil =>
      change Q.card ≤ 1
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply injective (sub ha) (sub hb)
      simpa [split,transcript] using agree a ha b hb
    | cons i rest ih =>
      refine ⟨?_,?_⟩
      · intro a ha
        have qsub : Q ⊆ P.filter (fun b => transcript obs prior b = transcript obs prior a) :=
          fun b hb => Finset.mem_filter.mpr ⟨sub hb,agree b hb a ha⟩
        have bound := count prior i rest split a (sub ha)
        have le := Finset.card_le_card (Finset.image_subset_image (f := obs i) qsub)
        exact (Nat.cast_le.mpr le).trans bound
      · intro y hy
        apply ih (prior ++ [i])
        · simpa only [List.append_assoc,List.singleton_append] using split
        · exact (Finset.filter_subset _ _).trans sub
        · intro a ha b hb
          obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
          obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
          simp only [transcript,List.map_append,List.map_singleton]
          have same := agree a ha b hb
          unfold transcript at same
          rw [same,ea,eb]
  exact descend order [] rfl P Subset.rfl (by simp [transcript])

omit [DecidableEq α] in
theorem budget_positive {obs : ι → α → β} {cap : ι → α → ℝ} {P : Finset α}
    {order : List ι} (valid : WeightBudget obs cap order P) :
    ∀ a ∈ P, ∀ i ∈ order, 0 < cap i a := by
  induction order generalizing P with
  | nil => simp
  | cons i rest ih =>
    intro a ha j hj
    have inner := Finset.mem_image_of_mem (obs i) ha
    rcases List.mem_cons.mp hj with eq | h
    · subst j
      exact (show 0 < ((P.image (obs i)).card:ℝ) by
        exact_mod_cast Finset.card_pos.mpr ⟨_,inner⟩).trans_le (valid.1 a ha)
    · exact ih (valid.2 (obs i a) inner) a (Finset.mem_filter.mpr ⟨ha,rfl⟩) _ h

theorem budget_mass {obs : ι → α → β} {cap : ι → α → ℝ} {P : Finset α}
    {order : List ι} (valid : WeightBudget obs cap order P) :
    (∑ a ∈ P, (order.map (fun i => (cap i a)⁻¹)).prod) ≤ 1 := by
  induction order generalizing P with
  | nil =>
    have h : P.card ≤ 1 := valid
    simp only [List.map_nil,List.prod_nil,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  | cons i rest ih =>
    by_cases empty : P.Nonempty
    · let U := P.image (obs i)
      let k : ℝ := U.card
      have kp : 0 < k := by
        dsimp [k,U]
        exact_mod_cast Finset.card_pos.mpr (empty.image _)
      rw [← Finset.sum_fiberwise_of_maps_to (t := U)
        (fun a ha => Finset.mem_image_of_mem _ ha)]
      calc
        _ ≤ ∑ y ∈ U, k⁻¹ := by
          apply Finset.sum_le_sum
          intro y hy
          have sub := valid.2 y hy
          let F := P.filter fun a => obs i a = y
          change (∑ a ∈ F, (cap i a)⁻¹*(rest.map (fun j => (cap j a)⁻¹)).prod) ≤ k⁻¹
          calc
            _ ≤ ∑ a ∈ F, k⁻¹*(rest.map (fun j => (cap j a)⁻¹)).prod := by
              apply Finset.sum_le_sum
              intro a ha
              have h := valid.1 a (Finset.mem_filter.mp ha).1
              have inverse := inv_anti₀ kp h
              exact mul_le_mul_of_nonneg_right inverse
                (List.prod_nonneg (fun x hx => by
                  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
                  exact inv_nonneg.mpr (budget_positive sub a ha j hj).le))
            _ = k⁻¹*(∑ a ∈ F, (rest.map (fun j => (cap j a)⁻¹)).prod) := by rw [Finset.mul_sum]
            _ ≤ k⁻¹*1 := mul_le_mul_of_nonneg_left (ih sub) (inv_nonneg.mpr kp.le)
            _ = _ := mul_one _
        _ = 1 := by rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ kp.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty]
      exact zero_le_one

end LabeledMatching
