import Mathlib

namespace NearPerfect

open Finset
open scoped Classical

theorem matrix_with_marginals {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℕ) (c : κ → ℕ) (eq : ∑ i, r i = ∑ j, c j) :
    ∃ A : ι → κ → ℕ, (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) := by
  generalize hn : (∑ i, r i) = n at eq ⊢
  induction n generalizing r c with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · intro i
      have ri := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le (r v))).mp hn i
        (Finset.mem_univ _)
      simpa only [Finset.sum_const_zero] using ri.symm
    · intro j
      have cj := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le (c v))).mp
        eq.symm j (Finset.mem_univ _)
      simpa only [Finset.sum_const_zero] using cj.symm
  | succ n ih =>
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ i, r i) ≠ 0 by omega)
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ j, c j) ≠ 0 by omega)
    let r' := Function.update r i (r i - 1)
    let c' := Function.update c j (c j - 1)
    have rsum : ∑ u, r' u = n := by
      have prev := Finset.sum_erase_add Finset.univ r (Finset.mem_univ i)
      dsimp [r']
      rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
      simp only [Finset.sdiff_singleton_eq_erase]
      omega
    have csum : ∑ v, c' v = n := by
      have prev := Finset.sum_erase_add Finset.univ c (Finset.mem_univ j)
      dsimp [c']
      rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
      simp only [Finset.sdiff_singleton_eq_erase]
      omega
    obtain ⟨A,ra,ca⟩ := ih r' c' rsum csum.symm
    refine ⟨fun u v => A u v + (if u = i ∧ v = j then 1 else 0),?_,?_⟩
    · intro u
      rw [Finset.sum_add_distrib,ra u]
      by_cases hu : u = i
      · subst u
        simp [r']
        omega
      · simp [r',hu,Function.update_of_ne]
    · intro v
      rw [Finset.sum_add_distrib,ca v]
      by_cases hv : v = j
      · subst v
        simp [c']
        omega
      · simp [c',hv,Function.update_of_ne]

end NearPerfect
