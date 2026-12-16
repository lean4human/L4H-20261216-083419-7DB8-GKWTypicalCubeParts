import FiniteBudget

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {α ι β : Type*} [DecidableEq β]

theorem log_mass_bound {P : Finset α} (hP : P.Nonempty) (w : α → ℝ)
    (positive : ∀ a ∈ P, 0 < w a) (mass : (∑ a ∈ P, w a) ≤ 1) :
    (P.card:ℝ)*Real.log P.card ≤ -∑ a ∈ P, Real.log (w a) := by
  let n : ℝ := P.card
  have np : 0 < n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr hP
  have weights : ∑ a ∈ P, n⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ np.ne'
  have conc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have jensen := conc.le_map_sum
    (t := P) (w := fun _ => n⁻¹) (p := w)
    (fun _ _ => inv_nonneg.mpr np.le) weights (fun a ha => positive a ha)
  simp only [smul_eq_mul,← Finset.mul_sum] at jensen
  have wp : 0 < ∑ a ∈ P, w a := Finset.sum_pos positive hP
  have le : n⁻¹*(∑ a ∈ P, w a) ≤ n⁻¹ :=
    mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr np.le) |>.trans_eq (mul_one _)
  have log := Real.log_le_log (mul_pos (inv_pos.mpr np) wp) le
  rw [Real.log_inv] at log
  have h := mul_le_mul_of_nonneg_left (jensen.trans log) np.le
  rw [← mul_assoc,mul_inv_cancel₀ np.ne',one_mul] at h
  change n*Real.log n ≤ _
  linarith only [h]

theorem log_inverse_prod {I : List ι} {f : ι → ℝ} (pos : ∀ i ∈ I, 0 < f i) :
    Real.log ((I.map fun i => (f i)⁻¹).prod) =
      -(I.map fun i => Real.log (f i)).sum := by
  induction I with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    have ip := inv_pos.mpr (pos i (by simp))
    have lp : 0 < (L.map (fun j => (f j)⁻¹)).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact inv_pos.mpr (pos j (List.mem_cons_of_mem _ hj))
    rw [Real.log_mul ip.ne' lp.ne',Real.log_inv,
      ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))]
    ring

theorem log_support_bound {P : Finset α} {obs : ι → α → β} {cap : ι → α → ℝ}
    {I : List ι} (hP : P.Nonempty) (valid : WeightBudget obs cap I P) :
    (P.card:ℝ)*Real.log P.card ≤ ∑ a ∈ P, (I.map fun i => Real.log (cap i a)).sum := by
  let w (a : α) := (I.map fun i => (cap i a)⁻¹).prod
  have positive (a : α) (ha : a ∈ P) : 0 < w a := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inv_pos.mpr (budget_positive valid a ha i hi)
  calc
    _ ≤ -∑ a ∈ P, Real.log (w a) := log_mass_bound hP w positive (budget_mass valid)
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [show Real.log (w a) = -(I.map fun i => Real.log (cap i a)).sum from
        log_inverse_prod (fun i hi => budget_positive valid a ha i hi),neg_neg]

end LabeledMatching
