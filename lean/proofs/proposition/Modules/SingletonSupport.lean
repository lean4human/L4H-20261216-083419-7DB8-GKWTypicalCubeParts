import Mathlib

open scoped Classical BigOperators
open Set Finset

namespace CubeLower

theorem weighted_powerset {α : Type*} [DecidableEq α] (U : Finset α) (x : ℝ) :
    (∑ S ∈ U.powerset, x ^ S.card) = (1+x)^U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have card (S : Finset α) (hS : S ∈ U.powerset) :
          (insert a S).card = S.card+1 :=
        Finset.card_insert_of_notMem (fun h => ha ((Finset.mem_powerset.mp hS) h))
      rw [Finset.card_insert_of_notMem ha]
      calc
        _ = (∑ S ∈ U.powerset, x ^ S.card) + ∑ S ∈ U.powerset, x ^ S.card * x := by
          congr 1
          exact Finset.sum_congr rfl fun S hS => by rw [card S hS, pow_succ]
        _ = (1+x)^U.card + (1+x)^U.card*x := by rw [← Finset.sum_mul,ih]
        _ = (1+x)^(U.card+1) := by rw [pow_succ]; ring
    · intro S hS V hV eq
      have da (T : Finset α) (hT : T ∈ U.powerset) : a ∉ T :=
        fun h => ha ((Finset.mem_powerset.mp hT) h)
      have er := congrArg (fun T : Finset α => T.erase a) eq
      simpa [Finset.erase_insert,da S hS,da V hV] using er
    · apply Finset.disjoint_left.mpr
      intro S hS hI
      obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hI
      exact ha ((Finset.mem_powerset.mp hS) (Finset.mem_insert_self _ _))

theorem log_of_small_sets {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset (Finset α)) (hb : B.Nonempty)
    (x t : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (card : ∀ S ∈ B, (S.card : ℝ) ≤ t) :
    Real.log B.card ≤ (Fintype.card α : ℝ)*x + t*Real.log x⁻¹ := by
  have sub : B ⊆ (Finset.univ : Finset α).powerset :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
  have pow (S : Finset α) (hS : S ∈ B) : x^t ≤ x^S.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (card S hS)
  have bound : (B.card : ℝ)*x^t ≤ (1+x)^Fintype.card α := by
    calc
      _ = ∑ _ ∈ B, x^t := by simp
      _ ≤ ∑ S ∈ B, x^S.card := Finset.sum_le_sum pow
      _ ≤ ∑ S ∈ (Finset.univ : Finset α).powerset, x^S.card :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by rw [weighted_powerset,Finset.card_univ]
  have cb : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  have l := Real.log_le_log (mul_pos cb (Real.rpow_pos_of_pos hx _)) bound
  rw [Real.log_mul cb.ne' (Real.rpow_pos_of_pos hx _).ne',Real.log_rpow hx,
    Real.log_pow, Real.log_inv] at *
  have le : Real.log (1+x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]
  nlinarith only [l,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (Fintype.card α))]

end CubeLower
