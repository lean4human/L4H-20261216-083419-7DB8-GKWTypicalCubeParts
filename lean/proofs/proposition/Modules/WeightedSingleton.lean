import SingletonDeletion
import SingletonSupport

namespace SquareCount

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

theorem count_with_singletons {d : ℕ} (A : Set (V d)) (K : ℝ)
    (pure : ∀ A' : Set (V d), ∀ b : ℕ, gkwBalanced A' b →
      ((gkwPartitions 2 d {1,2} A').ncard:ℝ) ≤ Real.exp ((b:ℝ)*leading d + K*errScale d)) :
    ((gkwPartitions 2 d {0,1,2} A).ncard:ℝ) ≤
      Real.exp ((A.ncard:ℝ)/2*leading d + K*errScale d) *
        (1+Real.exp (-(leading d)/2)) ^ A.ncard := by
  let U := (Set.toFinite A).toFinset
  let P := gkwPartitions 2 d {0,1,2} A
  let sing (Q : Set (Part d)) := (Set.toFinite (singletons Q)).toFinset
  have maps : (↑((Set.toFinite P).toFinset) : Set (Set (Part d))).MapsTo sing (↑U.powerset) := by
    intro Q hQ
    have h : Q ∈ P := by simpa using hQ
    apply Finset.mem_powerset.mpr
    intro v hv
    have hit : v ∈ singletons Q := by simpa [sing] using hv
    have sub := singleton_subset h hit
    simpa [U] using sub
  let common := Real.exp ((A.ncard:ℝ)/2*leading d + K*errScale d)
  let w := Real.exp (-(leading d)/2)
  have part (D : Finset (V d)) (hD : D ∈ U.powerset) :
      ({Q ∈ P | sing Q = D}.ncard:ℝ) ≤ common*w^D.card := by
    have sub : (↑D : Set (V d)) ⊆ A := by
      intro v hv
      have inc := Finset.mem_powerset.mp hD
      have hit : v ∈ U := inc hv
      simpa [U] using hit
    have dcard : (↑D : Set (V d)).ncard = D.card := Set.ncard_coe_finset _
    have eq : {Q ∈ P | sing Q = D} = {Q ∈ P | singletons Q = (↑D : Set (V d))} := by
      ext Q
      refine and_congr_right (fun _ => ?_)
      constructor
      · intro h
        simpa [sing] using congrArg (fun X : Finset (V d) => (X : Set (V d))) h
      · intro h
        apply Finset.coe_injective
        simpa [sing] using h
    have raw := deletion_fiber (A := A) (↑D : Set (V d))
    rw [← eq] at raw
    have cf : (({Q ∈ P | sing Q = D}).ncard:ℝ) ≤
        ((gkwPartitions 2 d {1,2} (A\(↑D : Set (V d)))).ncard:ℝ) := by
      exact_mod_cast raw
    by_cases no : (gkwPartitions 2 d {1,2} (A\(↑D : Set (V d)))).Nonempty
    · obtain ⟨Q,hQ⟩ := no
      obtain ⟨b,bal⟩ := balanced_index hQ
      have n := total_of_balanced bal
      rw [Set.ncard_sdiff sub,dcard] at n
      have cardSub : D.card ≤ A.ncard := dcard ▸ Set.ncard_le_ncard sub
      have realSub : (A.ncard:ℝ) - (D.card:ℝ) = 2*(b:ℝ) := by
        have cast : (((A.ncard-D.card:ℕ):ℝ)) = (2:ℝ)*b := by exact_mod_cast n
        rwa [Nat.cast_sub cardSub] at cast
      refine cf.trans ((pure _ _ bal).trans_eq ?_)
      unfold common w
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      nlinarith only [congrArg (fun x : ℝ => x*leading d) realSub]
    · rw [Set.not_nonempty_iff_eq_empty.mp no,Set.ncard_empty,Nat.cast_zero] at cf
      exact cf.trans (by positivity)
  have cnt := Finset.card_eq_sum_card_fiberwise maps
  have fiber (D : Finset (V d)) :
      (((Set.toFinite P).toFinset).filter fun Q => sing Q = D).card =
        {Q ∈ P | sing Q = D}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Q
    simp
  simp_rw [fiber] at cnt
  have sum : (P.ncard:ℝ) = ∑ D ∈ U.powerset, ({Q ∈ P | sing Q = D}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card P]
    exact_mod_cast cnt
  change (P.ncard:ℝ) ≤ _
  rw [sum]
  calc
    _ ≤ ∑ D ∈ U.powerset, common*w^D.card := Finset.sum_le_sum part
    _ = _ := by rw [← Finset.mul_sum,CubeLower.weighted_powerset,← Set.ncard_eq_toFinset_card A]

end SquareCount
