import TypicalProjection
import WeightedSingleton

namespace CubeTypical

open CubePartitions SquareCount Set Finset
open scoped Classical BigOperators

variable {d : ℕ}

theorem singleton_card (P : Parts d) : gkwCount P 0 = (singletons P).ncard := by
  have eq : {C ∈ P | gkwCube C 0} =
      (fun v : Vertex d => ({v} : Set (Vertex d))) '' singletons P := by
    ext C
    constructor
    · rintro ⟨hC,h⟩
      obtain ⟨v,rfl⟩ := cube_dimension_zero.mp h
      exact ⟨v,hC,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨h,cube_dimension_zero.mpr ⟨v,rfl⟩⟩
  unfold gkwCount
  rw [eq,Set.ncard_image_of_injective _ Set.singleton_injective]

theorem deletion_square (P : Parts d) : gkwCount (nonsingletons P) 2 = gkwCount P 2 := by
  unfold gkwCount
  congr 1
  ext C
  constructor
  · rintro ⟨h,c⟩
    exact ⟨h.1,c⟩
  · rintro ⟨h,c⟩
    exact ⟨⟨h,fun zero => by
      have := cube_dimension_unique c zero
      omega⟩,c⟩

theorem sum_deletion_fibers (E : Parts d → Prop) (a w : ℝ)
    (bound : ∀ S : Set (Vertex d),
      ({P ∈ gkwPartitions 2 d {0,1,2} Set.univ | E P ∧ singletons P = S}.ncard:ℝ) ≤ a * w ^ S.ncard) :
    ({P ∈ gkwPartitions 2 d {0,1,2} Set.univ | E P}.ncard:ℝ) ≤ a * (1+w)^(2^d:ℕ) := by
  let P := {P ∈ gkwPartitions 2 d {0,1,2} Set.univ | E P}
  let U := (Set.toFinite P).toFinset
  let S (Q : Parts d) := (Set.toFinite (singletons Q)).toFinset
  have cnt := Finset.card_eq_sum_card_fiberwise
    (f := S) (s := U) (t := (Finset.univ : Finset (Vertex d)).powerset)
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
  have f (A : Finset (Vertex d)) :
      (U.filter (fun Q => S Q = A)).card = {Q ∈ P | singletons Q = (A : Set (Vertex d))}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Q
    simp only [Finset.mem_coe,Finset.mem_filter,U,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    apply and_congr_right
    intro _
    constructor
    · intro h
      simpa [S] using congrArg (fun X : Finset (Vertex d) => (X : Set (Vertex d))) h
    · intro h
      apply Finset.coe_injective
      simpa [S] using h
  simp_rw [f] at cnt
  have sum : (P.ncard:ℝ) = ∑ A ∈ (Finset.univ : Finset (Vertex d)).powerset,
      ({Q ∈ P | singletons Q = (A : Set (Vertex d))}.ncard:ℝ) := by
    rw [Set.ncard_eq_toFinset_card P]
    exact_mod_cast cnt
  change (P.ncard:ℝ) ≤ _
  rw [sum]
  calc
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Vertex d)).powerset, a*w^A.card := by
      apply Finset.sum_le_sum
      intro A _
      have eq : {Q ∈ P | singletons Q = (↑A : Set (Vertex d))} =
          {Q ∈ gkwPartitions 2 d {0,1,2} Set.univ | E Q ∧ singletons Q = (↑A : Set (Vertex d))} := by
        ext Q
        simp only [P,Set.mem_ofPred_eq]
        tauto
      simpa only [eq,Set.ncard_coe_finset] using bound (↑A : Set (Vertex d))
    _ = _ := by
      rw [← Finset.mul_sum,CubeLower.weighted_powerset,Finset.card_univ]
      simp [Vertex,GKWPoint]

theorem deletion_event_fiber (E : Parts d → Prop) (E' : Parts d → Prop)
    (D : Set (Vertex d))
    (transfer : ∀ P ∈ gkwPartitions 2 d {0,1,2} Set.univ,
      E P → singletons P = D → E' (nonsingletons P)) :
    {P ∈ gkwPartitions 2 d {0,1,2} Set.univ | E P ∧ singletons P = D}.ncard ≤
    {P ∈ gkwPartitions 2 d {1,2} (Set.univ \ D) | E' P}.ncard := by
  apply Set.ncard_le_ncard_of_injOn (ht := Set.toFinite _) nonsingletons
  · intro P hp
    refine ⟨?_,transfer P hp.1 hp.2.1 hp.2.2⟩
    rw [← hp.2.2]
    exact nonsingletons_valid hp.1
  · intro P hp Q hq eq
    have p := recover_singletons P
    have q := recover_singletons Q
    rw [eq,hp.2.2,← hq.2.2] at p
    exact p.trans q.symm

end CubeTypical
