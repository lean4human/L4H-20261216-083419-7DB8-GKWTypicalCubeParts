import Recover

namespace CubeLayers

open Set Finset
open scoped Classical

abbrev Family (k : ℕ) := Set (Set (Set (V k)))

def fiber {k : ℕ} (A : Family k) (S : Set (V k)) : Family k :=
  {P ∈ A | singletonVerts P = S}

noncomputable def a {k : ℕ} (A : Family k) (S : Set (V k)) : ℝ :=
  (fiber A S).ncard

theorem glue_count {k r : ℕ} {D : Set ℕ} (A : Family k)
    (valid : A ⊆ gkwPartitions 2 k (insert 0 D) univ) :
    ∑ S : Set (V k), a A S ^ (2^r : ℕ) ≤ gkwF 2 (k+r) (insert r D) := by
  let X := Σ S : Set (V k), V r → ↥(fiber A S)
  let Y := ↥(gkwPartitions 2 (k+r) (insert r D) (univ : Set (V (k+r))))
  let image (p : X) : Y :=
    ⟨glue p.1 (fun y => (p.2 y).1), glue_valid (fun y => valid (p.2 y).2.1)
      (fun y => (p.2 y).2.2)⟩
  have injective : Function.Injective image := by
    intro p q eq
    have glued : glue p.1 (fun y => (p.2 y).1) = glue q.1 (fun y => (q.2 y).1) :=
      congrArg Subtype.val eq
    have each (y : V r) : (p.2 y).1 = (q.2 y).1 := by
      rw [← slice_glue (fun v => valid (p.2 v).2.1) (fun v => (p.2 v).2.2) y,
          ← slice_glue (fun v => valid (q.2 v).2.1) (fun v => (q.2 v).2.2) y, glued]
    have same : p.1 = q.1 := by
      let y : V r := fun _ => 0
      calc
        p.1 = singletonVerts (p.2 y).1 := (p.2 y).2.2.symm
        _ = singletonVerts (q.2 y).1 := congrArg singletonVerts (each y)
        _ = q.1 := (q.2 y).2.2
    cases p with
    | mk s p =>
      cases q with
      | mk t q =>
        change s = t at same
        subst t
        congr 1
        funext y
        exact Subtype.ext (each y)
  have bound := Nat.card_le_card_of_injective image injective
  have layers : Fintype.card (V r) = 2^r := by simp [V, GKWPoint]
  have cardX : Nat.card X = ∑ S : Set (V k), (fiber A S).ncard ^ (2^r : ℕ) := by
    unfold X
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro S _
    rw [Fintype.card_fun,layers, Set.fintypeCard_eq_ncard]
  rw [cardX,Nat.card_coe_set_eq] at bound
  unfold a gkwF
  exact_mod_cast bound

end CubeLayers
