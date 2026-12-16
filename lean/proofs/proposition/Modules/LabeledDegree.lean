import LabelIncidence

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d k b : ℕ} {A : Set (V d)}

theorem label_degree (bal : gkwBalanced A b) (v : V d) :
    (labelsAt k A v).card ≤ b*d*d + k*d.choose 2 := by
  rw [labelsAt,label_filter_card k (fun C => v ∈ C)]
  change ((edgePairs A).filter fun P => v ∈ support P).card +
    (through A 2 v).card*k ≤ _
  have e := (edge_pair_degree (A := A) v).trans (Nat.mul_le_mul_left d (edges_bound bal))
  have s := Nat.mul_le_mul_right k (through_bound A 2 v)
  calc
    _ ≤ d*(b*d)+(d.choose 2)*k := Nat.add_le_add e s
    _ = _ := by ring

def containsPair (v w : V d) (C : Set (V d)) := v ∈ C ∧ w ∈ C

noncomputable def pairLabels (k : ℕ) (A : Set (V d)) (v w : V d) : Finset (labels A k) :=
  Finset.univ.filter (fun L => containsPair v w (labelSupport A L))

theorem square_pair_filter (A : Set (V d)) (v w : V d) :
    (cubes A 2).filter (containsPair v w) = ((through A 2 v).filter fun C => w ∈ C) := by
  ext C
  simp only [through,containsPair,Finset.mem_filter]
  tauto

theorem edge_pair_filter (A : Set (V d)) (v w : V d) :
    (edgePairs A).filter (fun P => containsPair v w (support P)) =
      (edgePairs A).filter (fun P => v ∈ support P ∧ w ∈ support P) := by
  ext P
  exact (Finset.mem_filter (p := fun Q => containsPair v w (support Q))).trans
    (Finset.mem_filter (p := fun Q => v ∈ support Q ∧ w ∈ support Q)).symm

theorem label_pair_filter (v w : V d) :
    (pairLabels k A v w).card =
      ((edgePairs A).filter fun P => v ∈ support P ∧ w ∈ support P).card +
      ((through A 2 v).filter fun C => w ∈ C).card*k := by
  unfold pairLabels
  exact (label_filter_card (A := A) k (containsPair v w)).trans
    (congrArg₂ (fun (a b : ℕ) => a+b*k)
      (congrArg Finset.card (edge_pair_filter A v w))
      (congrArg Finset.card (square_pair_filter A v w)))

theorem label_codegree (bal : gkwBalanced A b) (v w : V d) (ne : v ≠ w) :
    (pairLabels k A v w).card ≤
      b*d+d*d+k*(d-1) := by
  rw [label_pair_filter]
  have e : ((edgePairs A).filter fun P => v ∈ support P ∧ w ∈ support P).card ≤ b*d+d*d :=
    (edge_pair_codegree (A := A) v w ne).trans (Nat.add_le_add_right (edges_bound bal) (d*d))
  have s : ((through A 2 v).filter (fun C => w ∈ C)).card*k ≤ (d-1)*k :=
    Nat.mul_le_mul_right k (by simpa using through_pair_bound A 2 ne)
  exact (Nat.add_le_add e s).trans_eq (by ring)

theorem vertex_count (bal : gkwBalanced A b) :
    Nat.card A = 2*b := by
  have z : (parityPart A 0).ncard = b := bal 0 (by decide)
  have o : (parityPart A 1).ncard = b := bal 1 (by decide)
  rw [Nat.card_coe_set_eq,← parity_sum A,z,o]
  omega

noncomputable def liftLabel (L : labels A k) : Finset ↥A :=
  Finset.univ.filter fun v => v.1 ∈ labelSupport A L

theorem liftLabel_card (L : labels A k) : (liftLabel L).card = 4 := by
  let e : ↥(liftLabel L) ≃ ↥(labelSupport A L) :=
    {toFun := fun v => ⟨v.1.1,(Finset.mem_filter.mp v.2).2⟩
     invFun := fun v => ⟨⟨v.1,label_sub A L v.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.2⟩⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  have hc : (liftLabel L).card = (labelSupport A L).ncard := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  exact hc.trans (label_card A L)

end SquareCount
