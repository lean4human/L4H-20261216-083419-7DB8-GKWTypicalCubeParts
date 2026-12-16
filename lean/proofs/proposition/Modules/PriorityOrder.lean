import PrioritySupport

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N m q : ℕ} (E : Fin m → Finset (Fin N))

def priorityKey (z : Fin N → Fin q) (v : Fin N) : ℕ := (z v).val * N + v.val

instance priorityTotal (z : Fin N → Fin q) : Std.Total (fun v w => priorityKey z w ≤ priorityKey z v) :=
  ⟨fun _ _ => le_total _ _⟩

instance priorityTrans (z : Fin N → Fin q) : IsTrans (Fin N) (fun v w => priorityKey z w ≤ priorityKey z v) :=
  ⟨fun _ _ _ h g => g.trans h⟩

theorem priority_strict (z : Fin N → Fin q) {v w : Fin N} (h : z v < z w) :
    priorityKey z v < priorityKey z w := by
  have t : (z v).val + 1 ≤ (z w).val := h
  have step := Nat.mul_le_mul_right N t
  unfold priorityKey
  rw [Nat.add_mul,one_mul] at step
  have hv := v.isLt
  omega

instance priorityAntisymm (z : Fin N → Fin q) : Std.Antisymm (fun v w => priorityKey z w ≤ priorityKey z v) :=
  ⟨fun v w p q => by
    have same := le_antisymm q p
    have eq : z v = z w := by
      rcases lt_trichotomy (z v) (z w) with h | e | h
      · exact ((priority_strict z h).ne same).elim
      · exact e
      · exact ((priority_strict z h).ne same.symm).elim
    apply Fin.ext
    unfold priorityKey at same
    rw [eq] at same
    omega⟩

noncomputable def priorityOrder (z : Fin N → Fin q) : List (Fin N) :=
  (Finset.univ : Finset (Fin N)).sort (fun v w => priorityKey z w ≤ priorityKey z v)

theorem priority_members (z : Fin N → Fin q) (v : Fin N) :
    v ∈ priorityOrder z := by simp [priorityOrder]

theorem larger_before {z : Fin N → Fin q} {I J : List (Fin N)} {v w : Fin N}
    (split : priorityOrder z = I ++ v::J) (larger : z v < z w) : w ∈ I := by
  have ord : (priorityOrder z).Pairwise (fun i j => priorityKey z j ≤ priorityKey z i) := by
    unfold priorityOrder
    apply Finset.pairwise_sort
  have hw := priority_members z w
  rw [split,List.mem_append] at hw
  rcases hw with h | h
  · exact h
  · rw [split,List.pairwise_append] at ord
    have tail := (List.pairwise_cons.mp ord.2.1).1
    rcases List.mem_cons.mp h with eq | h
    · exact (larger.ne' (congrArg z eq)).elim
    · exact (not_le_of_gt (priority_strict z larger) (tail w h)).elim

theorem log_matching_support {r : ℕ} (hr : 0 < r) (uniform : ∀ i, (E i).card = r)
    (exist : (matchings E).Nonempty) (z : Fin N → Fin q) :
    ((matchings E).card:ℝ)*Real.log (matchings E).card ≤
      ∑ S ∈ matchings E, ∑ v : Fin N, Real.log (pointCapacity E z v S) := by
  let I := priorityOrder z
  let obs := fun v S => edgeOf E S v
  let cap := pointCapacity E z
  have valid := budget_of_prefix obs cap (matchings E) I
    (matching_inj E hr uniform (priority_members z))
    (fun L v R split S hs =>
      finite_prefix_bound E z v L (fun _ h => larger_before split h) (Finset.mem_filter.mp hs).2)
  have h := log_support_bound exist valid
  have nodup : I.Nodup := Finset.sort_nodup _ _
  have sumEq (g : Fin N → ℝ) : (I.map g).sum = ∑ v : Fin N, g v := by
    have set : I.toFinset = Finset.univ := by ext v; simp [I,priority_members]
    rw [← set]
    exact (List.sum_toFinset _ nodup).symm
  simpa only [sumEq,cap] using h

end LabeledMatching
