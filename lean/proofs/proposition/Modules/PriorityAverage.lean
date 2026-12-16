import SliceMean

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators
variable {N m q : ℕ} (E : Fin m → Finset (Fin N))
variable {S : Finset (Fin m)} (hS : Perfect E S)

noncomputable def priorityScore (r : ℕ) (K : ℝ) (v : Fin N) (y : ℝ) : ℝ :=
  y^(r-1) * Real.log (1+(BadIncident E hS v).card+K*y^((r-1)*r))

theorem vertex_mean {r : ℕ} (uniform : ∀ i, (E i).card = r) (v : Fin N) (K : ℝ)
    (degree : ((Incident E v).card:ℝ) ≤ K) :
    (∑ z : Fin N → Fin q, Real.log (positiveCap E hS z v))/(q:ℝ)^N ≤
      ∑ x : Fin q, priorityScore E hS r K v (((x.val:ℝ)+1)/q)/q := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin N → Fin q)) (fun z => z v)]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  have eq : (∑ z ∈ slice v x, Real.log (positiveCap E hS z v)) =
      ∑ z ∈ vSlice E hS v x, Real.log (positiveCap E hS z v) := by
    apply (Finset.sum_subset (Finset.filter_subset _ _)
      (f := fun z => Real.log (positiveCap E hS z v)) ?_).symm
    intro z hz hn
    have notEl : ¬ eligible z v ((E (matchedLabel E hS v)).erase v) :=
      fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp only [positiveCap,ite_eq_right notEl,Real.log_one]
  change (∑ z ∈ slice v x, Real.log (positiveCap E hS z v))/(q:ℝ)^N ≤ _
  rw [eq]
  simpa only [priorityScore,div_mul_eq_mul_div] using log_slice_mean E hS uniform v x K degree

theorem averaged_vertex_bound {r : ℕ} (hr : 0 < r) (uniform : ∀ i, (E i).card = r)
    (hq : 0 < q) (exist : (matchings E).Nonempty) (K : ℝ)
    (degree : ∀ v, ((Incident E v).card:ℝ) ≤ K) :
    ((matchings E).card:ℝ)*Real.log (matchings E).card ≤
      ∑ S ∈ matchings E, ∑ v : Fin N, ∑ x : Fin q,
        (if h : Perfect E S then
          priorityScore E h r K v (((x.val:ℝ)+1)/q) else 0)/q := by
  have qpow : 0 < (q:ℝ)^N := by
    have cast : 0 < (q:ℝ) := by exact_mod_cast hq
    positivity
  have count : (Fintype.card (Fin N → Fin q):ℝ) = (q:ℝ)^N := by
    simp
  have h := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin N → Fin q)))
    (f := fun _ => ((matchings E).card:ℝ)*Real.log (matchings E).card)
    (g := fun z => ∑ S ∈ matchings E, ∑ v : Fin N, Real.log (pointCapacity E z v S))
    (fun z _ => log_matching_support E hr uniform exist z)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,count,Finset.sum_comm] at h
  have bound :
      ((matchings E).card:ℝ)*Real.log (matchings E).card ≤
        ∑ S ∈ matchings E, ∑ v : Fin N,
          (∑ z : Fin N → Fin q, Real.log (pointCapacity E z v S)) / (q:ℝ)^N := by
    have hDiv : ((matchings E).card:ℝ)*Real.log (matchings E).card ≤
        (∑ S ∈ matchings E, ∑ z : Fin N → Fin q, ∑ v : Fin N,
          Real.log (pointCapacity E z v S)) / (q:ℝ)^N :=
      (le_div_iff₀ qpow).mpr (by simpa only [mul_comm] using h)
    rw [Finset.sum_div] at hDiv
    refine hDiv.trans_eq (Finset.sum_congr rfl fun S _ => ?_)
    rw [Finset.sum_comm,Finset.sum_div]
  refine bound.trans (Finset.sum_le_sum fun S hs => Finset.sum_le_sum fun v _ => ?_)
  have hp := (Finset.mem_filter.mp hs).2
  simpa only [pointCapacity,dite_eq_left hp] using vertex_mean E hp uniform v K (degree v)

end LabeledMatching
