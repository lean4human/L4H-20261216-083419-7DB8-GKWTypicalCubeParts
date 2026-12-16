import CodegreeBound
import PriorityGrid

namespace LabeledMatching

open Set Finset MeasureTheory
open scoped Classical BigOperators Interval

noncomputable def envelope (r : ℕ) (K B y : ℝ) : ℝ :=
  y^(r-1)*Real.log (1+B+K*y^((r-1)*r))

theorem vertex_sum_bound {N m r : ℕ} (E : Fin m → Finset (Fin N))
    (uniform : ∀ i, (E i).card = r) (hN : 0 < N) {S : Finset (Fin m)} (perf : Perfect E S)
    (K : ℝ) (hK : 0 ≤ K) (y : ℝ) (hy : 0 ≤ y) :
    ∑ v : Fin N, priorityScore E perf r K v y ≤
      N * envelope r K (2*(r.choose 2:ℝ)*codegree E) y := by
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  let p (v : Fin N) : ℝ := 1+(BadIncident E perf v).card + K*y^((r-1)*r)
  have pp (v : Fin N) : 0 < p v := by dsimp [p]; positivity
  have weights : ∑ _ : Fin N, (N:ℝ)⁻¹ = 1 := by simp [np.ne']
  have conc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have jensen := conc.le_map_sum (t := (Finset.univ : Finset (Fin N)))
    (w := fun _ => (N:ℝ)⁻¹) (p := p) (fun _ _ => by positivity) weights (fun v _ => pp v)
  simp only [smul_eq_mul] at jensen
  rw [← Finset.mul_sum,← Finset.mul_sum,← div_eq_inv_mul,← div_eq_inv_mul] at jensen
  have exceptional : (∑ v : Fin N, ((BadIncident E perf v).card:ℝ)) ≤
      2*N*(r.choose 2:ℝ)*codegree E := by
    exact_mod_cast bad_bounded E perf uniform
  have avg : (∑ v : Fin N, p v)/(N:ℝ) ≤ 1+2*(r.choose 2:ℝ)*codegree E + K*y^((r-1)*r) := by
    apply (div_le_iff₀ np).2
    simp only [p,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    nlinarith only [exceptional]
  have pavg : 0 < (∑ v : Fin N, p v)/(N:ℝ) := by
    refine div_pos (Finset.sum_pos (fun v _ => pp v) ?_) np
    exact ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  have bound := (div_le_iff₀ np).mp (jensen.trans (Real.log_le_log pavg avg))
  unfold priorityScore envelope
  rw [← Finset.mul_sum]
  change y^(r-1)*(∑ v : Fin N, Real.log (p v)) ≤ _
  exact (mul_le_mul_of_nonneg_left bound (pow_nonneg hy _)).trans_eq (by ring)

theorem envelope_cont (r : ℕ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ContinuousOn (envelope r K B) (Icc 0 1) := by
  unfold envelope
  apply (continuous_id.pow _).continuousOn.mul
  apply ((continuous_const.add (continuous_const.mul (continuous_id.pow _))).continuousOn).log
  intro y hy
  exact (show 0 < 1+B+K*y^((r-1)*r) from by have := hy.1; positivity).ne'

theorem envelope_mono (r : ℕ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    MonotoneOn (envelope r K B) (Icc 0 1) := by
  intro x hx y _ hxy
  unfold envelope
  have xp := hx.1
  have yp := xp.trans hxy
  apply mul_le_mul (pow_le_pow_left₀ xp hxy _) _ _ (pow_nonneg yp _)
  · apply Real.log_le_log (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp hxy _) hK) _
  · apply Real.log_nonneg
    linarith [mul_nonneg hK (pow_nonneg xp ((r-1)*r))]

theorem log_matching_integral {N m r : ℕ} (E : Fin m → Finset (Fin N))
    (hr : 0 < r) (hN : 0 < N) (uniform : ∀ i, (E i).card = r)
    (exist : (matchings E).Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (degree : ∀ v, ((Incident E v).card:ℝ) ≤ K) :
    Real.log (matchings E).card ≤
      N*(∫ y in (0:ℝ)..1, envelope r K (2*(r.choose 2:ℝ)*codegree E) y) := by
  let B : ℝ := 2*(r.choose 2:ℝ)*codegree E
  let f := envelope r K B
  have bB : 0 ≤ B := by unfold B; positivity
  have cardPos : 0 < ((matchings E).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr exist
  apply remove_grid_error (C := (N:ℝ)*(f 1-f 0))
  intro q hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have all := averaged_vertex_bound E hr uniform hq exist K degree
  have upS (S : Finset (Fin m)) (hS : S ∈ matchings E) :
      (∑ v : Fin N, ∑ x : Fin q, (if h : Perfect E S then
        priorityScore E h r K v (((x.val:ℝ)+1)/q) else 0)/q) ≤
        N*(∑ x : Fin q, f (((x.val:ℝ)+1)/q)/q) := by
    have perf := (Finset.mem_filter.mp hS).2
    rw [Finset.sum_comm,Finset.mul_sum]
    simp only [dite_eq_left perf,← Finset.sum_div]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (vertex_sum_bound E uniform hN perf K hK _ (by positivity)) qp.le
  have bound := all.trans (Finset.sum_le_sum upS)
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have grid := upper_grid f (envelope_cont _ hK bB) (envelope_mono _ hK bB) q hq
  have hh := le_of_mul_le_mul_left bound cardPos
  exact hh.trans ((mul_le_mul_of_nonneg_left grid (Nat.cast_nonneg N)).trans_eq (by ring))

end LabeledMatching
