import PriorityBoxes

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N m q : ℕ} (E : Fin m → Finset (Fin N))
variable {S : Finset (Fin m)} (hS : Perfect E S)

noncomputable def vSlice (zv : Fin N) (x : Fin q) : Finset (Fin N → Fin q) :=
  (slice zv x).filter fun z => eligible z zv ((E (matchedLabel E hS zv)).erase zv)

theorem card_vSlice {r : ℕ} (uniform : ∀ i, (E i).card = r) (v : Fin N) (x : Fin q) :
    ((vSlice E hS v x).card:ℝ)/(q:ℝ)^N = (((x.val:ℝ)+1)/q)^(r-1)/q := by
  have h : ((E (matchedLabel E hS v)).erase v).card = r-1 := by
    rw [Finset.card_erase_of_mem (matchedLabel_mem E hS v).2,uniform]
  unfold vSlice
  rw [box_ratio v x _ (Finset.notMem_erase _ _),h]

theorem available_ratio {r : ℕ} (uniform : ∀ i, (E i).card = r) (v : Fin N) (x : Fin q)
    {i : Fin m} (hi : i ∈ GoodIncident E hS v) :
    (((vSlice E hS v x).filter fun z => eligible z v (distant E hS i v)).card:ℝ) /
        (q:ℝ)^N = (((x.val:ℝ)+1)/q)^((r-1)+(r-1)*r)/q := by
  obtain ⟨inc,good⟩ := Finset.mem_filter.mp hi
  have hv : v ∈ E i := (Finset.mem_filter.mp inc).2
  let U := (E (matchedLabel E hS v)).erase v
  let V := distant E hS i v
  have eq : (vSlice E hS v x).filter (fun z => eligible z v V) =
      (slice v x).filter (fun z => eligible z v (U ∪ V)) := by
    ext z
    simp only [vSlice,Finset.mem_filter,eligible_union,U,and_assoc]
  have dis : Disjoint U V := (distant_disjoint E hS hv good).symm.mono_left (Finset.erase_subset _ _)
  have nv : v ∉ U ∪ V := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.notMem_erase _ _ h
    · exact Finset.disjoint_left.mp (distant_disjoint E hS hv good) h (matchedLabel_mem E hS v).2
  rw [eq,box_ratio v x _ nv,Finset.card_union_of_disjoint dis]
  have u : U.card = r-1 := by unfold U; rw [Finset.card_erase_of_mem (matchedLabel_mem E hS v).2,uniform]
  rw [u,distant_card E hS uniform hv good]

theorem log_slice_mean {r : ℕ} (uniform : ∀ i, (E i).card = r) (v : Fin N) (x : Fin q)
    (K : ℝ) (degree : ((Incident E v).card:ℝ) ≤ K) :
    (∑ z ∈ vSlice E hS v x, Real.log (positiveCap E hS z v)) / (q:ℝ)^N ≤
      ((((x.val:ℝ)+1)/q)^(r-1)/q) *
        Real.log (1+(BadIncident E hS v).card + K*(((x.val:ℝ)+1)/q)^((r-1)*r)) := by
  let F := vSlice E hS v x
  let y : ℝ := ((x.val:ℝ)+1)/q
  let a : ℝ := 1+(BadIncident E hS v).card
  let G := GoodIncident E hS v
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from Nat.zero_lt_of_lt x.isLt)
  have ypos : 0 < y := by dsimp [y]; positivity
  have qpow : 0 < (q:ℝ)^N := by positivity
  have fpos : 0 < (F.card:ℝ) := by
    have h := card_vSlice E hS uniform v x
    exact (div_pos_iff.mp (h.trans_gt (show 0 < y^(r-1)/q by positivity))).resolve_right
      (fun out => qpow.not_gt out.2) |>.1
  have weights : ∑ z ∈ F, (F.card:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ fpos.ne']
  have conc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have jensen := conc.le_map_sum (t := F) (w := fun _ => (F.card:ℝ)⁻¹)
    (p := fun z => positiveCap E hS z v)
    (fun _ _ => inv_nonneg.mpr fpos.le) weights (fun z _ => pos_cap E hS z v)
  simp only [smul_eq_mul] at jensen
  rw [← Finset.mul_sum,← Finset.mul_sum,← div_eq_inv_mul,← div_eq_inv_mul] at jensen
  have capEq (z : Fin N → Fin q) (hz : z ∈ F) :
      positiveCap E hS z v = a+((G.filter fun i => eligible z v (distant E hS i v)).card:ℝ) := by
    unfold positiveCap
    rw [ite_eq_left (Finset.mem_filter.mp hz).2]
  have mass :
      (∑ z ∈ F, positiveCap E hS z v)/(F.card:ℝ) ≤ a+K*y^((r-1)*r) := by
    have localEq (z : Fin N → Fin q) (hz : z ∈ F) :
        positiveCap E hS z v = a+∑ i ∈ G, if eligible z v (distant E hS i v) then 1 else 0 := by
      rw [capEq z hz,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    have fratio : (F.card:ℝ)/(q:ℝ)^N = y^(r-1)/q := card_vSlice E hS uniform v x
    have part (i : Fin m) (hi : i ∈ G) :
        ((F.filter fun z => eligible z v (distant E hS i v)).card:ℝ) =
          (F.card:ℝ)*y^((r-1)*r) := by
      have hh := available_ratio E hS uniform v x hi
      change ((F.filter fun z => eligible z v (distant E hS i v)).card:ℝ)/(q:ℝ)^N =
        y^((r-1)+(r-1)*r)/q at hh
      rw [pow_add, mul_div_right_comm,← fratio,div_mul_eq_mul_div] at hh
      have h := congrArg (fun y : ℝ => y * (q:ℝ)^N) hh
      simpa only [div_mul_cancel₀ _ qpow.ne'] using h
    have sumEq :
        (∑ z ∈ F, positiveCap E hS z v) = (F.card:ℝ)*a +
          ∑ i ∈ G, ((F.filter fun z => eligible z v (distant E hS i v)).card:ℝ) := by
      rw [Finset.sum_congr rfl localEq,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [sumEq,Finset.sum_congr rfl part,Finset.sum_const,nsmul_eq_mul]
    have hG : (G.card:ℝ) ≤ ((Incident E v).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (Incident E v))
    have le := hG.trans degree
    apply (div_le_iff₀ fpos).2
    nlinarith only [mul_le_mul_of_nonneg_right le
      (show 0 ≤ (F.card:ℝ)*y^((r-1)*r) by positivity)]
  have nonneg : 0 < (∑ z ∈ F, positiveCap E hS z v) / F.card :=
    div_pos (Finset.sum_pos (fun _ _ => pos_cap E hS _ v)
      (Finset.card_pos.mp (by exact_mod_cast fpos))) fpos
  have log := jensen.trans (Real.log_le_log nonneg mass)
  have h := mul_le_mul_of_nonneg_left log (show 0 ≤ (F.card:ℝ)/(q:ℝ)^N by positivity)
  have ffrac : (F.card:ℝ)/(q:ℝ)^N = y^(r-1)/q := card_vSlice E hS uniform v x
  rw [show (F.card:ℝ)/(q:ℝ)^N *
        ((∑ z ∈ F, Real.log (positiveCap E hS z v)) / F.card) =
      (∑ z ∈ F, Real.log (positiveCap E hS z v)) / (q:ℝ)^N by field_simp,
      ffrac] at h
  exact h

end LabeledMatching
