import TrimmedGraph
import DegreeConcentration

namespace SquarePacking

open Finset Set
open scoped Classical

variable {d b : ℕ}

theorem trimmed_deficit (B : Packing d) (L : Fin b ≃ onSide (clear B) 0)
    (R : Fin b ≃ onSide (clear B) 1) (r : ℝ) (q : ℕ)
    (r0 : 0 ≤ r) (qlo : gkwP*d+r ≤ q) (qhi : (q:ℝ) ≤ gkwP*d+r+1) :
    ((b*q-(trimmedEdges B L R r).card:ℕ):ℝ) ≤
      (b:ℝ)*(2*r+1) + badDegreeCount r B*((q:ℝ)+d) := by
  let E := residualEdges B L R
  let T := trimmedEdges B L R r
  let badL := Finset.univ.filter (fun i : Fin b => r < |(gkwDeg (clear B) (L i):ℝ)-gkwP*d|)
  let badR := Finset.univ.filter (fun j : Fin b => r < |(gkwDeg (clear B) (R j):ℝ)-gkwP*d|)
  have hT : T ⊆ E := trimmed_subset B L R r
  have hcap : T.card ≤ b*q := by
    rw [← card_sum_rows]
    exact (Finset.sum_le_sum (fun i _ => trimmed_row B L R r q qlo i)).trans_eq (by simp)
  have perRow (i : Fin b) : (q:ℝ)-((E.filter fun e => e.1=i).card:ℝ) ≤
      (2*r+1) + (if i ∈ badL then (q:ℝ) else 0) := by
    rw [residual_row B L R]
    by_cases h : i ∈ badL
    · rw [ite_eq_left h]
      have hd : 0 ≤ (gkwDeg (clear B) (L i):ℝ) := Nat.cast_nonneg _
      linarith
    · rw [ite_eq_right h]
      have close : |(gkwDeg (clear B) (L i):ℝ)-gkwP*d| ≤ r := by simpa [badL] using h
      linarith only [(abs_le.mp close).1,qhi]
  have estimateE : (b:ℝ)*q-(E.card:ℝ) ≤ (b:ℝ)*(2*r+1)+(badL.card:ℝ)*q := by
    have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => perRow i)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_sum,card_sum_rows,Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter] using s
  have lostSubset : E \ T ⊆ (badL.biUnion (fun i => E.filter (fun e => e.1=i))) ∪
      (badR.biUnion (fun j => E.filter (fun e => e.2=j))) := by
    intro e he
    obtain ⟨original,removed⟩ := Finset.mem_sdiff.mp he
    have why : r < |(gkwDeg (clear B) (L e.1):ℝ)-gkwP*d| ∨
        r < |(gkwDeg (clear B) (R e.2):ℝ)-gkwP*d| := by
      contrapose! removed
      exact Finset.mem_filter.mpr ⟨original,removed⟩
    rcases why with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e.1,by simp [badL,h],
        Finset.mem_filter.mpr ⟨original,rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.2,by simp [badR,h],
        Finset.mem_filter.mpr ⟨original,rfl⟩⟩)
  have boundL : (badL.biUnion (fun i => E.filter (fun e => e.1=i))).card ≤ badL.card*d := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ badL, d := Finset.sum_le_sum (fun i _ => (residual_row B L R i).trans_le (degree_upper B (L i)))
      _ = _ := by simp
  have boundR : (badR.biUnion (fun j => E.filter (fun e => e.2=j))).card ≤ badR.card*d := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ badR, d := Finset.sum_le_sum (fun j _ => (residual_col B L R j).trans_le (degree_upper B (R j)))
      _ = _ := by simp
  have lost : (E \ T).card ≤ (badL.card+badR.card)*d :=
    (Finset.card_le_card lostSubset).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add boundL boundR).trans_eq (Nat.add_mul ..).symm))
  have totalBad : (badL.card+badR.card:ℝ) ≤ badDegreeCount r B := by
    let Bad : Set (V d) := {v ∈ clear B | r < |(gkwDeg (clear B) v:ℝ)-gkwP*d|}
    let f : (↥badL ⊕ ↥badR) → Bad := fun e =>
      match e with
      | Sum.inl i => ⟨L i.1, (L i.1).2.1, (Finset.mem_filter.mp i.2).2⟩
      | Sum.inr j => ⟨R j.1, (R j.1).2.1, (Finset.mem_filter.mp j.2).2⟩
    have inj : Function.Injective f := by
      intro u v eq
      have val := congrArg Subtype.val eq
      cases u with
      | inl i =>
        cases v with
        | inl j => exact congrArg Sum.inl (Subtype.ext (L.injective (Subtype.ext val)))
        | inr j =>
          have s := (L i.1).2.2
          have t := (R j.1).2.2
          change (L i.1 : V d) = (R j.1 : V d) at val
          rw [val,t] at s
          omega
      | inr i =>
        cases v with
        | inl j =>
          have s := (R i.1).2.2
          have t := (L j.1).2.2
          change (R i.1 : V d) = (L j.1 : V d) at val
          rw [val,t] at s
          omega
        | inr j => exact congrArg Sum.inr (Subtype.ext (R.injective (Subtype.ext val)))
    have h := Fintype.card_le_of_injective f inj
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Set.fintypeCard_eq_ncard] at h
    change ((badL.card:ℕ):ℝ) + ((badR.card:ℕ):ℝ) ≤ (Bad.ncard:ℝ)
    exact_mod_cast h
  have dnon : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have qnon : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have castLost : ((E \ T).card:ℝ) ≤ (badL.card+badR.card:ℝ)*d := by exact_mod_cast lost
  have lostEq : ((E \ T).card:ℝ) + T.card = E.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hT
  have bq : (badL.card:ℝ) * q ≤ badDegreeCount r B * q := by
    exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) totalBad) qnon
  have bd := mul_le_mul_of_nonneg_right totalBad dnon
  change ((b*q-T.card:ℕ):ℝ) ≤ _
  rw [Nat.cast_sub hcap,Nat.cast_mul]
  linarith only [estimateE,castLost,lostEq,bq,bd,
    show badDegreeCount r B*((q:ℝ)+d) = badDegreeCount r B*q + badDegreeCount r B*d by ring]

end SquarePacking
