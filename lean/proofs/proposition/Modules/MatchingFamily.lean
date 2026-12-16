import PerPackingBound

namespace SquarePacking

open Set Finset
open scoped Classical

theorem matching_family (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (C0 : 0 ≤ C)
    (hlog : 3 ≤ Real.log (d:ℝ)) (hr : gkwRho d ≤ 1) :
    ∃ A ⊆ gkwPartitions 2 d {0,1,2} Set.univ,
      (∀ P ∈ A, ∀ j : ℕ, j < 2 →
        ({v : V d | {v} ∈ P ∧ gkwSide v = j}.ncard : ℝ)
          ≤ singletonAllowance C*gkwN d*gkwRho d) ∧
      ((goodPacks d C).card:ℝ) * Real.exp (gkwP*gkwN d*(Real.log (gkwP*d)-1) -
        (2+4*singletonAllowance C)*gkwN d*gkwRho d*Real.log d) ≤ (A.ncard:ℝ) := by
  let M := goodMatchings d C (by omega : 1 ≤ d)
  let aExp := Real.exp (gkwP*gkwN d*(Real.log (gkwP*d)-1) -
    (2+4*singletonAllowance C)*gkwN d*gkwRho d*Real.log d)
  apply union_of_finishes M (by omega) ?_ aExp ?_
  · intro B S hs
    let b := 2^(d-1)-2*B.1.ncard
    let L := parityIndex B.1 0 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 0 (by decide))
    let R := parityIndex B.1 1 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 1 (by decide))
    let r := (d:ℝ)*gkwRho d
    let E := trimmedEdges B.1 L R r
    let a := defect b (qChoice d) E.card
    have hh : S ∈ NearPerfect.near E a := hs
    obtain ⟨sub,hmatch,hsize⟩ := Finset.mem_filter.mp hh
    have aBound : (a:ℝ) ≤ singletonAllowance C*gkwN d*gkwRho d :=
      (matching_bounds d hd C C0 hlog hr B).1
    have sBound : ((b-S.card:ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast (show b-S.card ≤ a by omega)
    exact ⟨(Finset.mem_powerset.mp sub).trans (trimmed_subset B.1 L R r),hmatch,sBound.trans aBound⟩
  · intro B
    exact (matching_bounds d hd C C0 hlog hr B).2

end SquarePacking
