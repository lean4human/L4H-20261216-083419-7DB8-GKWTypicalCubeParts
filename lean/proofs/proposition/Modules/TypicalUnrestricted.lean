import TypicalPreimages

namespace CubeTypical

open CubePartitions SquareCount Set Finset Filter Topology
open scoped Classical BigOperators

def bad {d : ℕ} (δ : ℝ) (P : Parts d) : Prop :=
  smallBad δ P ∨ δ*gkwN d ≤ (gkwCovered P (Set.Ici 3):ℝ)

theorem full_bad_bound (δ : ℝ) (δp : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      (({P ∈ gkwPartitions 2 d Set.univ Set.univ | bad δ P}.ncard:ℝ) ≤
        Real.exp (gkwN d*leading d-η*gkwN d) +
          gkwF 2 d Set.univ * Real.exp (-c*gkwN d*(d:ℝ)^(-(1/4:ℝ)))) := by
  obtain ⟨η,hη,hsmall⟩ := small_bad_count δ δp δ1
  obtain ⟨K,c,hK,hc,large⟩ := CubeTail.coverage_tail
  have pre := (preimage_ratio_zero (K := K)).eventually_lt_const (show 0 < η/2 by positivity)
  have shrinks := ((rpow_zero (show (0:ℝ)<1/4 by norm_num)).const_mul (2*K))
  rw [mul_zero] at shrinks
  refine ⟨η/2,c,by positivity,hc,?_⟩
  filter_upwards [hsmall,large,pre,shrinks.eventually_lt_const δp,
    Filter.eventually_ge_atTop (1:ℕ)] with d hs ht hp hd h1
  let n := gkwN d
  let r := (d:ℝ)^(-(1/4:ℝ))
  let m : ℕ := ⌈K*n*r⌉₊
  let P := gkwPartitions 2 d Set.univ (Set.univ : Set (Vertex d))
  let A := {P' ∈ P | coverageIndex P' < m ∧ smallBad δ (unpack P')}
  let L := {P' ∈ P | m ≤ coverageIndex P'}
  have np : 0 < n := by unfold n gkwN; positivity
  have sub : {P' ∈ P | bad δ P'} ⊆ A ∪ L := by
    intro P' hP
    by_cases large : m ≤ coverageIndex P'
    · exact Or.inr ⟨hP.1,large⟩
    · have index_lt : (coverageIndex P':ℝ) < K*n*r :=
        Nat.lt_ceil.mp (lt_of_not_ge large)
      have small : (gkwCovered P' (Set.Ici 3):ℝ) < δ*n := by
        rw [coverage_eq hP.1,Nat.cast_mul]
        push_cast
        have scale := mul_lt_mul_of_pos_right hd np
        nlinarith only [index_lt,scale]
      have e : smallBad δ P' := hP.2.resolve_right small.not_ge
      refine Or.inl ⟨hP.1,lt_of_not_ge large,?_⟩
      rcases e with e | e
      · exact Or.inl (by rwa [unpack_square])
      · exact Or.inr (e.trans (by exact_mod_cast (unpack_singleton_le (P := P'))))
  have countA : (A.ncard:ℝ) ≤ Real.exp (n*leading d-(η/2)*n) := by
    refine (small_cover_count h1 m (smallBad δ)).trans ?_
    have coeff := preimages_tilt (K := K) h1
    change _ ≤ _
    refine (mul_le_mul hs coeff (by positivity) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact le_of_lt (by nlinarith only [mul_lt_mul_of_pos_left hp np])
  have countL : (L.ncard:ℝ) ≤ gkwF 2 d Set.univ * Real.exp (-c*n*r) := by
    refine (tail_count (show 0 < d by omega) m).trans ?_
    let total := gkwF 2 d Set.univ
    have nonneg : 0 ≤ total := by unfold total gkwF; positivity
    rcases nonneg.eq_or_lt with hz | hz
    · have em : P.ncard = 0 := by
        have h : (P.ncard:ℝ) = 0 := hz.symm
        exact_mod_cast h
      have no : P = ∅ := (Set.ncard_eq_zero (Set.toFinite P)).mp em
      have all_zero : ∀ T : ℕ, gkwFT d T = 0 := by
        intro T
        unfold gkwFT
        have h : {P' ∈ P | gkwBalanced {v | ∃ B ∈ P', v ∈ B ∧ ∃ r ≥ 3, gkwCube B r} T} = ∅ := by
          rw [no]
          simp
        rw [h,Set.ncard_empty,Nat.cast_zero]
      simp [all_zero,show gkwF 2 d Set.univ = 0 from hz.symm]
    · have bound := (div_le_iff₀ hz).mp ht
      have shift : K*(gkwN d*(d:ℝ)^(-(1/4:ℝ))) = K*n*r := by dsimp [n,r]; ring
      rw [shift] at bound
      change (∑ T ∈ Finset.Icc m (2^(d-1)),gkwFT d T) ≤ _ at bound
      refine bound.trans_eq ?_
      rw [mul_comm]
      congr 2
      ring
  have card := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le A L)
  exact (show (({P' ∈ P | bad δ P'}).ncard:ℝ) ≤ A.ncard + L.ncard by exact_mod_cast card).trans
    (add_le_add countA countL)

end CubeTypical
