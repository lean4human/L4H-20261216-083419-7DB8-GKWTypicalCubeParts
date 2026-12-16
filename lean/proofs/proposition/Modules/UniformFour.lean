import QuantitativeBound

namespace LabeledMatching

open scoped Classical

theorem four_uniform_bound (N m : ℕ) (E : Fin m → Finset (Fin N))
    (uniform : ∀ i, (E i).card = 4) (K : ℝ) (hK : 0 < K)
    (degree : ∀ v, ((Finset.univ.filter fun i => v ∈ E i).card:ℝ) ≤ K)
    (D : ℕ) (codeg : ∀ v w, v ≠ w → (Finset.univ.filter fun i => v ∈ E i ∧ w ∈ E i).card ≤ D)
    (small : (1+6*(D:ℝ))/K ≤ 1/2) :
    ((Finset.univ.filter fun S : Finset (Fin m) =>
      ∀ v, ∃! i, i ∈ S ∧ v ∈ E i).card:ℝ) ≤
      (K/Real.exp 3)^((N:ℝ)/4)*Real.exp (10*N*((1+6*(D:ℝ))/K)^(1/3:ℝ)) := by
  let δ := (1+(Nat.choose 4 2:ℝ)*codegree E)/K
  have dEq : (Nat.choose 4 2 : ℝ) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
  have maxD : codegree E ≤ D := by
    unfold codegree
    apply Finset.sup_le
    intro p hp
    by_cases ne : p.1 ≠ p.2
    · have cnt := codeg p.1 p.2 ne
      rw [ite_eq_left ne]
      exact cnt
    · simp [ne]
  have δle : δ ≤ (1+6*(D:ℝ))/K := by
    unfold δ
    rw [dEq]
    gcongr
  have h := quantitative_bound 4 (by decide) N m E uniform K hK degree δ rfl (δle.trans small)
  have mEq : matchings E = Finset.univ.filter (fun S => ∀ v, ∃! i, i ∈ S ∧ v ∈ E i) := by
    ext S
    simp [matchings,Perfect]
  rw [mEq] at h
  norm_num at h
  refine h.trans ?_
  gcongr

end LabeledMatching
