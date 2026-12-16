import BinaryFlip

namespace CubePartitions

open Set Finset
open scoped Classical

def differences {d : ℕ} (a b : Vertex d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => a i ≠ b i)

theorem mem_differences {d : ℕ} {a b : Vertex d} {i : Fin d} :
    i ∈ differences a b ↔ a i ≠ b i := by simp [differences]

theorem differences_empty {d : ℕ} {a b : Vertex d} (h : differences a b = ∅) : a = b := by
  funext i
  by_contra ne
  have yes := mem_differences.mpr ne
  rw [h] at yes
  exact Finset.notMem_empty _ yes

theorem differences_subset_free {d : ℕ} {S : Finset (Fin d)} {a b c : Vertex d}
    (hb : b ∈ cubeAt S a) (hc : c ∈ cubeAt S a) : differences b c ⊆ S := by
  intro i hi
  by_contra hs
  exact mem_differences.mp hi ((hb i hs).trans (hc i hs).symm)

theorem one_difference_of_parity {d : ℕ} {a b : Vertex d}
    (small : (differences a b).card ≤ 2) (opposite : gkwSide a ≠ gkwSide b) :
    ∃! i : Fin d, flip a i = b := by
  have notZero : (differences a b).card ≠ 0 := by
    intro empty
    have eq := differences_empty (Finset.card_eq_zero.mp empty)
    exact opposite (congrArg gkwSide eq)
  have notTwo : (differences a b).card ≠ 2 := by
    intro two
    obtain ⟨i,j,ne,shape⟩ := Finset.card_eq_two.mp two
    have both : flip (flip a i) j = b := by
      funext k
      by_cases ki : k = i
      · subst k
        rw [flip_ne _ ne, flip_eq]
        apply rev_eq_of_ne
        exact mem_differences.mp (by simp [shape])
      by_cases kj : k = j
      · subst k
        rw [flip_eq, flip_ne a ki]
        apply rev_eq_of_ne
        exact mem_differences.mp (by simp [shape])
      · rw [flip_ne _ kj, flip_ne a ki]
        by_contra diff
        have included := mem_differences.mpr diff
        simp [shape, ki, kj] at included
    have changeOne := side_flip a i
    have changeTwo := side_flip (flip a i) j
    have boundA := side_lt_two a
    have boundB := side_lt_two b
    have boundMid := side_lt_two (flip a i)
    rw [both] at changeTwo
    omega
  have one : (differences a b).card = 1 := by omega
  obtain ⟨i, shape⟩ := Finset.card_eq_one.mp one
  have eq : flip a i = b := by
    apply flip_back
    · exact mem_differences.mp (by simp [shape])
    · intro j hj
      by_contra diff
      have hm := mem_differences.mpr diff
      simp [shape, hj] at hm
  refine ⟨i,eq,?_⟩
  intro j hj
  have diff : a j ≠ b j := by
    intro same
    have value := congrFun hj j
    rw [flip_eq, ← same] at value
    exact rev_ne _ value
  have hm := mem_differences.mpr diff
  simpa [shape] using hm

theorem cube_has_odd {d : ℕ} {S : Finset (Fin d)} (a : Vertex d) (nonempty : S.Nonempty) :
    ∃ u ∈ cubeAt S a, gkwSide u = 1 := by
  by_cases odd : gkwSide a = 1
  · exact ⟨a,center_mem,odd⟩
  · obtain ⟨i,hi⟩ := nonempty
    have even : gkwSide a = 0 := by have := side_lt_two a; omega
    exact ⟨flip a i,flip_mem_cube center_mem hi,side_odd_of_even even⟩

theorem cube_has_even {d : ℕ} {S : Finset (Fin d)} (a : Vertex d) (nonempty : S.Nonempty) :
    ∃ u ∈ cubeAt S a, gkwSide u = 0 := by
  by_cases even : gkwSide a = 0
  · exact ⟨a,center_mem,even⟩
  · obtain ⟨i,hi⟩ := nonempty
    have odd : gkwSide a = 1 := by have := side_lt_two a; omega
    exact ⟨flip a i,flip_mem_cube center_mem hi,side_even_of_odd odd⟩

theorem cube_dimension_zero {d : ℕ} {B : Set (Vertex d)} :
    gkwCube B 0 ↔ ∃ a, B = {a} := by
  constructor
  · rintro ⟨S,a,zero,rfl⟩
    refine ⟨a,?_⟩
    rw [Finset.card_eq_zero.mp zero]
    ext x
    change (∀ i, i ∉ (∅ : Finset (Fin d)) → x i = a i) ↔ x ∈ ({a} : Set _)
    simp [funext_iff]
  · rintro ⟨a,rfl⟩
    refine ⟨∅,a,rfl,?_⟩
    ext x
    simp [funext_iff]

end CubePartitions
