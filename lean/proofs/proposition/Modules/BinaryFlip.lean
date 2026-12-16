import CompanionDefinitions

namespace CubePartitions

open Set Finset
open scoped Classical

abbrev Vertex (d : ℕ) := GKWPoint 2 d

def flip {d : ℕ} (v : Vertex d) (i : Fin d) : Vertex d :=
  Function.update v i (Fin.rev (v i))

theorem flip_eq {d : ℕ} (v : Vertex d) (i : Fin d) :
    flip v i i = Fin.rev (v i) := by simp [flip]

theorem flip_ne {d : ℕ} (v : Vertex d) {i j : Fin d} (h : j ≠ i) :
    flip v i j = v j := by simp [flip, h]

theorem rev_ne (b : Fin 2) : Fin.rev b ≠ b := by fin_cases b <;> decide

theorem rev_eq_of_ne {a b : Fin 2} (h : a ≠ b) : Fin.rev a = b := by
  fin_cases a <;> fin_cases b <;> first | decide | exact (h rfl).elim

theorem flip_involutive {d : ℕ} (i : Fin d) :
    Function.Involutive (fun v : Vertex d => flip v i) := by
  intro v
  funext j
  by_cases h : j = i
  · subst j
    simp [flip_eq]
  · change flip (flip v i) i j = v j
    rw [flip_ne _ h, flip_ne _ h]

theorem side_flip {d : ℕ} (v : Vertex d) (i : Fin d) :
    gkwSide (flip v i) ≠ gkwSide v := by
  unfold gkwSide
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have eq : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, ((flip v i) j).val) =
      ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, (v j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [flip_ne v (Finset.mem_erase.mp hj).1]
  rw [eq, flip_eq]
  have h : (Fin.rev (v i)).val + (v i).val = 1 := by
    generalize v i = b
    fin_cases b <;> decide
  omega

theorem side_lt_two {d : ℕ} (v : Vertex d) : gkwSide v < 2 := Nat.mod_lt _ (by decide)

theorem side_odd_of_even {d : ℕ} {v : Vertex d} {i : Fin d} (h : gkwSide v = 0) :
    gkwSide (flip v i) = 1 := by
  have := side_flip v i
  have := side_lt_two (flip v i)
  omega

theorem side_even_of_odd {d : ℕ} {v : Vertex d} {i : Fin d} (h : gkwSide v = 1) :
    gkwSide (flip v i) = 0 := by
  have := side_flip v i
  have := side_lt_two (flip v i)
  omega

def cubeAt {d : ℕ} (S : Finset (Fin d)) (a : Vertex d) : Set (Vertex d) :=
  {x | ∀ i, i ∉ S → x i = a i}

theorem center_mem {d : ℕ} {S : Finset (Fin d)} {a : Vertex d} :
    a ∈ cubeAt S a := by intro i _; rfl

theorem recenter {d : ℕ} {S : Finset (Fin d)} {a b : Vertex d} (hb : b ∈ cubeAt S a) :
    cubeAt S a = cubeAt S b := by
  ext x
  constructor
  · intro hx i hi
    exact (hx i hi).trans (hb i hi).symm
  · intro hx i hi
    exact (hx i hi).trans (hb i hi)

theorem flip_mem_cube {d : ℕ} {S : Finset (Fin d)} {a v : Vertex d} {i : Fin d}
    (hv : v ∈ cubeAt S a) (hi : i ∈ S) : flip v i ∈ cubeAt S a := by
  intro j hj
  rw [flip_ne v (by intro h; exact hj (h ▸ hi)), hv j hj]

theorem free_iff {d : ℕ} {S : Finset (Fin d)} {a v : Vertex d}
    (hv : v ∈ cubeAt S a) (i : Fin d) : flip v i ∈ cubeAt S a ↔ i ∈ S := by
  refine ⟨fun h => ?_, flip_mem_cube hv⟩
  by_contra missing
  exact rev_ne (v i) ((flip_eq v i).symm.trans ((h i missing).trans (hv i missing).symm))

theorem flip_back {d : ℕ} {a b : Vertex d} (i : Fin d)
    (different : a i ≠ b i) (other : ∀ j, j ≠ i → a j = b j) : flip a i = b := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flip_eq, rev_eq_of_ne different]
  · exact (flip_ne a h).trans (other j h)

end CubePartitions
