import PureBalanced

namespace SquareCount

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

variable {d : ℕ} {A : Set (V d)} {P : Set (Part d)}

def singletons (P : Set (Part d)) : Set (V d) := {v | {v} ∈ P}

def nonsingletons (P : Set (Part d)) : Set (Part d) := {C ∈ P | ¬gkwCube C 0}

theorem singleton_subset (valid : P ∈ gkwPartitions 2 d {0,1,2} A) : singletons P ⊆ A := by
  intro v hv
  exact part_subset valid hv (Set.mem_singleton v)

theorem nonsingletons_valid (valid : P ∈ gkwPartitions 2 d {0,1,2} A) :
    nonsingletons P ∈ gkwPartitions 2 d {1,2} (A\singletons P) := by
  refine ⟨?_,valid.2.1.mono (fun _ h => h.1),?_⟩
  · intro C hC
    obtain ⟨r,hr,cube⟩ := valid.1 C hC.1
    have r' : r = 0 ∨ r = 1 ∨ r = 2 := by simpa using hr
    rcases r' with rfl | rfl | rfl
    · exact (hC.2 cube).elim
    · exact ⟨1,by simp,cube⟩
    · exact ⟨2,by simp,cube⟩
  · ext v
    constructor
    · rintro ⟨C,hC,hv⟩
      refine ⟨part_subset valid hC.1 hv,fun s => ?_⟩
      have equal : C = {v} := parts_unique valid hC.1 s hv (Set.mem_singleton v)
      exact hC.2 (cube_dimension_zero.mpr ⟨v,equal⟩)
    · rintro ⟨hv,ns⟩
      obtain ⟨C,hC,hit⟩ := exists_part valid hv
      refine Set.mem_sUnion_of_mem hit ⟨hC,?_⟩
      intro hc
      obtain ⟨w,rfl⟩ := cube_dimension_zero.mp hc
      have eq : v = w := Set.mem_singleton_iff.mp hit
      exact ns (eq.symm ▸ hC)

theorem recover_singletons (P : Set (Part d)) :
    P = nonsingletons P ∪ ((fun v : V d => ({v}:Part d)) '' singletons P) := by
  ext C
  constructor
  · intro hC
    by_cases zero : gkwCube C 0
    · obtain ⟨v,rfl⟩ := cube_dimension_zero.mp zero
      exact Or.inr ⟨v,hC,rfl⟩
    · exact Or.inl ⟨hC,zero⟩
  · rintro (h | ⟨v,h,rfl⟩)
    · exact h.1
    · exact h

theorem deletion_fiber (D : Set (V d)) :
    ({P ∈ gkwPartitions 2 d {0,1,2} A | singletons P = D}).ncard ≤
      (gkwPartitions 2 d {1,2} (A\D)).ncard := by
  apply Set.ncard_le_ncard_of_injOn nonsingletons
  · intro P hP
    rw [← hP.2]
    exact nonsingletons_valid hP.1
  · intro P hP Q hQ eq
    have left := recover_singletons P
    have right := recover_singletons Q
    rw [hP.2,eq] at left
    rw [hQ.2] at right
    exact left.trans right.symm

end SquareCount
