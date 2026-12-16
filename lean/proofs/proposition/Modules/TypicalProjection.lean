import TypicalSizes
import SingletonDeletion

namespace CubeTypical

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d : ℕ} {P : Parts d}

def unpack (P : Parts d) : Parts d :=
  (P \ largeParts P) ∪ (fun v : Vertex d => ({v} : Set (Vertex d))) '' (⋃₀ largeParts P)

theorem large_nonone {C : Set (Vertex d)} (h : C ∈ largeParts P) : ¬gkwCube C 0 := by
  obtain ⟨r,hr,rc⟩ := h.2
  intro zero
  have := SquareCount.cube_dimension_unique zero rc
  omega

theorem singleton_not_large {v : Vertex d} : ({v} : Set (Vertex d)) ∉ largeParts P :=
  fun h => large_nonone h (cube_dimension_zero.mpr ⟨v,rfl⟩)

theorem unpack_valid (valid : P ∈ gkwPartitions 2 d Set.univ Set.univ) :
    unpack P ∈ gkwPartitions 2 d {0,1,2} Set.univ := by
  have v := remainder_valid valid
  have cover : ⋃₀ (P \ largeParts P) = (⋃₀ largeParts P)ᶜ := v.2.2
  refine ⟨?_,?_,?_⟩
  · rintro C (h | ⟨a,_,rfl⟩)
    · exact v.1 C h
    · exact ⟨0,by simp,cube_dimension_zero.mpr ⟨a,rfl⟩⟩
  · intro C hc E he ne
    rcases hc with hc | ⟨a,ha,rfl⟩ <;> rcases he with he | ⟨b,hb,rfl⟩
    · exact v.2.1 hc he ne
    · apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain rfl := Set.mem_singleton_iff.mp hx'
      exact (show x ∈ (⋃₀ largeParts P)ᶜ from cover ▸ Set.mem_sUnion_of_mem hx hc) hb
    · apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact (show x ∈ (⋃₀ largeParts P)ᶜ from cover ▸ Set.mem_sUnion_of_mem hx' he) ha
    · exact Set.disjoint_singleton.mpr (fun h => ne (congrArg (fun v : Vertex d => ({v} : Set _)) h))
  · apply Set.eq_univ_of_forall
    intro a
    by_cases inside : a ∈ ⋃₀ largeParts P
    · exact Set.mem_sUnion_of_mem (Set.mem_singleton a) (Or.inr ⟨a,inside,rfl⟩)
    · obtain ⟨C,hC,hv⟩ := Set.mem_sUnion.mp (cover.symm ▸ (show a ∈ (⋃₀ largeParts P)ᶜ from inside))
      exact Set.mem_sUnion_of_mem hv (Or.inl hC)

theorem unpack_square : gkwCount (unpack P) 2 = gkwCount P 2 := by
  unfold gkwCount
  congr 1
  ext C
  constructor
  · rintro ⟨h,cube⟩
    rcases h with h | ⟨v,_,rfl⟩
    · exact ⟨h.1,cube⟩
    · have h := SquareCount.cube_dimension_unique cube (cube_dimension_zero.mpr ⟨v,rfl⟩)
      omega
  · rintro ⟨h,cube⟩
    exact ⟨Or.inl ⟨h,fun b => by
      obtain ⟨r,hr,rc⟩ := b.2
      have := SquareCount.cube_dimension_unique cube rc
      omega⟩,cube⟩

theorem unpack_singleton_le : gkwCount P 0 ≤ gkwCount (unpack P) 0 := by
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  rintro C ⟨hc,cube⟩
  exact ⟨Or.inl ⟨hc,fun h => large_nonone h cube⟩,cube⟩

theorem unpack_recover (valid : P ∈ gkwPartitions 2 d Set.univ Set.univ) :
    (unpack P \ ((fun v : Vertex d => ({v} : Set (Vertex d))) '' (⋃₀ largeParts P))) ∪
      largeParts P = P := by
  have cover := (remainder_valid valid).2.2
  have dis : Disjoint (P \ largeParts P)
      ((fun v : Vertex d => ({v} : Set (Vertex d))) '' (⋃₀ largeParts P)) := by
    apply Set.disjoint_left.mpr
    rintro C h ⟨v,hv,rfl⟩
    have e := Set.mem_sUnion_of_mem (Set.mem_singleton v) h
    rw [cover] at e
    exact e hv
  have eq : unpack P \ (fun v : Vertex d => ({v} : Set (Vertex d))) '' (⋃₀ largeParts P) =
      P \ largeParts P := by
    ext C
    constructor
    · rintro ⟨(h | h),hn⟩
      · exact h
      · exact (hn h).elim
    · intro h
      exact ⟨Or.inl h,fun hC => Set.disjoint_left.mp dis h hC⟩
  rw [eq]
  exact Set.sdiff_union_of_subset (fun _ h => h.1)

end CubeTypical

namespace CubeTypical

open CubePartitions Set Finset
open scoped Classical BigOperators

theorem unpack_fiber {d T : ℕ} (hd : 1 ≤ d) (A : Parts d) :
    ({P ∈ CountingFamily d T | unpack P = A}.ncard:ℝ) ≤
      (2^(d-1)).choose T * (2^T * (d:ℝ)^(3*T/4:ℕ)) := by
  have h : {P ∈ CountingFamily d T | unpack P = A}.ncard ≤ (LargeFamilies d T).ncard := by
    apply Set.ncard_le_ncard_of_injOn (ht := Set.toFinite _) largeParts
    · intro P hp
      exact ⟨fun _ hx => hx.2,hp.1.1.2.1.mono (fun _ hx => hx.1),hp.1.2⟩
    · intro P hp R hr eq
      have p := unpack_recover hp.1.1
      have r := unpack_recover hr.1.1
      rw [hp.2,eq] at p
      rw [hr.2] at r
      exact p.symm.trans r
  exact (show (({P ∈ CountingFamily d T | unpack P = A}).ncard:ℝ) ≤
    (LargeFamilies d T).ncard by exact_mod_cast h).trans (large_families_bound hd)

end CubeTypical
