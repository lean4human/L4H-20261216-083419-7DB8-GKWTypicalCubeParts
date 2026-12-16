import CompanionDefinitions

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

abbrev V (d : ℕ) := GKWPoint 2 d
abbrev Packing (d : ℕ) := Set (Set (V d))

def around (U : Set (V d)) (v : V d) (F : Set (V d)) : Prop :=
  gkwCube F 2 ∧ v ∈ F ∧ Disjoint F U

def packed (v : V d) (B : Packing d) : Prop := ∃ F ∈ B, v ∈ F

theorem pack_avoid_insert {U : Set (V d)} {v : V d} {B : Packing d} :
    gkwPack (insert v U) B ↔ gkwPack U B ∧ ¬ packed v B := by
  constructor
  · rintro ⟨h,good⟩
    refine ⟨⟨h,?_⟩,?_⟩
    · intro F hF
      exact ⟨(good F hF).1, (good F hF).2.mono_right (Set.subset_insert _ _)⟩
    · rintro ⟨F,hF,hv⟩
      exact Set.disjoint_left.mp (good F hF).2 hv (Set.mem_insert _ _)
  · rintro ⟨⟨h,good⟩,outside⟩
    refine ⟨h,?_⟩
    intro F hF
    refine ⟨(good F hF).1, Set.disjoint_left.mpr ?_⟩
    intro x hx other
    rcases Set.mem_insert_iff.mp other with rfl | hU
    · exact outside ⟨F,hF,hx⟩
    · exact Set.disjoint_left.mp (good F hF).2 hx hU

theorem square_remove {U F : Set (V d)} {v : V d} {B : Packing d}
    (valid : gkwPack U B) (member : F ∈ B) (inF : v ∈ F) :
    around U v F ∧ gkwPack (U ∪ F) (B \ {F}) := by
  refine ⟨⟨(valid.2 F member).1, inF, (valid.2 F member).2⟩, ?_⟩
  refine ⟨valid.1.mono Set.sdiff_subset, ?_⟩
  rintro G ⟨inB,ne⟩
  exact ⟨(valid.2 G inB).1, Set.disjoint_union_right.mpr
    ⟨(valid.2 G inB).2, valid.1 inB member (fun same => ne (Set.mem_singleton_iff.mpr same))⟩⟩

theorem square_insert {U F : Set (V d)} {v : V d} {B : Packing d}
    (hF : around U v F) (b : gkwPack (U ∪ F) B) :
    F ∉ B ∧ gkwPack U (insert F B) := by
  have absent : F ∉ B := by
    intro inB
    exact Set.disjoint_left.mp (b.2 F inB).2 hF.2.1 (Set.mem_union_right _ hF.2.1)
  refine ⟨absent,⟨?_,?_⟩⟩
  · intro G hG J hJ ne
    rcases Set.mem_insert_iff.mp hG with eG | gIn
    · subst G
      rcases Set.mem_insert_iff.mp hJ with eJ | jIn
      · exact (ne eJ.symm).elim
      · exact ((b.2 J jIn).2.mono_right Set.subset_union_right).symm
    · rcases Set.mem_insert_iff.mp hJ with eJ | jIn
      · rw [eJ]
        exact (b.2 G gIn).2.mono_right Set.subset_union_right
      · exact b.1 gIn jIn ne
  · intro G hG
    rcases Set.mem_insert_iff.mp hG with rfl | hG
    · exact ⟨hF.1,hF.2.2⟩
    · exact ⟨(b.2 G hG).1, (b.2 G hG).2.mono_right Set.subset_union_left⟩

theorem covering_part_unique {U : Set (V d)} {v : V d} {B : Packing d}
    (p : gkwPack U B) {F G : Set (V d)} (inF : F ∈ B) (inG : G ∈ B)
    (vF : v ∈ F) (vG : v ∈ G) : F = G := by
  by_contra n
  exact Set.disjoint_left.mp (p.1 inF inG n) vF vG

end SquarePacking
