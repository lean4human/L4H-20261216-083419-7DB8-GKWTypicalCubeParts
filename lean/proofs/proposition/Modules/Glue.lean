import Layers

namespace CubeLayers

open Set
open scoped Classical

abbrev singletonVerts {k : ℕ} (P : Set (Set (V k))) : Set (V k) :=
  {x | {x} ∈ P}

def glue {k r : ℕ} (S : Set (V k)) (P : V r → Set (Set (V k))) :
    Set (Set (V (k+r))) :=
  {C | (∃ x ∈ S, C = column x) ∨
    ∃ y, ∃ B ∈ P y, (¬ ∃ x, B = {x}) ∧ C = layer B y}

theorem glue_cover {k r : ℕ} {D : Set ℕ} {S : Set (V k)}
    {P : V r → Set (Set (V k))}
    (valid : ∀ y, P y ∈ gkwPartitions 2 k (insert 0 D) univ)
    (same : ∀ y, singletonVerts (P y) = S) :
    ⋃₀ (glue S P) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k r).surjective z
  have xf : x ∈ ⋃₀ P y := by rw [(valid y).2.2]; exact mem_univ _
  obtain ⟨B,inP,inB⟩ := mem_sUnion.mp xf
  by_cases h : ∃ a, B = {a}
  · obtain ⟨a,rfl⟩ := h
    have xa := mem_singleton_iff.mp inB
    subst a
    apply mem_sUnion.mpr
    exact ⟨column x, Or.inl ⟨x, same y ▸ inP, rfl⟩, (append_column x x y).mpr rfl⟩
  · exact mem_sUnion.mpr ⟨layer B y, Or.inr ⟨y,B,inP,h,rfl⟩,
      (append_layer B x y y).mpr ⟨inB,rfl⟩⟩

theorem overlap_same {k r : ℕ} {D : Set ℕ} {S : Set (V k)}
    {P : V r → Set (Set (V k))}
    (valid : ∀ y, P y ∈ gkwPartitions 2 k (insert 0 D) univ)
    (same : ∀ y, singletonVerts (P y) = S) {B C : Set (V (k+r))}
    (hb : B ∈ glue S P) (hc : C ∈ glue S P) {z : V (k+r)}
    (zb : z ∈ B) (zc : z ∈ C) : B = C := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k r).surjective z
  have singleton_disjoint (v : V r) (U : Set (V k)) (hU : U ∈ P v)
      (pos : ¬ ∃ a, U = {a}) (inU : x ∈ U) (sx : x ∈ S) : False := by
    have hx : x ∈ singletonVerts (P v) := by rw [same v]; exact sx
    apply pos
    refine ⟨x,?_⟩
    by_contra ne
    exact Set.disjoint_left.mp ((valid v).2.1 hU hx ne) inU (mem_singleton _)
  rcases hb with ⟨b,inS,rfl⟩ | ⟨v,U,hU,hpos,rfl⟩ <;>
    rcases hc with ⟨c,inT,rfl⟩ | ⟨w,W,hW,hpos',rfl⟩
  · rw [← (append_column _ _ _).mp zb, ← (append_column _ _ _).mp zc]
  · obtain ⟨inU,rfl⟩ := (append_layer _ _ _ _).mp zc
    exact (singleton_disjoint _ _ hW hpos' inU (by have eq : x = b := (append_column _ _ _).mp zb; exact eq.symm ▸ inS)).elim
  · obtain ⟨inU,rfl⟩ := (append_layer _ _ _ _).mp zb
    exact (singleton_disjoint _ _ hU hpos inU (by have eq : x = c := (append_column _ _ _).mp zc; exact eq.symm ▸ inT)).elim
  · obtain ⟨inU,rfl⟩ := (append_layer _ _ _ _).mp zb
    obtain ⟨inW,rfl⟩ := (append_layer _ _ _ _).mp zc
    have samePart : U = W := by
      by_contra ne
      exact Set.disjoint_left.mp ((valid _).2.1 hU hW ne) inU inW
    rw [samePart]

theorem glue_valid {k r : ℕ} {D : Set ℕ} {S : Set (V k)}
    {P : V r → Set (Set (V k))}
    (valid : ∀ y, P y ∈ gkwPartitions 2 k (insert 0 D) univ)
    (same : ∀ y, singletonVerts (P y) = S) :
    glue S P ∈ gkwPartitions 2 (k+r) (insert r D) univ := by
  refine ⟨?_,?_,glue_cover valid same⟩
  · intro B hB
    rcases hB with ⟨b,_,rfl⟩ | ⟨y,U,hU,pos,rfl⟩
    · exact ⟨r,mem_insert _ _,column_cube _⟩
    · obtain ⟨j,hj,cube⟩ := (valid y).1 U hU
      refine ⟨j,mem_insert_of_mem _ ((mem_insert_iff.mp hj).resolve_left ?_),layer_cube cube _⟩
      exact fun hz => pos (cube_zero.mp (hz ▸ cube))
  · intro B hB C hC ne
    exact Set.disjoint_left.mpr (fun _ hb hc => ne (overlap_same valid same hB hC hb hc))

end CubeLayers
