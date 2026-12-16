import Vacancy

namespace SquarePacking

open Finset Set
open scoped Classical

variable {d : ℕ}

def anchored (v : V d) (S : Finset (Fin d)) : Set (V d) :=
  {x | ∀ i, i ∉ S → x i = v i}

theorem anchored_of_cube {v : V d} {F : Set (V d)} (hF : gkwCube F 2)
    (hv : v ∈ F) : ∃ S : Finset (Fin d), S.card = 2 ∧ F = anchored v S := by
  obtain ⟨S,a,hsize,rfl⟩ := hF
  refine ⟨S,hsize,?_⟩
  ext x
  change (∀ i, i ∉ S → x i = a i) ↔ (∀ i, i ∉ S → x i = v i)
  change ∀ i, i ∉ S → v i = a i at hv
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hv i hi]

theorem anchored_inj (v : V d) : Function.Injective (anchored v) := by
  intro S T eq
  have inclusion (A B : Finset (Fin d)) (e : anchored v A = anchored v B) : A ⊆ B := by
    intro i hi
    by_contra ni
    let x : V d := Function.update v i (v i + 1)
    have hA : x ∈ anchored v A := by
      intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hj hi) _ _
    have hB : x ∈ anchored v B := e ▸ hA
    have same := hB i ni
    change Function.update v i (v i + 1) i = v i at same
    rw [Function.update_self] at same
    revert same
    have options : v i = 0 ∨ v i = 1 := by
      generalize v i = b
      fin_cases b <;> decide
    rcases options with h | h <;> rw [h] <;> decide
  exact Finset.Subset.antisymm (inclusion S T eq) (inclusion T S eq.symm)

private noncomputable def through (v : V d) : Finset (Set (V d)) :=
  ((Finset.univ : Finset (Fin d)).powersetCard 2).image (anchored v)

theorem mem_through {v : V d} {F : Set (V d)} :
    F ∈ through v ↔ gkwCube F 2 ∧ v ∈ F := by
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨S,v,(Finset.mem_powersetCard.mp hS).2,rfl⟩,fun _ _ => rfl⟩
  · rintro ⟨cube,hv⟩
    obtain ⟨S,hs,rfl⟩ := anchored_of_cube cube hv
    exact Finset.mem_image.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,rfl⟩

theorem through_card (v : V d) : (through v).card = d.choose 2 := by
  simp [through, Finset.card_image_of_injective _ (anchored_inj v), Finset.card_powersetCard]

private theorem through_pair_bound (v u : V d) (distinct : u ≠ v) :
    ((through v).filter fun F => u ∈ F).card ≤ d-1 := by
  obtain ⟨i,ne⟩ : ∃ i, u i ≠ v i := by
    by_contra! h
    exact distinct (funext h)
  let rest := (Finset.univ : Finset (Fin d)).erase i
  have maps : (through v).filter (fun F => u ∈ F) ⊆ rest.image (fun j => anchored v {i,j}) := by
    intro F hF
    obtain ⟨hv,hu⟩ := Finset.mem_filter.mp hF
    obtain ⟨S,hs,rfl⟩ := anchored_of_cube (mem_through.mp hv).1 (mem_through.mp hv).2
    have hi : i ∈ S := by
      by_contra ni
      exact ne (hu i ni)
    have card : (S.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hs]
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp card
    have hj' : j ∈ S.erase i := by simp [hj]
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj').1,Finset.mem_univ _⟩,?_⟩
    rw [← hj, Finset.insert_erase hi]
  calc
    _ ≤ (rest.image fun j => anchored v {i,j}).card := Finset.card_le_card maps
    _ ≤ rest.card := Finset.card_image_le
    _ = d-1 := by simp [rest, Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem squares_count (U : Set (V d)) (v : V d) (hv : v ∉ U) :
    (squares U v).card ≤ d.choose 2 ∧
      d.choose 2 ≤ (squares U v).card + U.ncard * (d-1) := by
  let blocked := (through v).filter (fun F => ¬Disjoint F U)
  have good : (through v).filter (fun F => Disjoint F U) = squares U v := by
    ext F
    simp only [Finset.mem_filter, mem_through, mem_squares, around, and_assoc]
  have total : (squares U v).card + blocked.card = d.choose 2 := by
    rw [← good, ← through_card v]
    exact Finset.card_filter_add_card_filter_not (fun F => Disjoint F U) (s := through v)
  have hblock : blocked ⊆ U.toFinset.biUnion (fun u => (through v).filter fun F => u ∈ F) := by
    intro F hF
    obtain ⟨ons,hit⟩ := Finset.mem_filter.mp hF
    obtain ⟨u,inF,inU⟩ : ∃ u, u ∈ F ∧ u ∈ U := by
      by_contra! nope
      exact hit (Set.disjoint_left.mpr fun _ hF hU => nope _ hF hU)
    exact Finset.mem_biUnion.mpr ⟨u,Set.mem_toFinset.mpr inU,Finset.mem_filter.mpr ⟨ons,inF⟩⟩
  have many : blocked.card ≤ U.ncard * (d-1) := calc
    _ ≤ (U.toFinset.biUnion (fun u => (through v).filter fun F => u ∈ F)).card :=
      Finset.card_le_card hblock
    _ ≤ ∑ u ∈ U.toFinset, ((through v).filter fun F => u ∈ F).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ U.toFinset, (d-1) := by
      refine Finset.sum_le_sum fun u hu => through_pair_bound v u ?_
      intro eq
      exact hv (eq ▸ Set.mem_toFinset.mp hu)
    _ = U.ncard * (d-1) := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card', Nat.cast_id]
  omega

theorem cube_square_card {F : Set (V d)} {v : V d} (hF : gkwCube F 2) (hv : v ∈ F) :
    F.ncard = 4 := by
  obtain ⟨S,hs,rfl⟩ := anchored_of_cube hF hv
  let e : (anchored v S) ≃ (S → Fin 2) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f => ⟨fun i => if hi : i ∈ S then f ⟨i,hi⟩ else v i, by
        intro i ni
        exact dite_eq_right ni⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans (x.2 i hi).symm
      right_inv := by
        intro g
        funext i
        exact dite_eq_left i.2 }
  rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
  have hcoe : Fintype.card (anchored v S) = Fintype.card (S → Fin 2) := Fintype.card_congr e
  have same : Fintype.card ↥(anchored v S).toFinset = Fintype.card (anchored v S) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)
  rw [same, hcoe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hs]
  decide

noncomputable def squareOrder (v : V d) (F : Set (V d)) : Fin 3 → V d :=
  if h : gkwCube F 2 ∧ v ∈ F then
    let e : ↥(F \ {v}) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card]
      change (F \ {v}).ncard = 3
      rw [Set.ncard_sdiff_singleton_of_mem h.2, cube_square_card h.1 h.2])
    fun j => (e.symm j).1
  else fun _ => v

theorem squareOrder_range {v : V d} {F : Set (V d)} (hF : gkwCube F 2) (hv : v ∈ F) :
    Set.range (squareOrder v F) = F \ {v} := by
  simp only [squareOrder, dite_eq_left (show gkwCube F 2 ∧ v ∈ F from ⟨hF,hv⟩)]
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact Subtype.property _
  · intro hx
    let e : ↥(F \ {v}) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card]
      change (F \ {v}).ncard = 3
      rw [Set.ncard_sdiff_singleton_of_mem hv, cube_square_card hF hv])
    exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

end SquarePacking
