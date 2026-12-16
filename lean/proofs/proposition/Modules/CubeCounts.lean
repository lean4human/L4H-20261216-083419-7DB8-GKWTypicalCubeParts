import CubeRecovery

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ} {A : Set (Vertex d)}

abbrev Partitions d (D : Set ℕ) (A : Set (Vertex d)) := ↥(gkwPartitions 2 d D A)

theorem allowed_enlarge {P : Set (Set (Vertex d))}
    (h : P ∈ gkwPartitions 2 d {1,2} A) :
    P ∈ gkwPartitions 2 d {0,1,2} A := by
  refine ⟨?_,h.2⟩
  intro C hc
  obtain ⟨r,hr,shape⟩ := h.1 C hc
  exact ⟨r, Set.mem_insert_of_mem _ hr, shape⟩

theorem no_singletons {P : Set (Set (Vertex d))} (h : P ∈ gkwPartitions 2 d {1,2} A)
    (x : Vertex d) : {x} ∉ P := by
  intro bad
  obtain ⟨r,hr,S,a,sz,e⟩ := h.1 _ bad
  have rpos : 0 < r := by
    have rr : r = 1 ∨ r = 2 := by simpa using hr
    omega
  have positive : S.Nonempty := Finset.card_pos.mp (sz ▸ rpos)
  obtain ⟨u,he,ev⟩ := cube_has_even a positive
  obtain ⟨v,ho,od⟩ := cube_has_odd a positive
  have eu : u = x := Set.mem_singleton_iff.mp (e ▸ he)
  have eo : v = x := Set.mem_singleton_iff.mp (e ▸ ho)
  rw [eu] at ev
  rw [eo] at od
  omega

theorem balanced_bound (h : gkwBalanced A b) :
    (gkwPartitions 2 d {1,2} A).ncard ≤ d^b := by
  let F (P : Partitions d {1,2} A) (x : evenVertices A) : Fin d :=
    direction (allowed_enlarge P.2) x.2.1 x.2.2 (no_singletons P.2 x.val)
  have inj : Function.Injective F := by
    intro P Q equal
    apply Subtype.ext
    apply encoding_injective (allowed_enlarge P.2) (allowed_enlarge Q.2)
    funext x
    simp only [activeEven, dite_eq_left (no_singletons P.2 x.val),
      dite_eq_left (no_singletons Q.2 x.val)]
    exact congrArg some (congrFun equal x)
  have cnt := Nat.card_le_card_of_injective F inj
  let : Fintype (evenVertices A) := Fintype.ofFinite _
  have evCard : Fintype.card (evenVertices A) = b :=
    (Set.fintypeCard_eq_ncard _).trans (h 0 (by decide))
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, evCard] at cnt
  exact cnt

theorem cube_even_count (hd : 1 ≤ d) : Nat.card (evenVertices (univ : Set (Vertex d))) = 2^(d-1) := by
  let i : Fin d := ⟨0,by omega⟩
  let E := evenVertices (univ : Set (Vertex d))
  let O : Set (Vertex d) := {v | gkwSide v = 1}
  let rev : Vertex d ≃ Vertex d := ⟨(flip · i),(flip · i),flip_involutive i,flip_involutive i⟩
  have sides : ∀ v, v ∈ E ↔ rev v ∈ O := by
    intro v
    change (v ∈ univ ∧ gkwSide v = 0) ↔ gkwSide (flip v i) = 1
    have v1 := side_lt_two v
    have v2 := side_lt_two (flip v i)
    have v3 := side_flip v i
    simp only [Set.mem_univ, true_and]
    omega
  have eq : Nat.card E = Nat.card O := Nat.card_congr (Equiv.subtypeEquiv rev sides)
  have neg : Eᶜ = O := by
    ext v
    change ¬ (v ∈ univ ∧ gkwSide v = 0) ↔ gkwSide v = 1
    have v1 := side_lt_two v
    simp only [Set.mem_univ,true_and]
    omega
  have sidesTotal : Nat.card E + Nat.card O = Nat.card (Vertex d) := by
    have h := Set.ncard_add_ncard_compl E
    rw [neg] at h
    exact h
  have full : Nat.card (Vertex d) = 2^d := by simp [Vertex, GKWPoint, Nat.card_eq_fintype_card]
  have power : 2^d = 2^(d-1)*2 := by
    nth_rw 1 [show d = (d-1)+1 by omega]
    exact Nat.pow_succ _ _
  rw [full,power,← eq] at sidesTotal
  change Nat.card E = _
  omega

end CubePartitions
