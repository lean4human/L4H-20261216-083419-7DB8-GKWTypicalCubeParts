import CubeDirections

namespace CubePartitions

open Set Finset
open scoped Classical

theorem cube_free_unique {d : ℕ} {S T : Finset (Fin d)} {a b : Vertex d}
    (eq : cubeAt S a = cubeAt T b) : S = T := by
  have amem : a ∈ cubeAt T b := eq ▸ center_mem
  ext i
  rw [← free_iff (a := a) center_mem,eq,free_iff amem]

theorem cube_cardinality {d : ℕ} (S : Finset (Fin d)) (a : Vertex d) :
    (cubeAt S a).ncard = 2^S.card := by
  let restr : cubeAt S a ≃ (↥S → Fin 2) :=
    { toFun := fun v i => v.1 i
      invFun := fun f => ⟨fun i => if h : i ∈ S then f ⟨i,h⟩ else a i,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        by_cases h : i ∈ S
        · simp [h]
        · simpa only [dite_eq_right h] using (v.2 i h).symm
      right_inv := by intro f; funext i; simp [i.2] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr restr]
  simp [Nat.card_eq_fintype_card]

def parityPart {d : ℕ} (A : Set (Vertex d)) (j : ℕ) : Set (Vertex d) :=
  {v ∈ A | gkwSide v = j}

theorem parity_union {d : ℕ} (A : Set (Vertex d)) :
    parityPart A 0 ∪ parityPart A 1 = A := by
  ext v
  change (v ∈ A ∧ gkwSide v = 0) ∨ (v ∈ A ∧ gkwSide v = 1) ↔ v ∈ A
  have h := side_lt_two v
  have side : gkwSide v = 0 ∨ gkwSide v = 1 := by omega
  tauto

theorem parity_disjoint {d : ℕ} (A : Set (Vertex d)) :
    Disjoint (parityPart A 0) (parityPart A 1) :=
  Set.disjoint_left.mpr (by rintro _ ⟨_,even⟩ ⟨_,odd⟩; omega)

theorem parity_sum {d : ℕ} (A : Set (Vertex d)) :
    (parityPart A 0).ncard + (parityPart A 1).ncard = A.ncard := by
  rw [← Set.ncard_union_eq (parity_disjoint A), parity_union]

theorem parity_cube {d : ℕ} {B : Set (Vertex d)} {r : ℕ} (hr : 0 < r)
    (cube : gkwCube B r) : gkwBalanced B (2^(r-1)) := by
  obtain ⟨S,a,hS,rfl⟩ := cube
  obtain ⟨i,hi⟩ : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hr)
  let f : Vertex d ≃ Vertex d := ⟨(flip · i),(flip · i),flip_involutive i,flip_involutive i⟩
  have equivSides (v : Vertex d) : v ∈ parityPart (cubeAt S a) 0 ↔
      f v ∈ parityPart (cubeAt S a) 1 := by
    change _ ∧ _ ↔ flip v i ∈ cubeAt S a ∧ gkwSide (flip v i) = 1
    constructor
    · rintro ⟨h,p⟩
      exact ⟨flip_mem_cube h hi,side_odd_of_even p⟩
    · rintro ⟨h,p⟩
      have h' := flip_mem_cube h hi
      have p' := side_even_of_odd (i := i) p
      have restore : flip (flip v i) i = v := (flip_involutive i) v
      rw [restore] at h' p'
      exact ⟨h',p'⟩
  have eq : (parityPart (cubeAt S a) 0).ncard = (parityPart (cubeAt S a) 1).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquiv f equivSides)
  have tot := parity_sum (cubeAt S a)
  rw [cube_cardinality,hS] at tot
  have power : 2^r = 2^(r-1)*2 := by
    nth_rw 1 [show r = (r-1)+1 by omega]
    exact Nat.pow_succ _ _
  rw [power] at tot
  intro j hj
  change (parityPart (cubeAt S a) j).ncard = _
  have sides : j = 0 ∨ j = 1 := by omega
  rcases sides with rfl | rfl <;> omega

theorem dim_le_parity_card {r : ℕ} (hr : 3 ≤ r) : 4*r ≤ 3*2^(r-1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have power : 2^(r+1-1) = 2^(r-1)*2 := by
      rw [show r+1-1 = (r-1)+1 by omega,pow_succ]
    rw [power]
    omega

end CubePartitions
