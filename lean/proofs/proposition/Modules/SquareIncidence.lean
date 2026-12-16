import SquareGeometry
import MarkedDerivative

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

theorem all_square_card (hd : 1 ≤ d) :
    ((allSquares d).card : ℝ) = gkwN d * (d.choose 2:ℝ) / 2 := by
  let I := (Finset.univ : Finset (V d)).sigma (squares ∅)
  let J := (allSquares d).sigma (fun F => (Set.toFinite F).toFinset)
  have eq : I.card = J.card := by
    refine Finset.card_bij (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_
    · rintro ⟨v,F⟩ hp
      obtain ⟨_,hF⟩ := Finset.mem_sigma.mp hp
      have sq := mem_squares.mp hF
      exact Finset.mem_sigma.mpr ⟨mem_allSquares.mpr sq.1,(Set.Finite.mem_toFinset _).mpr sq.2.1⟩
    · rintro ⟨v,F⟩ _ ⟨u,G⟩ _ hh
      have e1 : F = G := congrArg Sigma.fst hh
      have e2 : v = u := congrArg (fun p : Σ _ : Set (V d), V d => p.2) hh
      subst G
      subst u
      rfl
    · rintro ⟨F,v⟩ hp
      obtain ⟨hF,hv⟩ := Finset.mem_sigma.mp hp
      have sq : around ∅ v F := ⟨mem_allSquares.mp hF,(Set.Finite.mem_toFinset _).mp hv,by simp⟩
      exact ⟨⟨v,F⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,mem_squares.mpr sq⟩,rfl⟩
  have left : I.card = 2^d * d.choose 2 := by
    unfold I
    rw [Finset.card_sigma]
    have each (v : V d) : (squares ∅ v).card = d.choose 2 := by
      have b := squares_count (∅ : Set (V d)) v (by simp)
      simpa using le_antisymm b.1 (by simpa using b.2)
    simp only [each, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ]
    change Fintype.card (Fin d → Fin 2) * d.choose 2 = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have right : J.card = (allSquares d).card * 4 := by
    unfold J
    rw [Finset.card_sigma]
    calc
      _ = ∑ _F ∈ allSquares d, 4 := by
        apply Finset.sum_congr rfl
        intro F hF
        rw [← Set.ncard_eq_toFinset_card]
        have cube := mem_allSquares.mp hF
        obtain ⟨S,v,sz,desc⟩ := cube
        exact cube_square_card (mem_allSquares.mp hF) (by rw [desc]; exact fun _ _ => rfl)
      _ = _ := by simp [Finset.sum_const]
  have e : (2:ℝ)^d * (d.choose 2:ℝ) = (allSquares d).card * 4 := by
    exact_mod_cast left.symm.trans (eq.trans right)
  have expo : d = (d-1)+1 := by omega
  have e2 : (2:ℝ)^d = 2*gkwN d := by
    unfold gkwN
    conv_lhs => rw [expo, pow_succ']
  nlinarith only [e,e2,show (2:ℝ)^d*(d.choose 2:ℝ) =
    (2*gkwN d)*(d.choose 2:ℝ) by rw [e2]]

end SquarePacking
