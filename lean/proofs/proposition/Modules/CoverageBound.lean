import CoverageCount

namespace CubePartitions

open Set Filter Topology
open scoped Classical

theorem finite_large_bound (d T : ℕ) (hd : 1 ≤ d) (hT : T ≤ 2^(d-1)) (C : ℝ)
    (small : ∀ A : Set (Vertex d),
      ((gkwPartitions 2 d {0,1,2} A).ncard : ℝ) ≤
        Real.exp ((A.ncard : ℝ)/2*(Real.log d-1+gkwGamma) +
          C*gkwN d*(d:ℝ)^(-(1/3:ℝ)))) :
    gkwFT d T ≤ Real.exp (gkwN d*(Real.log d-1+gkwGamma) +
      C*gkwN d*(d:ℝ)^(-(1/3:ℝ))) * Nat.choose (2^(d-1)) T *
      (2 * Real.exp (1-gkwGamma) * (d:ℝ)^(-(1/4:ℝ)))^T := by
  let N := gkwN d
  let l := Real.log d
  let err := C*N*(d:ℝ)^(-(1/3:ℝ))
  let b := Real.exp ((N-T)*(l-1+gkwGamma)+err)
  have count := coverage_count (T := T) hd (b := b) (by positivity) (by
    intro A hA
    have s := small A
    rw [hA, Nat.cast_mul, Nat.cast_sub hT] at s
    push_cast at s
    convert s using 2 <;> push_cast <;> dsimp [b,N,l,err,gkwN] <;> ring)
  let a := ((2^(d-1)).choose T : ℝ)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := lt_of_lt_of_le zero_lt_one d1
  have exponents : ((3*T/4:ℕ):ℝ) ≤ 3*(T:ℝ)/4 := by
    have nat := Nat.div_mul_le_self (3*T) 4
    have cast : ((3*T/4:ℕ):ℝ)*4 ≤ 3*T := by exact_mod_cast nat
    linarith
  have pow := Real.rpow_le_rpow_of_exponent_le d1 exponents
  rw [Real.rpow_natCast] at pow
  have h := count.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow (by positivity : 0 ≤ (2:ℝ)^T))
      (by positivity : 0 ≤ a)) (by positivity : 0 ≤ b))
  refine h.trans_eq ?_
  have p1 : (d:ℝ)^(3*(T:ℝ)/4) = Real.exp ((3*(T:ℝ)/4)*l) := by
    rw [Real.rpow_def_of_pos dp]
    congr 1
    unfold l
    ring
  have p2 : ((d:ℝ)^(-(1/4:ℝ)))^T = Real.exp (-(T:ℝ)/4*l) := by
    rw [Real.rpow_def_of_pos dp,← Real.exp_nat_mul]
    congr 1
    unfold l
    ring
  have p3 : (Real.exp (1-gkwGamma))^T = Real.exp (T*(1-gkwGamma)) :=
    (Real.exp_nat_mul _ _).symm
  change a*((2:ℝ)^T*(d:ℝ)^(3*(T:ℝ)/4))*b =
    Real.exp (N*(l-1+gkwGamma)+err)*a*(2*Real.exp (1-gkwGamma)*(d:ℝ)^(-(1/4:ℝ)))^T
  rw [p1,mul_pow,mul_pow,p2,p3]
  unfold b
  calc
    _ = a*(2:ℝ)^T*Real.exp ((3*(T:ℝ)/4)*l+((N-T)*(l-1+gkwGamma)+err)) := by
      rw [show Real.exp ((3*(T:ℝ)/4)*l+((N-T)*(l-1+gkwGamma)+err)) =
        Real.exp ((3*(T:ℝ)/4)*l)*Real.exp ((N-T)*(l-1+gkwGamma)+err) from Real.exp_add _ _]
      ring
    _ = a*(2:ℝ)^T*Real.exp
        ((N*(l-1+gkwGamma)+err)+(T:ℝ)*(1-gkwGamma)+(-(T:ℝ)/4*l)) := by
      congr 2
      ring
    _ = _ := by
      rw [show Real.exp ((N*(l-1+gkwGamma)+err)+(T:ℝ)*(1-gkwGamma)+(-(T:ℝ)/4*l)) =
        Real.exp (N*(l-1+gkwGamma)+err)*Real.exp ((T:ℝ)*(1-gkwGamma))*Real.exp (-(T:ℝ)/4*l) by
          rw [Real.exp_add,Real.exp_add (N*(l-1+gkwGamma)+err)]]
      ring

theorem large_bound_from_subset
    (hyp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ A : Set (Vertex d),
      ((gkwPartitions 2 d {0,1,2} A).ncard : ℝ) ≤
        Real.exp ((A.ncard : ℝ)/2*(Real.log d-1+gkwGamma) +
          C*gkwN d*(d:ℝ)^(-(1/3:ℝ)))) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, T ≤ 2^(d-1) →
    gkwFT d T ≤ Real.exp (gkwN d * (Real.log d - 1 + gkwGamma) +
      C * gkwN d * (d : ℝ)^(-(1/3:ℝ))) * Nat.choose (2^(d-1)) T *
      (2 * Real.exp (1-gkwGamma) * (d : ℝ)^(-(1/4:ℝ)))^T) := by
  obtain ⟨C,hC,ev⟩ := hyp
  refine ⟨C,hC,?_⟩
  filter_upwards [ev,Filter.eventually_ge_atTop (1:ℕ)] with d h hd T hT
  exact finite_large_bound d T hd hT C h

end CubePartitions
