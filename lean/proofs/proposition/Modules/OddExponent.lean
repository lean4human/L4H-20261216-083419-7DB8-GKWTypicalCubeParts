import EvenBound
import OddDeletion

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical

noncomputable def exponent (q : ℝ) (d b s : ℕ) : ℝ :=
  (b:ℝ)*(Real.log d-1+gkwPsi q ((s:ℝ)/b))

theorem exponent_expand (q : ℝ) {d b s : ℕ} (hp : 0 < b) (hs : 2*s ≤ b) :
    exponent q d b s =
      (b:ℝ)*(Real.log d-1+Real.log (1+q/2)/2) - s -
        (((b-2*s:ℕ):ℝ)*Real.log (b-2*s:ℕ) - ((b-2*s:ℕ):ℝ)*Real.log b)/2 -
        (s:ℝ)*Real.log q := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hp
  have diff : ((b-2*s:ℕ):ℝ) = (b:ℝ)-2*(s:ℝ) := by rw [Nat.cast_sub hs]; push_cast; rfl
  have eq : 1-2*((s:ℝ)/b) = ((b-2*s:ℕ):ℝ)/b := by rw [diff]; field_simp
  unfold exponent gkwPsi
  rw [eq]
  by_cases t : b-2*s=0
  · simp only [t,Nat.cast_zero,zero_div,zero_mul,sub_zero]
    field_simp
    ring
  · have p : ((b-2*s:ℕ):ℝ) ≠ 0 := by exact_mod_cast t
    rw [Real.log_div p bp.ne']
    field_simp
    ring

theorem mul_log_step (n b : ℕ) (hn : 1 ≤ n) (le : n ≤ b) :
    (n:ℝ)*Real.log n - ((n-1:ℕ):ℝ)*Real.log (n-1:ℕ) ≤ Real.log b+1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have logle : Real.log n ≤ Real.log b := Real.log_le_log np (by exact_mod_cast le)
  by_cases eh : n=1
  · simp [eh]
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast hn.trans le
    linarith [Real.log_nonneg b1]
  have mp : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have adj : (n:ℝ) - ((n-1:ℕ):ℝ) = 1 := by rw [Nat.cast_sub hn,Nat.cast_one]; ring
  have ratio := Real.log_le_sub_one_of_pos (div_pos np mp)
  rw [Real.log_div np.ne' mp.ne'] at ratio
  have scaled := mul_le_mul_of_nonneg_left ratio mp.le
  have rhs : ((n-1:ℕ):ℝ)*((n:ℝ)/((n-1:ℕ):ℝ)-1) = 1 := by
    rw [mul_sub,mul_one,mul_comm _ ((n:ℝ)/((n-1:ℕ):ℝ)),div_mul_cancel₀ _ mp.ne',adj]
  rw [rhs] at scaled
  nlinarith only [scaled,logle,congrArg (fun u : ℝ => u*Real.log n) adj]

theorem exponent_delete (q : ℝ) (hq : 0 < q) {d b s : ℕ} (hd : 0 < d)
    (hb : 2 ≤ b) (hs : 2*s ≤ b-1) :
    exponent q d (b-1) s ≤ exponent q d b s + (Real.log b+3)/2 := by
  let t := b-2*s
  let a := b-1
  have ta : a-2*s = t-1 := by dsimp [a,t]; omega
  have t1 : 1 ≤ t := by dsimp [t]; omega
  have le : t ≤ b := Nat.sub_le _ _
  have cast : (a:ℝ) = (b:ℝ)-1 := by dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  have main := mul_log_step t b t1 le
  have logmono : Real.log a ≤ Real.log b := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < a by dsimp [a]; omega)
    · exact_mod_cast Nat.sub_le b 1
  have l0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have c : ((t-1:ℕ):ℝ)*Real.log a ≤ (t:ℝ)*Real.log b := by
    exact mul_le_mul (by exact_mod_cast Nat.sub_le t 1) logmono
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by dsimp [a]; omega))) (Nat.cast_nonneg _)
  have d0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have q0 : 0 ≤ Real.log (1+q/2) := Real.log_nonneg (by linarith)
  change exponent q d a s ≤ _
  rw [exponent_expand q (b := a) (by dsimp [a]; omega) hs,
    exponent_expand q (by omega) (by omega : 2*s ≤ b),ta]
  change (a:ℝ)*(Real.log d-1+Real.log (1+q/2)/2) - s -
      (((t-1:ℕ):ℝ)*Real.log (t-1:ℕ) - ((t-1:ℕ):ℝ)*Real.log a)/2 - (s:ℝ)*Real.log q ≤ _
  have hbEq : b-2*s = t := rfl
  rw [hbEq,cast]
  rw [cast] at c
  nlinarith only [main,c,d0,q0]

end SquareCount
