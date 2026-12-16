import LiftLog
import MatchUpper

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical

theorem even_main (q : ℝ) (hq : 0 < q) {d b s t : ℕ} {A : Set (V d)}
    (hd : 0 < d) (hbd : d ≤ b) (hbs : b = 2*(t+s)) (bal : gkwBalanced A b)
    (large : 2*(13+6*q) ≤ d) (floorBound : 2 ≤ q*b) :
    ((counted A s).ncard:ℝ) ≤
      Real.exp ((b:ℝ)*(Real.log d-1+gkwPsi q ((s:ℝ)/b)) +
        20*(13+6*q)^(1/3:ℝ)*(b:ℝ)*(d:ℝ)^(-(1/3:ℝ)) + Real.log b + 1 + 2/q) := by
  let k : ℕ := ⌊q*(b:ℝ)⌋₊
  let K : ℝ := (b:ℝ)*(d:ℝ)^2*(1+q/2)
  let err := 20*(13+6*q)^(1/3:ℝ)*(b:ℝ)*(d:ℝ)^(-(1/3:ℝ))
  let f := ((counted A s).ncard:ℝ)
  have bp : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hbd
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have kOne : (↑(1:ℕ):ℝ) ≤ q*b := by push_cast; linarith
  have kp : 0 < k := Nat.le_floor kOne
  have pairingPos : 0 < (Nat.doubleFactorial (2*t-1):ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have labelPos : 0 < (k:ℝ)^s := by exact pow_pos (by exact_mod_cast kp) _
  have mulBound := lifting_count (k := k) bal t hbs
  have powBound := matching_upper bal q hq hd hbd large
  have raw : f*((Nat.doubleFactorial (2*t-1):ℝ)*(k:ℝ)^s) ≤
      Real.exp ((b:ℝ)/2*(Real.log K-3)+err) :=
    (show f*((Nat.doubleFactorial (2*t-1):ℝ)*(k:ℝ)^s) ≤ ((perfectLabels k A).card:ℝ) by
      dsimp only [f]
      exact_mod_cast mulBound).trans powBound
  by_cases hf : f = 0
  · change f ≤ _
    rw [hf]
    exact (Real.exp_pos _).le
  have fp : 0 < f := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hf)
  have logs := Real.log_le_log (mul_pos fp (mul_pos pairingPos labelPos)) raw
  rw [Real.log_mul fp.ne' (mul_pos pairingPos labelPos).ne',
    Real.log_mul pairingPos.ne' labelPos.ne',Real.log_exp] at logs
  have lpair := log_pairing_count t b (by omega) (by omega)
  have llabel := log_floor_labels q hq floorBound (s := s) (by omega)
  have eqK : Real.log K = Real.log b+2*Real.log d+Real.log (1+q/2) := by
    unfold K
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul bp.ne' (pow_pos dp 2).ne',Real.log_pow]
    norm_num
  have u : 1-2*((s:ℝ)/b) = 2*(t:ℝ)/b := by
    have bs : (b:ℝ) = 2*((t:ℝ)+s) := by exact_mod_cast hbs
    field_simp
    linarith
  have bridge : (b:ℝ)/2*(1-2*((s:ℝ)/b))*Real.log (1-2*((s:ℝ)/b)) =
      (t:ℝ)*(Real.log (2*(t:ℝ))-Real.log b) := by
    rw [u]
    by_cases z : t = 0
    · simp [z]
    have nz : 2*(t:ℝ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast z)
    rw [Real.log_div nz bp.ne']
    field_simp
    <;> ring
  have algebra : (b:ℝ)/2*(Real.log K-3) -
      ((t:ℝ)*Real.log (2*(t:ℝ))-t) - (s:ℝ)*(Real.log b+Real.log q) =
        (b:ℝ)*(Real.log d-1+gkwPsi q ((s:ℝ)/b)) := by
    rw [eqK]
    unfold gkwPsi
    have bs : (b:ℝ) = 2*((t:ℝ)+s) := by exact_mod_cast hbs
    have cancellation : (b:ℝ)*((s:ℝ)/b) = s := by field_simp
    calc
      _ = (b:ℝ)*(Real.log d-1) + (b:ℝ)/2*Real.log (1+q/2) - s -
          (b:ℝ)/2*(1-2*((s:ℝ)/b))*Real.log (1-2*((s:ℝ)/b)) - (s:ℝ)*Real.log q := by
        rw [bridge]
        nlinarith only [congrArg (fun x : ℝ => x*Real.log b) bs,bs]
      _ = _ := by field_simp; ring
  have logBound : Real.log f ≤
      (b:ℝ)*(Real.log d-1+gkwPsi q ((s:ℝ)/b)) + err + Real.log b + 1 + 2/q := by
    change (s:ℝ)*(Real.log b+Real.log q)-2/q ≤ Real.log ((k:ℝ)^s) at llabel
    linarith only [logs,lpair,llabel,algebra]
  change f ≤ _
  rw [← Real.exp_log fp]
  exact Real.exp_le_exp.mpr logBound

end SquareCount
