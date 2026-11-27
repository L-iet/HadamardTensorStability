/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TensorFinite
public import TensorStability.RectangularMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem logarithmic_power_cutoff (p ρ : ℝ) (k : ℕ)
    (hp : 2 < p) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hk : Real.log (p-1) / Real.log (1/ρ) < (k : ℝ)) :
    (p-1) * ρ ^ k < 1 := by
  have hl : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlog : Real.log (1/ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  rw [hlog] at hk
  have hb := (div_lt_iff₀ (by linarith : 0 < -Real.log ρ)).mp hk
  apply (Real.log_neg_iff (mul_pos (by linarith : 0 < p-1) (pow_pos hρ0 k))).mp
  rw [Real.log_mul (by linarith : p-1 ≠ 0) (pow_ne_zero k (ne_of_gt hρ0)), Real.log_pow]
  nlinarith

theorem tensor_local_min_trace_test {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    1 + (p-2) / (Fintype.card ι : ℝ) ^ k ≤
      (p-1) * (framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)) ^ k := by
  exact normalized_trace_inequality _ _ _ _ k
    (by exact_mod_cast Fintype.card_pos) (framePowerSum_pos U p hrow)
    (tensor_local_min_trace_polynomial U p hp hrow k hmin)

theorem nonflat_tensor_negative_two_column_rotation {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ)
    (hk : Real.log (p-1) / Real.log (1 /
      (framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p))) < (k : ℝ)) :
    ∃ a b : Fin k → ι, a ≠ b ∧ deriv (deriv (fun t : ℝ => framePowerSum
      (frameTensorPower U k * NormedSpace.exp
        (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 < 0 := by
  let n : ℝ := Fintype.card ι
  let q := framePowerSum U p
  let r := framePowerSum U (p-2)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := framePowerSum_pos U p hrow
  have hr : 0 < r := framePowerSum_pos U (p-2) hrow
  have hratio0 : 0 < r / (n*q) := div_pos hr (mul_pos hn hq)
  have hratio1 : r / (n*q) < 1 :=
    (div_lt_one (mul_pos hn hq)).mpr (rectangular_strict_moment_comparison U p hp hrow hflat)
  have hs := logarithmic_power_cutoff p (r/(n*q)) k hp hratio0 hratio1 hk
  rw [div_pow, mul_pow, ← mul_div_assoc] at hs
  have hraw := (div_lt_one (mul_pos (pow_pos hn k) (pow_pos hq k))).mp hs
  have hgap : (p-1) * r ^ k < (n ^ k + p - 2) * q ^ k := by
    have hlt : n ^ k * q ^ k < (n ^ k + p - 2) * q ^ k :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hq k)
    exact hraw.trans hlt
  have hnorm (a : Fin k → δ) : (∑ b : Fin k → ι, frameTensorPower U k a b ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [frameTensorPower_row_gram]
    simp_rw [← pow_two, hrow]
    simp
  apply rectangular_trace_negative_rotation (frameTensorPower U k) p hp hnorm
  simpa only [n, q, r, framePowerSum, frameTensorPower_energy, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] using hgap

end TensorStability
