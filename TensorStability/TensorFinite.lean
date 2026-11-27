/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.FiniteTrace
public import TensorStability.TensorPowers
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem tensor_local_min_trace_polynomial {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    ((Fintype.card ι : ℝ) ^ k + p - 2) * (framePowerSum U p) ^ k ≤
      (p-1) * (framePowerSum U (p-2)) ^ k := by
  have hr (a : Fin k → δ) : (∑ b : Fin k → ι, frameTensorPower U k a b ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [frameTensorPower_row_gram]
    simp_rw [← pow_two, hrow]
    simp
  have h := rectangular_local_min_trace_test (frameTensorPower U k) p hp hr hmin
  have he (s : ℝ) : framePowerSum (frameTensorPower U k) s = (framePowerSum U s) ^ k :=
    frameTensorPower_energy U k s
  simp only [he, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  exact h

theorem normalized_trace_inequality (n q r p : ℝ) (k : ℕ)
    (hn : 0 < n) (hq : 0 < q)
    (h : (n ^ k + p - 2) * q ^ k ≤ (p-1) * r ^ k) :
    1 + (p-2) / n ^ k ≤ (p-1) * (r / (n*q)) ^ k := by
  rw [div_pow, mul_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mpr
  convert h using 1; field_simp; ring

end TensorStability
