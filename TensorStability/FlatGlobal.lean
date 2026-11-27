/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TensorTraceTest
public import Mathlib.Analysis.MeanInequalitiesPow
@[expose] public section
namespace TensorStability

theorem row_power_energy_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (p : ℝ) (hp : 2 ≤ p) (hrow : (∑ j, u j ^ 2) = 1) :
    (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) ^ (p/2) ≤
      ∑ j, |u j| ^ p := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, 1/n) = 1 := by simp [n, ne_of_gt hn]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : ι => 1/n) (fun j => u j ^ 2) (fun _ _ => (div_pos one_pos hn).le)
    hw (fun j _ => sq_nonneg _) (by linarith : 1 ≤ p/2)
  have he : 2 * (p/2) = p := by ring
  simp only [← Finset.mul_sum, hrow, mul_one, square_rpow_abs, he] at h
  have hm := mul_le_mul_of_nonneg_left h hn.le
  have hc : n * (1/n) = 1 := by field_simp
  simpa only [← mul_assoc, hc, one_mul] using hm


theorem flat_row_energy {δ ι : Type*} [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (i : δ) :
    (∑ j, |U i j| ^ p) = (Fintype.card ι : ℝ) *
      (1 / (Fintype.card ι : ℝ)) ^ (p/2) := by
  have he (j : ι) : |U i j| ^ p = (1 / (Fintype.card ι : ℝ)) ^ (p/2) := by
    have h := square_rpow_abs (U i j) (p/2)
    rw [hflat i j] at h
    convert h.symm using 1; congr 1; ring
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem flat_frame_global_minimum {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U Q : Matrix δ ι ℝ) (p : ℝ) (hp : 2 ≤ p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (hgram : Q * Q.transpose = U * U.transpose) :
    framePowerSum U p ≤ framePowerSum Q p := by
  have hQrow (i : δ) : (∑ j, Q i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix δ δ ℝ => M i i) hgram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at h
    exact h.trans (hrow i)
  apply Finset.sum_le_sum
  intro i hi
  rw [flat_row_energy U p hflat i]
  exact row_power_energy_lower_bound (Q i) p hp (hQrow i)


theorem frameTensorPower_flat {δ ι : Type*} [Fintype ι]
    (U : Matrix δ ι ℝ) (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (k : ℕ) (a : Fin k → δ) (b : Fin k → ι) :
    frameTensorPower U k a b ^ 2 = 1 / (Fintype.card (Fin k → ι) : ℝ) := by
  simp only [frameTensorPower, ← Finset.prod_pow, hflat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, div_pow, one_pow]

theorem flat_frame_tensor_stable_minimum {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 ≤ p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ) :
    IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k) := by
  classical
  have hnorm (a : Fin k → δ) : (∑ b : Fin k → ι, frameTensorPower U k a b ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [frameTensorPower_row_gram]
    simp_rw [← pow_two, hrow]
    simp
  have hm : IsMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k) := by
    intro Q hQ
    exact flat_frame_global_minimum (frameTensorPower U k) Q p hp hnorm
      (frameTensorPower_flat U hflat k) hQ
  exact hm.isLocalMinOn

end TensorStability
