/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.SubquadraticMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
@[expose] public section
namespace TensorStability

theorem row_subquadratic_energy_upper_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) (hrow : (∑ j, u j ^ 2) = 1) :
    (∑ j, |u j| ^ p) ≤ (Fintype.card ι : ℝ) *
      (1 / (Fintype.card ι : ℝ)) ^ (p/2) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, 1/n) = 1 := by simp [n, ne_of_gt hn]
  have h := (Real.concaveOn_rpow (by linarith : 0 ≤ p/2) (by linarith : p/2 ≤ 1)).le_map_sum
    (fun (_ : ι) (_ : _ ∈ Finset.univ) => (div_pos one_pos hn).le) hw
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (u j))
  have he : 2 * (p/2) = p := by ring
  simp only [smul_eq_mul, ← Finset.mul_sum, hrow, mul_one, square_rpow_abs, he] at h
  have hm := mul_le_mul_of_nonneg_left h hn.le
  have hc : n * (1/n) = 1 := by field_simp
  simpa only [← mul_assoc, hc, one_mul] using hm


theorem real_flat_frame_global_maximum {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U Q : Matrix δ ι ℝ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (hgram : Q * Q.transpose = U * U.transpose) :
    framePowerSum Q p ≤ framePowerSum U p := by
  have hQrow (i : δ) : (∑ j, Q i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix δ δ ℝ => M i i) hgram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at h
    exact h.trans (hrow i)
  apply Finset.sum_le_sum
  intro i hi
  rw [flat_row_energy U p hflat i]
  exact row_subquadratic_energy_upper_bound (Q i) p hp hp2 (hQrow i)

theorem complex_flat_frame_global_maximum {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U Q : Matrix δ ι ℂ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ))
    (hgram : Q * Q.conjTranspose = U * U.conjTranspose) :
    complexFramePowerSum Q p ≤ complexFramePowerSum U p := by
  have hQrow (i : δ) : (∑ j, ‖Q i j‖ ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix δ δ ℂ => (M i i).re) hgram
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      complex_mul_star_self_re] at h
    exact h.trans (hrow i)
  apply Finset.sum_le_sum
  intro i hi
  have he := flat_row_energy (Matrix.of (fun i j => ‖U i j‖)) p hflat i
  have hb := row_subquadratic_energy_upper_bound (fun j => ‖Q i j‖) p hp hp2 (hQrow i)
  simp only [Matrix.of_apply, abs_norm] at he hb
  rw [he]
  exact hb

theorem real_flat_frame_tensor_stable_maximum {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ) :
    IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k) := by
  classical
  have hnorm (a : Fin k → δ) : (∑ b : Fin k → ι, frameTensorPower U k a b ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [frameTensorPower_row_gram]
    simp_rw [← pow_two, hrow]
    simp
  have hm : IsMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k) := by
    intro Q hQ
    exact real_flat_frame_global_maximum (frameTensorPower U k) Q p hp hp2 hnorm
      (frameTensorPower_flat U hflat k) hQ
  exact hm.isLocalMaxOn

theorem complex_flat_frame_tensor_stable_maximum {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ) :
    IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k) := by
  classical
  have hm : IsMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k) := by
    intro Q hQ
    exact complex_flat_frame_global_maximum (complexFrameTensorPower U k) Q p hp hp2
      (complexFrameTensorPower_row_norm U hrow k) (complexFrameTensorPower_flat U hflat k) hQ
  exact hm.isLocalMaxOn

end TensorStability
