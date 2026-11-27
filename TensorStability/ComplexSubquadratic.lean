/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.MaximumCurvature
public import TensorStability.SubquadraticFlat
@[expose] public section
namespace TensorStability

theorem complex_subquadratic_tensor_trace_polynomial {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (k : ℕ)
    (hmax : IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k)) :
    p * (complexFramePowerSum U (p-2)) ^ k ≤
      (2*(Fintype.card ι : ℝ) ^ k + p - 2) * (complexFramePowerSum U p) ^ k := by
  have h := complex_subquadratic_local_max_trace_test (complexFrameTensorPower U k) p hp hp2
    (complexFrameTensorPower_row_norm U hrow k) hmax
  simpa only [complexFrameTensorPower_energy, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

theorem complex_normalized_upper_trace_inequality (n q r p : ℝ) (k : ℕ)
    (hn : 0 < n) (hq : 0 < q)
    (h : p * r ^ k ≤ (2*n ^ k + p - 2) * q ^ k) :
    p * (r / (n*q)) ^ k ≤ 2 + (p-2) / n ^ k := by
  rw [div_pow, mul_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mpr
  convert h using 1; field_simp; ring

theorem complex_subquadratic_tensor_trace_test {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (k : ℕ)
    (hmax : IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k)) :
    p * (complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)) ^ k ≤
      2 + (p-2) / (Fintype.card ι : ℝ) ^ k := by
  exact complex_normalized_upper_trace_inequality _ _ _ _ k
    (by exact_mod_cast Fintype.card_pos) (complex_framePowerSum_pos U p hrow)
    (complex_subquadratic_tensor_trace_polynomial U p hp hp2 hrow k hmax)

theorem complex_tensor_stable_maximum_is_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hstable : ∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k)) :
    ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hz1 := complex_subquadratic_local_max_no_zero (complexFrameTensorPower U 1) p hp hp2
    (complexFrameTensorPower_row_norm U hrow 1) (hstable 1 (by decide))
  have hz : ∀ i j, U i j ≠ 0 := by
    intro i j
    simpa [complexFrameTensorPower, Fin.prod_univ_succ] using hz1 (fun _ => i) (fun _ => j)
  have hρ := complex_moment_ratio_subquadratic U p hp hp2 hrow hz
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hone := expanding_trace_forces_ratio_one hp hp2 hρ.2.1 hn (by linarith : p-2 < 0)
    (fun k hk => complex_subquadratic_tensor_trace_test U p hp hp2 hrow k (hstable k hk))
  exact hρ.2.2.mp hone

theorem complex_tensor_stable_maximum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k)) ↔
      ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · exact complex_tensor_stable_maximum_is_flat U p hp hp2 hrow
  · intro hflat k hk
    exact complex_flat_frame_tensor_stable_maximum U p hp.le hp2.le hrow hflat k

end TensorStability
