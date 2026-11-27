/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RectangularCurvature
public import TensorStability.TangentTrace
public import TensorStability.LocalFrame
@[expose] public section
namespace TensorStability
open Finset
theorem rectangular_ordered_skew_coordinate_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (i : δ) (j : ι) :
    (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix δ ι ℝ) i j) ^ 2) =
      2 * ((∑ a, (U i a) ^ 2) - (U i j) ^ 2) := by
  have heq (a b : ι) :
      (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix δ ι ℝ) i j =
        U i a * (if b = j then 1 else 0) - U i b * (if a = j then 1 else 0) := by
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [Matrix.mul_apply, Matrix.single, ha, hb]
  simp_rw [heq]
  exact ordered_skew_coordinate_trace (U i) j

/-- Weighted skew tangent trace for a matrix whose rows have squared norm one. -/
theorem rectangular_weighted_skew_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (U w : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1) :
    (∑ i, ∑ j, w i j *
      (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) :
        Matrix δ ι ℝ) i j) ^ 2)) =
      2 * ((∑ i, ∑ j, w i j) - ∑ i, ∑ j, w i j * (U i j) ^ 2) := by
  simp_rw [rectangular_ordered_skew_coordinate_trace, hrow]
  have hp (i : δ) (j : ι) : w i j * (2 * (1 - U i j ^ 2)) =
      2 * w i j - 2 * (w i j * U i j ^ 2) := by ring
  simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring



theorem rectangular_moment_trace {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0) :
    (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)).trace = framePowerSum U p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = |U i j| ^ (p-2) * U i j ^ 2 := by ring
    _ = _ := rpow_weight_identity _ _ hp

theorem rectangular_ordered_rotation_energy {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, ∑ i, ∑ j, |U i j| ^ (p-2) *
      (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix δ ι ℝ) i j ^ 2) =
      2 * (framePowerSum U (p-2) - framePowerSum U p) := by
  calc
    _ = ∑ i, ∑ j, |U i j| ^ (p-2) *
        (∑ a, ∑ b, (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix δ ι ℝ) i j ^ 2) := by
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      simpa only [framePowerSum, Matrix.of_apply, rpow_weight_identity _ p hp] using
        rectangular_weighted_skew_trace U (Matrix.of (fun i j => |U i j| ^ (p-2))) hrow


open scoped Matrix.Norms.Operator

theorem rectangular_ordered_rotation_curvature {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0) =
      2 * p * ((p-1) * framePowerSum U (p-2) -
        ((Fintype.card ι : ℝ) + p - 2) * framePowerSum U p) := by
  let K (a b : ι) : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hk (a b : ι) : (K a b).transpose = -(K a b) := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_single]
    abel
  have hc (a b : ι) := (real_rectangular_exponential_curvature U (K a b) p hp (hk a b)).deriv
  change (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • K a b)) p)) 0) = _
  simp_rw [hc]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ht := rectangular_ordered_rotation_energy U p (by linarith) hrow
  change (∑ a, ∑ b, ∑ i, ∑ j, |U i j| ^ (p-2) * (U * K a b) i j ^ 2) = _ at ht
  have hs := ordered_skew_contraction_trace
    (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j))
  rw [rectangular_moment_trace U p (by linarith)] at hs
  change (∑ a, ∑ b, tangentContraction
    (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) (K a b)) = _ at hs
  rw [ht, hs]
  ring

end TensorStability
