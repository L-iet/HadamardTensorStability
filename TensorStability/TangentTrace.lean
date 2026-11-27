/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import TensorStability.Moments
public import Mathlib.LinearAlgebra.Matrix.Trace
public section
namespace TensorStability
open Finset

/-- Ordered elementary skew generators give twice the tangent-basis trace.
The formula is coordinatewise and requires no positivity of the Hessian. -/
theorem ordered_skew_coordinate_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (j : ι) :
    (∑ a, ∑ b, (u a * (if b = j then 1 else 0) -
      u b * (if a = j then 1 else 0)) ^ 2) =
      2 * ((∑ a, (u a) ^ 2) - (u j) ^ 2) := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

theorem ordered_symmetric_coordinate_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (j : ι) :
    (∑ a, ∑ b, (u a * (if b = j then 1 else 0) +
      u b * (if a = j then 1 else 0)) ^ 2) =
      2 * ((∑ a, (u a) ^ 2) + (u j) ^ 2) := by
  simp_rw [add_sq, Finset.sum_add_distrib]
  simp
  ring

/-- The contraction trace for an elementary skew rotation, including a=b. -/
theorem skew_contraction_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a b : ι) :
    (M * ((Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ)).transpose *
      (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ)))).trace =
      M a a + M b b - (if a = b then 2 * M a a else 0) := by
  by_cases hab : a = b
  · subst b
    simp
    ring
  · simp [Matrix.transpose_sub, Matrix.transpose_single,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
      Matrix.trace_mul_single, hab, Ne.symm hab]
    ring

/-- Summing the contraction over ordered skew generators gives the full trace. -/
theorem ordered_skew_contraction_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (∑ a, ∑ b, (M * ((Matrix.single a b (1 : ℝ) - Matrix.single b a 1).transpose *
      (Matrix.single a b 1 - Matrix.single b a 1))).trace) =
      2 * ((Fintype.card ι : ℝ) - 1) * M.trace := by
  simp_rw [skew_contraction_trace, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  simp [← Finset.mul_sum, Matrix.trace, Matrix.diag]
  ring

/-- The matrix-coordinate tangent trace, before applying row normalization. -/
theorem matrix_ordered_skew_coordinate_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (i j : ι) :
    (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix ι ι ℝ) i j) ^ 2) =
      2 * ((∑ a, (U i a) ^ 2) - (U i j) ^ 2) := by
  have heq (a b : ι) :
      (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix ι ι ℝ) i j =
        U i a * (if b = j then 1 else 0) - U i b * (if a = j then 1 else 0) := by
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [Matrix.mul_apply, Matrix.single, ha, hb]
  simp_rw [heq]
  exact ordered_skew_coordinate_trace (U i) j

/-- Weighted skew tangent trace for a matrix whose rows have squared norm one. -/
theorem weighted_skew_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U w : Matrix ι ι ℝ) (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1) :
    (∑ i, ∑ j, w i j *
      (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) :
        Matrix ι ι ℝ) i j) ^ 2)) =
      2 * ((∑ i, ∑ j, w i j) - ∑ i, ∑ j, w i j * (U i j) ^ 2) := by
  simp_rw [matrix_ordered_skew_coordinate_trace, hrow]
  have hp (i j : ι) : w i j * (2 * (1 - U i j ^ 2)) =
      2 * w i j - 2 * (w i j * U i j ^ 2) := by ring
  simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The contraction trace for an elementary symmetric generator, including a=b. -/
theorem symmetric_contraction_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a b : ι) :
    (M * ((Matrix.single a b (1 : ℝ) + Matrix.single b a (1 : ℝ)).transpose *
      (Matrix.single a b (1 : ℝ) + Matrix.single b a (1 : ℝ)))).trace =
      M a a + M b b + (if a = b then 2 * M a a else 0) := by
  by_cases hab : a = b
  · subst b
    simp [Matrix.transpose_add, Matrix.transpose_single, Matrix.add_mul,
      Matrix.mul_add, Matrix.single_mul_single_same, Matrix.trace_add, Matrix.trace_mul_single]
    ring
  · simp [Matrix.transpose_add, Matrix.transpose_single,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
      Matrix.trace_mul_single, hab, Ne.symm hab]
    ring


/-- Summing the contraction over ordered symmetric generators gives the full trace. -/
theorem ordered_symmetric_contraction_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (∑ a, ∑ b, (M * ((Matrix.single a b (1 : ℝ) + Matrix.single b a 1).transpose *
      (Matrix.single a b 1 + Matrix.single b a 1))).trace) =
      2 * ((Fintype.card ι : ℝ) + 1) * M.trace := by
  simp_rw [symmetric_contraction_trace, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  simp [← Finset.mul_sum, Matrix.trace, Matrix.diag]
  ring

/-- The matrix-coordinate tangent trace, before applying row normalization. -/
theorem matrix_ordered_symmetric_coordinate_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (i j : ι) :
    (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) : Matrix ι ι ℝ) i j) ^ 2) =
      2 * ((∑ a, (U i a) ^ 2) + (U i j) ^ 2) := by
  have heq (a b : ι) :
      (U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) : Matrix ι ι ℝ) i j =
        U i a * (if b = j then 1 else 0) + U i b * (if a = j then 1 else 0) := by
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [Matrix.mul_apply, Matrix.single, ha, hb, mul_add, Finset.sum_add_distrib]
  simp_rw [heq]
  exact ordered_symmetric_coordinate_trace (U i) j

/-- Weighted symmetric tangent trace for a matrix whose rows have squared norm one. -/
theorem weighted_symmetric_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U w : Matrix ι ι ℝ) (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1) :
    (∑ i, ∑ j, w i j *
      (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) :
        Matrix ι ι ℝ) i j) ^ 2)) =
      2 * ((∑ i, ∑ j, w i j) + ∑ i, ∑ j, w i j * (U i j) ^ 2) := by
  simp_rw [matrix_ordered_symmetric_coordinate_trace, hrow]
  have hp (i j : ι) : w i j * (2 * (1 + U i j ^ 2)) =
      2 * w i j + 2 * (w i j * U i j ^ 2) := by ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring


end TensorStability
