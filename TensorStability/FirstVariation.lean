/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.HessianStability
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem rectangular_exponential_first_variation {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) (p : ℝ) (hp : 1 < p) :
    HasDerivAt (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p)
      (p * (∑ i, ∑ j, |U i j| ^ (p-2) * U i j * (U * V) i j)) 0 := by
  have he (i : δ) (j : ι) :=
    (hasDerivAt_abs_rpow ((U * NormedSpace.exp ((0 : ℝ) • V)) i j) hp).comp 0
      (rectangular_exp_entry_deriv U V i j 0)
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at he
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))
  convert! h using 1
  simp only [Finset.mul_sum, mul_assoc]

theorem rectangular_first_variation_trace {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U W : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) :
    (∑ i, ∑ j, W i j * (U * V) i j) = ((U.transpose * W).transpose * V).trace := by
  calc
    _ = (W.transpose * (U * V)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem symmetric_skew_trace_zero {ι : Type*} [Fintype ι]
    (M V : Matrix ι ι ℝ) (hM : M.transpose = M) (hV : V.transpose = -V) :
    (M * V).trace = 0 := by
  have h : (M * V).trace = -(M * V).trace := by
    calc
      _ = ((M * V).transpose).trace := (Matrix.trace_transpose _).symm
      _ = (V.transpose * M.transpose).trace := by rw [Matrix.transpose_mul]
      _ = -(V * M).trace := by rw [hV, hM, Matrix.neg_mul, Matrix.trace_neg]
      _ = _ := by rw [Matrix.trace_mul_comm]
  linarith

theorem symmetric_moment_implies_stationary {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) (p : ℝ) (hp : 1 < p)
    (hV : V.transpose = -V)
    (hM : (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)).transpose =
      U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) :
    deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0 := by
  rw [(rectangular_exponential_first_variation U V p hp).deriv]
  have h := rectangular_first_variation_trace U
    (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) V
  change (∑ i, ∑ j, |U i j| ^ (p-2) * U i j * (U * V) i j) = _ at h
  rw [h, hM, symmetric_skew_trace_zero _ V hM hV, mul_zero]

end TensorStability
