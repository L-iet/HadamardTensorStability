/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ExponentialCurves
@[expose] public section
namespace TensorStability
noncomputable def framePowerSum {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) : ℝ := ∑ i, ∑ j, |U i j| ^ p

theorem real_rectangular_curve_second_derivative {δ ι : Type*} [Fintype δ] [Fintype ι]
    (C C' : ℝ → Matrix δ ι ℝ) (C'' : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hC : ∀ i j t, HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ i j, HasDerivAt (fun s => C' s i j) (C'' i j) 0) :
    HasDerivAt (deriv (fun t => framePowerSum (C t) p))
      (p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) 0 := by
  classical
  have he : deriv (fun t => framePowerSum (C t) p) =
      fun t => ∑ i, ∑ j, deriv (fun s => |C s i j| ^ p) t := by
    funext t
    have hentry (i : δ) (j : ι) :=
      (hasDerivAt_abs_rpow (C t i j) (by linarith : 1 < p)).comp t (hC i j t)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    have hd := hsum.deriv
    change deriv (fun t => framePowerSum (C t) p) t = _ at hd
    rw [hd]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact (hentry i j).deriv.symm
  rw [he]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      real_curve_power_second_derivative (fun t => C t i j) (fun t => C' t i j)
        (C'' i j) p hp (hC i j) (hC' i j)))
  have hcoeff : (∑ i, ∑ j,
      (p * (p-1) * |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2 +
        p * |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) =
      p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simpa only [hcoeff] using hsum


theorem rectangular_skew_curve_contraction {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U W : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) (hV : V.transpose = -V) :
    (∑ i, ∑ j, W i j * (U * (V * V)) i j) =
      -((U.transpose * W) * (V.transpose * V)).trace := by
  have hs : (V * V).transpose = V * V := by
    rw [Matrix.transpose_mul, hV]
    simp
  calc
    _ = (W.transpose * (U * (V * V))).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    _ = ((W.transpose * U) * (V * V)).trace := by rw [Matrix.mul_assoc]
    _ = (((W.transpose * U) * (V * V)).transpose).trace := (Matrix.trace_transpose _).symm
    _ = ((V * V).transpose * (W.transpose * U).transpose).trace := by rw [Matrix.transpose_mul]
    _ = ((V * V) * (U.transpose * W)).trace := by
      rw [hs, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = ((U.transpose * W) * (V * V)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp [hV]



open scoped Matrix.Norms.Operator

theorem rectangular_exp_entry_profile {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V B : Matrix ι ι ℝ)
    (i : δ) (j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P * (NormedSpace.exp (s • V) * B)) i j)
      ((P * ((NormedSpace.exp (t • V) * V) * B)) i j) t := by
  have h := (matrix_exp_curve_deriv V t).mul_const B
  have he (a : ι) := ((matrixEntryCLM a j).hasFDerivAt.comp_hasDerivAt t h).const_mul (P i a)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => he a)
  convert! hs using 1

theorem rectangular_exp_entry_deriv {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (i : δ) (j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P * NormedSpace.exp (s • V)) i j)
      (((P * NormedSpace.exp (t • V)) * V) i j) t := by
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using
    rectangular_exp_entry_profile P V 1 i j t

theorem rectangular_exp_entry_second_deriv {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (i : δ) (j : ι) :
    HasDerivAt (fun s : ℝ => ((P * NormedSpace.exp (s • V)) * V) i j)
      ((P * (V * V)) i j) 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_assoc] using
    rectangular_exp_entry_profile P V V i j 0


theorem real_rectangular_exponential_curvature {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hp : 2 < p) (hV : V.transpose = -V) :
    HasDerivAt (deriv (fun t : ℝ => framePowerSum (P * NormedSpace.exp (t • V)) p))
      (p * ((p-1) * (∑ i, ∑ j, |P i j| ^ (p-2) * (P * V) i j ^ 2) -
        tangentContraction (P.transpose * Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V)) 0 := by
  have h := real_rectangular_curve_second_derivative
    (fun t : ℝ => P * NormedSpace.exp (t • V))
    (fun t : ℝ => (P * NormedSpace.exp (t • V)) * V) (P * (V * V)) p hp
    (fun i j t => rectangular_exp_entry_deriv P V i j t)
    (fun i j => rectangular_exp_entry_second_deriv P V i j)
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
  have hc := rectangular_skew_curve_contraction P
    (Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V hV
  change (∑ i, ∑ j, |P i j| ^ (p-2) * P i j * (P * (V * V)) i j) =
    -tangentContraction (P.transpose * Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V at hc
  rw [hc] at h
  convert! h using 1; ring

theorem rectangular_exp_row_gram {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (hV : V.transpose = -V) (t : ℝ) :
    (P * NormedSpace.exp (t • V)) * (P * NormedSpace.exp (t • V)).transpose =
      P * P.transpose := by
  have he := realExponentialCurve_unitary (1 : Matrix ι ι ℝ) V
    (one_mem (unitary (Matrix ι ι ℝ))) hV t
  simp only [realExponentialCurve, Matrix.one_mul] at he
  have hh := (Unitary.mem_iff.mp he).2
  change NormedSpace.exp (t • V) * (NormedSpace.exp (t • V)).conjTranspose = 1 at hh
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (t • V)), hh]
  simp


end TensorStability
