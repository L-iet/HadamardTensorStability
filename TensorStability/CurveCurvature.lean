/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ScalarCurvature
public import TensorStability.FrobeniusTrace
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
namespace TensorStability

theorem real_curve_power_second_derivative (f f' : ℝ → ℝ) (f'' p : ℝ)
    (hp : 2 < p) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t => |f t| ^ p))
      (p * (p-1) * |f 0| ^ (p-2) * (f' 0) ^ 2 +
        p * |f 0| ^ (p-2) * f 0 * f'') 0 := by
  have he : deriv (fun t => |f t| ^ p) =
      fun t => (p * |f t| ^ (p-2) * f t) * f' t := by
    funext t
    exact ((hasDerivAt_abs_rpow (f t) (by linarith : 1 < p)).comp t (hf t)).deriv
  rw [he]
  have hg := (signedPower_hasDerivAt (f 0) p hp).comp 0 (hf 0)
  have hprod := hg.mul hf'
  convert! hprod using 1 <;> simp only [Function.comp_apply] <;> ring

theorem real_matrix_curve_second_derivative {ι : Type*} [Fintype ι]
    (C C' : ℝ → Matrix ι ι ℝ) (C'' : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hC : ∀ i j t, HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ i j, HasDerivAt (fun s => C' s i j) (C'' i j) 0) :
    HasDerivAt (deriv (fun t => entryPowerSum (C t) p))
      (p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) 0 := by
  classical
  have he : deriv (fun t => entryPowerSum (C t) p) =
      fun t => ∑ i, ∑ j, deriv (fun s => |C s i j| ^ p) t := by
    funext t
    have hentry (i j : ι) :=
      (hasDerivAt_abs_rpow (C t i j) (by linarith : 1 < p)).comp t (hC i j t)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    have hd := hsum.deriv
    change deriv (fun t => entryPowerSum (C t) p) t = _ at hd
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

theorem skew_curve_contraction {ι : Type*} [Fintype ι]
    (U W V : Matrix ι ι ℝ) (hV : V.transpose = -V) :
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

theorem real_skew_curve_curvature {ι : Type*} [Fintype ι]
    (U V : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p) (hV : V.transpose = -V)
    (C C' : ℝ → Matrix ι ι ℝ) (hC0 : C 0 = U) (hC1 : C' 0 = U * V)
    (hC : ∀ i j t, HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ i j, HasDerivAt (fun s => C' s i j) ((U * (V * V)) i j) 0) :
    HasDerivAt (deriv (fun t => entryPowerSum (C t) p))
      (p * ((p-1) * tangentEnergy U p V - tangentContraction (powerMomentMatrix U p) V)) 0 := by
  have h := real_matrix_curve_second_derivative C C' (U * (V * V)) p hp hC hC'
  rw [hC0, hC1] at h
  have hterm := skew_curve_contraction U (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) V hV
  change (∑ i, ∑ j, |U i j| ^ (p-2) * U i j * (U * (V * V)) i j) =
    -tangentContraction (powerMomentMatrix U p) V at hterm
  rw [hterm] at h
  change HasDerivAt (deriv (fun t => entryPowerSum (C t) p))
    (p * (p-1) * tangentEnergy U p V + p * (-tangentContraction (powerMomentMatrix U p) V)) 0 at h
  convert! h using 1 <;> ring

end TensorStability
