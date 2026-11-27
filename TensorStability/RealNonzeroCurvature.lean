/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexSubquadratic
@[expose] public section
namespace TensorStability
open scoped Topology Matrix.Norms.Operator

theorem real_curve_power_first_derivative_nonzero (f : ℝ → ℝ) (v p t : ℝ)
    (hf : HasDerivAt f v t) (hz : f t ≠ 0) :
    HasDerivAt (fun s : ℝ => |f s| ^ p) (p * |f t| ^ (p-2) * f t * v) t := by
  have h := inner_curve_norm_first_derivative_nonzero f v p t hf hz
  convert! h using 1 <;> simp [Real.norm_eq_abs, RCLike.inner_apply, smul_eq_mul, mul_assoc] <;> ring

theorem real_curve_power_second_derivative_nonzero (f f' : ℝ → ℝ) (f'' p : ℝ)
    (hz : f 0 ≠ 0) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t => |f t| ^ p))
      (p * (p-1) * |f 0| ^ (p-2) * (f' 0) ^ 2 +
        p * |f 0| ^ (p-2) * f 0 * f'') 0 := by
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := (hf 0).continuousAt.eventually_ne hz
  have he : deriv (fun t : ℝ => |f t| ^ p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (p * |f t| ^ (p-2) * f t) * f' t := hn.mono (fun t ht =>
    (real_curve_power_first_derivative_nonzero f (f' t) p t (hf t) ht).deriv)
  have hg := (signedPower_hasDerivAt_nonzero (f 0) p hz).comp 0 (hf 0)
  have hprod := hg.mul hf'
  have hc : HasDerivAt (fun t => (p * |f t| ^ (p-2) * f t) * f' t)
      (p * (p-1) * |f 0| ^ (p-2) * (f' 0) ^ 2 +
        p * |f 0| ^ (p-2) * f 0 * f'') 0 := by
    convert! hprod using 1 <;> simp only [Function.comp_apply] <;> ring
  exact hc.congr_of_eventuallyEq he

theorem real_rectangular_curve_second_derivative_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    (C C' : ℝ → Matrix δ ι ℝ) (C'' : Matrix δ ι ℝ) (p : ℝ)
    (hz : ∀ i j, C 0 i j ≠ 0)
    (hC : ∀ i j t, HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ i j, HasDerivAt (fun s => C' s i j) (C'' i j) 0) :
    HasDerivAt (deriv (fun t => framePowerSum (C t) p))
      (p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) 0 := by
  classical
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, C t i j ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact (hC i j 0).continuousAt.eventually_ne (hz i j)
  have he : deriv (fun t => framePowerSum (C t) p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i, ∑ j, deriv (fun s => |C s i j| ^ p) t := by
    filter_upwards [hn] with t ht
    have hentry (i : δ) (j : ι) := real_curve_power_first_derivative_nonzero
      (fun s => C s i j) (C' t i j) p t (hC i j t) (ht i j)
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
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      real_curve_power_second_derivative_nonzero (fun t => C t i j) (fun t => C' t i j)
        (C'' i j) p (hz i j) (hC i j) (hC' i j)))
  have hcoeff : (∑ i, ∑ j,
      (p * (p-1) * |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2 +
        p * |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) =
      p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hc : HasDerivAt (fun t => ∑ i, ∑ j, deriv (fun s => |C s i j| ^ p) t)
      (p * (p-1) * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * (C' 0 i j) ^ 2) +
        p * (∑ i, ∑ j, |C 0 i j| ^ (p-2) * C 0 i j * C'' i j)) 0 := by
    simpa only [hcoeff] using hsum
  exact hc.congr_of_eventuallyEq he


theorem real_rectangular_exponential_curvature_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hz : ∀ i j, P i j ≠ 0) (hV : V.transpose = -V) :
    HasDerivAt (deriv (fun t : ℝ => framePowerSum (P * NormedSpace.exp (t • V)) p))
      (p * ((p-1) * (∑ i, ∑ j, |P i j| ^ (p-2) * (P * V) i j ^ 2) -
        tangentContraction (P.transpose * Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V)) 0 := by
  have h := real_rectangular_curve_second_derivative_nonzero
    (fun t : ℝ => P * NormedSpace.exp (t • V))
    (fun t : ℝ => (P * NormedSpace.exp (t • V)) * V) (P * (V * V)) p (by simpa using hz)
    (fun i j t => rectangular_exp_entry_deriv P V i j t)
    (fun i j => rectangular_exp_entry_second_deriv P V i j)
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
  have hc := rectangular_skew_curve_contraction P
    (Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V hV
  change (∑ i, ∑ j, |P i j| ^ (p-2) * P i j * (P * (V * V)) i j) =
    -tangentContraction (P.transpose * Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V at hc
  rw [hc] at h
  convert! h using 1; ring


theorem real_rectangular_ordered_rotation_curvature_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0) (hz : ∀ i j, U i j ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0) =
      2 * p * ((p-1) * framePowerSum U (p-2) -
        ((Fintype.card ι : ℝ) + p - 2) * framePowerSum U p) := by
  let K (a b : ι) : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hk (a b : ι) : (K a b).transpose = -(K a b) := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_single]
    abel
  have hc (a b : ι) := (real_rectangular_exponential_curvature_nonzero U (K a b) p hz (hk a b)).deriv
  change (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • K a b)) p)) 0) = _
  simp_rw [hc]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ht := rectangular_ordered_rotation_energy U p hp hrow
  change (∑ a, ∑ b, ∑ i, ∑ j, |U i j| ^ (p-2) * (U * K a b) i j ^ 2) = _ at ht
  have hs := ordered_skew_contraction_trace
    (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j))
  rw [rectangular_moment_trace U p hp] at hs
  change (∑ a, ∑ b, tangentContraction
    (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) (K a b)) = _ at hs
  rw [ht, hs]
  ring


end TensorStability
