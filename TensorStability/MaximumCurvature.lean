/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.SubquadraticMoments
@[expose] public section
namespace TensorStability
open scoped Topology Matrix.Norms.Operator

theorem local_max_second_derivative_nonpos (f : ℝ → ℝ) (z : ℝ)
    (hmax : IsLocalMax f 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hsecond : HasDerivAt (deriv f) z 0) : z ≤ 0 := by
  have hs : HasDerivAt (deriv (fun t => -f t)) (-z) 0 := by
    simp only [deriv.fun_neg']
    convert! hsecond.neg using 1
  have h := local_min_second_derivative_nonneg (fun t => -f t) (-z) hmax.neg
    (hdiff.mono (fun t ht => ht.neg)) hs
  linarith


theorem complex_local_max_rotation_curvature_nonpos {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hV : V.conjTranspose = -V) (hz : ∀ i j, P i j ≠ 0)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} P) :
    deriv (deriv (fun t : ℝ => complexFramePowerSum
      (P * NormedSpace.exp (t • V)) p)) 0 ≤ 0 := by
  have hm := complex_rectangular_exp_local_max P V p hV hmax
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, (P * NormedSpace.exp (t • V)) i j ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have h := (complex_rectangular_exp_entry_deriv P V i j 0).continuousAt.eventually_ne
      (by simpa using hz i j)
    exact h
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ
      (fun s : ℝ => complexFramePowerSum (P * NormedSpace.exp (s • V)) p) t := by
    filter_upwards [hn] with t ht
    have he (i : δ) (j : ι) := inner_curve_norm_first_derivative_nonzero
      (fun s => (P * NormedSpace.exp (s • V)) i j)
      (((P * NormedSpace.exp (t • V)) * V) i j) p t
      (complex_rectangular_exp_entry_deriv P V i j t) (ht i j)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))).differentiableAt
  have hs := complex_rectangular_exponential_curvature_nonzero P V p hz
  rw [hs.deriv]
  exact local_max_second_derivative_nonpos _ _ hm hd hs

theorem complex_subquadratic_local_max_trace_test {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : 0 < p) (hp2 : p < 2) (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = U * U.conjTranspose} U) :
    p * complexFramePowerSum U (p-2) ≤
      (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p := by
  have hz := complex_subquadratic_local_max_no_zero U p hp hp2 hrow hmax
  let B := stdOrthonormalBasis ℝ (complexSkewSpace ι)
  have hskew (s : Fin (Module.finrank ℝ (complexSkewSpace ι))) :
      (complexSkewBasisMatrix B s).conjTranspose = -(complexSkewBasisMatrix B s) := by
    apply Matrix.ext
    intro i j
    change star ((B s).val (j,i)) = -(B s).val (i,j)
    rw [(B s).property i j]
    simp
  have hn := Finset.sum_nonpos (fun s (_ : s ∈ Finset.univ) =>
    complex_local_max_rotation_curvature_nonpos U (complexSkewBasisMatrix B s) p (hskew s) hz hmax)
  rw [complex_exponential_tangent_trace_nonzero B U p (ne_of_gt hp) (by linarith) hrow hz] at hn
  apply sub_nonpos.mp
  by_contra hh
  have hpos := mul_pos (by linarith : 0 < p/2) (lt_of_not_ge hh)
  linarith

end TensorStability
