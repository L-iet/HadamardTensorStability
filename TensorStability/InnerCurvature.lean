/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ScalarCurvature
public import Mathlib.Analysis.InnerProductSpace.Calculus
@[expose] public section
namespace TensorStability
open Filter Asymptotics
open scoped Topology

theorem norm_sq_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (a : ℝ) :
    (‖x‖ ^ 2) ^ a = ‖x‖ ^ (2*a) := by
  simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul (norm_nonneg x) 2 a).symm

theorem norm_gradient_curve_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (p : ℝ) (hp : 2 < p)
    (hf : HasDerivAt f v 0) (hz : f 0 = 0) :
    HasDerivAt (fun t : ℝ => (p * ‖f t‖ ^ (p-2)) • f t) 0 0 := by
  have ha : 0 < p-2 := by linarith
  have hc : ContinuousAt (fun t : ℝ => p * ‖f t‖ ^ (p-2)) 0 :=
    continuousAt_const.mul (hf.continuousAt.norm.rpow_const (.inr ha.le))
  have hl : Tendsto (fun t : ℝ => p * ‖f t‖ ^ (p-2)) (𝓝 0) (𝓝 0) := by
    simpa only [hz, norm_zero, Real.zero_rpow (ne_of_gt ha), mul_zero] using hc.tendsto
  have ho : (fun t : ℝ => p * ‖f t‖ ^ (p-2)) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (isLittleO_const_iff (by simp)).mpr hl
  have hb : f =O[𝓝 0] (fun t : ℝ => t) := by simpa only [hz, sub_zero] using hf.isBigO_sub
  have hm := ho.smul_isBigO hb
  apply HasDerivAt.of_isLittleO
  simpa only [hz, smul_zero, sub_zero, zero_smul, mul_one, one_smul] using hm


theorem norm_gradient_curve_nonzero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E) (v : E) (p : ℝ) (hf : HasDerivAt f v 0) (hz : f 0 ≠ 0) :
    HasDerivAt (fun t : ℝ => (p * ‖f t‖ ^ (p-2)) • f t)
      ((p * (p-2) * ‖f 0‖ ^ (p-4) * inner ℝ (f 0) v) • f 0 +
        (p * ‖f 0‖ ^ (p-2)) • v) 0 := by
  have hn : ‖f 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hw := (hf.norm_sq.rpow_const (p := (p-2)/2) (.inl hn)).const_mul p
  have h := hw.smul hf
  have h1 : 2 * ((p-2)/2) = p-2 := by ring
  have h2 : 2 * ((p-2)/2-1) = p-4 := by ring
  simp only [norm_sq_rpow, h1, h2] at h
  rw [add_comm] at h
  convert! h using 1
  congr 1
  congr 1
  ring


theorem norm_gradient_curve_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E) (v : E) (p : ℝ) (hp : 2 < p) (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t : ℝ => (p * ‖f t‖ ^ (p-2)) • f t)
      ((p * (p-2) * ‖f 0‖ ^ (p-4) * inner ℝ (f 0) v) • f 0 +
        (p * ‖f 0‖ ^ (p-2)) • v) 0 := by
  by_cases hz : f 0 = 0
  · simpa only [hz, inner_zero_left, mul_zero, smul_zero, norm_zero,
      Real.zero_rpow (by linarith : p-2 ≠ 0), zero_smul, zero_add] using
      norm_gradient_curve_zero f v p hp hf hz
  · exact norm_gradient_curve_nonzero f v p hf hz

theorem inner_curve_norm_first_derivative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E) (v : E) (p : ℝ) (hp : 1 < p) (t : ℝ) (hf : HasDerivAt f v t) :
    HasDerivAt (fun s : ℝ => ‖f s‖ ^ p)
      (inner ℝ ((p * ‖f t‖ ^ (p-2)) • f t) v) t := by
  have h := (hasFDerivAt_norm_rpow (f t) hp).comp_hasDerivAt t hf
  convert! h using 1
  simp only [real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul]

theorem inner_curve_norm_second_derivative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f f' : ℝ → E) (f'' : E) (p : ℝ) (hp : 2 < p)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t : ℝ => ‖f t‖ ^ p))
      (p * ‖f 0‖ ^ (p-2) * (‖f' 0‖ ^ 2 + inner ℝ (f 0) f'') +
        p * (p-2) * ‖f 0‖ ^ (p-4) * (inner ℝ (f 0) (f' 0)) ^ 2) 0 := by
  have he : deriv (fun t : ℝ => ‖f t‖ ^ p) =
      fun t => inner ℝ ((p * ‖f t‖ ^ (p-2)) • f t) (f' t) := by
    funext t
    exact (inner_curve_norm_first_derivative f (f' t) p (by linarith) t (hf t)).deriv
  rw [he]
  have h := (norm_gradient_curve_deriv f (f' 0) p hp (hf 0)).inner ℝ hf'
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  convert! h using 1
  · funext t; simp only [real_inner_smul_left]
  · ring


theorem inner_curve_norm_first_derivative_nonzero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E) (v : E) (p t : ℝ) (hf : HasDerivAt f v t) (hz : f t ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖f s‖ ^ p)
      (inner ℝ ((p * ‖f t‖ ^ (p-2)) • f t) v) t := by
  have hn : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h := hf.norm_sq.rpow_const (p := p/2) (.inl hn)
  have h1 : 2 * (p/2) = p := by ring
  have h2 : 2 * (p/2-1) = p-2 := by ring
  simp only [norm_sq_rpow, h1, h2] at h
  convert! h using 1
  rw [real_inner_smul_left]
  ring

theorem inner_curve_norm_second_derivative_nonzero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f f' : ℝ → E) (f'' : E) (p : ℝ) (hz : f 0 ≠ 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t : ℝ => ‖f t‖ ^ p))
      (p * ‖f 0‖ ^ (p-2) * (‖f' 0‖ ^ 2 + inner ℝ (f 0) f'') +
        p * (p-2) * ‖f 0‖ ^ (p-4) * (inner ℝ (f 0) (f' 0)) ^ 2) 0 := by
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := (hf 0).continuousAt.eventually_ne hz
  have he : deriv (fun t : ℝ => ‖f t‖ ^ p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => inner ℝ ((p * ‖f t‖ ^ (p-2)) • f t) (f' t) := hn.mono (fun t ht =>
    (inner_curve_norm_first_derivative_nonzero f (f' t) p t (hf t) ht).deriv)
  have h := (norm_gradient_curve_nonzero f (f' 0) p (hf 0) hz).inner ℝ hf'
  have hc : HasDerivAt (fun t => inner ℝ ((p * ‖f t‖ ^ (p-2)) • f t) (f' t))
      (p * ‖f 0‖ ^ (p-2) * (‖f' 0‖ ^ 2 + inner ℝ (f 0) f'') +
        p * (p-2) * ‖f 0‖ ^ (p-4) * (inner ℝ (f 0) (f' 0)) ^ 2) 0 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    convert! h using 1
    · funext t; simp only [real_inner_smul_left]
    · ring
  exact hc.congr_of_eventuallyEq he


theorem complex_curve_norm_second_derivative
    (f f' : ℝ → ℂ) (f'' : ℂ) (p : ℝ) (hp : 2 < p)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t : ℝ => ‖f t‖ ^ p))
      (p * ‖f 0‖ ^ (p-2) * (‖f' 0‖ ^ 2 + (star (f 0) * f'').re) +
        p * (p-2) * ‖f 0‖ ^ (p-4) * ((star (f 0) * f' 0).re) ^ 2) 0 := by
  simpa only [Complex.inner, Complex.star_def, mul_comm] using
    inner_curve_norm_second_derivative f f' f'' p hp hf hf'

theorem complex_curve_norm_second_derivative_nonzero
    (f f' : ℝ → ℂ) (f'' : ℂ) (p : ℝ) (hz : f 0 ≠ 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' 0) :
    HasDerivAt (deriv (fun t : ℝ => ‖f t‖ ^ p))
      (p * ‖f 0‖ ^ (p-2) * (‖f' 0‖ ^ 2 + (star (f 0) * f'').re) +
        p * (p-2) * ‖f 0‖ ^ (p-4) * ((star (f 0) * f' 0).re) ^ 2) 0 := by
  simpa only [Complex.inner, Complex.star_def, mul_comm] using
    inner_curve_norm_second_derivative_nonzero f f' f'' p hz hf hf'

end TensorStability
