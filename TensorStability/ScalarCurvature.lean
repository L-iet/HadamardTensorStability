/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
open Filter Asymptotics
open scoped Topology
namespace TensorStability

theorem signedPower_hasDerivAt_zero (p : ℝ) (hp : 2 < p) :
    HasDerivAt (fun x : ℝ => p * |x| ^ (p-2) * x) 0 0 := by
  have ha : 0 < p-2 := by linarith
  have hc : ContinuousAt (fun x : ℝ => p * |x| ^ (p-2)) 0 :=
    continuousAt_const.mul (continuousAt_id.abs.rpow_const (.inr ha.le))
  have hl : Tendsto (fun x : ℝ => p * |x| ^ (p-2)) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, Real.zero_rpow (ne_of_gt ha), mul_zero] using hc.tendsto
  have ho : (fun x : ℝ => p * |x| ^ (p-2)) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (isLittleO_const_iff (by simp)).mpr hl
  have hm := ho.mul_isBigO (isBigO_refl (fun x : ℝ => x) (𝓝 (0 : ℝ)))
  apply HasDerivAt.of_isLittleO
  simpa using hm

theorem signedPower_hasDerivAt_nonzero (x p : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => p * |y| ^ (p-2) * y)
      (p * (p-1) * |x| ^ (p-2)) x := by
  have ha : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hw : |x| ^ ((p-2)-1) * |x| = |x| ^ (p-2) := by
    rw [← Real.rpow_add_one ha]
    congr 1
    ring
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hd := (((hasDerivAt_abs_neg hneg).rpow_const (p := p-2) (.inl ha)).const_mul p).mul
      (hasDerivAt_id x)
    have he : p * ((-1) * (p-2) * |x| ^ ((p-2)-1)) * x +
        p * |x| ^ (p-2) * 1 = p * (p-1) * |x| ^ (p-2) := by
      calc
        _ = p * (p-2) * (|x| ^ ((p-2)-1) * |x|) + p * |x| ^ (p-2) := by
          rw [abs_of_neg hneg]
          ring
        _ = _ := by rw [hw]; ring
    simp only [id_eq, he] at hd
    convert! hd using 1
  · have hd := (((hasDerivAt_abs_pos hpos).rpow_const (p := p-2) (.inl ha)).const_mul p).mul
      (hasDerivAt_id x)
    have he : p * (1 * (p-2) * |x| ^ ((p-2)-1)) * x +
        p * |x| ^ (p-2) * 1 = p * (p-1) * |x| ^ (p-2) := by
      calc
        _ = p * (p-2) * (|x| ^ ((p-2)-1) * |x|) + p * |x| ^ (p-2) := by
          rw [abs_of_pos hpos]
          ring
        _ = _ := by rw [hw]; ring
    simp only [id_eq, he] at hd
    convert! hd using 1

theorem signedPower_hasDerivAt (x p : ℝ) (hp : 2 < p) :
    HasDerivAt (fun y : ℝ => p * |y| ^ (p-2) * y)
      (p * (p-1) * |x| ^ (p-2)) x := by
  by_cases hx : x = 0
  · subst x
    simpa only [abs_zero, Real.zero_rpow (by linarith : p-2 ≠ 0), mul_zero] using
      signedPower_hasDerivAt_zero p hp
  · exact signedPower_hasDerivAt_nonzero x p hx

theorem abs_rpow_second_derivative (x p : ℝ) (hp : 2 < p) :
    HasDerivAt (deriv (fun y : ℝ => |y| ^ p)) (p * (p-1) * |x| ^ (p-2)) x := by
  have he : deriv (fun y : ℝ => |y| ^ p) = fun y => p * |y| ^ (p-2) * y := by
    funext y
    exact (hasDerivAt_abs_rpow y (by linarith : 1 < p)).deriv
  rw [he]
  exact signedPower_hasDerivAt x p hp

end TensorStability
