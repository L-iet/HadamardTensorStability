/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ScalarCurvature
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
@[expose] public section
namespace TensorStability

theorem abs_rpow_contDiff_two (p : ℝ) (hp : 2 < p) :
    ContDiff ℝ 2 (fun x : ℝ => |x|^p) := by
  have hd2 : deriv (deriv (fun x : ℝ => |x|^p)) =
      fun x : ℝ => p*(p-1)*|x|^(p-2) := by
    funext x
    exact (abs_rpow_second_derivative x p hp).deriv
  have hc2 : Continuous (fun x : ℝ => p*(p-1)*|x|^(p-2)) :=
    continuous_const.mul (continuous_abs.rpow_const (by intro x; exact Or.inr (by linarith)))
  have hc1 : ContDiff ℝ 1 (deriv (fun x : ℝ => |x|^p)) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (abs_rpow_second_derivative x p hp).differentiableAt,?_⟩
    rw [hd2]
    exact hc2
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (hasDerivAt_abs_rpow x (by linarith : 1<p)).differentiableAt,?_,hc1⟩
  norm_num

theorem euclidean_entry_energy_contDiffAt_two {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : E → EuclideanSpace ℝ ι) (x : E) (hf : ContDiffAt ℝ 2 f x)
    (p : ℝ) (hp : 2 < p) :
    ContDiffAt ℝ 2 (fun y : E => ∑ i, |f y i|^p) x := by
  apply ContDiffAt.sum
  intro i hi
  have hc := (PiLp.proj 2 (fun _ : ι => ℝ) i).contDiff.contDiffAt.comp x hf
  exact (abs_rpow_contDiff_two p hp).contDiffAt.comp x hc

end TensorStability
