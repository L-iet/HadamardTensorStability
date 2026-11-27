/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RectangularCurvature
public import TensorStability.LocalCurvature
@[expose] public section
namespace TensorStability
open scoped Topology Matrix.Norms.Operator

theorem rectangular_exp_local_min {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hV : V.transpose = -V)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} P) :
    IsLocalMin (fun t : ℝ => framePowerSum (P * NormedSpace.exp (t • V)) p) 0 := by
  let C : ℝ → Matrix δ ι ℝ := fun t => P * NormedSpace.exp (t • V)
  have hc : Continuous C := continuous_matrix (fun i j =>
    continuous_iff_continuousAt.mpr (fun t =>
      (rectangular_exp_entry_deriv P V i j t).continuousAt))
  have hzero : C 0 = P := by simp [C]
  have hm : IsLocalMinOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} (C 0) := by rwa [hzero]
  have hs : Set.univ ⊆ C ⁻¹' {Q | Q * Q.transpose = P * P.transpose} := by
    intro t ht
    exact rectangular_exp_row_gram P V hV t
  exact isLocalMinOn_univ_iff.mp (hm.comp_continuousOn hs hc.continuousOn (Set.mem_univ 0))


theorem rectangular_local_min_curvature_nonneg {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hp : 2 < p) (hV : V.transpose = -V)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} P) :
    tangentContraction (P.transpose * Matrix.of (fun i j => |P i j| ^ (p-2) * P i j)) V ≤
      (p-1) * (∑ i, ∑ j, |P i j| ^ (p-2) * (P * V) i j ^ 2) := by
  have hm := rectangular_exp_local_min P V p hV hmin
  have hd (t : ℝ) : DifferentiableAt ℝ
      (fun s : ℝ => framePowerSum (P * NormedSpace.exp (s • V)) p) t := by
    have he (i : δ) (j : ι) :=
      (hasDerivAt_abs_rpow ((P * NormedSpace.exp (t • V)) i j)
        (by linarith : 1 < p)).comp t (rectangular_exp_entry_deriv P V i j t)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))).differentiableAt
  have h := local_min_second_derivative_nonneg _ _ hm
    (Filter.Eventually.of_forall hd) (real_rectangular_exponential_curvature P V p hp hV)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by linarith : 0 < p)).mp h)

end TensorStability
