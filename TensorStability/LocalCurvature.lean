/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
open Filter Set Function
open scoped Topology
namespace TensorStability

theorem local_min_second_derivative_nonneg (f : ℝ → ℝ) (z : ℝ)
    (hmin : IsLocalMin f 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hsecond : HasDerivAt (deriv f) z 0) : 0 ≤ z := by
  by_contra hn
  have hz : z < 0 := lt_of_not_ge hn
  have hzero : deriv f 0 = 0 := hmin.deriv_eq_zero
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (deriv f) 0 t < 0 :=
    (tendsto_order.mp hsecond.tendsto_slope).2 0 hz
  obtain ⟨δ, hδ, hδspec⟩ := Metric.mem_nhdsWithin_iff.mp he
  change ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t at hmin
  obtain ⟨ε, hε, hεspec⟩ := Metric.mem_nhds_iff.mp (hmin.and hdiff)
  let b := min δ ε / 2
  have hb : 0 < b := div_pos (lt_min hδ hε) (by norm_num)
  have hbd : b < δ := by dsimp [b]; linarith [min_le_left δ ε, lt_min hδ hε]
  have hbe : b < ε := by dsimp [b]; linarith [min_le_right δ ε, lt_min hδ hε]
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 b) : x ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hbe
  have hcont : ContinuousOn f (Icc 0 b) := by
    intro x hx
    exact ((hεspec (hsmall x hx)).2).continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ f (Ioo 0 b) := by
    intro x hx
    exact ((hεspec (hsmall x ⟨hx.1.le, hx.2.le⟩)).2).differentiableWithinAt
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f hb hcont hdf
  have hcball : c ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans hbd
  have hneg := hδspec ⟨hcball, (by simpa using ne_of_gt hc.1)⟩
  change slope (deriv f) 0 c < 0 at hneg
  rw [slope_def_field, hzero, sub_zero, sub_zero] at hneg
  have hdc : deriv f c < 0 := by
    simpa using (div_lt_iff₀ hc.1).mp hneg
  have hfb : f 0 ≤ f b := (hεspec (hsmall b ⟨hb.le, le_rfl⟩)).1
  have hnonneg : 0 ≤ (f b - f 0) / (b - 0) :=
    div_nonneg (sub_nonneg.mpr hfb) (by linarith)
  rw [hderiv] at hdc
  linarith

end TensorStability
