/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.NearestPoint
public import TensorStability.VectorTaylor
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
namespace TensorStability
open Filter Asymptotics Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_stationary_quadratic_bound (q : E → ℝ) (x : E)
    (hq : ContDiffAt ℝ 2 q x) (hzero : fderiv ℝ q x=0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in nhds x, ‖q y-q x‖ ≤ C*‖y-x‖^2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ q) x := hq.fderiv_right (by norm_num)
  obtain ⟨K,s,hs,hLip⟩ := (hd.hasStrictFDerivAt (by norm_num)).exists_lipschitzOnWith
  have hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ q y :=
    (hq.eventually (by norm_num)).mono (fun y hy => hy.differentiableAt (by norm_num))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hdiff)
  let C := (K : ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hx : x ∈ Metric.ball x ε := by simpa using hε
  have hsegb : segment ℝ x y ⊆ Metric.ball x ε := (convex_ball x ε).segment_subset hx hy
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ q z‖ ≤ C*‖y-x‖ := by
    intro z hz
    have hl := hLip.norm_sub_le (hball (hsegb hz)).1 (mem_of_mem_nhds hs)
    rw [hzero,sub_zero] at hl
    calc
      _ ≤ (K : ℝ)*‖z-x‖ := hl
      _ ≤ (K : ℝ)*‖y-x‖ := mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.coe_nonneg
      _ ≤ C*‖y-x‖ := by dsimp [C]; nlinarith [norm_nonneg (y-x)]
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (s := segment ℝ x y) (fun z hz => (hball (hsegb hz)).2) hbound
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two,mul_assoc] using hm


theorem stationary_quadratic_composition_quartic_bound (q : E → ℝ) (x : E)
    (hq : ContDiffAt ℝ 2 q x) (hzero : fderiv ℝ q x=0)
    (a : ℝ → E) (ha : Tendsto a (nhds 0) (nhds x))
    (hab : (fun t : ℝ => a t-x) =O[nhds 0] (fun t : ℝ => t^2)) :
    (fun t : ℝ => q (a t)-q x) =O[nhds 0] (fun t : ℝ => t^4) := by
  obtain ⟨C,hC,hbound⟩ := smooth_stationary_quadratic_bound q x hq hzero
  have hqO : (fun t : ℝ => q (a t)-q x) =O[nhds 0]
      (fun t : ℝ => ‖a t-x‖^2) := by
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [ha.eventually hbound] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖a t-x‖)] using ht
  have hpow : (fun t : ℝ => ‖a t-x‖^2) =O[nhds 0] (fun t : ℝ => t^4) := by
    simpa only [← pow_mul] using hab.norm_left.pow 2
  exact hqO.trans hpow

end TensorStability

namespace TensorStability
open Filter Asymptotics
open scoped Topology
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_nearest_projection_energy_quartic_bound (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) (hinj : Function.Injective (fderiv ℝ f x))
    (q : E → ℝ) (hq : ContDiffAt ℝ 2 q x) (hqmin : IsLocalMin q x)
    (w : ℝ → H) (v : H) (hw : ContDiffAt ℝ 2 w 0)
    (hwzero : w 0=f x) (hwd : HasDerivAt w v 0)
    (hv : (fderiv ℝ f x).adjoint v=0) :
    ∃ ψ : H → E, ψ (f x)=x ∧ ContDiffAt ℝ 2 ψ (f x) ∧
      (fun t : ℝ => ψ (w t)-x) =O[nhds 0] (fun t : ℝ => t^2) ∧
      (fun t : ℝ => q (ψ (w t))-q x) =O[nhds 0] (fun t : ℝ => t^4) ∧
      (∀ᶠ t in nhds (0 : ℝ), q x ≤ q (ψ (w t))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ W in nhds (f x),
        ψ W ∈ Metric.ball x ε ∧ ∀ a ∈ Metric.ball x ε, a ≠ ψ W →
          ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by
  obtain ⟨ψ,hbase,hψc,hψd,ε,hε,hmin⟩ := exists_smooth_local_nearest_chart_map f x hf hinj
  have hψc0 : ContDiffAt ℝ 2 ψ (w 0) := by rw [hwzero]; exact hψc
  have hψd0 : HasFDerivAt ψ
      (((fderiv ℝ f x).adjoint ∘L fderiv ℝ f x).inverse ∘L (fderiv ℝ f x).adjoint) (w 0) := by
    rw [hwzero]; exact hψd
  have hg := hψd0.comp_hasDerivAt 0 hwd
  have hgd : deriv (fun t : ℝ => ψ (w t)) 0=0 := by
    change deriv (ψ ∘ w) 0=0
    rw [hg.deriv]
    simp only [ContinuousLinearMap.comp_apply,hv,map_zero]
  have hparam0 := stationary_twice_smooth_curve_quadratic_bound
    (fun t : ℝ => ψ (w t)) (hψc0.comp 0 hw) hgd
  have hparam : (fun t : ℝ => ψ (w t)-x) =O[nhds 0] (fun t : ℝ => t^2) := by
    simpa only [hwzero,hbase] using hparam0
  have hat : Tendsto (fun t : ℝ => ψ (w t)) (nhds 0) (nhds x) := by
    simpa only [Function.comp_def,hwzero,hbase] using (hψc0.comp 0 hw).continuousAt.tendsto
  have henergy := stationary_quadratic_composition_quartic_bound q x hq hqmin.fderiv_eq_zero
    (fun t : ℝ => ψ (w t)) hat hparam
  have hsign : ∀ᶠ t in nhds (0 : ℝ), q x ≤ q (ψ (w t)) := hat.eventually hqmin
  exact ⟨ψ,hbase,hψc,hparam,henergy,hsign,ε,hε,hmin⟩

end TensorStability
