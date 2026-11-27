/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.NearestPoint
public import TensorStability.VectorTaylor
@[expose] public section
namespace TensorStability
open Filter Asymptotics
open scoped Topology
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_smooth_local_nearest_image_map (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ P : H → H, P (f x)=f x ∧ ContDiffAt ℝ 2 P (f x) ∧
      HasFDerivAt P ((fderiv ℝ f x) ∘L
        (((fderiv ℝ f x).adjoint ∘L fderiv ℝ f x).inverse ∘L (fderiv ℝ f x).adjoint)) (f x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ W in nhds (f x),
        P W ∈ f '' Metric.ball x ε ∧
          ∀ z ∈ f '' Metric.ball x ε, ‖P W-W‖ ≤ ‖z-W‖ := by
  obtain ⟨ψ,hbase,hψc,hψd,ε,hε,hmin⟩ := exists_smooth_local_nearest_chart_map f x hf hinj
  let P := fun W : H => f (ψ W)
  have hfc : ContDiffAt ℝ 2 f (ψ (f x)) := by
    rw [hbase]
    exact hf.of_le (by norm_num)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (ψ (f x)) := by
    rw [hbase]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨P,by simp [P,hbase],hfc.comp (f x) hψc,hfd.comp (f x) hψd,ε,hε,?_⟩
  filter_upwards [hmin] with W hW
  refine ⟨⟨ψ W,hW.1,rfl⟩,?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := hz
  by_cases he : a=ψ W
  · simp [P,he]
  · have hs := hW.2 a ha he
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs.le

theorem exists_normal_curve_nearest_quadratic_bound (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) (hinj : Function.Injective (fderiv ℝ f x))
    (w : ℝ → H) (v : H) (hw : ContDiffAt ℝ 2 w 0)
    (hwzero : w 0=f x) (hwd : HasDerivAt w v 0)
    (hv : (fderiv ℝ f x).adjoint v=0) :
    ∃ P : H → H, P (f x)=f x ∧ ContDiffAt ℝ 2 P (f x) ∧
      (fun t : ℝ => P (w t)-f x) =O[nhds 0] (fun t : ℝ => t^2) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ W in nhds (f x),
        P W ∈ f '' Metric.ball x ε ∧
          ∀ z ∈ f '' Metric.ball x ε, ‖P W-W‖ ≤ ‖z-W‖ := by
  obtain ⟨P,hbase,hPc,hPd,ε,hε,hmin⟩ := exists_smooth_local_nearest_image_map f x hf hinj
  have hPc0 : ContDiffAt ℝ 2 P (w 0) := by rw [hwzero]; exact hPc
  have hPd0 : HasFDerivAt P ((fderiv ℝ f x) ∘L
      (((fderiv ℝ f x).adjoint ∘L fderiv ℝ f x).inverse ∘L (fderiv ℝ f x).adjoint)) (w 0) := by
    rw [hwzero]; exact hPd
  have hg := hPd0.comp_hasDerivAt 0 hwd
  have hg0 : deriv (fun t : ℝ => P (w t)) 0=0 := by
    change deriv (P ∘ w) 0=0
    rw [hg.deriv]
    simp only [ContinuousLinearMap.comp_apply]
    exact gram_pseudoinverse_annihilates_normal (fderiv ℝ f x) v hv
  have hb := stationary_twice_smooth_curve_quadratic_bound
    (fun t : ℝ => P (w t)) (hPc0.comp 0 hw) hg0
  refine ⟨P,hbase,hPc,?_,ε,hε,hmin⟩
  simpa only [hwzero,hbase] using hb

end TensorStability
