/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductDerivative
public import TensorStability.ProductEnergy
public import TensorStability.ProjectionEnergy
@[expose] public section
namespace TensorStability
open Filter Asymptotics
attribute [local instance 3000] productTwoAtLeastTwo
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem exists_independent_product_nearest_energy_quartic_bound {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (w : ℝ → EuclideanSpace ℝ ((σ → ι) × (σ → ι)))
    (v : EuclideanSpace ℝ ((σ → ι) × (σ → ι)))
    (hw : ContDiffAt ℝ 2 w 0) (hwzero : w 0=productCayleyEmbedding U (0 : ProductSkewParameters ι σ))
    (hwd : HasDerivAt w v 0)
    (hv : (fderiv ℝ (productCayleyEmbedding (σ := σ) U) 0).adjoint v=0) :
    ∃ ψ : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) → ProductSkewParameters ι σ,
      ψ (productCayleyEmbedding U 0)=0 ∧ ContDiffAt ℝ 2 ψ (productCayleyEmbedding U 0) ∧
      (fun t : ℝ => ψ (w t)) =O[nhds 0] (fun t : ℝ => t^2) ∧
      (fun t : ℝ => framePowerSum (productCayleyMatrix U (ψ (w t))) p-
        (framePowerSum U p)^Fintype.card σ) =O[nhds 0] (fun t : ℝ => t^4) ∧
      (∀ᶠ t in nhds (0 : ℝ), (framePowerSum U p)^Fintype.card σ ≤
        framePowerSum (productCayleyMatrix U (ψ (w t))) p) ∧
      ∃ ε : ℝ, 0<ε ∧ ∀ᶠ W in nhds (productCayleyEmbedding U (0 : ProductSkewParameters ι σ)),
        ψ W ∈ Metric.ball 0 ε ∧ ∀ a ∈ Metric.ball 0 ε, a ≠ ψ W →
          ‖productCayleyEmbedding U (ψ W)-W‖^2 < ‖productCayleyEmbedding U a-W‖^2 := by
  have hq0 : framePowerSum (productCayleyMatrix U (0 : ProductSkewParameters ι σ)) p =
      (framePowerSum U p)^Fintype.card σ := by
    rw [productCayleyMatrix_zero]
    change framePowerSum (independentTensor (fun _ : σ => U)) p = _
    rw [independentTensor_energy]
    simp
  obtain ⟨ψ,hbase,hc,hparam,henergy,hsign,hnear⟩ :=
    exists_nearest_projection_energy_quartic_bound
      (productCayleyEmbedding (σ := σ) U) 0
      (productCayleyEmbedding_contDiffAt_zero U 3)
      (productCayleyEmbedding_fderiv_injective U hU)
      (fun a => framePowerSum (productCayleyMatrix U a) p)
      (productCayley_energy_contDiffAt_two U p hp)
      (productCayley_energy_local_minimum U p hU hmin) w v hw hwzero hwd hv
  refine ⟨ψ,hbase,hc,?_,?_,?_,hnear⟩
  · simpa only [sub_zero] using hparam
  · simpa only [hq0] using henergy
  · simpa only [hq0] using hsign

end TensorStability
