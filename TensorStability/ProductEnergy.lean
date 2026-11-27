/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductCoordinates
public import TensorStability.EnergyRegularity
@[expose] public section
namespace TensorStability
open Filter
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem productCayley_energy_local_minimum {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U) :
    IsLocalMin (fun v : ProductSkewParameters ι σ => framePowerSum (productCayleyMatrix U v) p) 0 := by
  have hr (r : σ) : ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ),
      framePowerSum U p ≤ framePowerSum (U*orthogonalCayley (factorSkewCLM r v)) p := by
    have hcz : ContinuousAt (orthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ)
        (factorSkewCLM r (0 : ProductSkewParameters ι σ)) := by
      rw [map_zero]
      exact (orthogonalCayley_contDiffAt_zero 1).continuousAt
    have hc : ContinuousAt (fun v : ProductSkewParameters ι σ =>
        U*orthogonalCayley (factorSkewCLM r v)) 0 :=
      continuousAt_const.mul (hcz.comp (factorSkewCLM r).continuous.continuousAt)
    have hn : ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ), ‖factorSkewCLM r v‖<1 :=
      (factorSkewCLM r).continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
    have ho : ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ),
        (U*orthogonalCayley (factorSkewCLM r v))*(U*orthogonalCayley (factorSkewCLM r v)).transpose=1 := by
      filter_upwards [hn] with v hv
      have hC := orthogonalCayley_orthogonal_near_zero _ (factorSkewCLM_skew v r) hv
      rw [Matrix.transpose_mul]
      calc
        _ = U*(orthogonalCayley (factorSkewCLM r v)*
          (orthogonalCayley (factorSkewCLM r v)).transpose)*U.transpose := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hC,Matrix.mul_one,hU]
    have ht : Tendsto (fun v : ProductSkewParameters ι σ => U*orthogonalCayley (factorSkewCLM r v))
        (nhds 0) (nhdsWithin U {Q : Matrix ι ι ℝ | Q*Q.transpose=1}) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [map_zero,orthogonalCayley_zero,Matrix.mul_one] using hc.tendsto,ho⟩
    exact ht.eventually hmin
  change ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ), _
  filter_upwards [Filter.eventually_all.mpr hr] with v hv
  rw [productCayleyMatrix_zero]
  change framePowerSum (independentTensor (fun _ : σ => U)) p ≤
    framePowerSum (independentTensor (fun r => U*orthogonalCayley (factorSkewCLM r v))) p
  rw [independentTensor_energy,independentTensor_energy]
  exact Finset.prod_le_prod₀ (fun r _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)))
    (fun r _ => hv r)

theorem productCayley_energy_contDiffAt_two {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) :
    ContDiffAt ℝ 2 (fun v : ProductSkewParameters ι σ => framePowerSum (productCayleyMatrix U v) p) 0 := by
  have h := euclidean_entry_energy_contDiffAt_two (productCayleyEmbedding (σ := σ) U) 0
    (productCayleyEmbedding_contDiffAt_zero U 2) p hp
  convert! h using 1
  funext v
  simp only [framePowerSum,Fintype.sum_prod_type,productCayleyEmbedding,matrixAsFrobeniusCLM]
  rfl

end TensorStability
