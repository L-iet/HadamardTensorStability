/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductDerivative
public import TensorStability.ProductEnergy
public import TensorStability.FullProductImage
public import TensorStability.NearestEmbedding
public import TensorStability.NearestPoint
@[expose] public section
namespace TensorStability
open Filter Set
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

theorem independent_tensor_full_image_local_minimum {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U) :
    IsLocalMinOn (fun W : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) => ∑ ij,|W ij|^p)
      (Set.range (fun V : σ → unitary (Matrix ι ι ℝ) =>
        matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val))))
      (matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U))) := by
  let f := productCayleyEmbedding (σ := σ) U
  let g := fun W : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) => ∑ ij,|W ij|^p
  let M := Set.range (fun V : σ → unitary (Matrix ι ι ℝ) =>
    matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)))
  let z := matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U))
  let u : unitary (Matrix ι ι ℝ) := ⟨U,by
    rw [Unitary.mem_iff]
    change U.conjTranspose*U=1 ∧ U*U.conjTranspose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp hU,hU⟩⟩
  obtain ⟨ψ,hbase,hψc,hψd,ε,hε,hnear⟩ := exists_smooth_local_nearest_chart_map f 0
    (productCayleyEmbedding_contDiffAt_zero (σ := σ) U 3)
    (productCayleyEmbedding_fderiv_injective U hU)
  obtain ⟨s,hs,h0,hEmb,hleft,hNear⟩ := embedded_local_chart_of_nearest_coordinates
    f 0 (productCayleyEmbedding_contDiffAt_zero (σ := σ) U 3) ψ hbase hψc ε hε hnear
  have hG : (fun a : ProductSkewParameters ι σ => g (f a))=
      fun a => framePowerSum (productCayleyMatrix U a) p := by
    funext a
    simp only [g,f,productCayleyEmbedding,framePowerSum,Fintype.sum_prod_type,matrixAsFrobeniusCLM]
    rfl
  have hq : IsLocalMin (fun a => g (f a)) 0 := by
    rw [hG]
    exact productCayley_energy_local_minimum U p hU hmin
  have hImage := local_min_on_chart_image_of_left_inverse f ψ 0 s g hbase hψc.continuousAt hleft hq
  have hf0 : f 0=z := by
    dsimp only [f,z,productCayleyEmbedding]
    rw [productCayleyMatrix_zero]
  have hcover : f '' s ∈ nhdsWithin (f 0) M := by
    rw [hf0]
    exact productCayley_image_neighborhood_full u s (hs.mem_nhds h0)
  have hm := local_min_on_larger_set_of_neighborhood g (f 0) (f '' s) M hcover hImage
  simpa only [hf0] using hm

end TensorStability
