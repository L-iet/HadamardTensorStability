/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductCoordinates
public import TensorStability.FactorInjection
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem productCayleyFactor_hasFDerivAt_zero {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : Matrix ι ι ℝ) (r : σ) :
    HasFDerivAt (fun v : ProductSkewParameters ι σ =>
      U*orthogonalCayley (factorSkewCLM r v))
      (matrixLeftMulCLM U ∘L (factorSkewCLM r+factorSkewCLM r)) 0 := by
  have hc := (orthogonalCayley_hasFDerivAt_zero (ι := ι)).comp
    (0 : ProductSkewParameters ι σ) (factorSkewCLM r).hasFDerivAt
  simp only [map_zero,ContinuousLinearMap.add_comp,ContinuousLinearMap.id_comp] at hc
  have hh := (matrixLeftMulCLM U).hasFDerivAt.comp (0 : ProductSkewParameters ι σ) hc
  convert! hh using 1

theorem productCayleyEmbedding_fderiv_apply {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (v : ProductSkewParameters ι σ) (i j : σ → ι) :
    (fderiv ℝ (productCayleyEmbedding (σ := σ) U) 0 v) (i,j) =
      (familyTensor (fun _ : σ => U) *
        ∑ r, factorInsertion r (factorSkewCLM r v+factorSkewCLM r v)) i j := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hf (r : σ) : HasDerivAt
      (fun t : ℝ => (U*orthogonalCayley (factorSkewCLM r (t • v))) (i r) (j r))
      ((U*(factorSkewCLM r v+factorSkewCLM r v)) (i r) (j r)) 0 := by
    have h := (productCayleyFactor_hasFDerivAt_zero U r).comp_hasDerivAt_of_eq 0 hline (by simp)
    have he := (matrixCoordinateCLM (i r) (j r)).hasFDerivAt.comp_hasDerivAt 0 h
    convert! he using 1
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun r _ => hf r)
  have hd := ((productCayleyEmbedding_contDiffAt_zero (σ := σ) U 1).differentiableAt (by norm_num)).hasFDerivAt
  have he := ((PiLp.proj 2 (fun _ : (σ → ι) × (σ → ι) => ℝ) (i,j)).hasFDerivAt.comp 0 hd).comp_hasDerivAt_of_eq 0 hline (by simp)
  have hv := he.unique hp
  simp only [Matrix.mul_sum,Matrix.sum_apply,familyTensor_insertion_mul_apply]
  convert! hv using 1 <;> simp [productCayleyMatrix,orthogonalCayley_zero]

theorem productCayleyEmbedding_fderiv_injective {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (hU : U*U.transpose=1) :
    Function.Injective (fderiv ℝ (productCayleyEmbedding (σ := σ) U) 0) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hzero : (familyTensor (fun _ : σ => U) *
      ∑ r, factorInsertion r (factorSkewCLM r v+factorSkewCLM r v))=0 := by
    ext i j
    rw [← productCayleyEmbedding_fderiv_apply U v i j]
    exact congrArg (fun w : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) => w (i,j)) hv
  have hW := familyTensor_orthogonal (fun _ : σ => U) (fun _ => hU)
  have hWt := mul_eq_one_comm.mp hW
  have hsum : (∑ r, factorInsertion r (factorSkewCLM r v+factorSkewCLM r v))=0 := by
    have he := congrArg (fun M => (familyTensor (fun _ : σ => U)).transpose*M) hzero
    simpa only [← Matrix.mul_assoc,hWt,Matrix.one_mul,Matrix.mul_zero] using he
  have hA (r : σ) : (factorSkewCLM r v+factorSkewCLM r v).transpose =
      -(factorSkewCLM r v+factorSkewCLM r v) := by
    simp only [Matrix.transpose_add,factorSkewCLM_skew,neg_add]
  have ha := sum_factorInsertion_skew_injective _ hA hsum
  apply PiLp.ext
  intro r
  apply Subtype.ext
  apply PiLp.ext
  intro ij
  have hh := congrArg (fun M : Matrix ι ι ℝ => M ij.1 ij.2) (ha r)
  change (v r).val ij+(v r).val ij=0 at hh
  change (v r).val ij=0
  linarith

end TensorStability
