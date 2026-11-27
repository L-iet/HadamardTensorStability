/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.CayleyChart
public import TensorStability.FrobeniusTrace
public import TensorStability.IndependentProducts
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
@[expose] public section
namespace TensorStability
open Filter
open scoped Matrix.Norms.Operator

local instance (priority := 3000) productTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

abbrev ProductSkewParameters (ι σ : Type*) [Fintype ι] :=
  PiLp 2 (fun _ : σ => frobeniusParitySpace ι (-1))

noncomputable def skewSpaceMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    frobeniusParitySpace ι (-1) →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := fun v i j => v.val (i,j)
     map_add' := by intro v w; ext i j; rfl
     map_smul' := by intro r v; ext i j; rfl } :
    frobeniusParitySpace ι (-1) →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

theorem skewSpaceMatrixCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : frobeniusParitySpace ι (-1)) (i j : ι) :
    skewSpaceMatrixCLM v i j = v.val (i,j) := rfl

theorem skewSpaceMatrixCLM_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : frobeniusParitySpace ι (-1)) :
    (skewSpaceMatrixCLM v).transpose = -skewSpaceMatrixCLM v := by
  ext i j
  simpa only [Matrix.transpose_apply,Matrix.neg_apply,skewSpaceMatrixCLM_apply,neg_one_mul]
    using v.property i j

noncomputable def factorSkewCLM {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (r : σ) : ProductSkewParameters ι σ →L[ℝ] Matrix ι ι ℝ :=
  skewSpaceMatrixCLM ∘L PiLp.proj 2 (fun _ : σ => frobeniusParitySpace ι (-1)) r

theorem factorSkewCLM_skew {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (v : ProductSkewParameters ι σ) (r : σ) :
    (factorSkewCLM r v).transpose = -factorSkewCLM r v :=
  skewSpaceMatrixCLM_skew (v r)

noncomputable def matrixAsFrobeniusCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  ({ toFun := fun A => WithLp.toLp 2 (fun p => A p.1 p.2)
     map_add' := by intro A B; ext p; rfl
     map_smul' := by intro r A; ext p; rfl } :
    Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι × ι)).toContinuousLinearMap

noncomputable def frobeniusAsMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℝ (ι × ι) →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := fun v i j => v (i,j)
     map_add' := by intro v w; ext i j; rfl
     map_smul' := by intro r v; ext i j; rfl } :
    EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

theorem matrix_frobenius_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : frobeniusAsMatrixCLM (matrixAsFrobeniusCLM A) = A := by
  ext i j; rfl

theorem frobenius_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ (ι × ι)) : matrixAsFrobeniusCLM (frobeniusAsMatrixCLM v) = v := by
  ext p; rfl


noncomputable def matrixCoordinateCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := by intro A B; rfl
     map_smul' := by intro r A; rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem matrixCoordinateCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) : matrixCoordinateCLM i j A = A i j := rfl

noncomputable def matrixLeftMulCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (mulLeftLinearMap ι ℝ U).toContinuousLinearMap

theorem matrixLeftMulCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℝ) : matrixLeftMulCLM U A=U*A := rfl

noncomputable def productCayleyMatrix {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : Matrix ι ι ℝ) (v : ProductSkewParameters ι σ) : Matrix (σ → ι) (σ → ι) ℝ :=
  familyTensor (fun r => U*orthogonalCayley (factorSkewCLM r v))

noncomputable def productCayleyEmbedding {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (v : ProductSkewParameters ι σ) : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) :=
  matrixAsFrobeniusCLM (productCayleyMatrix U v)

theorem productCayleyMatrix_zero {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : Matrix ι ι ℝ) :
    productCayleyMatrix U (0 : ProductSkewParameters ι σ) = familyTensor (fun _ : σ => U) := by
  simp only [productCayleyMatrix,map_zero,orthogonalCayley_zero,Matrix.mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
theorem productCayleyEmbedding_contDiffAt_zero {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (m : ℕ) :
    ContDiffAt ℝ m (productCayleyEmbedding (σ := σ) U) 0 := by
  have hc (r : σ) : ContDiffAt ℝ m
      (fun v : ProductSkewParameters ι σ => orthogonalCayley (factorSkewCLM r v)) 0 := by
    have hcz : ContDiffAt ℝ m (orthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ)
        (factorSkewCLM r (0 : ProductSkewParameters ι σ)) := by
      rw [map_zero]
      exact orthogonalCayley_contDiffAt_zero m
    have hlin : ContDiffAt ℝ m
        (factorSkewCLM (ι := ι) r : ProductSkewParameters ι σ → Matrix ι ι ℝ) 0 := by
      convert! (factorSkewCLM (ι := ι) (σ := σ) r).contDiff.contDiffAt using 1
    exact hcz.comp 0 hlin
  have hf (r : σ) : ContDiffAt ℝ m
      (fun v : ProductSkewParameters ι σ => U*orthogonalCayley (factorSkewCLM r v)) 0 := by
    have hh := (matrixLeftMulCLM U).contDiff.contDiffAt.comp 0 (hc r)
    convert! hh using 1 <;> funext v <;> exact (matrixLeftMulCLM_apply U _).symm
  apply (contDiffAt_piLp 2).mpr
  intro p
  change ContDiffAt ℝ m (fun v : ProductSkewParameters ι σ =>
    ∏ r, (U*orthogonalCayley (factorSkewCLM r v)) (p.1 r) (p.2 r)) 0
  apply contDiffAt_prod
  intro r hr
  have hh := (matrixCoordinateCLM (p.1 r) (p.2 r)).contDiff.contDiffAt.comp 0 (hf r)
  convert! hh using 1 <;> funext v <;> exact (matrixCoordinateCLM_apply _ (p.1 r) (p.2 r)).symm

theorem familyTensor_transpose {ι σ : Type*} [Fintype σ] (M : σ → Matrix ι ι ℝ) :
    (familyTensor M).transpose = familyTensor (fun r => (M r).transpose) := rfl

theorem familyTensor_one {ι σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι] :
    familyTensor (fun _ : σ => (1 : Matrix ι ι ℝ)) = 1 := by
  classical
  ext i j
  change (∏ r : σ, (1 : Matrix ι ι ℝ) (i r) (j r)) = if i=j then 1 else 0
  by_cases hij : i=j
  · subst j; simp
  · rw [if_neg hij]
    have hn : ¬∀ r, i r=j r := fun h => hij (funext h)
    obtain ⟨r,hr⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Matrix.one_apply,hr])

theorem familyTensor_orthogonal {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (M : σ → Matrix ι ι ℝ) (hM : ∀ r, M r*(M r).transpose=1) :
    familyTensor M*(familyTensor M).transpose=1 := by
  rw [familyTensor_transpose,familyTensor_mul]
  have he : (fun r => M r*(M r).transpose) = fun _ : σ => (1 : Matrix ι ι ℝ) := funext hM
  rw [he,familyTensor_one]

theorem productCayleyMatrix_eventually_orthogonal {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (hU : U*U.transpose=1) :
    ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ),
      productCayleyMatrix U v*(productCayleyMatrix U v).transpose=1 := by
  have hn (r : σ) : ∀ᶠ v in nhds (0 : ProductSkewParameters ι σ), ‖factorSkewCLM r v‖<1 :=
    (factorSkewCLM r).continuous.continuousAt.norm.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [Filter.eventually_all.mpr hn] with v hv
  apply familyTensor_orthogonal
  intro r
  have hC := orthogonalCayley_orthogonal_near_zero (factorSkewCLM r v)
    (factorSkewCLM_skew v r) (hv r)
  rw [Matrix.transpose_mul]
  calc
    _ = U*(orthogonalCayley (factorSkewCLM r v)*
      (orthogonalCayley (factorSkewCLM r v)).transpose)*U.transpose := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hC,Matrix.mul_one,hU]

end TensorStability
