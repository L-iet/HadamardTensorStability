/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.IndependentProducts
public import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

noncomputable def orthogonalCayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1+A)*(1-A)⁻¹

theorem orthogonalCayley_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    orthogonalCayley (0 : Matrix ι ι ℝ) = 1 := by simp [orthogonalCayley]

theorem orthogonalCayley_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hd : IsUnit (1-A).det) :
    orthogonalCayley A * (orthogonalCayley A).transpose = 1 := by
  let D := (1 : Matrix ι ι ℝ)-A
  let N := (1 : Matrix ι ι ℝ)+A
  have hDt : D.transpose = N := by simp [D,N,Matrix.transpose_sub,hA]
  have hNt : N.transpose = D := by simp [D,N,Matrix.transpose_add,hA,sub_eq_add_neg]
  have hn : IsUnit N.det := by rw [← hDt, Matrix.det_transpose]; exact hd
  have hc : D*N=N*D := by dsimp [D,N]; noncomm_ring
  have hQ : (orthogonalCayley A).transpose * orthogonalCayley A = 1 := by
    change (N*D⁻¹).transpose*(N*D⁻¹)=1
    rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hDt,hNt]
    calc
      N⁻¹*D*(N*D⁻¹)=N⁻¹*(D*N)*D⁻¹ := by simp [Matrix.mul_assoc]
      _ = N⁻¹*(N*D)*D⁻¹ := by rw [hc]
      _ = 1 := by simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul N hn,
        Matrix.mul_nonsing_inv D hd]
  exact mul_eq_one_comm.mp hQ

theorem orthogonalCayley_orthogonal_near_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : ‖A‖ < 1) :
    orthogonalCayley A * (orthogonalCayley A).transpose = 1 := by
  exact orthogonalCayley_orthogonal A hA
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hnorm))


noncomputable def inverseOrthogonalCayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := (Q-1)*(Q+1)⁻¹

theorem inverseOrthogonalCayley_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q*Q.transpose=1) (hn : IsUnit (Q+1).det) :
    (inverseOrthogonalCayley Q).transpose = -inverseOrthogonalCayley Q := by
  let N := Q+1
  let B := Q-1
  let A := inverseOrthogonalCayley Q
  have hQt : Q.transpose*Q=1 := mul_eq_one_comm.mp hQ
  have hAN : A*N=B := Matrix.nonsing_inv_mul_cancel_right N B hn
  have hNA : N.transpose*A.transpose=B.transpose := by
    rw [← Matrix.transpose_mul,hAN]
  have hzero : N.transpose*(A.transpose+A)*N=0 := by
    calc
      _ = (N.transpose*A.transpose)*N+N.transpose*(A*N) := by noncomm_ring
      _ = B.transpose*N+N.transpose*B := by rw [hNA,hAN]
      _ = 0 := by
        dsimp [B,N]
        simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_one]
        noncomm_ring [hQt]
  have hnT : IsUnit N.transpose.det := by simpa only [Matrix.det_transpose] using hn
  have ha0 : A.transpose+A=0 := by
    calc
      _ = N.transpose⁻¹*(N.transpose*(A.transpose+A)*N)*N⁻¹ := by
        symm
        calc
          _ = (N.transpose⁻¹*N.transpose)*(A.transpose+A)*(N*N⁻¹) := by noncomm_ring
          _ = A.transpose+A := by
            rw [Matrix.nonsing_inv_mul N.transpose hnT,Matrix.mul_nonsing_inv N hn]
            simp
      _ = 0 := by rw [hzero]; simp
  exact add_eq_zero_iff_eq_neg.mp ha0


theorem matrix_inverse_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A) (n : ℕ) :
    ContDiffAt ℝ n (fun M : Matrix ι ι ℝ => M⁻¹) A := by
  rcases hA with ⟨u,rfl⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using contDiffAt_ringInverse ℝ u

theorem orthogonalCayley_contDiffAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) : ContDiffAt ℝ n (orthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ) 0 := by
  have hi : ContDiffAt ℝ n (fun M : Matrix ι ι ℝ => M⁻¹) (1-(0 : Matrix ι ι ℝ)) := by
    simpa only [sub_zero] using matrix_inverse_contDiffAt (1 : Matrix ι ι ℝ) isUnit_one n
  exact (contDiffAt_const.add contDiffAt_id).mul
    (hi.comp 0 (contDiffAt_const.sub contDiffAt_id))


theorem orthogonalCayley_inverseOrthogonalCayley {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (hn : IsUnit (Q+1).det) :
    orthogonalCayley (inverseOrthogonalCayley Q) = Q := by
  let N := Q+1
  let B := Q-1
  let A := inverseOrthogonalCayley Q
  let D := 1-A
  have hAN : A*N=B := Matrix.nonsing_inv_mul_cancel_right N B hn
  have hDN : D*N=(2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    calc
      _ = N-A*N := by dsimp [D]; noncomm_ring
      _ = N-B := by rw [hAN]
      _ = _ := by dsimp [N,B]; simp [two_smul]
  have h2det : IsUnit (((2 : ℝ) • (1 : Matrix ι ι ℝ)).det) := by
    simp [Matrix.det_smul]
  have hDdet : IsUnit D.det := by
    have hp : IsUnit (D.det*N.det) := by rw [← Matrix.det_mul,hDN]; exact h2det
    exact isUnit_of_mul_isUnit_left hp
  have hEq : (Q*D)*N=(1+A)*N := by
    calc
      _ = Q*((2 : ℝ) • (1 : Matrix ι ι ℝ)) := by rw [Matrix.mul_assoc,hDN]
      _ = (2 : ℝ) • Q := by simp
      _ = N+B := by dsimp [N,B]; simp [two_smul]
      _ = (1+A)*N := by rw [Matrix.add_mul,Matrix.one_mul,hAN]
  have hQD : Q*D=1+A := by
    have he := congrArg (fun M : Matrix ι ι ℝ => M*N⁻¹) hEq
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv N hn,Matrix.mul_one] using he
  change (1+A)*D⁻¹=Q
  rw [← hQD,Matrix.mul_assoc,Matrix.mul_nonsing_inv D hDdet,Matrix.mul_one]


theorem inverseOrthogonalCayley_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    inverseOrthogonalCayley (1 : Matrix ι ι ℝ) = 0 := by simp [inverseOrthogonalCayley]

theorem inverseOrthogonalCayley_contDiffAt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) : ContDiffAt ℝ n
      (inverseOrthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ) 1 := by
  have htwo : (1 : Matrix ι ι ℝ)+1=(2 : ℝ) • (1 : Matrix ι ι ℝ) := by simp [two_smul]
  have hu : IsUnit ((1 : Matrix ι ι ℝ)+1) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [htwo]
    simp
  have hi := matrix_inverse_contDiffAt ((1 : Matrix ι ι ℝ)+1) hu n
  have hnum : ContDiffAt ℝ n (fun Q : Matrix ι ι ℝ => Q-1) 1 :=
    contDiffAt_id.sub contDiffAt_const
  have hden : ContDiffAt ℝ n (fun Q : Matrix ι ι ℝ => Q+1) 1 :=
    contDiffAt_id.add contDiffAt_const
  have hInv : ContDiffAt ℝ n (fun Q : Matrix ι ι ℝ => (Q+1)⁻¹) 1 :=
    hi.comp (f := fun Q : Matrix ι ι ℝ => Q+1) 1 hden
  exact hnum.mul hInv


noncomputable section CoherentMatrixCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance (priority := 3000) cayleyOpAddCommGroup : AddCommGroup (Matrix ι ι ℝ) :=
  Matrix.linftyOpNormedRing.toAddCommGroup
local instance (priority := 3000) cayleyOpModule : Module ℝ (Matrix ι ι ℝ) :=
  (NormedAlgebra.toNormedSpace (Matrix ι ι ℝ)).toModule
local instance (priority := 3000) cayleyOpTopology : TopologicalSpace (Matrix ι ι ℝ) :=
  Matrix.linftyOpNormedRing.toUniformSpace.toTopologicalSpace

theorem matrix_inverse_hasFDerivAt_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (fun M : Matrix ι ι ℝ => M⁻¹)
      (-ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 1 := by
  convert! (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ι ι ℝ)ˣ)) using 1
  all_goals
    first
    | rfl
    | (ext M i j; simp [ContinuousLinearMap.mulLeftRight_apply,
        ContinuousLinearMap.id_apply,ContinuousLinearMap.neg_apply,Matrix.nonsing_inv_eq_ringInverse]; try rfl)


noncomputable def matrixProductCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := fun A => (mulLeftLinearMap ι ℝ A).toContinuousLinearMap
     map_add' := by intro A B; ext C i j; simp [Matrix.add_mul]
     map_smul' := by intro r A; ext C i j; simp [Matrix.smul_mul] } :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

theorem matrixProductCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) : matrixProductCLM A B = A*B := by simp [matrixProductCLM]

theorem orthogonalCayley_hasFDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (orthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ) + ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
  have hnum : HasFDerivAt (fun A : Matrix ι ι ℝ => 1+A)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)).add
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Matrix ι ι ℝ)) using 1 <;>
      first | rfl | (ext A i j; simp [Pi.add_apply,Pi.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply]; try rfl)
  have hden : HasFDerivAt (fun A : Matrix ι ι ℝ => 1-A)
      (-ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)).sub
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Matrix ι ι ℝ)) using 1 <;>
      first | rfl | (ext A i j; simp [Pi.add_apply,Pi.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply]; try rfl)
  have hi : HasFDerivAt (fun M : Matrix ι ι ℝ => M⁻¹)
      (-ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) (1-(0 : Matrix ι ι ℝ)) := by
    simpa only [sub_zero] using matrix_inverse_hasFDerivAt_one (ι := ι)
  have hi' : HasFDerivAt (fun A : Matrix ι ι ℝ => (1-A)⁻¹)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
    convert! hi.comp 0 hden using 1 <;> first | rfl | (ext A i j; simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply]; try rfl)
  have hnCLM := (matrixProductCLM (ι := ι)).hasFDerivAt.comp 0 hnum
  have hh := hnCLM.clm_apply hi'
  change HasFDerivAt (fun A : Matrix ι ι ℝ => (1+A)*(1-A)⁻¹) _ 0
  convert! hh using 1
  all_goals
    first
    | rfl
    | (ext A i j; simp [two_smul,matrixProductCLM_apply,Function.comp_def,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply,Matrix.add_mul]; try rfl)


end CoherentMatrixCalculus
end TensorStability
