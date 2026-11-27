/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.CurveCurvature
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
namespace TensorStability
open Matrix
open scoped Matrix.Norms.Operator

noncomputable def matrixEntryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun X => X i j
     map_add' := by intro X Y; rfl
     map_smul' := by intro c X; rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem matrix_exp_curve_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • V)) (NormedSpace.exp (t • V) * V) t := by
  exact hasDerivAt_exp_smul_const V t

noncomputable def realExponentialCurve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := U * NormedSpace.exp (t • V)

theorem realExponentialCurve_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) : realExponentialCurve U V 0 = U := by
  simp [realExponentialCurve]

theorem realExponentialCurve_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (realExponentialCurve U V) (realExponentialCurve U V t * V) t := by
  have h := (matrix_exp_curve_deriv V t).const_mul U
  convert! h using 1 <;> simp [realExponentialCurve, Matrix.mul_assoc]

theorem realExponentialCurve_entry_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s => realExponentialCurve U V s i j)
      ((realExponentialCurve U V t * V) i j) t := by
  have h := (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (realExponentialCurve_deriv U V t)
  exact h

theorem realExponentialCurve_entry_second_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (i j : ι) :
    HasDerivAt (fun s => (realExponentialCurve U V s * V) i j) ((U * (V * V)) i j) 0 := by
  have h := (realExponentialCurve_deriv U V 0).mul_const V
  have he := (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [realExponentialCurve_zero, Matrix.mul_assoc] at he
  convert! he using 1

theorem real_exponential_energy_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p) (hV : V.transpose = -V) :
    HasDerivAt (deriv (fun t => entryPowerSum (realExponentialCurve U V t) p))
      (p * ((p-1) * tangentEnergy U p V - tangentContraction (powerMomentMatrix U p) V)) 0 := by
  apply real_skew_curve_curvature U V p hp hV (realExponentialCurve U V)
    (fun t => realExponentialCurve U V t * V)
  · exact realExponentialCurve_zero U V
  · rw [realExponentialCurve_zero]
  · exact fun i j t => realExponentialCurve_entry_deriv U V i j t
  · exact fun i j => realExponentialCurve_entry_second_deriv U V i j

theorem realExponentialCurve_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (hU : U ∈ unitary (Matrix ι ι ℝ)) (hV : V.transpose = -V) (t : ℝ) :
    realExponentialCurve U V t ∈ unitary (Matrix ι ι ℝ) := by
  let A : Matrix ι ι ℝ := t • V
  have hs : (NormedSpace.exp A).transpose = NormedSpace.exp (-A) := by
    rw [← Matrix.exp_transpose]
    change NormedSpace.exp ((t • V).transpose) = NormedSpace.exp (-(t • V))
    rw [Matrix.transpose_smul, hV, smul_neg]
  have he : NormedSpace.exp A ∈ unitary (Matrix ι ι ℝ) := by
    rw [Unitary.mem_iff]
    change (NormedSpace.exp A).conjTranspose * NormedSpace.exp A = 1 ∧
      NormedSpace.exp A * (NormedSpace.exp A).conjTranspose = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs]
    constructor
    · calc
        _ = NormedSpace.exp (-A + A) :=
          (Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left).symm
        _ = 1 := by simp
    · calc
        _ = NormedSpace.exp (A + -A) :=
          (Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right).symm
        _ = 1 := by simp
  exact (unitary (Matrix ι ι ℝ)).mul_mem hU he

theorem real_exponential_tangent_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι (-1))) :
    (∑ s, deriv (deriv (fun t => entryPowerSum
      (realExponentialCurve U (frobeniusBasisMatrix b s) t) p)) 0) =
      p / 2 * ((p-1) * entryPowerSum U (p-2) -
        ((Fintype.card ι : ℝ) + p - 2) * entryPowerSum U p) := by
  have hskew (s : β) : (frobeniusBasisMatrix b s).transpose = -frobeniusBasisMatrix b s := by
    ext i j
    change (b s).val (j,i) = -(b s).val (i,j)
    simpa only [neg_one_mul] using (b s).property i j
  have hcurv (s : β) := (real_exponential_energy_curvature U (frobeniusBasisMatrix b s) p hp (hskew s)).deriv
  simp_rw [hcurv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ht := frobenius_basis_power_energy (-1) (by norm_num) b U p (by linarith : p ≠ 0) hrow
  have hs := frobenius_basis_contraction_trace (-1) (by norm_num) b (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p (by linarith : p ≠ 0)] at hs
  change (∑ s, tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix b s)) =
    ((Fintype.card ι : ℝ) + (-1)) / 2 * entryPowerSum U p at hs
  rw [ht, hs]
  ring

end TensorStability
