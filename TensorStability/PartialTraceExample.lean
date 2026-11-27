/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.PartialTracePolar
public import TensorStability.ReflectionThreshold
public import TensorStability.QuarticQuantitative
public import Mathlib.Tactic.NoncommRing
@[expose] public section
namespace TensorStability
open scoped Kronecker Matrix.Norms.Operator

@[simp] theorem secondCLM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι × κ) (ι × κ) ℝ) :
    partialTraceSecondCLM A = partialTraceSecond A := by
  simp [partialTraceSecondCLM]
@[simp] theorem firstCLM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι × κ) (ι × κ) ℝ) :
    partialTraceFirstCLM A = partialTraceFirst A := by
  simp [partialTraceFirstCLM]

theorem involution_conjugate_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D A : Matrix ι ι ℝ) (hD : D*D=1) (m : ℕ) :
    (D*A*D)^m = D*A^m*D := by
  induction m with
  | zero => simpa using hD.symm
  | succ m hm =>
    rw [pow_succ,hm,pow_succ]
    calc
      (D*A^m*D)*(D*A*D) = D*A^m*(D*D)*A*D := by noncomm_ring
      _ = D*(A^m*A)*D := by rw [hD]; simp [Matrix.mul_assoc]

theorem odd_trace_pow_zero_of_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D Z : Matrix ι ι ℝ) (hD : D*D=1) (hZ : D*Z*D = -Z)
    (m : ℕ) (hm : Odd m) : (Z^m).trace = 0 := by
  have he := involution_conjugate_pow D Z hD m
  rw [hZ,hm.neg_pow] at he
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_neg,Matrix.trace_mul_cycle, hD, Matrix.one_mul] at ht
  linarith

noncomputable def cycle5Parity : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1,-1,1,-1,1]

theorem cycle5Parity_involution : cycle5Parity*cycle5Parity = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [cycle5Parity, Matrix.mul_apply, Fin.sum_univ_succ]

theorem cycle5Parity_conjugate : cycle5Parity*cycle5*cycle5Parity = -cycle5 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [cycle5Parity, cycle5, Matrix.mul_apply, Fin.sum_univ_succ]

theorem cycle5_odd_trace (m : ℕ) (hm : Odd m) : (cycle5^m).trace = 0 :=
  odd_trace_pow_zero_of_involution cycle5Parity cycle5 cycle5Parity_involution
    cycle5Parity_conjugate m hm


theorem cycle5_partialTraces_eventually_posDef :
    ∀ᶠ t in nhds (0 : ℝ),
      (partialTraceSecond (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).PosDef ∧
      (partialTraceFirst (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).PosDef := by
  have hs : ∀ t : ℝ,
      (partialTraceSecond (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).IsHermitian := by
    intro t
    rw [Matrix.isHermitian_iff_isSymm]
    change (partialTraceSecond (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).transpose = _
    simp only [← secondCLM_apply]
    apply linear_image_exp_symmetric partialTraceSecondCLM (triangle5 ⊗ₖ cycle5) _ t
    intro m
    simp only [secondCLM_apply]
    change (partialTraceSecond ((triangle5 ⊗ₖ cycle5)^m)).transpose = _
    rw [matrix_kronecker_pow,partialTraceSecond_kronecker]
    by_cases hm : Odd m
    · rw [cycle5_odd_trace m hm,zero_smul,Matrix.transpose_zero]
    · have hev := (Nat.even_or_odd m).resolve_right hm
      rw [Matrix.transpose_smul,Matrix.transpose_pow,triangle5_skew,hev.neg_pow]
  have hf : ∀ t : ℝ,
      (partialTraceFirst (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).IsHermitian := by
    intro t
    rw [Matrix.isHermitian_iff_isSymm]
    change (partialTraceFirst (NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5)))).transpose = _
    simp only [← firstCLM_apply]
    apply linear_image_exp_symmetric partialTraceFirstCLM (triangle5 ⊗ₖ cycle5) _ t
    intro m
    simp only [firstCLM_apply]
    change (partialTraceFirst ((triangle5 ⊗ₖ cycle5)^m)).transpose = _
    rw [matrix_kronecker_pow,partialTraceFirst_kronecker,Matrix.transpose_smul,
      Matrix.transpose_pow,cycle5_symmetric]
  simpa only [secondCLM_apply, firstCLM_apply] using (linear_image_exp_eventually_posDef partialTraceSecondCLM (triangle5 ⊗ₖ cycle5) 5 (by norm_num)
    (by simpa [secondCLM_apply] using (partialTraceSecond_one (ι := Fin 5) (κ := Fin 5))) (by simpa only [secondCLM_apply] using hs)).and
      (linear_image_exp_eventually_posDef partialTraceFirstCLM (triangle5 ⊗ₖ cycle5) 5 (by norm_num)
        (by simpa [firstCLM_apply] using (partialTraceFirst_one (ι := Fin 5) (κ := Fin 5))) (by simpa only [firstCLM_apply] using hf))


theorem quartic_exponential_energy_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X : Matrix ι ι ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • X)) 4) 0 := by
  have he : ContDiffAt ℝ 2 (fun t : ℝ => NormedSpace.exp (t • X)) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) ((0 : ℝ) • X)).contDiffAt.comp 0
      (contDiffAt_id.smul contDiffAt_const)
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => U * NormedSpace.exp (t • X)) 0 :=
    contDiffAt_const.mul he
  simp_rw [framePowerSum_four_eq_sum]
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (((matrixEntryCLM i j).contDiff.contDiffAt).comp 0 hc).pow 4

theorem reflection5_cycle_curvature :
    deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ reflection5) *
      NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))) 4)) 0 = -192/625 := by
  have hsk := skew_symmetric_kronecker triangle5 cycle5 triangle5_skew cycle5_symmetric
  have hh := (real_exponential_energy_curvature (reflection5 ⊗ₖ reflection5)
    (triangle5 ⊗ₖ cycle5) 4 (by norm_num) hsk).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ reflection5) *
    NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))) 4)) 0 = _ at hh
  rw [hh,tangentEnergy_kronecker,powerMomentMatrix_kronecker,tangentContraction_kronecker,
    reflection5_triangle_general_energy,reflection5_cycle_general_energy,
    reflection5_triangle_general_contraction,reflection5_cycle_general_contraction]
  norm_num [reflectionCoefficient]


theorem reflection5_cycle_stationary :
    deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ reflection5) *
      NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))) 4) 0 = 0 := by
  have hM : (powerMomentMatrix reflection5 4).transpose = powerMomentMatrix reflection5 4 := by
    rw [reflection5_general_moment]
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  apply symmetric_moment_implies_stationary _ _ 4 (by norm_num)
    (skew_symmetric_kronecker triangle5 cycle5 triangle5_skew cycle5_symmetric)
  change (powerMomentMatrix (reflection5 ⊗ₖ reflection5) 4).transpose =
    powerMomentMatrix (reflection5 ⊗ₖ reflection5) 4
  rw [powerMomentMatrix_kronecker, ← Matrix.kroneckerMap_transpose, hM]

theorem reflection5_cycle_strict_decrease :
    ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 →
      framePowerSum ((reflection5 ⊗ₖ reflection5) *
        NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))) 4 <
      framePowerSum (reflection5 ⊗ₖ reflection5) 4 := by
  let g := fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ reflection5) *
    NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))) 4
  have hg : ContDiffAt ℝ 2 g 0 := quartic_exponential_energy_contDiffAt _ _
  have hd : deriv g 0 = 0 := reflection5_cycle_stationary
  have hdd : deriv (deriv g) 0 = -192/625 := reflection5_cycle_curvature
  have hnd : deriv (fun t => -g t) 0 = 0 := by rw [deriv.fun_neg,hd]; simp
  have hndd : deriv (deriv (fun t => -g t)) 0 = 192/625 := by
    have heq : deriv (fun t => -g t) = fun t => -deriv g t := by
      funext t; exact deriv.fun_neg
    rw [heq,deriv.fun_neg,hdd]; norm_num
  have ht := smooth_scalar_quadratic_lower (fun t => -g t) hg.neg (48/625) (by norm_num)
  filter_upwards [ht] with t ht hne
  rw [hnd,hndd] at ht
  have hsq : 0 < t^2 := sq_pos_of_ne_zero hne
  have hlt : g t < g 0 := by nlinarith
  simpa [g] using hlt

theorem reflection5_seed_strict_local_minimum :
    ∀ᶠ Q : Matrix (Fin 5) (Fin 5) ℝ in nhds reflection5,
      Q*Q.transpose=1 → Q ≠ reflection5 → framePowerSum reflection5 4 < framePowerSum Q 4 := by
  have hM : (powerMomentMatrix reflection5 4).transpose = powerMomentMatrix reflection5 4 := by
    rw [reflection5_general_moment]
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hw : Matrix.of (fun i j => |reflection5 i j|^((4 : ℝ)-2)*reflection5 i j) =
      reflection5 * powerMomentMatrix reflection5 4 := by
    rw [powerMomentMatrix, ← Matrix.mul_assoc,reflection5_orthogonal,Matrix.one_mul]
  apply power_strict_local_minimum_of_weight_gap reflection5 _ 4 (4/25) (reflectionCoefficient 4)
    (by norm_num) reflection5_orthogonal hM hw
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [reflection5]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [reflection5]
  · exact norm_bound_tangent_contraction _ _
      (reflection5_coefficient_bounds 4 (by norm_num)).1.le
      (reflection5_moment_vector_norm_bound 4 (by norm_num))
  · norm_num [reflectionCoefficient]

section Polar
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem cycle5_partialTrace_polar_stationary :
    ∀ᶠ t in nhds (0 : ℝ),
      let E := NormedSpace.exp (t • (triangle5 ⊗ₖ cycle5))
      let A := (1/5 : ℝ) • partialTraceSecond E
      let B := (1/5 : ℝ) • partialTraceFirst E
      A.PosDef ∧ B.PosDef ∧ orthogonalPolarFactor A = 1 ∧
        orthogonalPolarFactor B = 1 ∧
        reflection5 * orthogonalPolarFactor A = reflection5 ∧
        reflection5 * orthogonalPolarFactor B = reflection5 := by
  filter_upwards [cycle5_partialTraces_eventually_posDef] with t ht
  dsimp only
  have hA := ht.1.smul (by norm_num : (0 : ℝ) < 1/5)
  have hB := ht.2.smul (by norm_num : (0 : ℝ) < 1/5)
  have hAp := orthogonalPolarFactor_of_posDef _ hA
  have hBp := orthogonalPolarFactor_of_posDef _ hB
  exact ⟨hA,hB,hAp,hBp,by rw [hAp,Matrix.mul_one],by rw [hBp,Matrix.mul_one]⟩
end Polar

end TensorStability
