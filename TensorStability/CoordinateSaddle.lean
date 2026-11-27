/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ReflectionTraps
@[expose] public section
namespace TensorStability
open scoped Kronecker

noncomputable def reflection7 : Matrix (Fin 7) (Fin 7) ℝ := fun i j => 2/7 - if i=j then 1 else 0

noncomputable def triangle7 : Matrix (Fin 7) (Fin 7) ℝ := fun i j =>
    (if (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) then 1 else 0) -
    (if (j=0 ∧ i=1) ∨ (j=1 ∧ i=2) ∨ (j=2 ∧ i=0) then 1 else 0)

set_option maxHeartbeats 2000000 in
theorem reflection7_orthogonal : reflection7 * reflection7.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reflection7,Matrix.mul_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
theorem reflection7_critical_matrix :
    powerMomentMatrix reflection7 4 = Matrix.of (fun i j => (if i=j then (19/49 : ℝ) else 0) - 30/343) := by
  rw [quartic_moment_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reflection7,entryCube,Matrix.mul_apply,Fin.sum_univ_succ]

theorem triangle7_skew : triangle7.transpose = -triangle7 := by
  ext i j
  simp only [triangle7,Matrix.transpose_apply,Matrix.neg_apply]
  ring

set_option backward.isDefEq.respectTransparency.types false in
theorem givens_quartic_tangent_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (a b : ι) (hab : a ≠ b) :
    tangentEnergy U 4 (Matrix.single a b 1 - Matrix.single b a 1) =
      2 * (∑ i, U i a ^ 2 * U i b ^ 2) := by
  have he (i j : ι) : (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix ι ι ℝ) i j =
      U i a * (if b=j then 1 else 0) - U i b * (if a=j then 1 else 0) := by
    by_cases ha : a=j <;> by_cases hb : b=j <;>
      simp [Matrix.mul_apply,Matrix.single,ha,hb]
  have ht (i j : ι) : U i j ^ 2 * (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix ι ι ℝ) i j ^ 2 =
      (if j=a then U i a ^ 2 * U i b ^ 2 else 0) +
      (if j=b then U i a ^ 2 * U i b ^ 2 else 0) := by
    rw [he]
    by_cases hja : j=a
    · subst j
      simp [hab,Ne.symm hab] <;> ring
    · by_cases hjb : j=b
      · subst j
        simp [hab,Ne.symm hab] <;> ring
      · simp only [if_neg hja,if_neg hjb,if_neg (Ne.symm hja),if_neg (Ne.symm hjb),
          mul_zero,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  change (∑ i : ι, ∑ j : ι, |U i j| ^ (4-2 : ℝ) *
    (U * (Matrix.single a b (1 : ℝ) - Matrix.single b a 1) : Matrix ι ι ℝ) i j ^ 2) = _
  norm_num only [show (4 : ℝ)-2=2 from by norm_num,Real.rpow_two,sq_abs]
  simp_rw [ht,Finset.sum_add_distrib]
  simp [two_mul,Finset.sum_add_distrib]

theorem givens_quartic_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (a b : ι) (hab : a ≠ b) :
    deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0 =
      4 * (6 * (∑ i, U i a ^ 2 * U i b ^ 2) - (∑ i, U i a ^ 4) - (∑ i, U i b ^ 4)) := by
  have hk : (Matrix.single a b (1 : ℝ) - Matrix.single b a 1).transpose =
      -(Matrix.single a b (1 : ℝ) - Matrix.single b a 1) := by
    simp only [Matrix.transpose_sub,Matrix.transpose_single]; abel
  have hc := (real_exponential_energy_curvature U _ 4 (by norm_num) hk).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp
    (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0 = _ at hc
  rw [hc,givens_quartic_tangent_energy U a b hab]
  unfold tangentContraction
  rw [skew_contraction_trace]
  have hd (j : ι) : powerMomentMatrix U 4 j j = ∑ i, U i j ^ 4 := by
    rw [quartic_moment_matrix]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,entryCube]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hd,hd]
  simp only [hab,ite_false,sub_zero]
  ring

set_option maxHeartbeats 2000000 in
theorem reflection7_column_fourth (j : Fin 7) :
    (∑ i : Fin 7, reflection7 i j ^ 4) = 103/343 := by
  fin_cases j <;> norm_num [reflection7,Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
theorem reflection7_column_cross (a b : Fin 7) :
    (∑ i : Fin 7, reflection7 i a ^ 2 * reflection7 i b ^ 2) =
      if a=b then 103/343 else 40/343 := by
  fin_cases a <;> fin_cases b <;> norm_num [reflection7,Fin.sum_univ_succ]

theorem flat_four_column_fourth (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (j : Fin 4) :
    (∑ i : Fin 4, B i j ^ 4) = 1/4 := by
  simp_rw [show ∀ i j, B i j ^ 4 = (B i j ^ 2)^2 by intros;ring,hf]
  norm_num

theorem flat_four_column_cross (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (a b : Fin 4) :
    (∑ i : Fin 4, B i a ^ 2 * B i b ^ 2) = 1/4 := by
  simp_rw [hf]
  norm_num

theorem reflection7_tensor_column_fourth (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (j : Fin 7 × Fin 4) :
    (∑ i : Fin 7 × Fin 4, (reflection7 ⊗ₖ B) i j ^ 4) = 103/1372 := by
  calc
    _ = (∑ i : Fin 7, reflection7 i j.1 ^ 4) * (∑ q : Fin 4, B q j.2 ^ 4) := by
      simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,mul_pow,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by rw [reflection7_column_fourth,flat_four_column_fourth B hf]; norm_num

theorem reflection7_tensor_column_cross (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (a b : Fin 7 × Fin 4) :
    (∑ i : Fin 7 × Fin 4, (reflection7 ⊗ₖ B) i a ^ 2 * (reflection7 ⊗ₖ B) i b ^ 2) =
      if a.1=b.1 then 103/1372 else 10/343 := by
  calc
    _ = (∑ i : Fin 7, reflection7 i a.1 ^ 2 * reflection7 i b.1 ^ 2) *
        (∑ q : Fin 4, B q a.2 ^ 2 * B q b.2 ^ 2) := by
      simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,mul_pow,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := by
      rw [reflection7_column_cross,flat_four_column_cross B hf]
      split_ifs <;> norm_num

theorem reflection7_tensor_givens_curvature (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (a b : Fin 7 × Fin 4) (hab : a ≠ b) :
    deriv (deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp
      (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0 =
      if a.1=b.1 then 412/343 else 34/343 := by
  rw [givens_quartic_curvature _ a b hab,reflection7_tensor_column_cross B hf,
    reflection7_tensor_column_fourth B hf,reflection7_tensor_column_fourth B hf]
  split_ifs <;> norm_num

theorem reflection7_tensor_givens_positive (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) (a b : Fin 7 × Fin 4) (hab : a ≠ b) :
    0 < deriv (deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp
      (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0 := by
  rw [reflection7_tensor_givens_curvature B hf a b hab]
  split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
theorem reflection7_triangle_energy : tangentEnergy reflection7 4 triangle7 = 24/49 := by
  norm_num [tangentEnergy,Real.rpow_two,reflection7,triangle7,Matrix.mul_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
theorem reflection7_triangle_contraction : tangentContraction (powerMomentMatrix reflection7 4) triangle7 = 114/49 := by
  rw [reflection7_critical_matrix]
  norm_num [tangentContraction,triangle7,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]

theorem flat_four_identity_tangent_energy (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) : tangentEnergy B 4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  unfold tangentEnergy
  norm_num only [show (4 : ℝ)-2=2 from by norm_num,Real.rpow_two,sq_abs,Matrix.mul_one]
  simp_rw [hf]
  norm_num

theorem flat_four_identity_contraction (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) :
    tangentContraction (powerMomentMatrix B 4) (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  simp only [tangentContraction,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  rw [powerMomentMatrix_trace B 4 (by norm_num)]
  exact flat_orthogonal_quartic_energy B (by simpa using hf)

theorem reflection7_tensor_joint_curvature (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1/4) :
    deriv (deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp
      (t • (triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)))) 4)) 0 = -24/7 := by
  have hk := skew_symmetric_kronecker triangle7 (1 : Matrix (Fin 4) (Fin 4) ℝ) triangle7_skew (by simp)
  have hc := (real_exponential_energy_curvature (reflection7 ⊗ₖ B)
    (triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) 4 (by norm_num) hk).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp
    (t • (triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)))) 4)) 0 = _ at hc
  rw [hc,tangentEnergy_kronecker,powerMomentMatrix_kronecker,tangentContraction_kronecker,
    reflection7_triangle_energy,reflection7_triangle_contraction,
    flat_four_identity_tangent_energy B hf,flat_four_identity_contraction B hf]
  norm_num

theorem reflection7_tensor_orthogonal (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : B * B.transpose = 1) :
    (reflection7 ⊗ₖ B) * (reflection7 ⊗ₖ B).transpose = 1 := by
  rw [← Matrix.kroneckerMap_transpose,← Matrix.mul_kronecker_mul,
    reflection7_orthogonal,hB,Matrix.one_kronecker_one]

theorem reflection7_tensor_moment_symmetric (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : B * B.transpose = 1) (hf : ∀ i j, B i j ^ 2 = 1/4) :
    (powerMomentMatrix (reflection7 ⊗ₖ B) 4).transpose = powerMomentMatrix (reflection7 ⊗ₖ B) 4 := by
  rw [powerMomentMatrix_kronecker,flat_quartic_moment_matrix B hB (by simpa using hf)]
  apply symmetric_kronecker
  · rw [reflection7_critical_matrix]
    ext i j
    simp only [Matrix.transpose_apply,Matrix.of_apply,eq_comm]
  · simp

theorem reflection7_tensor_stationary (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : B * B.transpose = 1) (hf : ∀ i j, B i j ^ 2 = 1/4)
    (V : Matrix (Fin 7 × Fin 4) (Fin 7 × Fin 4) ℝ) (hV : V.transpose = -V) :
    deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp (t • V)) 4) 0 = 0 := by
  exact symmetric_moment_implies_stationary _ V 4 (by norm_num) hV
    (reflection7_tensor_moment_symmetric B hB hf)

open scoped Topology in
theorem exists_order28_coordinate_saddle :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      B * B.transpose = 1 ∧ (∀ i j, B i j ^ 2 = 1/4) ∧
      let U := reflection7 ⊗ₖ B
      let X := triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
      U * U.transpose = 1 ∧
      (∀ V : Matrix (Fin 7 × Fin 4) (Fin 7 × Fin 4) ℝ, V.transpose = -V →
        deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) 4) 0 = 0) ∧
      (∀ a b : Fin 7 × Fin 4, a ≠ b →
        let c := deriv (deriv (fun t : ℝ => framePowerSum
          (U * NormedSpace.exp (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0
        0 < c ∧ c = if a.1=b.1 then 412/343 else 34/343) ∧
      X ≠ 0 ∧ X.transpose = -X ∧ U * X ≠ 0 ∧
      deriv (deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • X)) 4)) 0 = -24/7 := by
  have hH : ∃ H : Matrix (Fin 4) (Fin 4) ℝ, Matrix.IsHadamard H := by
    simpa using exists_hadamard_four_times_power_two 0
  obtain ⟨H,hH⟩ := hH
  obtain ⟨B,hB,hf⟩ := hadamard_normalizes_to_flat_orthogonal H hH
  have hf' : ∀ i j, B i j ^ 2 = 1/4 := by simpa using hf
  have hX := skew_symmetric_kronecker triangle7 (1 : Matrix (Fin 4) (Fin 4) ℝ) triangle7_skew (by simp)
  have hd := reflection7_tensor_joint_curvature B hf'
  have hneg : deriv (deriv (fun t : ℝ => framePowerSum ((reflection7 ⊗ₖ B) * NormedSpace.exp
      (t • (triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)))) 4)) 0 < 0 := by rw [hd]; norm_num
  have ht := rectangular_negative_curvature_nonzero_tangent _ _ 4 (by norm_num) hX hneg
  have hne : triangle7 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 := by
    intro hz
    rw [hz,Matrix.mul_zero] at ht
    exact ht rfl
  refine ⟨B,hB,hf',reflection7_tensor_orthogonal B hB,
    reflection7_tensor_stationary B hB hf',?_,hne,hX,ht,hd⟩
  intro a b hab
  exact ⟨reflection7_tensor_givens_positive B hf' a b hab,
    reflection7_tensor_givens_curvature B hf' a b hab⟩

end TensorStability
