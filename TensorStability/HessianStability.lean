/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RealStability
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem tensor_nonnegative_curvature_is_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hpsd : ∀ k : ℕ, 0 < k → ∀ V : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      V.transpose = -V → 0 ≤ deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp (t • V)) p)) 0) :
    ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  by_contra hflat
  let threshold := Real.log (p-1) / Real.log (1 /
    (framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)))
  obtain ⟨k,hk⟩ := exists_nat_gt (max threshold 0)
  have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right threshold 0) hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hcut : threshold < (k : ℝ) := lt_of_le_of_lt (le_max_left threshold 0) hk
  obtain ⟨a,b,hab,hneg⟩ := nonflat_tensor_negative_two_column_rotation U p hp hrow hflat k hcut
  have hskew : (Matrix.single a b (1 : ℝ) - Matrix.single b a 1).transpose =
      -(Matrix.single a b (1 : ℝ) - Matrix.single b a 1) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_single]
    abel
  exact (not_lt_of_ge (hpsd k hkpos _ hskew)) hneg

theorem flat_frame_rotation_critical_psd {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (hV : V.transpose = -V) :
    deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0 ∧
      0 ≤ deriv (deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p)) 0 := by
  have hmin : IsLocalMinOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = U * U.transpose} U := by
    apply IsMinOn.isLocalMinOn
    intro Q hQ
    exact flat_frame_global_minimum U Q p hp.le hrow hflat hQ
  refine ⟨(rectangular_exp_local_min U V p hV hmin).deriv_eq_zero, ?_⟩
  rw [(real_rectangular_exponential_curvature U V p hp hV).deriv]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr
    (rectangular_local_min_curvature_nonneg U V p hp hV hmin))


theorem real_tensor_critical_psd_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∀ k : ℕ, 0 < k → ∀ V : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (frameTensorPower U k * NormedSpace.exp (t • V)) p) 0 = 0 ∧
      0 ≤ deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp (t • V)) p)) 0) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · intro h
    exact tensor_nonnegative_curvature_is_flat U p hp hrow
      (fun k hk V hV => (h k hk V hV).2)
  · intro hflat k hk V hV
    have hnorm (a : Fin k → δ) : (∑ b : Fin k → ι, frameTensorPower U k a b ^ 2) = 1 := by
      simp_rw [pow_two]
      rw [frameTensorPower_row_gram]
      simp_rw [← pow_two, hrow]
      simp
    exact flat_frame_rotation_critical_psd (frameTensorPower U k) V p hp hnorm
      (frameTensorPower_flat U hflat k) hV

theorem real_tensor_local_min_iff_critical_psd {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) ↔
    (∀ k : ℕ, 0 < k → ∀ V : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (frameTensorPower U k * NormedSpace.exp (t • V)) p) 0 = 0 ∧
      0 ≤ deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp (t • V)) p)) 0) := by
  exact (real_tensor_stable_minimum_iff_flat U p hp hrow).trans
    (real_tensor_critical_psd_iff_flat U p hp hrow).symm

theorem flat_orthogonal_scaled_hadamard {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    Matrix.IsHadamard (Real.sqrt (Fintype.card ι : ℝ) • U) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    apply sq_eq_one_iff.mp
    change (Real.sqrt (Fintype.card ι : ℝ) * U i j) ^ 2 = 1
    rw [mul_pow, Real.sq_sqrt hn.le, hflat]
    field_simp
  · simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
    rw [← pow_two, Real.sq_sqrt hn.le]
  · exact isRegular_iff_ne_zero.mpr (ne_of_gt hn)


end TensorStability
