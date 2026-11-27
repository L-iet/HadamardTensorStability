/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexInstability
public import TensorStability.HessianStability
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem real_superquadratic_finite_negative_direction {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧
      deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp (t • X)) p)) 0 < 0 := by
  let threshold := Real.log (p-1) / Real.log (1 /
    (framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)))
  obtain ⟨k,hk⟩ := exists_nat_gt (max threshold 0)
  have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right threshold 0) hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  obtain ⟨a,b,hab,hneg⟩ := nonflat_tensor_negative_two_column_rotation U p hp hrow hflat k
    (lt_of_le_of_lt (le_max_left threshold 0) hk)
  let X : Matrix (Fin k → ι) (Fin k → ι) ℝ := Matrix.single a b 1 - Matrix.single b a 1
  refine ⟨k,hkpos,X,?_,?_,hneg⟩
  · intro hx
    have h := congrArg (fun M : Matrix (Fin k → ι) (Fin k → ι) ℝ => M a b) hx
    simp [X, Matrix.single, hab, Ne.symm hab] at h
  · simp only [X, Matrix.transpose_sub, Matrix.transpose_single]
    abel

theorem real_tensor_stable_extremum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k))) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  by_cases h : p < 2
  · simpa only [h, ite_true] using real_tensor_stable_maximum_iff_flat U p hp h hrow
  · have hgt : 2 < p := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hp2)
    simpa only [h, ite_false] using real_tensor_stable_minimum_iff_flat U p hgt hrow

theorem complex_tensor_stable_extremum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p ≠ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k))) ↔
      ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  by_cases h : p < 2
  · simpa only [h, ite_true] using complex_tensor_stable_maximum_iff_flat U p hp h hrow
  · have hgt : 2 < p := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hp2)
    simpa only [h, ite_false] using complex_tensor_stable_minimum_iff_flat U p hgt hrow

theorem complexFrameTensorPower_row_gram {δ ι : Type*} [Fintype ι]
    (P : Matrix δ ι ℂ) (k : ℕ) (a c : Fin k → δ) :
    (∑ b : Fin k → ι, complexFrameTensorPower P k a b * star (complexFrameTensorPower P k c b)) =
      ∏ r, (∑ j, P (a r) j * star (P (c r) j)) := by
  simp only [complexFrameTensorPower, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin k) (j : ι) => P (a r) j * star (P (c r) j))).symm

theorem complexFrameTensorPower_row_orthonormal {δ ι : Type*} [Fintype ι]
    [DecidableEq δ] (P : Matrix δ ι ℂ)
    (hP : ∀ a c, (∑ j, P a j * star (P c j)) = if a = c then 1 else 0)
    (k : ℕ) (a c : Fin k → δ) :
    (∑ b : Fin k → ι, complexFrameTensorPower P k a b * star (complexFrameTensorPower P k c b)) =
      if a = c then 1 else 0 := by
  rw [complexFrameTensorPower_row_gram]
  simp_rw [hP]
  by_cases hac : a = c
  · subst c; simp
  · rw [ite_eq_right hac]
    obtain ⟨r,hr⟩ : ∃ r, a r ≠ c r := by
      by_contra hn
      push Not at hn
      exact hac (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

theorem complexFrameTensorPower_gram {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℂ) (hP : P * P.conjTranspose = 1) (k : ℕ) :
    complexFrameTensorPower P k * (complexFrameTensorPower P k).conjTranspose = 1 := by
  have hr (a c : δ) : (∑ j, P a j * star (P c j)) = if a = c then 1 else 0 := by
    have h := congrArg (fun M : Matrix δ δ ℂ => M a c) hP
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  apply Matrix.ext
  intro a c
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    complexFrameTensorPower_row_orthonormal P hr k a c

theorem frameTensorPower_gram {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℝ) (hP : P * P.transpose = 1) (k : ℕ) :
    frameTensorPower P k * (frameTensorPower P k).transpose = 1 := by
  have hr (a c : δ) : (∑ j, P a j * P c j) = if a = c then 1 else 0 := by
    have h := congrArg (fun M : Matrix δ δ ℝ => M a c) hP
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  apply Matrix.ext
  intro a c
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    frameTensorPower_row_orthonormal P hr k a c


theorem real_orthonormal_tensor_stable_extremum_iff_flat {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U * U.transpose = 1) (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = 1} (frameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = 1} (frameTensorPower U k))) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hrow (i : ι) : (∑ j, U i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two] using h
  have hW (k : ℕ) : frameTensorPower U k * (frameTensorPower U k).transpose = 1 :=
    frameTensorPower_gram U hU k
  simpa only [hW] using real_tensor_stable_extremum_iff_flat U p hp hp2 hrow

theorem complex_orthonormal_tensor_stable_extremum_iff_flat {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U * U.conjTranspose = 1) (p : ℝ) (hp : 0 < p) (hp2 : p ≠ 2) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = 1} (complexFrameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = 1} (complexFrameTensorPower U k))) ↔
      ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hrow (i : ι) : (∑ j, ‖U i j‖ ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hU
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      complex_mul_star_self_re, Matrix.one_apply_eq, Complex.one_re] using h
  have hW (k : ℕ) : complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose = 1 :=
    complexFrameTensorPower_gram U hU k
  simpa only [hW] using complex_tensor_stable_extremum_iff_flat U p hp hp2 hrow


theorem matrix_mem_unitary_iff_row_gram {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (U : Matrix ι ι 𝕜) :
    U ∈ unitary (Matrix ι ι 𝕜) ↔ U * U.conjTranspose = 1 := by
  rw [Unitary.mem_iff]
  change (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ↔ U * U.conjTranspose = 1
  exact ⟨And.right, fun h => ⟨mul_eq_one_comm.mp h,h⟩⟩

theorem complexFrameTensorPower_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ)) (k : ℕ) :
    complexFrameTensorPower U k ∈ unitary (Matrix (Fin k → ι) (Fin k → ι) ℂ) := by
  apply (matrix_mem_unitary_iff_row_gram _).mpr
  exact complexFrameTensorPower_gram U ((matrix_mem_unitary_iff_row_gram U).mp hU) k

theorem frameTensorPower_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ unitary (Matrix ι ι ℝ)) (k : ℕ) :
    frameTensorPower U k ∈ unitary (Matrix (Fin k → ι) (Fin k → ι) ℝ) := by
  apply (matrix_mem_unitary_iff_row_gram _).mpr
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  apply frameTensorPower_gram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (matrix_mem_unitary_iff_row_gram U).mp hU

theorem real_unitary_tensor_stable_extremum_iff_flat {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U ∈ unitary (Matrix ι ι ℝ)) (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℝ => framePowerSum Q p)
        (unitary (Matrix (Fin k → ι) (Fin k → ι) ℝ)) (frameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℝ => framePowerSum Q p)
        (unitary (Matrix (Fin k → ι) (Fin k → ι) ℝ)) (frameTensorPower U k))) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hGram : U * U.transpose = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (matrix_mem_unitary_iff_row_gram U).mp hU
  have hset (k : ℕ) : {Q : Matrix (Fin k → ι) (Fin k → ι) ℝ | Q * Q.transpose = 1} =
      (unitary (Matrix (Fin k → ι) (Fin k → ι) ℝ) : Set (Matrix (Fin k → ι) (Fin k → ι) ℝ)) := by
    ext Q
    change (Q * Q.transpose = 1) ↔ Q ∈ unitary (Matrix (Fin k → ι) (Fin k → ι) ℝ)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (matrix_mem_unitary_iff_row_gram Q).symm
  simpa only [hset] using real_orthonormal_tensor_stable_extremum_iff_flat U hGram p hp hp2

theorem complex_unitary_tensor_stable_extremum_iff_flat {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (p : ℝ) (hp : 0 < p) (hp2 : p ≠ 2) :
    (if p < 2 then (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        (unitary (Matrix (Fin k → ι) (Fin k → ι) ℂ)) (complexFrameTensorPower U k)) else (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        (unitary (Matrix (Fin k → ι) (Fin k → ι) ℂ)) (complexFrameTensorPower U k))) ↔
      ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hGram : U * U.conjTranspose = 1 := by
    exact (matrix_mem_unitary_iff_row_gram U).mp hU
  have hset (k : ℕ) : {Q : Matrix (Fin k → ι) (Fin k → ι) ℂ | Q * Q.conjTranspose = 1} =
      (unitary (Matrix (Fin k → ι) (Fin k → ι) ℂ) : Set (Matrix (Fin k → ι) (Fin k → ι) ℂ)) := by
    ext Q
    exact (matrix_mem_unitary_iff_row_gram Q).symm
  simpa only [hset] using complex_orthonormal_tensor_stable_extremum_iff_flat U hGram p hp hp2


theorem complex_flat_orthonormal_scaled_hadamard {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U * U.conjTranspose = 1)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    Matrix.IsHadamard ((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • U) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    let x : ℂ := (Real.sqrt (Fintype.card ι : ℝ) : ℂ) * U i j
    have hx : ‖x‖ ^ 2 = 1 := by
      simp only [x, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hn.le, hflat]
      field_simp
    rw [Unitary.mem_iff]
    change star x * x = 1 ∧ x * star x = 1
    simp only [Complex.star_def, Complex.conj_mul', Complex.mul_conj', ← Complex.ofReal_pow, hx, Complex.ofReal_one]
    exact ⟨True.intro,True.intro⟩
  · simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hn.le]
    simp
  · exact isRegular_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero)

end TensorStability
