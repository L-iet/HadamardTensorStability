/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexFrobenius
@[expose] public section
namespace TensorStability
set_option maxHeartbeats 1000000

theorem complex_skew_basis_entry_real_covariance {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι))
    (a b c d : ι) (z w : ℂ) :
    (∑ s, (star z * (B s).val (a,b)).re * (star w * (B s).val (c,d)).re) =
      ((if b = d then (if c = a then (star z * w).re else 0) else 0) -
        (if b = c then (if d = a then (star z * star w).re else 0) else 0)) / 2 := by
  have h := complex_skew_basis_probe_covariance B
    (fun x => if x = a then 1 else 0) (fun x => if x = c then 1 else 0) b d z w
  simpa only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_one, star_zero,
    apply_ite Complex.re, Complex.zero_re] using h

theorem complex_skew_basis_entry_covariance {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (a b c d : ι) :
    (∑ s, (B s).val (a,b) * (B s).val (c,d)) =
      if d = a ∧ b = c then (-1 : ℂ) else 0 := by
  have hrr := complex_skew_basis_entry_real_covariance B a b c d 1 1
  have hii := complex_skew_basis_entry_real_covariance B a b c d Complex.I Complex.I
  have hri := complex_skew_basis_entry_real_covariance B a b c d 1 Complex.I
  have hir := complex_skew_basis_entry_real_covariance B a b c d Complex.I 1
  by_cases hda : d = a <;> by_cases hbc : b = c
  all_goals
    simp only [star_one, one_mul] at hrr hri hir
    simp only [hda, hbc, ite_true, ite_false, ite_self, zero_div,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero, sub_zero, zero_sub,
      neg_zero, mul_neg, neg_mul, neg_neg] at hrr hii hri hir
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
      simp only [hda, hbc, and_true, and_false, true_and, false_and, ite_true, ite_false, ite_self, zero_div,
        Complex.neg_re, Complex.one_re, Complex.zero_re, Complex.neg_im, Complex.one_im, Complex.zero_im, neg_zero]
      linarith only [hrr, hii, hri, hir]
    · simp only [Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
      simp only [hda, hbc, and_true, and_false, true_and, false_and, ite_true, ite_false, ite_self, zero_div,
        Complex.neg_re, Complex.one_re, Complex.zero_re, Complex.neg_im, Complex.one_im, Complex.zero_im, neg_zero]
      linarith only [hrr, hii, hri, hir]


noncomputable def complexSkewBasisMatrix {ι β : Type*} [Fintype ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (s : β) : Matrix ι ι ℂ :=
  fun i j => (B s).val (i,j)

theorem complex_skew_basis_square_sum {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) :
    (∑ s, (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s : Matrix ι ι ℂ)) =
      -(Fintype.card ι : ℂ) • (1 : Matrix ι ι ℂ) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, complexSkewBasisMatrix]
  rw [Finset.sum_comm]
  simp_rw [complex_skew_basis_entry_covariance]
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij, Ne.symm hij, Matrix.one_apply]

theorem complex_skew_basis_right_square_sum {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ) :
    (∑ s, U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) =
      -(Fintype.card ι : ℂ) • U := by
  rw [← Matrix.mul_sum, complex_skew_basis_square_sum]
  simp [Matrix.mul_smul]


theorem complex_skew_basis_second_entry_trace {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ) (i : δ) (j : ι) :
    (∑ s, (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re) =
      -(Fintype.card ι : ℝ) * ‖U i j‖ ^ 2 := by
  have h := congrArg (fun M : Matrix δ ι ℂ => M i j) (complex_skew_basis_right_square_sum B U)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  calc
    _ = (star (U i j) * ∑ s, (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re := by
      rw [Finset.mul_sum, Complex.re_sum]
    _ = (star (U i j) * (-(Fintype.card ι : ℂ) * U i j)).re := by rw [h]
    _ = _ := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
      ring

end TensorStability
