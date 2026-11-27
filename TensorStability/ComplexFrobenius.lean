/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexCurves
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
namespace TensorStability

def complexSkewSpace (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℂ (ι × ι)) where
  carrier := {X | ∀ i j, X (j,i) = -star (X (i,j))}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro X Y hX hY i j
    change X (j,i) + Y (j,i) = -star (X (i,j) + Y (i,j))
    rw [hX i j, hY i j]
    simp [add_comm]
  smul_mem' := by
    intro c X hX i j
    change (c : ℂ) * X (j,i) = -star ((c : ℂ) * X (i,j))
    rw [hX i j]
    simp

noncomputable def complexSkewProjection {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℂ (ι × ι)) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => (X p - star (X (p.2,p.1))) / 2)

theorem complexSkewProjection_mem {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℂ (ι × ι)) : complexSkewProjection X ∈ complexSkewSpace ι := by
  intro i j
  change (X (j,i) - star (X (i,j))) / 2 = -star ((X (i,j) - star (X (j,i))) / 2)
  simp only [star_div₀, star_sub, star_star]
  norm_num [Complex.star_def]
  ring

theorem complex_frobenius_inner_eq_sum {ι : Type*} [Fintype ι]
    (X Y : EuclideanSpace ℂ (ι × ι)) :
    inner ℝ X Y = ∑ p, (Y p * star (X p)).re := by
  simp [PiLp.inner_apply, Complex.inner, Complex.star_def]


noncomputable def complexFrobeniusAdjoint {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℂ (ι × ι)) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => star (X (p.2,p.1)))

theorem complexSkewProjection_eq_smul {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℂ (ι × ι)) :
    complexSkewProjection X = (1/2 : ℝ) • (X - complexFrobeniusAdjoint X) := by
  ext p
  change (X p - star (X (p.2,p.1))) / 2 =
    ((1/2 : ℝ) : ℂ) * (X p - star (X (p.2,p.1)))
  norm_num
  ring

theorem complex_adjoint_inner_skew {ι : Type*} [Fintype ι]
    (X Y : EuclideanSpace ℂ (ι × ι)) (hY : Y ∈ complexSkewSpace ι) :
    inner ℝ (complexFrobeniusAdjoint X) Y = -inner ℝ X Y := by
  rw [complex_frobenius_inner_eq_sum, complex_frobenius_inner_eq_sum]
  change (∑ p, (Y p * star (star (X (p.2,p.1)))).re) = _
  simp only [star_star]
  calc
    _ = ∑ p, (Y (p.2,p.1) * X p).re := by
      apply Fintype.sum_equiv (Equiv.prodComm ι ι)
      intro p
      rfl
    _ = ∑ p, -(Y p * star (X p)).re := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hY p.1 p.2]
      change (-star (Y p) * X p).re = -(Y p * star (X p)).re
      simp only [Complex.star_def, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := by rw [Finset.sum_neg_distrib]

theorem complexSkewProjection_inner {ι : Type*} [Fintype ι]
    (X Y : EuclideanSpace ℂ (ι × ι)) (hY : Y ∈ complexSkewSpace ι) :
    inner ℝ (complexSkewProjection X) Y = inner ℝ X Y := by
  rw [complexSkewProjection_eq_smul, real_inner_smul_left, inner_sub_left,
    complex_adjoint_inner_skew X Y hY]
  ring

theorem complex_skew_basis_covariance {ι β : Type*} [Fintype ι] [Fintype β]
    (b : OrthonormalBasis β ℝ (complexSkewSpace ι))
    (X Y : EuclideanSpace ℂ (ι × ι)) :
    (∑ k, inner ℝ X (b k).val * inner ℝ Y (b k).val) =
      inner ℝ (complexSkewProjection X) (complexSkewProjection Y) := by
  let x : complexSkewSpace ι := ⟨_, complexSkewProjection_mem X⟩
  let y : complexSkewSpace ι := ⟨_, complexSkewProjection_mem Y⟩
  have hleft (k : β) : inner ℝ X (b k).val = inner ℝ x (b k) :=
    (complexSkewProjection_inner X (b k).val (b k).property).symm
  have hright (k : β) : inner ℝ Y (b k).val = inner ℝ (b k) y := by
    change inner ℝ Y (b k).val = inner ℝ (b k).val (complexSkewProjection Y)
    exact (complexSkewProjection_inner Y (b k).val (b k).property).symm.trans
      (real_inner_comm _ _)
  simp_rw [hleft, hright]
  exact b.sum_inner_mul_inner x y


theorem complex_skew_projection_covariance {ι : Type*} [Fintype ι]
    (X Y : EuclideanSpace ℂ (ι × ι)) :
    inner ℝ (complexSkewProjection X) (complexSkewProjection Y) =
      (inner ℝ X Y - inner ℝ X (complexFrobeniusAdjoint Y)) / 2 := by
  rw [complexSkewProjection_inner X _ (complexSkewProjection_mem Y),
    complexSkewProjection_eq_smul, real_inner_smul_right, inner_sub_right]
  ring

noncomputable def complexColumnProbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (j : ι) (z : ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => if p.2 = j then z * star (u p.1) else 0)

theorem complexColumnProbe_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (j : ι) (z : ℂ) (X : EuclideanSpace ℂ (ι × ι)) :
    inner ℝ (complexColumnProbe u j z) X = (star z * ∑ a, u a * X (a,j)).re := by
  rw [complex_frobenius_inner_eq_sum]
  simp only [complexColumnProbe, WithLp.ofLp_toLp, Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, star_mul, star_star, mul_ite, mul_zero,
    apply_ite Complex.re, Complex.zero_re, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  ring


theorem complexColumnProbe_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) (j k : ι) (z w : ℂ) :
    inner ℝ (complexColumnProbe u j z) (complexColumnProbe v k w) =
      if j = k then (star z * ∑ a, u a * (w * star (v a))).re else 0 := by
  rw [complexColumnProbe_inner]
  by_cases h : j = k <;> simp [complexColumnProbe, h, mul_ite]

theorem complexColumnProbe_adjoint_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) (j k : ι) (z w : ℂ) :
    inner ℝ (complexColumnProbe u j z) (complexFrobeniusAdjoint (complexColumnProbe v k w)) =
      (star z * (u k * (star w * v j))).re := by
  rw [complexColumnProbe_inner]
  change (star z * ∑ a, u a * star (if a = k then w * star (v j) else 0)).re = _
  simp only [apply_ite star, star_mul, star_star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  ring

theorem complex_skew_basis_probe_covariance {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (b : OrthonormalBasis β ℝ (complexSkewSpace ι))
    (u v : ι → ℂ) (j k : ι) (z w : ℂ) :
    (∑ s, (star z * ∑ a, u a * (b s).val (a,j)).re *
      (star w * ∑ a, v a * (b s).val (a,k)).re) =
      ((if j = k then (star z * ∑ a, u a * (w * star (v a))).re else 0) -
        (star z * (u k * (star w * v j))).re) / 2 := by
  have h := complex_skew_basis_covariance b (complexColumnProbe u j z) (complexColumnProbe v k w)
  rw [complex_skew_projection_covariance, complexColumnProbe_cross,
    complexColumnProbe_adjoint_cross] at h
  simpa only [complexColumnProbe_inner] using h


theorem complex_skew_basis_probe_square {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (b : OrthonormalBasis β ℝ (complexSkewSpace ι))
    (u : ι → ℂ) (j : ι) (z : ℂ) :
    (∑ s, ((star z * ∑ a, u a * (b s).val (a,j)).re) ^ 2) =
      (‖z‖ ^ 2 * (∑ a, ‖u a‖ ^ 2) - ((star z * u j) ^ 2).re) / 2 := by
  have h := complex_skew_basis_probe_covariance b u u j j z z
  have hs : (star z * ∑ a, u a * (z * star (u a))).re =
      ‖z‖ ^ 2 * (∑ a, ‖u a‖ ^ 2) := by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hc : star z * (u j * (star z * u j)) = (star z * u j) ^ 2 := by ring
  simpa only [ite_true, hs, hc, ← pow_two] using h


theorem complex_skew_basis_angle_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (b : OrthonormalBasis β ℝ (complexSkewSpace ι)) (u : ι → ℂ) (j : ι) :
    (∑ s, ((star (u j) * ∑ a, u a * (b s).val (a,j)).re) ^ 2) =
      ‖u j‖ ^ 2 * ((∑ a, ‖u a‖ ^ 2) - ‖u j‖ ^ 2) / 2 := by
  have h := complex_skew_basis_probe_square b u j (u j)
  have hc : ((star (u j) * u j) ^ 2).re = (‖u j‖ ^ 2) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hc] at h
  convert h using 1; ring

theorem complex_skew_basis_norm_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (b : OrthonormalBasis β ℝ (complexSkewSpace ι)) (u : ι → ℂ) (j : ι) :
    (∑ s, ‖∑ a, u a * (b s).val (a,j)‖ ^ 2) = ∑ a, ‖u a‖ ^ 2 := by
  have h1 := complex_skew_basis_probe_square b u j 1
  have hi := complex_skew_basis_probe_square b u j Complex.I
  simp only [star_one, one_mul, norm_one, one_pow] at h1
  have hsplit (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + ((star Complex.I * w).re) ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re]
    ring
  have hcross : ((star Complex.I * u j) ^ 2).re = -((u j) ^ 2).re := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.norm_I, one_pow, one_mul, hcross] at hi
  conv_lhs =>
    arg 2
    ext s
    rw [hsplit]
  rw [Finset.sum_add_distrib]
  rw [h1, hi]
  ring

end TensorStability
