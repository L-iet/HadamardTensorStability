/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexTrace
public import TensorStability.RealStability
@[expose] public section
namespace TensorStability

theorem complex_framePowerSum_pos {δ ι : Type*} [Fintype δ] [Nonempty δ] [Fintype ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    0 < complexFramePowerSum U p := by
  have h := framePowerSum_pos (Matrix.of (fun i j => ‖U i j‖)) p hrow
  simpa only [framePowerSum, complexFramePowerSum, Matrix.of_apply, abs_norm] using h

theorem complex_rectangular_strict_moment_comparison {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ¬ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    complexFramePowerSum U (p-2) < (Fintype.card ι : ℝ) * complexFramePowerSum U p := by
  have h := rectangular_strict_moment_comparison (Matrix.of (fun i j => ‖U i j‖)) p hp hrow hflat
  simpa only [framePowerSum, complexFramePowerSum, Matrix.of_apply, abs_norm] using h

noncomputable def complexFrameTensorPower {δ ι : Type*} (P : Matrix δ ι ℂ) (k : ℕ) :
    Matrix (Fin k → δ) (Fin k → ι) ℂ := fun a b => ∏ r, P (a r) (b r)

theorem complexFrameTensorPower_energy {δ ι : Type*} [Fintype δ] [Fintype ι]
    (P : Matrix δ ι ℂ) (k : ℕ) (p : ℝ) :
    complexFramePowerSum (complexFrameTensorPower P k) p = (complexFramePowerSum P p) ^ k := by
  have hr (a : Fin k → δ) (b : Fin k → ι) :
      ‖complexFrameTensorPower P k a b‖ ^ p = ∏ r, ‖P (a r) (b r)‖ ^ p := by
    simp only [complexFrameTensorPower, norm_prod]
    exact (Real.finsetProd_rpow Finset.univ (fun r => ‖P (a r) (b r)‖)
      (fun r _ => norm_nonneg _) p).symm
  change (∑ a : Fin k → δ, ∑ b : Fin k → ι, _) = _
  simp_rw [hr]
  have hb (a : Fin k → δ) := (Fintype.prod_sum
    (fun (r : Fin k) (j : ι) => ‖P (a r) j‖ ^ p)).symm
  simp_rw [hb]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : δ) => ∑ j, ‖P i j‖ ^ p)]
  simp [complexFramePowerSum]

theorem complexFrameTensorPower_row_norm {δ ι : Type*} [Fintype ι]
    (P : Matrix δ ι ℂ) (hrow : ∀ i, (∑ j, ‖P i j‖ ^ 2) = 1)
    (k : ℕ) (a : Fin k → δ) :
    (∑ b : Fin k → ι, ‖complexFrameTensorPower P k a b‖ ^ 2) = 1 := by
  simp only [complexFrameTensorPower, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (r : Fin k) (j : ι) => ‖P (a r) j‖ ^ 2)]
  simp [hrow]


theorem complex_mul_star_self_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.star_def, Complex.mul_re]

theorem complex_flat_frame_global_minimum {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U Q : Matrix δ ι ℂ) (p : ℝ) (hp : 2 ≤ p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ))
    (hgram : Q * Q.conjTranspose = U * U.conjTranspose) :
    complexFramePowerSum U p ≤ complexFramePowerSum Q p := by
  have hQrow (i : δ) : (∑ j, ‖Q i j‖ ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix δ δ ℂ => (M i i).re) hgram
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      complex_mul_star_self_re] at h
    exact h.trans (hrow i)
  apply Finset.sum_le_sum
  intro i hi
  have he := flat_row_energy (Matrix.of (fun i j => ‖U i j‖)) p hflat i
  have hb := row_power_energy_lower_bound (fun j => ‖Q i j‖) p hp (hQrow i)
  simp only [Matrix.of_apply, abs_norm] at he hb
  rw [he]
  exact hb

theorem complexFrameTensorPower_flat {δ ι : Type*} [Fintype ι]
    (U : Matrix δ ι ℂ) (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ))
    (k : ℕ) (a : Fin k → δ) (b : Fin k → ι) :
    ‖complexFrameTensorPower U k a b‖ ^ 2 = 1 / (Fintype.card (Fin k → ι) : ℝ) := by
  simp only [complexFrameTensorPower, norm_prod, ← Finset.prod_pow, hflat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, div_pow, one_pow]

theorem complex_flat_frame_tensor_stable_minimum {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 ≤ p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ) :
    IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k) := by
  classical
  have hm : IsMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k) := by
    intro Q hQ
    exact complex_flat_frame_global_minimum (complexFrameTensorPower U k) Q p hp
      (complexFrameTensorPower_row_norm U hrow k) (complexFrameTensorPower_flat U hflat k) hQ
  exact hm.isLocalMinOn


open scoped Topology Matrix.Norms.Operator

theorem complex_rectangular_exp_local_min {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hV : V.conjTranspose = -V)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} P) :
    IsLocalMin (fun t : ℝ => complexFramePowerSum (P * NormedSpace.exp (t • V)) p) 0 := by
  let C : ℝ → Matrix δ ι ℂ := fun t => P * NormedSpace.exp (t • V)
  have hc : Continuous C := continuous_matrix (fun i j =>
    continuous_iff_continuousAt.mpr (fun t =>
      (complex_rectangular_exp_entry_deriv P V i j t).continuousAt))
  have hzero : C 0 = P := by simp [C]
  have hm : IsLocalMinOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} (C 0) := by rwa [hzero]
  have hs : Set.univ ⊆ C ⁻¹' {Q | Q * Q.conjTranspose = P * P.conjTranspose} := by
    intro t ht
    exact complex_rectangular_exp_row_gram P V hV t
  exact isLocalMinOn_univ_iff.mp (hm.comp_continuousOn hs hc.continuousOn (Set.mem_univ 0))



theorem complex_local_min_rotation_curvature_nonneg {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hp : 2 < p) (hV : V.conjTranspose = -V)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} P) :
    0 ≤ deriv (deriv (fun t : ℝ => complexFramePowerSum
      (P * NormedSpace.exp (t • V)) p)) 0 := by
  have hm := complex_rectangular_exp_local_min P V p hV hmin
  have hd (t : ℝ) : DifferentiableAt ℝ
      (fun s : ℝ => complexFramePowerSum (P * NormedSpace.exp (s • V)) p) t := by
    have he (i : δ) (j : ι) := inner_curve_norm_first_derivative
      (fun s => (P * NormedSpace.exp (s • V)) i j)
      (((P * NormedSpace.exp (t • V)) * V) i j) p (by linarith) t
      (complex_rectangular_exp_entry_deriv P V i j t)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))).differentiableAt
  have hs := complex_rectangular_exponential_curvature P V p hp
  rw [hs.deriv]
  exact local_min_second_derivative_nonneg _ _ hm (Filter.Eventually.of_forall hd) hs

theorem complex_local_min_trace_test {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : 2 < p) (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = U * U.conjTranspose} U) :
    (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p ≤
      p * complexFramePowerSum U (p-2) := by
  let B := stdOrthonormalBasis ℝ (complexSkewSpace ι)
  have hskew (s : Fin (Module.finrank ℝ (complexSkewSpace ι))) :
      (complexSkewBasisMatrix B s).conjTranspose = -(complexSkewBasisMatrix B s) := by
    apply Matrix.ext
    intro i j
    change star ((B s).val (j,i)) = -(B s).val (i,j)
    rw [(B s).property i j]
    simp
  have hn := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) =>
    complex_local_min_rotation_curvature_nonneg U (complexSkewBasisMatrix B s) p hp (hskew s) hmin)
  rw [complex_exponential_tangent_trace B U p hp hrow] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by linarith : 0 < p/2)).mp hn)


theorem complex_tensor_local_min_trace_polynomial {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (k : ℕ)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k)) :
    (2*(Fintype.card ι : ℝ) ^ k + p - 2) * (complexFramePowerSum U p) ^ k ≤
      p * (complexFramePowerSum U (p-2)) ^ k := by
  have h := complex_local_min_trace_test (complexFrameTensorPower U k) p hp
    (complexFrameTensorPower_row_norm U hrow k) hmin
  simpa only [complexFrameTensorPower_energy, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

theorem complex_normalized_trace_inequality (n q r p : ℝ) (k : ℕ)
    (hn : 0 < n) (hq : 0 < q)
    (h : (2*n ^ k + p - 2) * q ^ k ≤ p * r ^ k) :
    2 + (p-2) / n ^ k ≤ p * (r / (n*q)) ^ k := by
  rw [div_pow, mul_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mpr
  convert h using 1; field_simp; ring

theorem complex_tensor_local_min_trace_test {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (k : ℕ)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
      (complexFrameTensorPower U k)) :
    2 + (p-2) / (Fintype.card ι : ℝ) ^ k ≤
      p * (complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)) ^ k := by
  exact complex_normalized_trace_inequality _ _ _ _ k
    (by exact_mod_cast Fintype.card_pos) (complex_framePowerSum_pos U p hrow)
    (complex_tensor_local_min_trace_polynomial U p hp hrow k hmin)

theorem complex_tensor_stable_minimum_is_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hstable : ∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k)) :
    ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  by_contra hflat
  let n : ℝ := Fintype.card ι
  let ρ := complexFramePowerSum U (p-2) / (n * complexFramePowerSum U p)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < complexFramePowerSum U p := complex_framePowerSum_pos U p hrow
  have hρ : ρ < 1 := (div_lt_one (mul_pos hn hq)).mpr
    (complex_rectangular_strict_moment_comparison U p hp hrow hflat)
  have hone := complex_trace_forces_ratio_one hp hρ.le hn
    (fun k hk => complex_tensor_local_min_trace_test U p hp hrow k (hstable k hk))
  exact (ne_of_lt hρ) hone

theorem complex_tensor_stable_minimum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℂ => complexFramePowerSum Q p)
        {Q | Q * Q.conjTranspose = complexFrameTensorPower U k * (complexFrameTensorPower U k).conjTranspose}
        (complexFrameTensorPower U k)) ↔
      ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · exact complex_tensor_stable_minimum_is_flat U p hp hrow
  · intro hflat k hk
    exact complex_flat_frame_tensor_stable_minimum U p hp.le hrow hflat k

end TensorStability
