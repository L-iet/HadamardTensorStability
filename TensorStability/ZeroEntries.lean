/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.SecondDifference
public import TensorStability.ComplexStability
public import Mathlib.Analysis.InnerProductSpace.Calculus
@[expose] public section
namespace TensorStability

theorem finite_curve_zero_excludes_local_max {α E : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : α → ℝ → E) (a₀ : α) (v : E) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hC : ∀ a, ContDiffAt ℝ 2 (f a) 0)
    (hf : HasDerivAt (f a₀) v 0) (hz : f a₀ 0 = 0) (hv : v ≠ 0) :
    ¬ IsLocalMax (fun t : ℝ => ∑ a, ‖f a t‖ ^ p) 0 := by
  classical
  let g : ℝ → ℝ := fun t => ∑ a, if f a 0 = 0 then 0 else ‖f a t‖ ^ p
  let h : ℝ → ℝ := fun t => ∑ a, if f a 0 = 0 then ‖f a t‖ ^ p else 0
  have hg : ContDiffAt ℝ 2 g 0 := by
    apply ContDiffAt.sum
    intro a ha
    by_cases hza : f a 0 = 0
    · simpa only [hza, ite_true] using
        (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℝ)) 0)
    · simpa only [hza, ite_false] using
        ((hC a).norm ℝ hza).rpow_const_of_ne (norm_ne_zero_iff.mpr hza)
  have hdecomp (t : ℝ) : g t + h t = ∑ a, ‖f a t‖ ^ p := by
    dsimp only [g,h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hza : f a 0 = 0 <;> simp only [hza, ite_true, ite_false, zero_add, add_zero]
  have hzero : h 0 = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    by_cases hza : f a 0 = 0 <;>
      simp only [hza, ite_true, ite_false, norm_zero, Real.zero_rpow (ne_of_gt hp)]
  have hterm (a : α) (t : ℝ) : 0 ≤ (if f a 0 = 0 then ‖f a t‖ ^ p else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hnon (t : ℝ) : 0 ≤ h t := Finset.sum_nonneg (fun a _ => hterm a t)
  have hselected (t : ℝ) : ‖f a₀ t‖ ^ p ≤ h t := by
    simpa only [hz, ite_true] using
      (Finset.single_le_sum (fun a _ => hterm a t) (Finset.mem_univ a₀))
  apply subquadratic_zero_activation_not_local_max _ g (f a₀) v p hp hp2 hg hf hz hv
  intro t
  have h1 := hdecomp t
  have h2 := hdecomp (-t)
  have h3 := hdecomp 0
  rw [hzero, add_zero] at h3
  have h4 := hselected t
  have h5 := hnon (-t)
  linarith


open scoped Matrix.Norms.Operator

theorem complex_rectangular_exp_entry_contDiffAt {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ) (i : δ) (j : ι) :
    ContDiffAt ℝ 2 (fun t : ℝ => (P * NormedSpace.exp (t • V)) i j) 0 := by
  have he : ContDiffAt ℝ 2 (fun t : ℝ => NormedSpace.exp (t • V)) 0 := by
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) ((0 : ℝ) • V)).contDiffAt.comp 0
      (contDiffAt_id.smul contDiffAt_const)
  have hc (a : ι) : ContDiffAt ℝ 2
      (fun t : ℝ => P i a * NormedSpace.exp (t • V) a j) 0 := by
    exact contDiffAt_const.mul ((complexMatrixEntryCLM a j).contDiff.contDiffAt.comp 0 he)
  simpa only [Matrix.mul_apply] using ContDiffAt.sum (fun a (_ : a ∈ Finset.univ) => hc a)


theorem complex_rectangular_exp_local_max {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hV : V.conjTranspose = -V)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} P) :
    IsLocalMax (fun t : ℝ => complexFramePowerSum (P * NormedSpace.exp (t • V)) p) 0 := by
  let C : ℝ → Matrix δ ι ℂ := fun t => P * NormedSpace.exp (t • V)
  have hc : Continuous C := continuous_matrix (fun i j =>
    continuous_iff_continuousAt.mpr (fun t =>
      (complex_rectangular_exp_entry_deriv P V i j t).continuousAt))
  have hzero : C 0 = P := by simp [C]
  have hm : IsLocalMaxOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = P * P.conjTranspose} (C 0) := by rwa [hzero]
  have hs : Set.univ ⊆ C ⁻¹' {Q | Q * Q.conjTranspose = P * P.conjTranspose} := by
    intro t ht
    exact complex_rectangular_exp_row_gram P V hV t
  exact isLocalMaxOn_univ_iff.mp (hm.comp_continuousOn hs hc.continuousOn (Set.mem_univ 0))

theorem complex_subquadratic_local_max_no_zero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℂ => complexFramePowerSum Q p)
      {Q | Q * Q.conjTranspose = U * U.conjTranspose} U) : ∀ i j, U i j ≠ 0 := by
  intro i j hz
  obtain ⟨k,hk⟩ : ∃ k, U i k ≠ 0 := by
    by_contra hn
    push Not at hn
    have h := hrow i
    simp [hn] at h
  have hkj : k ≠ j := by intro he; subst k; exact hk hz
  let V : Matrix ι ι ℂ := Matrix.single k j 1 - Matrix.single j k 1
  have hV : V.conjTranspose = -V := by
    simp only [V, Matrix.conjTranspose_sub, Matrix.conjTranspose_single, star_one]
    abel
  let C : ℝ → Matrix δ ι ℂ := fun t => U * NormedSpace.exp (t • V)
  have hd : HasDerivAt (fun t : ℝ => C t i j) (U i k) 0 := by
    have h := complex_rectangular_exp_entry_deriv U V i j 0
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
    convert! h using 1
    simp [V, Matrix.mul_apply, Matrix.single, hkj, Ne.symm hkj, mul_ite]
  have hn := finite_curve_zero_excludes_local_max
    (fun (a : δ × ι) (t : ℝ) => C t a.1 a.2) (i,j) (U i k) p hp hp2
    (fun a => complex_rectangular_exp_entry_contDiffAt U V a.1 a.2) hd
    (by simpa [C] using hz) hk
  apply hn
  simpa only [Fintype.sum_prod_type, complexFramePowerSum, C] using
    complex_rectangular_exp_local_max U V p hV hmax


theorem real_rectangular_exp_entry_contDiffAt {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ) (i : δ) (j : ι) :
    ContDiffAt ℝ 2 (fun t : ℝ => (P * NormedSpace.exp (t • V)) i j) 0 := by
  have he : ContDiffAt ℝ 2 (fun t : ℝ => NormedSpace.exp (t • V)) 0 := by
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) ((0 : ℝ) • V)).contDiffAt.comp 0
      (contDiffAt_id.smul contDiffAt_const)
  have hc (a : ι) : ContDiffAt ℝ 2
      (fun t : ℝ => P i a * NormedSpace.exp (t • V) a j) 0 := by
    exact contDiffAt_const.mul ((matrixEntryCLM a j).contDiff.contDiffAt.comp 0 he)
  simpa only [Matrix.mul_apply] using ContDiffAt.sum (fun a (_ : a ∈ Finset.univ) => hc a)


theorem real_rectangular_exp_local_max {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hV : V.transpose = -V)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} P) :
    IsLocalMax (fun t : ℝ => framePowerSum (P * NormedSpace.exp (t • V)) p) 0 := by
  let C : ℝ → Matrix δ ι ℝ := fun t => P * NormedSpace.exp (t • V)
  have hc : Continuous C := continuous_matrix (fun i j =>
    continuous_iff_continuousAt.mpr (fun t =>
      (rectangular_exp_entry_deriv P V i j t).continuousAt))
  have hzero : C 0 = P := by simp [C]
  have hm : IsLocalMaxOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} (C 0) := by rwa [hzero]
  have hs : Set.univ ⊆ C ⁻¹' {Q | Q * Q.transpose = P * P.transpose} := by
    intro t ht
    exact rectangular_exp_row_gram P V hV t
  exact isLocalMaxOn_univ_iff.mp (hm.comp_continuousOn hs hc.continuousOn (Set.mem_univ 0))

theorem real_subquadratic_local_max_no_zero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = U * U.transpose} U) : ∀ i j, U i j ≠ 0 := by
  intro i j hz
  obtain ⟨k,hk⟩ : ∃ k, U i k ≠ 0 := by
    by_contra hn
    push Not at hn
    have h := hrow i
    simp [hn] at h
  have hkj : k ≠ j := by intro he; subst k; exact hk hz
  let V : Matrix ι ι ℝ := Matrix.single k j 1 - Matrix.single j k 1
  have hV : V.transpose = -V := by
    simp only [V, Matrix.transpose_sub, Matrix.transpose_single]
    abel
  let C : ℝ → Matrix δ ι ℝ := fun t => U * NormedSpace.exp (t • V)
  have hd : HasDerivAt (fun t : ℝ => C t i j) (U i k) 0 := by
    have h := rectangular_exp_entry_deriv U V i j 0
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
    convert! h using 1
    simp [V, Matrix.mul_apply, Matrix.single, hkj, Ne.symm hkj, mul_ite]
  have hn := finite_curve_zero_excludes_local_max
    (fun (a : δ × ι) (t : ℝ) => C t a.1 a.2) (i,j) (U i k) p hp hp2
    (fun a => real_rectangular_exp_entry_contDiffAt U V a.1 a.2) hd
    (by simpa [C] using hz) hk
  apply hn
  simpa only [Real.norm_eq_abs, Fintype.sum_prod_type, framePowerSum, C] using
    real_rectangular_exp_local_max U V p hV hmax


end TensorStability
