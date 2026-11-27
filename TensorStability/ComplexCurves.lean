/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.InnerCurvature
public import TensorStability.ExponentialCurves
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

noncomputable def complexMatrixEntryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix ι ι ℂ →L[ℝ] ℂ :=
  ({ toFun := fun X => X i j
     map_add' := by intro X Y; rfl
     map_smul' := by intro c X; rfl } : Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

theorem complex_matrix_exp_curve_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • V)) (NormedSpace.exp (t • V) * V) t := by
  exact hasDerivAt_exp_smul_const V t

theorem complex_rectangular_exp_entry_profile {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℂ) (V B : Matrix ι ι ℂ)
    (i : δ) (j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P * (NormedSpace.exp (s • V) * B)) i j)
      ((P * ((NormedSpace.exp (t • V) * V) * B)) i j) t := by
  have h := (complex_matrix_exp_curve_deriv V t).mul_const B
  have he (a : ι) := ((complexMatrixEntryCLM a j).hasFDerivAt.comp_hasDerivAt t h).const_mul (P i a)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => he a)
  convert! hs using 1

theorem complex_rectangular_exp_entry_deriv {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (i : δ) (j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P * NormedSpace.exp (s • V)) i j)
      (((P * NormedSpace.exp (t • V)) * V) i j) t := by
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using
    complex_rectangular_exp_entry_profile P V 1 i j t

theorem complex_rectangular_exp_entry_second_deriv {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (i : δ) (j : ι) :
    HasDerivAt (fun s : ℝ => ((P * NormedSpace.exp (s • V)) * V) i j)
      ((P * (V * V)) i j) 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_assoc] using
    complex_rectangular_exp_entry_profile P V V i j 0


theorem complex_skew_exp_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hV : V.conjTranspose = -V) (t : ℝ) :
    NormedSpace.exp (t • V) ∈ unitary (Matrix ι ι ℂ) := by
  let A : Matrix ι ι ℂ := t • V
  have hs : (NormedSpace.exp A).conjTranspose = NormedSpace.exp (-A) := by
    rw [← Matrix.exp_conjTranspose]
    congr 1
    simp [A, Matrix.conjTranspose_smul, hV]
  rw [Unitary.mem_iff]
  change (NormedSpace.exp A).conjTranspose * NormedSpace.exp A = 1 ∧
    NormedSpace.exp A * (NormedSpace.exp A).conjTranspose = 1
  rw [hs]
  constructor
  · calc
      _ = NormedSpace.exp (-A + A) :=
        (Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left).symm
      _ = 1 := by simp
  · calc
      _ = NormedSpace.exp (A + -A) :=
        (Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right).symm
      _ = 1 := by simp

theorem complex_rectangular_exp_row_gram {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (hV : V.conjTranspose = -V) (t : ℝ) :
    (P * NormedSpace.exp (t • V)) * (P * NormedSpace.exp (t • V)).conjTranspose =
      P * P.conjTranspose := by
  have he := complex_skew_exp_unitary V hV t
  have hh := (Unitary.mem_iff.mp he).2
  change NormedSpace.exp (t • V) * (NormedSpace.exp (t • V)).conjTranspose = 1 at hh
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (t • V)), hh]
  simp


noncomputable def complexFramePowerSum {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℂ) (p : ℝ) : ℝ := ∑ i, ∑ j, ‖U i j‖ ^ p

theorem complex_matrix_curve_second_derivative {δ ι : Type*} [Fintype δ] [Fintype ι]
    (C C' : ℝ → Matrix δ ι ℂ) (C'' : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hC : ∀ (i : δ) (j : ι) (t : ℝ), HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ (i : δ) (j : ι), HasDerivAt (fun s => C' s i j) (C'' i j) 0) :
    HasDerivAt (deriv (fun t => complexFramePowerSum (C t) p))
      (∑ i : δ, ∑ j : ι, (p * ‖C 0 i j‖ ^ (p-2) *
        (‖C' 0 i j‖ ^ 2 + (star (C 0 i j) * (C'' i j) : ℂ).re) +
        p * (p-2) * ‖C 0 i j‖ ^ (p-4) * ((star (C 0 i j) * (C' 0 i j) : ℂ).re) ^ 2)) 0 := by
  classical
  have he : deriv (fun t => complexFramePowerSum (C t) p) =
      fun t => ∑ i, ∑ j, deriv (fun s => ‖C s i j‖ ^ p) t := by
    funext t
    have hentry (i : δ) (j : ι) := inner_curve_norm_first_derivative
      (fun s => C s i j) (C' t i j) p (by linarith) t (hC i j t)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    have hd := hsum.deriv
    change deriv (fun t => complexFramePowerSum (C t) p) t = _ at hd
    rw [hd]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact (hentry i j).deriv.symm
  rw [he]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      complex_curve_norm_second_derivative (fun t => C t i j) (fun t => C' t i j)
        (C'' i j) p hp (hC i j) (hC' i j)))


open scoped Topology

theorem complex_matrix_curve_second_derivative_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    (C C' : ℝ → Matrix δ ι ℂ) (C'' : Matrix δ ι ℂ) (p : ℝ)
    (hz : ∀ i j, C 0 i j ≠ 0)
    (hC : ∀ (i : δ) (j : ι) (t : ℝ), HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hC' : ∀ (i : δ) (j : ι), HasDerivAt (fun s => C' s i j) (C'' i j) 0) :
    HasDerivAt (deriv (fun t => complexFramePowerSum (C t) p))
      (∑ i : δ, ∑ j : ι, (p * ‖C 0 i j‖ ^ (p-2) *
        (‖C' 0 i j‖ ^ 2 + (star (C 0 i j) * (C'' i j) : ℂ).re) +
        p * (p-2) * ‖C 0 i j‖ ^ (p-4) * ((star (C 0 i j) * (C' 0 i j) : ℂ).re) ^ 2)) 0 := by
  classical
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, C t i j ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact (hC i j 0).continuousAt.eventually_ne (hz i j)
  have he : deriv (fun t => complexFramePowerSum (C t) p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i, ∑ j, deriv (fun s => ‖C s i j‖ ^ p) t := by
    filter_upwards [hn] with t ht
    have hentry (i : δ) (j : ι) := inner_curve_norm_first_derivative_nonzero
      (fun s => C s i j) (C' t i j) p t (hC i j t) (ht i j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
    have hd := hsum.deriv
    change deriv (fun t => complexFramePowerSum (C t) p) t = _ at hd
    rw [hd]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact (hentry i j).deriv.symm
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      complex_curve_norm_second_derivative_nonzero (fun t => C t i j) (fun t => C' t i j)
        (C'' i j) p (hz i j) (hC i j) (hC' i j)))
  exact h.congr_of_eventuallyEq he


theorem complex_rectangular_exponential_curvature {δ ι : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hp : 2 < p) :
    HasDerivAt (deriv (fun t : ℝ => complexFramePowerSum (P * NormedSpace.exp (t • V)) p))
      (∑ i : δ, ∑ j : ι, (p * ‖P i j‖ ^ (p-2) *
        (‖(P * V) i j‖ ^ 2 + (star (P i j) * (P * (V * V)) i j).re) +
        p * (p-2) * ‖P i j‖ ^ (p-4) * ((star (P i j) * (P * V) i j).re) ^ 2)) 0 := by
  have h := complex_matrix_curve_second_derivative
    (fun t : ℝ => P * NormedSpace.exp (t • V))
    (fun t : ℝ => (P * NormedSpace.exp (t • V)) * V) (P * (V * V)) p hp
    (fun i j t => complex_rectangular_exp_entry_deriv P V i j t)
    (fun i j => complex_rectangular_exp_entry_second_deriv P V i j)
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using h

theorem complex_rectangular_exponential_curvature_nonzero {δ ι : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] (P : Matrix δ ι ℂ) (V : Matrix ι ι ℂ)
    (p : ℝ) (hz : ∀ i j, P i j ≠ 0) :
    HasDerivAt (deriv (fun t : ℝ => complexFramePowerSum (P * NormedSpace.exp (t • V)) p))
      (∑ i : δ, ∑ j : ι, (p * ‖P i j‖ ^ (p-2) *
        (‖(P * V) i j‖ ^ 2 + (star (P i j) * (P * (V * V)) i j).re) +
        p * (p-2) * ‖P i j‖ ^ (p-4) * ((star (P i j) * (P * V) i j).re) ^ 2)) 0 := by
  have h := complex_matrix_curve_second_derivative_nonzero
    (fun t : ℝ => P * NormedSpace.exp (t • V))
    (fun t : ℝ => (P * NormedSpace.exp (t • V)) * V) (P * (V * V)) p (by simpa using hz)
    (fun i j t => complex_rectangular_exp_entry_deriv P V i j t)
    (fun i j => complex_rectangular_exp_entry_second_deriv P V i j)
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using h

end TensorStability
