/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RealNonzeroCurvature
@[expose] public section
namespace TensorStability
open scoped Topology Matrix.Norms.Operator
theorem real_local_max_rotation_curvature_nonpos {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (P : Matrix δ ι ℝ) (V : Matrix ι ι ℝ)
    (p : ℝ) (hV : V.transpose = -V) (hz : ∀ i j, P i j ≠ 0)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = P * P.transpose} P) :
    deriv (deriv (fun t : ℝ => framePowerSum
      (P * NormedSpace.exp (t • V)) p)) 0 ≤ 0 := by
  have hm := real_rectangular_exp_local_max P V p hV hmax
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, (P * NormedSpace.exp (t • V)) i j ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have h := (rectangular_exp_entry_deriv P V i j 0).continuousAt.eventually_ne
      (by simpa using hz i j)
    exact h
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ
      (fun s : ℝ => framePowerSum (P * NormedSpace.exp (s • V)) p) t := by
    filter_upwards [hn] with t ht
    have he (i : δ) (j : ι) := real_curve_power_first_derivative_nonzero
      (fun s => (P * NormedSpace.exp (s • V)) i j)
      (((P * NormedSpace.exp (t • V)) * V) i j) p t
      (rectangular_exp_entry_deriv P V i j t) (ht i j)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))).differentiableAt
  have hs := real_rectangular_exponential_curvature_nonzero P V p hz hV
  rw [hs.deriv]
  exact local_max_second_derivative_nonpos _ _ hm hd hs


theorem real_subquadratic_local_max_trace_test {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ)
    (p : ℝ) (hp : 0 < p) (hp2 : p < 2) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hmax : IsLocalMaxOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = U * U.transpose} U) :
    (p-1) * framePowerSum U (p-2) ≤
      ((Fintype.card ι : ℝ)+p-2) * framePowerSum U p := by
  have hz := real_subquadratic_local_max_no_zero U p hp hp2 hrow hmax
  let K (a b : ι) : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hk (a b : ι) : (K a b).transpose = -(K a b) := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_single]
    abel
  have hn := Finset.sum_nonpos (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_nonpos (fun b (_ : b ∈ Finset.univ) =>
      real_local_max_rotation_curvature_nonpos U (K a b) p (hk a b) hz hmax))
  dsimp only [K] at hn
  rw [real_rectangular_ordered_rotation_curvature_nonzero U p (ne_of_gt hp) hz hrow] at hn
  apply sub_nonpos.mp
  by_contra hh
  have hpos := mul_pos (by linarith : 0 < 2*p) (lt_of_not_ge hh)
  linarith

theorem frameTensorPower_row_norm {δ ι : Type*} [Fintype ι]
    (P : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, P i j ^ 2) = 1)
    (k : ℕ) (a : Fin k → δ) :
    (∑ b : Fin k → ι, frameTensorPower P k a b ^ 2) = 1 := by
  simp_rw [pow_two]
  rw [frameTensorPower_row_gram]
  simp_rw [← pow_two, hrow]
  simp

theorem real_subquadratic_tensor_trace_polynomial {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ)
    (hmax : IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    (p-1) * (framePowerSum U (p-2)) ^ k ≤
      ((Fintype.card ι : ℝ) ^ k + p - 2) * (framePowerSum U p) ^ k := by
  have h := real_subquadratic_local_max_trace_test (frameTensorPower U k) p hp hp2
    (frameTensorPower_row_norm U hrow k) hmax
  have he (s : ℝ) : framePowerSum (frameTensorPower U k) s = (framePowerSum U s)^k :=
    frameTensorPower_energy U k s
  simpa only [he, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

theorem real_normalized_upper_trace_inequality (n q r p : ℝ) (k : ℕ)
    (hn : 0 < n) (hq : 0 < q)
    (h : (p-1) * r ^ k ≤ (n ^ k + p - 2) * q ^ k) :
    (p-1) * (r / (n*q)) ^ k ≤ 1 + (p-2) / n ^ k := by
  rw [div_pow, mul_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mpr
  convert h using 1; field_simp; ring

theorem real_subquadratic_tensor_trace_test {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ)
    (hmax : IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    (p-1) * (framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)) ^ k ≤
      1 + (p-2) / (Fintype.card ι : ℝ) ^ k := by
  exact real_normalized_upper_trace_inequality _ _ _ _ k
    (by exact_mod_cast Fintype.card_pos) (framePowerSum_pos U p hrow)
    (real_subquadratic_tensor_trace_polynomial U p hp hp2 hrow k hmax)

theorem real_tensor_stable_maximum_is_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hstable : ∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) :
    ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hz1 := real_subquadratic_local_max_no_zero (frameTensorPower U 1) p hp0 hp2
    (frameTensorPower_row_norm U hrow 1) (hstable 1 (by decide))
  have hz : ∀ i j, U i j ≠ 0 := by
    intro i j
    simpa [frameTensorPower, Fin.prod_univ_succ] using hz1 (fun _ => i) (fun _ => j)
  have hρ := real_moment_ratio_subquadratic U p hp0 hp2 hrow hz
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hone := real_subquadratic_trace_forces_ratio_one hp hp2 hρ.2.1 hn
    (fun k hk => real_subquadratic_tensor_trace_test U p hp0 hp2 hrow k (hstable k hk))
  exact hρ.2.2.mp hone

theorem real_tensor_stable_maximum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∀ k : ℕ, 0 < k →
      IsLocalMaxOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · exact real_tensor_stable_maximum_is_flat U p hp hp2 hrow
  · intro hflat k hk
    exact real_flat_frame_tensor_stable_maximum U p (by linarith) hp2.le hrow hflat k


theorem real_trace_positive_rotation_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 < p)
    (hz : ∀ i j, U i j ≠ 0) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hgap : ((Fintype.card ι : ℝ)+p-2) * framePowerSum U p <
      (p-1) * framePowerSum U (p-2)) :
    ∃ a b : ι, a ≠ b ∧ 0 < deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 := by
  have hs := real_rectangular_ordered_rotation_curvature_nonzero U p (ne_of_gt hp) hz hrow
  have hpos : 0 < (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0) := by
    rw [hs]
    exact mul_pos (by linarith) (sub_pos.mpr hgap)
  have hex : ∃ a b : ι, 0 < deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 := by
    by_contra hn
    push Not at hn
    have hnon := Finset.sum_nonpos (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonpos (fun b (_ : b ∈ Finset.univ) => hn a b))
    linarith
  obtain ⟨a,b,hab⟩ := hex
  refine ⟨a,b,?_,hab⟩
  intro he
  subst b
  simp at hab

theorem real_subquadratic_finite_positive_rotation {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (hz : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ a b : Fin k → ι, a ≠ b ∧
      0 < deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp
          (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 := by
  let n : ℝ := Fintype.card ι
  let q := framePowerSum U p
  let r := framePowerSum U (p-2)
  let ρ := r/(n*q)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := framePowerSum_pos U p hrow
  have hρ : 1 < ρ := (one_lt_div (mul_pos hn hq)).mpr
    (real_rectangular_subquadratic_moment_comparison U p hp2 hrow hz hflat)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(p-1)) hρ
  have hth : 1 < 1/(p-1) := (one_lt_div (by linarith : 0 < p-1)).mpr (by linarith)
  have hkpos : 0 < k := by
    by_contra hh
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hh
    rw [hk0, pow_zero] at hk
    linarith
  have hlarge : 1 < (p-1)*ρ^k := by
    have h := (div_lt_iff₀ (by linarith : 0 < p-1)).mp hk
    nlinarith
  have hraw : n^k * q^k < (p-1)*r^k := by
    change 1 < (p-1)*(r/(n*q))^k at hlarge
    rw [div_pow, mul_pow, ← mul_div_assoc] at hlarge
    exact (one_lt_div (mul_pos (pow_pos hn k) (pow_pos hq k))).mp hlarge
  have hgap : (n^k+p-2)*q^k < (p-1)*r^k := by
    have hlt : (n^k+p-2)*q^k < n^k*q^k := mul_lt_mul_of_pos_right (by linarith) (pow_pos hq k)
    exact hlt.trans hraw
  have hzW : ∀ a b, frameTensorPower U k a b ≠ 0 := by
    intro a b
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hz (a r) (b r))
  refine ⟨k,hkpos,?_⟩
  apply real_trace_positive_rotation_nonzero (frameTensorPower U k) p (by linarith) hzW
    (frameTensorPower_row_norm U hrow k)
  simpa only [n,q,r,framePowerSum,frameTensorPower_energy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hgap


theorem real_subquadratic_finite_positive_direction {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (hz : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧
      0 < deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower U k * NormedSpace.exp (t • X)) p)) 0 := by
  obtain ⟨k,hk,a,b,hab,hpos⟩ := real_subquadratic_finite_positive_rotation U p hp hp2 hrow hz hflat
  let X : Matrix (Fin k → ι) (Fin k → ι) ℝ := Matrix.single a b 1 - Matrix.single b a 1
  refine ⟨k,hk,X,?_,?_,hpos⟩
  · intro hx
    have h := congrArg (fun M : Matrix (Fin k → ι) (Fin k → ι) ℝ => M a b) hx
    simp [X, Matrix.single, hab, Ne.symm hab] at h
  · simp only [X, Matrix.transpose_sub, Matrix.transpose_single]
    abel

end TensorStability
