/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RectangularFactored
public import TensorStability.QuarticQuantitative
public import TensorStability.OptimalEnergy
public import TensorStability.ExactWitnesses
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
@[expose] public section
namespace TensorStability
open scoped Kronecker

theorem scalar_quartic_perturbation_lower (u d a ε : ℝ)
    (hu : |u| ≤ 1) (hd : |d| ≤ ε) (hε : 0 ≤ ε) (ha : a ≤ u ^ 2) :
    4 * u ^ 3 * d + (6*a - 4*ε) * d ^ 2 ≤ (u+d) ^ 4 - u ^ 4 := by
  have hab : |u*d| ≤ ε := by
    rw [abs_mul]
    calc
      _ ≤ 1 * ε := mul_le_mul hu hd (abs_nonneg d) (by norm_num)
      _ = ε := one_mul ε
  have hlow : -ε ≤ u*d := (neg_le_neg hab).trans (neg_abs_le _)
  have hquad := mul_le_mul_of_nonneg_right ha (sq_nonneg d)
  have hcubic : -ε * d ^ 2 ≤ u * d ^ 3 := by
    calc
      _ ≤ (u*d) * d ^ 2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg d)
      _ = _ := by ring
  nlinarith [sq_nonneg (d ^ 2)]

theorem finite_quartic_perturbation_lower {ι : Type*} (s : Finset ι)
    (u d : ι → ℝ) (a m ε : ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hd : ∀ i ∈ s, |d i| ≤ ε) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ s, a ≤ u i ^ 2)
    (hlinear : -2*m*(∑ i ∈ s, d i ^ 2) ≤ 4*(∑ i ∈ s, u i ^ 3 * d i)) :
    (6*a - 2*m - 4*ε) * (∑ i ∈ s, d i ^ 2) ≤
      (∑ i ∈ s, (u i + d i) ^ 4) - (∑ i ∈ s, u i ^ 4) := by
  have h := Finset.sum_le_sum (fun i hi => scalar_quartic_perturbation_lower
    (u i) (d i) a ε (hu i hi) (hd i hi) hε (ha i hi))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  have he : (∑ i ∈ s, 4 * u i ^ 3 * d i) = 4 * (∑ i ∈ s, u i ^ 3 * d i) := by
    simp only [Finset.mul_sum,mul_assoc]
  rw [he] at h
  nlinarith

theorem orthogonal_quartic_linear_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q M : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (hQ : Q * Q.transpose = 1)
    (hM : M.transpose = M) (hW : Matrix.of (fun i j => U i j ^ 3) = U * M) :
    4 * (∑ i, ∑ j, U i j ^ 3 * (Q i j - U i j)) = -2 * tangentContraction M (Q-U) := by
  let D := Q-U
  have hUc : U.transpose * U = 1 := mul_eq_one_comm.mp hU
  have hQc : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hg : D.transpose * D + U.transpose * D + D.transpose * U = 0 := by
    calc
      _ = Q.transpose * Q - U.transpose * U := by
        dsimp [D]
        simp only [Matrix.transpose_sub]
        noncomm_ring
      _ = 0 := by rw [hQc,hUc]; abel
  have ht := congrArg (fun N : Matrix ι ι ℝ => (M*N).trace) hg
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_zero, Matrix.trace_zero] at ht
  have hk : (U.transpose * D - D.transpose * U).transpose = -(U.transpose * D - D.transpose * U) := by
    simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose]
    abel
  have hs := symmetric_skew_trace_zero M (U.transpose * D - D.transpose * U) hM hk
  simp only [Matrix.mul_sub,Matrix.trace_sub] at hs
  have hl : (∑ i, ∑ j, U i j ^ 3 * (Q i j-U i j)) =
      ((Matrix.of (fun i j => U i j ^ 3)).transpose * D).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    change (∑ i, ∑ j, U i j ^ 3 * D i j) = ∑ j, ∑ i, U i j ^ 3 * D i j
    exact Finset.sum_comm
  rw [hW, Matrix.transpose_mul, hM, Matrix.mul_assoc] at hl
  change 4 * _ = -2 * (M * (D.transpose * D)).trace
  linarith

theorem matrix_quartic_perturbation_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q M : Matrix ι ι ℝ) (a m ε : ℝ)
    (hU : U * U.transpose = 1) (hQ : Q * Q.transpose = 1)
    (hM : M.transpose = M) (hW : Matrix.of (fun i j => U i j ^ 3) = U * M)
    (hu : ∀ i j, |U i j| ≤ 1) (hd : ∀ i j, |Q i j - U i j| ≤ ε) (hε : 0 ≤ ε)
    (ha : ∀ i j, a ≤ U i j ^ 2)
    (hS : tangentContraction M (Q-U) ≤ m * (∑ i, ∑ j, (Q i j-U i j) ^ 2)) :
    (6*a - 2*m - 4*ε) * (∑ i, ∑ j, (Q i j-U i j) ^ 2) ≤
      framePowerSum Q 4 - framePowerSum U 4 := by
  have hl := orthogonal_quartic_linear_identity U Q M hU hQ hM hW
  have hh := finite_quartic_perturbation_lower Finset.univ
    (fun x : ι × ι => U x.1 x.2) (fun x : ι × ι => Q x.1 x.2-U x.1 x.2) a m ε
    (fun x _ => hu x.1 x.2) (fun x _ => hd x.1 x.2) hε (fun x _ => ha x.1 x.2)
    (by simp only [Fintype.sum_prod_type]; linarith)
  simp only [Fintype.sum_prod_type] at hh
  rw [framePowerSum_four_eq_sum Q,framePowerSum_four_eq_sum U]
  simpa only [add_sub_cancel] using hh

theorem matrix_square_distance_pos {ι : Type*} [Fintype ι]
    (U Q : Matrix ι ι ℝ) (hne : Q ≠ U) : 0 < ∑ i, ∑ j, (Q i j-U i j) ^ 2 := by
  have hex : ∃ i j, Q i j ≠ U i j := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hex
  have hj : 0 < ∑ j, (Q i j-U i j) ^ 2 :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => sq_nonneg _)).mpr
      ⟨j,Finset.mem_univ j,sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩
  exact (Finset.sum_pos_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))).mpr
    ⟨i,Finset.mem_univ i,hj⟩

open scoped Topology in
theorem quartic_strict_local_minimum_of_quadratic_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U M : Matrix ι ι ℝ) (a m : ℝ) (hU : U * U.transpose = 1)
    (hM : M.transpose = M) (hW : Matrix.of (fun i j => U i j ^ 3) = U * M)
    (hu : ∀ i j, |U i j| ≤ 1) (ha : ∀ i j, a ≤ U i j ^ 2)
    (hS : ∀ D : Matrix ι ι ℝ, tangentContraction M D ≤ m * (∑ i, ∑ j, D i j ^ 2))
    (hgap : m < 3*a) :
    ∀ᶠ Q : Matrix ι ι ℝ in 𝓝 U, Q * Q.transpose = 1 → Q ≠ U → framePowerSum U 4 < framePowerSum Q 4 := by
  let ε := (3*a-m)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he (i j : ι) : ∀ᶠ Q : Matrix ι ι ℝ in 𝓝 U, |Q i j-U i j| < ε := by
    have hc0 : Continuous (fun Q : Matrix ι ι ℝ => Q i j) := continuous_id.matrix_elem i j
    have hc : ContinuousAt (fun Q : Matrix ι ι ℝ => |Q i j-U i j|) U :=
      (hc0.sub continuous_const).abs.continuousAt
    exact hc.eventually_lt continuousAt_const (by simpa using hε)
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => he i j))
  filter_upwards [hall] with Q hQ hgram hne
  have hl := matrix_quartic_perturbation_lower U Q M a m ε hU hgram hM hW hu
    (fun i j => (hQ i j).le) hε.le ha (hS (Q-U))
  have hpos := matrix_square_distance_pos U Q hne
  have hc : 0 < 6*a - 2*m - 4*ε := by dsimp [ε]; linarith
  have hp := mul_pos hc hpos
  linarith


theorem block_quadratic_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x : ι × κ → ℝ) (c d : ℝ) :
    (∑ a, ∑ b, ((if a = b then c else 0) - (if a.2 = b.2 then d else 0)) * x b * x a) =
      c * (∑ a, x a ^ 2) - d * (∑ q, (∑ i, x (i,q)) ^ 2) := by
  have hd (a : ι × κ) : (∑ b, (if a = b then c else 0) * x b * x a) = c * x a ^ 2 := by
    simp [ite_mul,eq_comm,pow_two,mul_assoc]
  have hb (a : ι × κ) : (∑ b, (if a.2 = b.2 then d else 0) * x b * x a) =
      d * (∑ j, x (j,a.2)) * x a := by
    simp only [Fintype.sum_prod_type]
    simp [ite_mul,← Finset.mul_sum,← Finset.sum_mul]
  simp_rw [sub_mul,Finset.sum_sub_distrib,hd,hb]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp only [pow_two,mul_assoc]
  rw [← Finset.mul_sum]

theorem tangentContraction_row_quadratic {ι : Type*} [Fintype ι]
    (M D : Matrix ι ι ℝ) :
    tangentContraction M D = ∑ r, ∑ a, ∑ b, M a b * D r b * D r a := by
  unfold tangentContraction
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,mul_assoc]
  calc
    _ = ∑ a, ∑ r, ∑ b, M a b * (D r b * D r a) := by
      apply Finset.sum_congr rfl; intro a ha; exact Finset.sum_comm
    _ = _ := by rw [Finset.sum_comm]

theorem block_contraction_upper_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (D : Matrix (ι × κ) (ι × κ) ℝ) (c d : ℝ) (hd : 0 ≤ d) :
    tangentContraction (Matrix.of (fun a b => (if a = b then c else 0) - (if a.2 = b.2 then d else 0))) D ≤
      c * (∑ r, ∑ a, D r a ^ 2) := by
  rw [tangentContraction_row_quadratic]
  simp only [Matrix.of_apply]
  have h (r : ι × κ) := block_quadratic_form (D r) c d
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have hn : 0 ≤ ∑ r : ι × κ, d * (∑ q : κ, (∑ i : ι, D r (i,q)) ^ 2) :=
    Finset.sum_nonneg (fun r _ => mul_nonneg hd (Finset.sum_nonneg (fun q _ => sq_nonneg _)))
  linarith


theorem quartic_moment_matrix {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) :
    powerMomentMatrix U 4 = U.transpose * entryCube U := by
  unfold powerMomentMatrix entryCube
  congr 1
  ext i j
  norm_num only [show (4 : ℝ)-2=2 from by norm_num,Real.rpow_two,sq_abs,Matrix.of_apply]
  ring

theorem flat_quartic_moment_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    powerMomentMatrix B 4 = (1 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  rw [quartic_moment_matrix]
  have he : entryCube B = (1 / (Fintype.card ι : ℝ)) • B := by
    ext i j
    change B i j ^ 3 = (1 / (Fintype.card ι : ℝ)) * B i j
    rw [show B i j ^ 3 = B i j ^ 2 * B i j by ring,hf]
  rw [he,Matrix.mul_smul,mul_eq_one_comm.mp hB]

theorem reflection_tensor_quartic_moment {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    powerMomentMatrix (reflection5 ⊗ₖ B) 4 = Matrix.of (fun a b =>
      (if a = b then 7 / (25 * (Fintype.card ι : ℝ)) else 0) -
      (if a.2 = b.2 then 6 / (125 * (Fintype.card ι : ℝ)) else 0)) := by
  rw [powerMomentMatrix_kronecker,flat_quartic_moment_matrix B hB hf,
    quartic_moment_matrix,reflection5_critical_matrix]
  ext a b
  rcases a with ⟨i,q⟩
  rcases b with ⟨j,r⟩
  change ((if i=j then (7/25 : ℝ) else 0)-6/125) *
    ((1 / (Fintype.card ι : ℝ)) * (if q=r then 1 else 0)) = _
  by_cases hij : i=j <;> by_cases hqr : q=r
  all_goals simp [Matrix.of_apply,Prod.mk.injEq,hij,hqr]
  all_goals ring

theorem orthogonal_entry_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (i j : ι) : |U i j| ≤ 1 := by
  have hr : (∑ a, U i a ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using h
  have hs : U i j ^ 2 ≤ 1 := by
    rw [← hr]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (U i a)) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (U i j+1)],by nlinarith [sq_nonneg (U i j-1)]⟩

theorem reflection_tensor_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1) :
    (reflection5 ⊗ₖ B) * (reflection5 ⊗ₖ B).transpose = 1 := by
  rw [← Matrix.kroneckerMap_transpose,← Matrix.mul_kronecker_mul,
    reflection5_orthogonal,hB,Matrix.one_kronecker_one]

theorem reflection_tensor_moment_symmetric {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (powerMomentMatrix (reflection5 ⊗ₖ B) 4).transpose = powerMomentMatrix (reflection5 ⊗ₖ B) 4 := by
  rw [reflection_tensor_quartic_moment B hB hf]
  ext a b
  simp only [Matrix.transpose_apply,Matrix.of_apply]
  simp only [eq_comm]

theorem reflection_tensor_entry_square_lower {ι : Type*}
    [Fintype ι] [Nonempty ι] (B : Matrix ι ι ℝ)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (i j : Fin 5 × ι) :
    4 / (25 * (Fintype.card ι : ℝ)) ≤ (reflection5 ⊗ₖ B) i j ^ 2 := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA : (4/25 : ℝ) ≤ reflection5 i.1 j.1 ^ 2 := by
    by_cases hij : i.1=j.1 <;> norm_num [reflection5,hij]
  change _ ≤ (reflection5 i.1 j.1 * B i.2 j.2) ^ 2
  rw [mul_pow,hf]
  convert mul_le_mul_of_nonneg_right hA (le_of_lt (one_div_pos.mpr hn)) using 1 <;> ring

theorem reflection_tensor_contraction_upper {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (D : Matrix (Fin 5 × ι) (Fin 5 × ι) ℝ) :
    tangentContraction (powerMomentMatrix (reflection5 ⊗ₖ B) 4) D ≤
      7 / (25 * (Fintype.card ι : ℝ)) * (∑ i, ∑ j, D i j ^ 2) := by
  rw [reflection_tensor_quartic_moment B hB hf]
  exact block_contraction_upper_bound D _ _ (by positivity)

open scoped Topology in
theorem reflection_tensor_strict_local_minimum {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∀ᶠ Q : Matrix (Fin 5 × ι) (Fin 5 × ι) ℝ in 𝓝 (reflection5 ⊗ₖ B),
      Q * Q.transpose = 1 → Q ≠ reflection5 ⊗ₖ B →
      framePowerSum (reflection5 ⊗ₖ B) 4 < framePowerSum Q 4 := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hU := reflection_tensor_orthogonal B hB
  have hW : Matrix.of (fun i j => (reflection5 ⊗ₖ B) i j ^ 3) =
      (reflection5 ⊗ₖ B) * powerMomentMatrix (reflection5 ⊗ₖ B) 4 := by
    rw [quartic_moment_matrix,← Matrix.mul_assoc,hU,Matrix.one_mul]
    rfl
  apply quartic_strict_local_minimum_of_quadratic_gap _ _ (4/(25*(Fintype.card ι : ℝ)))
    (7/(25*(Fintype.card ι : ℝ))) hU (reflection_tensor_moment_symmetric B hB hf) hW
    (orthogonal_entry_abs_le_one _ hU) (reflection_tensor_entry_square_lower B hf)
    (reflection_tensor_contraction_upper B hB hf)
  have he : 3 * (4 / (25*(Fintype.card ι : ℝ))) = 12 / (25*(Fintype.card ι : ℝ)) := by ring
  rw [he]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

theorem quartic_energy_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    framePowerSum (A ⊗ₖ B) 4 = framePowerSum A 4 * framePowerSum B 4 := by
  rw [framePowerSum_four_eq_sum,framePowerSum_four_eq_sum,framePowerSum_four_eq_sum]
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply,mul_pow]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

theorem flat_orthogonal_quartic_energy {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    framePowerSum B 4 = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [framePowerSum_four_eq_sum]
  simp_rw [show ∀ i j, B i j ^ 4 = (B i j ^ 2)^2 by intros; ring,hf]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem reflection_tensor_quartic_energy {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    framePowerSum (reflection5 ⊗ₖ B) 4 = 29/25 := by
  rw [quartic_energy_kronecker,flat_orthogonal_quartic_energy B hf,mul_one,framePowerSum_four_eq_sum]
  norm_num [reflection5,Fin.sum_univ_succ]

theorem frobenius_square_eq_trace {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    (∑ i, ∑ j, D i j ^ 2) = (D.transpose * D).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

theorem orthogonal_left_frobenius_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X : Matrix ι ι ℝ) (hU : U * U.transpose = 1) :
    (∑ i, ∑ j, (U*X) i j ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  have hc : U.transpose * U = 1 := mul_eq_one_comm.mp hU
  have hh : (U*X).transpose * (U*X) = X.transpose * X := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.transpose U X,hc,Matrix.one_mul]
  rw [frobenius_square_eq_trace,frobenius_square_eq_trace,hh]

theorem reflection_tensor_weighted_energy_lower {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (X : Matrix (Fin 5 × ι) (Fin 5 × ι) ℝ) :
    4 / (25*(Fintype.card ι : ℝ)) * (∑ i, ∑ j, X i j ^ 2) ≤
      tangentEnergy (reflection5 ⊗ₖ B) 4 X := by
  rw [← orthogonal_left_frobenius_isometry (reflection5 ⊗ₖ B) X (reflection_tensor_orthogonal B hB)]
  unfold tangentEnergy
  norm_num only [show (4 : ℝ)-2=2 from by norm_num,Real.rpow_two,sq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (reflection_tensor_entry_square_lower B hf i j) (sq_nonneg _)

theorem reflection_tensor_quartic_hessian_bound {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B * B.transpose = 1)
    (hf : ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ))
    (X : Matrix (Fin 5 × ι) (Fin 5 × ι) ℝ) (hX : X.transpose = -X) :
    4 / (5*(Fintype.card ι : ℝ)) * (∑ i, ∑ j, X i j ^ 2) ≤
      deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ B) * NormedSpace.exp (t • X)) 4)) 0 := by
  have hc := (real_exponential_energy_curvature (reflection5 ⊗ₖ B) X 4 (by norm_num) hX).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ B) * NormedSpace.exp (t • X)) 4)) 0 = _ at hc
  rw [hc]
  norm_num only [show (4 : ℝ)-1=3 from by norm_num]
  have ht := reflection_tensor_weighted_energy_lower B hB hf X
  have hs := reflection_tensor_contraction_upper B hB hf X
  calc
    _ = 4 * (3 * (4/(25*(Fintype.card ι : ℝ)) * (∑ i, ∑ j, X i j ^ 2)) -
      7/(25*(Fintype.card ι : ℝ)) * (∑ i, ∑ j, X i j ^ 2)) := by ring
    _ ≤ _ := by linarith

theorem normalized_hadamard_is_flat_orthogonal {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : Matrix.IsHadamard H) :
    let B := (1 / Real.sqrt (Fintype.card ι : ℝ)) • H
    B * B.transpose = 1 ∧ ∀ i j, B i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  dsimp only

  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  let a : ℝ := 1 / Real.sqrt (Fintype.card ι : ℝ)
  have ha : a ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt hn.le]
  refine ⟨?_,?_⟩
  · have hg := hH.mul_conjTranspose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hg
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul]
    rw [← mul_assoc, ← pow_two, ha]
    have he : (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) = 1 := by field_simp
    rw [he,one_smul]
  · intro i j
    have he : H i j ^ 2 = 1 := by
      rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h
      all_goals rw [h]; norm_num
    change (a * H i j) ^ 2 = _
    rw [mul_pow,ha,he,mul_one]


open scoped Kronecker

def paley20Masks : Fin 20 → ℕ := ![0,398822,797644,546714,44854,89708,179416,358832,717664,386754,773508,498442,996884,945194,841814,635054,221534,443068,886136,723698]
def paley20Integer (i j : Fin 20) : ℤ := if (paley20Masks i).testBit j.val then -1 else 1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem paley20_integer_gram : ∀ i j : Fin 20,
    (∑ k : Fin 20, paley20Integer i k * paley20Integer j k) = if i=j then 20 else 0 := by
  decide +kernel

noncomputable def paley20Real : Matrix (Fin 20) (Fin 20) ℝ := fun i j => (paley20Integer i j : ℝ)

theorem paley20_real_gram (i j : Fin 20) :
    (∑ k : Fin 20, paley20Real i k * paley20Real j k) = if i=j then 20 else 0 := by
  unfold paley20Real
  exact_mod_cast paley20_integer_gram i j

theorem paley20Real_isHadamard : Matrix.IsHadamard paley20Real := by
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    unfold paley20Real paley20Integer
    split_ifs <;> norm_num
  · ext i j
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,
      mul_ite,mul_one,mul_zero] using paley20_real_gram i j
  · exact isRegular_iff_ne_zero.mpr (by norm_num)

def sylvesterTwoReal : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]

theorem sylvesterTwoReal_isHadamard : Matrix.IsHadamard sylvesterTwoReal := by
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    fin_cases i <;> fin_cases j <;> norm_num [sylvesterTwoReal]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sylvesterTwoReal,Matrix.mul_apply,Matrix.conjTranspose_eq_transpose_of_trivial,Fin.sum_univ_succ]
  · exact isRegular_iff_ne_zero.mpr (by norm_num)

theorem exists_sylvester_hadamard (a : ℕ) :
    ∃ H : Matrix (Fin (2^a)) (Fin (2^a)) ℝ, Matrix.IsHadamard H := by
  induction a with
  | zero =>
    change ∃ H : Matrix (Fin 1) (Fin 1) ℝ, Matrix.IsHadamard H
    refine ⟨Matrix.of (fun _ _ => 1),?_⟩
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · intro i j; simp
    · ext i j
      have hij : i=j := Subsingleton.elim i j
      simp [Matrix.mul_apply,Matrix.conjTranspose_eq_transpose_of_trivial,hij]
    · exact isRegular_iff_ne_zero.mpr (by norm_num)
  | succ a ih =>
    obtain ⟨H,hH⟩ := ih
    let e : Fin 2 × Fin (2^a) ≃ Fin (2^(a+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    exact ⟨_,(sylvesterTwoReal_isHadamard.kronecker hH).reindex e e⟩

theorem exists_hadamard_twenty_times_power_two (a : ℕ) :
    ∃ H : Matrix (Fin (20*2^a)) (Fin (20*2^a)) ℝ, Matrix.IsHadamard H := by
  obtain ⟨H,hH⟩ := exists_sylvester_hadamard a
  let e : Fin 20 × Fin (2^a) ≃ Fin (20*2^a) := Fintype.equivOfCardEq (by simp)
  exact ⟨_,(paley20Real_isHadamard.kronecker hH).reindex e e⟩

theorem exists_hadamard_four_times_power_two (a : ℕ) :
    ∃ H : Matrix (Fin (4*2^a)) (Fin (4*2^a)) ℝ, Matrix.IsHadamard H := by
  obtain ⟨H,hH⟩ := exists_sylvester_hadamard a
  let e : (Fin 2 × Fin 2) × Fin (2^a) ≃ Fin (4*2^a) := Fintype.equivOfCardEq (by simp)
  exact ⟨_,((sylvesterTwoReal_isHadamard.kronecker sylvesterTwoReal_isHadamard).kronecker hH).reindex e e⟩


open scoped Topology in
theorem exists_nonglobal_reflection_trap (a : ℕ) :
    ∃ B : Matrix (Fin (4*2^a)) (Fin (4*2^a)) ℝ,
      B * B.transpose = 1 ∧
      (∀ i j, B i j ^ 2 = 1 / (Fintype.card (Fin (4*2^a)) : ℝ)) ∧
      framePowerSum (reflection5 ⊗ₖ B) 4 = 29/25 ∧
      (∀ᶠ Q : Matrix (Fin 5 × Fin (4*2^a)) (Fin 5 × Fin (4*2^a)) ℝ in 𝓝 (reflection5 ⊗ₖ B),
        Q * Q.transpose = 1 → Q ≠ reflection5 ⊗ₖ B →
        framePowerSum (reflection5 ⊗ₖ B) 4 < framePowerSum Q 4) ∧
      ∃ Q : Matrix (Fin 5 × Fin (4*2^a)) (Fin 5 × Fin (4*2^a)) ℝ,
        Q * Q.transpose = 1 ∧ framePowerSum Q 4 = 1 ∧
        framePowerSum Q 4 < framePowerSum (reflection5 ⊗ₖ B) 4 := by
  letI : NeZero (4*2^a) := ⟨by positivity⟩
  obtain ⟨H4,hH4⟩ := exists_hadamard_four_times_power_two a
  obtain ⟨B,hB,hfB⟩ := hadamard_normalizes_to_flat_orthogonal H4 hH4
  obtain ⟨H20,hH20⟩ := exists_hadamard_twenty_times_power_two a
  let e : Fin (20*2^a) ≃ Fin 5 × Fin (4*2^a) := Fintype.equivOfCardEq (by simp; ring)
  obtain ⟨Q,hQ,hfQ⟩ := hadamard_normalizes_to_flat_orthogonal _ (hH20.reindex e e)
  refine ⟨B,hB,hfB,reflection_tensor_quartic_energy B hfB,
    reflection_tensor_strict_local_minimum B hB hfB,Q,hQ,flat_orthogonal_quartic_energy Q hfQ,?_⟩
  rw [flat_orthogonal_quartic_energy Q hfQ,reflection_tensor_quartic_energy B hfB]
  norm_num

end TensorStability
