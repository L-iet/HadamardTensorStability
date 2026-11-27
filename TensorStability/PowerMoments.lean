/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import TensorStability.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Push

/-! # Strict real-power moment inequalities used in the tensor trace argument -/
public section
namespace TensorStability
open Finset

 theorem monotone_pair_product_pos {x y : ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) : 0 < (x - y) * (g x - g y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hg hx hy h))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hg hy hx h))

 theorem strict_monotone_covariance {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (g : ℝ → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hg : StrictMonoOn g (Set.Ioi 0))
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, g (x i)) <
      (s.card : ℝ) * ∑ i ∈ s, x i * g (x i) := by
  apply strict_covariance
  · intro i hi j hj
    by_cases heq : x i = x j
    · simp [heq]
    · exact (monotone_pair_product_pos hg (hx i hi) (hx j hj) heq).le
  · obtain ⟨i, hi, j, hj, h⟩ := hne
    exact ⟨i, hi, j, hj, monotone_pair_product_pos hg (hx i hi) (hx j hj) h⟩

 theorem strict_positive_power_moment {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (hx : ∀ i ∈ s, 0 < x i)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, (x i) ^ a) <
      (s.card : ℝ) * ∑ i ∈ s, (x i) ^ (a + 1) := by
  have h := strict_monotone_covariance s x (fun t => t ^ a) hx
    (fun u hu v hv huv => Real.rpow_lt_rpow hu.le huv ha) hne
  have heq : (∑ i ∈ s, x i * (x i) ^ a) = ∑ i ∈ s, (x i) ^ (a + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_add (hx i hi), Real.rpow_one, mul_comm]
  rwa [heq] at h

 theorem strict_negative_power_moment {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a : ℝ) (ha : a < 0)
    (hx : ∀ i ∈ s, 0 < x i)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (s.card : ℝ) * (∑ i ∈ s, (x i) ^ (a + 1)) <
      (∑ i ∈ s, x i) * (∑ i ∈ s, (x i) ^ a) := by
  have hg : StrictMonoOn (fun t : ℝ => -(t ^ a)) (Set.Ioi 0) := by
    intro u hu v hv huv
    exact neg_lt_neg (Real.strictAntiOn_rpow_Ioi_of_exponent_neg ha hu hv huv)
  have h := strict_monotone_covariance s x (fun t => -(t ^ a)) hx hg hne
  have heq : (∑ i ∈ s, x i * -(x i) ^ a) = -(∑ i ∈ s, (x i) ^ (a + 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_add (hx i hi), Real.rpow_one]
    ring
  rw [heq, Finset.sum_neg_distrib] at h
  linarith

/-- The strict normalized moment comparison r < n q, for p > 2.
Here x lists the positive squared entries, with n-squared entries and mass n. -/
theorem normalized_positive_power_moment {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a n : ℝ) (ha : 0 < a) (hn : 0 < n)
    (hcard : (s.card : ℝ) = n ^ 2) (hmass : (∑ i ∈ s, x i) = n)
    (hx : ∀ i ∈ s, 0 < x i)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (∑ i ∈ s, (x i) ^ a) < n * ∑ i ∈ s, (x i) ^ (a + 1) := by
  have h := strict_positive_power_moment s x a ha hx hne
  rw [hcard, hmass] at h
  nlinarith

/-- The strict reversed comparison n q < r, for 1 < p < 2. -/
theorem normalized_negative_power_moment {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a n : ℝ) (ha : a < 0) (hn : 0 < n)
    (hcard : (s.card : ℝ) = n ^ 2) (hmass : (∑ i ∈ s, x i) = n)
    (hx : ∀ i ∈ s, 0 < x i)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    n * (∑ i ∈ s, (x i) ^ (a + 1)) < ∑ i ∈ s, (x i) ^ a := by
  have h := strict_negative_power_moment s x a ha hx hne
  rw [hcard, hmass] at h
  nlinarith

/-- Strict Chebyshev for nonnegative entries, including zero entries. -/
theorem nonnegative_positive_power_moment {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, (x i) ^ a) <
      (s.card : ℝ) * ∑ i ∈ s, (x i) ^ (a + 1) := by
  have hp (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (h : x i ≠ x j) :
      0 < (x i - x j) * ((x i) ^ a - (x j) ^ a) := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (sub_neg.mpr (Real.rpow_lt_rpow (hx i hi) hlt ha))
    · exact mul_pos (sub_pos.mpr hlt)
        (sub_pos.mpr (Real.rpow_lt_rpow (hx j hj) hlt ha))
  have hcov : (∑ i ∈ s, x i) * (∑ i ∈ s, (x i) ^ a) <
      (s.card : ℝ) * ∑ i ∈ s, x i * (x i) ^ a := by
    apply strict_covariance
    · intro i hi j hj
      by_cases h : x i = x j
      · simp [h]
      · exact (hp i hi j hj h).le
    · obtain ⟨i, hi, j, hj, h⟩ := hne
      exact ⟨i, hi, j, hj, hp i hi j hj h⟩
  have heq : (∑ i ∈ s, x i * (x i) ^ a) = ∑ i ∈ s, (x i) ^ (a + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hz : x i = 0
    · simp [hz, Real.zero_rpow (ne_of_gt ha), Real.zero_rpow (by linarith : a + 1 ≠ 0)]
    · rw [Real.rpow_add (lt_of_le_of_ne (hx i hi) (Ne.symm hz)), Real.rpow_one, mul_comm]
  rwa [heq] at hcov

/-- Exact strict moment conclusion used in the superquadratic trace proof,
with zero entries allowed and the non-strict lower comparison included. -/
theorem bounded_normalized_power_moments {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (a n : ℝ) (ha : 0 < a) (hn : 0 < n)
    (hcard : (s.card : ℝ) = n ^ 2) (hmass : (∑ i ∈ s, x i) = n)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1)
    (hne : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    (∑ i ∈ s, (x i) ^ (a + 1)) ≤ (∑ i ∈ s, (x i) ^ a) ∧
      (∑ i ∈ s, (x i) ^ a) < n * ∑ i ∈ s, (x i) ^ (a + 1) := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    by_cases hz : x i = 0
    · simp [hz, Real.zero_rpow (ne_of_gt ha), Real.zero_rpow (by linarith : a + 1 ≠ 0)]
    · rw [Real.rpow_add (lt_of_le_of_ne (hx i hi) (Ne.symm hz)), Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hx i hi) _) (hx1 i hi)
  · have h := nonnegative_positive_power_moment s x a ha hx hne
    rw [hcard, hmass] at h
    nlinarith

/-- The actual matrix moment comparison for a nonflat row-normalized square
matrix. No invertibility or criticality is needed for this strict moment step. -/
theorem row_normalized_power_moments {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (a : ℝ) (ha : 0 < a)
    (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1)
    (hflat : ¬ ∀ i j, (U i j) ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (∑ i, ∑ j, ((U i j) ^ 2) ^ (a + 1)) ≤
      (∑ i, ∑ j, ((U i j) ^ 2) ^ a) ∧
    (∑ i, ∑ j, ((U i j) ^ 2) ^ a) <
      (Fintype.card ι : ℝ) * ∑ i, ∑ j, ((U i j) ^ 2) ^ (a + 1) := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hne : ∃ x ∈ (Finset.univ : Finset (ι × ι)), ∃ y ∈ (Finset.univ : Finset (ι × ι)),
      (U x.1 x.2) ^ 2 ≠ (U y.1 y.2) ^ 2 := by
    by_contra h
    push Not at h
    let z : ι := Classical.arbitrary ι
    have hc (i j : ι) : (U i j) ^ 2 = (U z z) ^ 2 := h (i,j) (by simp) (z,z) (by simp)
    have hm := hrow z
    simp_rw [hc] at hm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
    apply hflat
    intro i j
    rw [hc]
    apply (eq_div_iff (ne_of_gt hn)).mpr
    nlinarith
  have hcard : ((Finset.univ : Finset (ι × ι)).card : ℝ) =
      (Fintype.card ι : ℝ) ^ 2 := by simp [Fintype.card_prod, pow_two]
  have hmass : (∑ x : ι × ι, (U x.1 x.2) ^ 2) = (Fintype.card ι : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    simp
  have hb (x : ι × ι) : (U x.1 x.2) ^ 2 ≤ 1 := by
    calc
      (U x.1 x.2) ^ 2 ≤ ∑ j, (U x.1 j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (U x.1 j)) (Finset.mem_univ x.2)
      _ = 1 := hrow x.1
  have h := bounded_normalized_power_moments Finset.univ
    (fun x : ι × ι => (U x.1 x.2) ^ 2) a (Fintype.card ι) ha hn hcard hmass
    (fun x _ => sq_nonneg _) (fun x _ => hb x) hne
  simpa only [Fintype.sum_prod_type] using h

theorem square_rpow_abs (u a : ℝ) :
    (u ^ 2) ^ a = |u| ^ (2 * a) := by
  simpa only [Nat.cast_ofNat, sq_abs] using
    (Real.rpow_natCast_mul (abs_nonneg u) 2 a).symm

/-- The paper's strict moment lemma, for every real p > 2, including zeros.
The row-normalized statement is stronger than requiring U to be orthogonal. -/
theorem matrix_strict_moment_comparison {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1)
    (hflat : ¬ ∀ i j, (U i j) ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (∑ i, ∑ j, |U i j| ^ p) ≤ (∑ i, ∑ j, |U i j| ^ (p - 2)) ∧
      (∑ i, ∑ j, |U i j| ^ (p - 2)) <
        (Fintype.card ι : ℝ) * ∑ i, ∑ j, |U i j| ^ p := by
  have h := row_normalized_power_moments U ((p - 2) / 2) (by linarith) hrow hflat
  have h1 : 2 * ((p - 2) / 2) = p - 2 := by ring
  have h2 : 2 * ((p - 2) / 2 + 1) = p := by ring
  simpa only [square_rpow_abs, h1, h2] using h

/-- The strict reversed moment comparison for the subquadratic theorem. -/
theorem matrix_subquadratic_moment_comparison {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p < 2)
    (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1)
    (hentry : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, (U i j) ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * (∑ i, ∑ j, |U i j| ^ p) <
      ∑ i, ∑ j, |U i j| ^ (p - 2) := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hne : ∃ x ∈ (Finset.univ : Finset (ι × ι)), ∃ y ∈ (Finset.univ : Finset (ι × ι)),
      (U x.1 x.2) ^ 2 ≠ (U y.1 y.2) ^ 2 := by
    by_contra h
    push Not at h
    let z : ι := Classical.arbitrary ι
    have hc (i j : ι) : (U i j) ^ 2 = (U z z) ^ 2 := h (i,j) (by simp) (z,z) (by simp)
    have hm := hrow z
    simp_rw [hc] at hm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
    apply hflat
    intro i j
    rw [hc]
    apply (eq_div_iff (ne_of_gt hn)).mpr
    nlinarith
  have hcard : ((Finset.univ : Finset (ι × ι)).card : ℝ) =
      (Fintype.card ι : ℝ) ^ 2 := by simp [Fintype.card_prod, pow_two]
  have hmass : (∑ x : ι × ι, (U x.1 x.2) ^ 2) = (Fintype.card ι : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    simp
  have h := normalized_negative_power_moment Finset.univ
    (fun x : ι × ι => (U x.1 x.2) ^ 2) ((p - 2) / 2) (Fintype.card ι)
    (by linarith) hn hcard hmass
    (fun x _ => sq_pos_of_ne_zero (hentry x.1 x.2)) hne
  have h1 : 2 * ((p - 2) / 2) = p - 2 := by ring
  have h2 : 2 * ((p - 2) / 2 + 1) = p := by ring
  simpa only [Fintype.sum_prod_type, square_rpow_abs, h1, h2] using h

end TensorStability
