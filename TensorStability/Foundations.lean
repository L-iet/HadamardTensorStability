/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-! # Algebraic foundations for tensor-stability trace arguments
Differential matrix trace identities are separate obligations; none is assumed as an axiom.
-/
public section
namespace TensorStability
open Finset

/-- Trace averaging remains valid with signed individual denominators. -/
theorem signed_trace_witness {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (hT : ∀ i ∈ s, 0 ≤ T i) (hS : 0 < ∑ i ∈ s, S i)
    {c : ℝ} (hc : 0 ≤ c) (hbound : (∑ i ∈ s, T i) ≤ c * ∑ i ∈ s, S i) :
    ∃ i ∈ s, 0 < S i ∧ T i ≤ c * S i := by
  classical
  by_contra h
  push Not at h
  have hex : ∃ i ∈ s, 0 < S i := by
    by_contra hn
    push Not at hn
    have hz : (∑ i ∈ s, S i) ≤ 0 := Finset.sum_nonpos fun i hi => hn i hi
    linarith
  obtain ⟨j, hj, hjS⟩ := hex
  have hle : ∀ i ∈ s, c * S i ≤ T i := by
    intro i hi
    by_cases hp : 0 < S i
    · exact (h i hi hp).le
    · have hn : S i ≤ 0 := le_of_not_gt hp
      exact (mul_nonpos_of_nonneg_of_nonpos hc hn).trans (hT i hi)
  have hlt : (∑ i ∈ s, c * S i) < ∑ i ∈ s, T i :=
    Finset.sum_lt_sum hle ⟨j, hj, h j hj hjS⟩
  rw [← Finset.mul_sum] at hlt
  linarith

/-- Contracting geometric powers cross every positive activation threshold. -/
theorem geometric_activation {c b ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hb : b < 1) : ∃ k : ℕ, c * b ^ k < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) hb
  refine ⟨k, ?_⟩
  have := (lt_div_iff₀ hc).mp hk
  nlinarith

/-- The real finite-power trace inequalities force the normalized moment ratio to one. -/
theorem real_trace_forces_ratio_one {p ρ n : ℝ} (hp : 2 < p) (hρ : ρ ≤ 1)
    (hn : 0 < n)
    (htrace : ∀ k : ℕ, 0 < k → 1 + (p - 2) / n ^ k ≤ (p - 1) * ρ ^ k) :
    ρ = 1 := by
  by_contra hne
  have hr : ρ < 1 := lt_of_le_of_ne hρ hne
  obtain ⟨k, hk⟩ := geometric_activation (c := p - 1) (b := ρ)
    (ε := 1) (by linarith) (by norm_num) hr
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hk
    linarith
  have hd : 0 < (p - 2) / n ^ k := div_pos (by linarith) (pow_pos hn _)
  have := htrace k hkpos
  linarith

/-- The complex finite-power trace inequalities likewise force ratio one. -/
theorem complex_trace_forces_ratio_one {p ρ n : ℝ} (hp : 2 < p) (hρ : ρ ≤ 1)
    (hn : 0 < n)
    (htrace : ∀ k : ℕ, 0 < k → 2 + (p - 2) / n ^ k ≤ p * ρ ^ k) :
    ρ = 1 := by
  by_contra hne
  have hr : ρ < 1 := lt_of_le_of_ne hρ hne
  obtain ⟨k, hk⟩ := geometric_activation (c := p) (b := ρ)
    (ε := 2) (by linarith) (by norm_num) hr
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hk
    linarith
  have hd : 0 < (p - 2) / n ^ k := div_pos (by linarith) (pow_pos hn _)
  have := htrace k hkpos
  linarith

/-- Entrywise matching-sign rounding, without square-root notation. -/
theorem matching_sign_square_bound (x a : ℝ) (ha : 0 ≤ a) :
    (|x| - a) ^ 2 * a ^ 2 ≤ (x ^ 2 - a ^ 2) ^ 2 := by
  have habs := abs_nonneg x
  have hfactor : a ^ 2 ≤ (|x| + a) ^ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hfactor (sq_nonneg (|x| - a))
  calc
    (|x| - a) ^ 2 * a ^ 2 ≤ (|x| - a) ^ 2 * (|x| + a) ^ 2 := h
    _ = (x ^ 2 - a ^ 2) ^ 2 := by rw [← sq_abs x]; ring

/-- The variance expansion underlying quantitative quartic flatness. -/
theorem variance_expansion {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, (x i - a) ^ 2) =
      (∑ i ∈ s, (x i) ^ 2) - 2 * a * (∑ i ∈ s, x i) + s.card * a ^ 2 := by
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Exact aggregate-ratio selection, allowing signed individual denominators. -/
theorem signed_ratio_witness {ι : Type*} (s : Finset ι) (T S : ι → ℝ)
    (hT : ∀ i ∈ s, 0 ≤ T i) (hS : 0 < ∑ i ∈ s, S i) :
    ∃ i ∈ s, 0 < S i ∧ T i / S i ≤ (∑ j ∈ s, T j) / (∑ j ∈ s, S j) := by
  have hc : 0 ≤ (∑ i ∈ s, T i) / (∑ i ∈ s, S i) :=
    div_nonneg (Finset.sum_nonneg hT) hS.le
  have hb : (∑ i ∈ s, T i) ≤
      ((∑ i ∈ s, T i) / (∑ i ∈ s, S i)) * (∑ i ∈ s, S i) := by
    rw [div_mul_cancel₀ _ (ne_of_gt hS)]
  obtain ⟨i, hi, hsi, ht⟩ := signed_trace_witness s T S hT hS hc hb
  exact ⟨i, hi, hsi, (div_le_iff₀ hsi).2 ht⟩

/-- Expanding powers cannot satisfy all finite-power upper trace bounds. -/
theorem expanding_trace_forces_ratio_one {c d ρ n e : ℝ}
    (hc : 0 < c) (hcd : c < d) (hρ : 1 ≤ ρ) (hn : 0 < n) (he : e < 0)
    (htrace : ∀ k : ℕ, 0 < k → c * ρ ^ k ≤ d + e / n ^ k) :
    ρ = 1 := by
  by_contra hne
  have hr : 1 < ρ := lt_of_le_of_ne hρ (Ne.symm hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d / c) hr
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := Nat.eq_zero_of_not_pos h
    simp only [hz, pow_zero] at hk
    have hdc : 1 < d / c := (lt_div_iff₀ hc).2 (by simpa using hcd)
    linarith
  have hlarge : d < c * ρ ^ k := by
    have h := (div_lt_iff₀ hc).1 hk
    nlinarith
  have hsmall : e / n ^ k < 0 := div_neg_of_neg_of_pos he (pow_pos hn _)
  have h := htrace k hkpos
  linarith

/-- Real subquadratic finite-power trace rigidity. -/
theorem real_subquadratic_trace_forces_ratio_one {p ρ n : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hρ : 1 ≤ ρ) (hn : 0 < n)
    (htrace : ∀ k : ℕ, 0 < k → (p - 1) * ρ ^ k ≤ 1 + (p - 2) / n ^ k) :
    ρ = 1 :=
  expanding_trace_forces_ratio_one (by linarith) (by linarith) hρ hn (by linarith) htrace

/-- Complex subquadratic finite-power trace rigidity. -/
theorem complex_subquadratic_trace_forces_ratio_one {p ρ n : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hρ : 1 ≤ ρ) (hn : 0 < n)
    (htrace : ∀ k : ℕ, 0 < k → p * ρ ^ k ≤ 2 + (p - 2) / n ^ k) :
    ρ = 1 :=
  expanding_trace_forces_ratio_one (by linarith) hp2 hρ hn (by linarith) htrace

end TensorStability



