/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Finite covariance identities and strict moment comparison -/
public section
namespace TensorStability
open Finset

theorem covariance_identity {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) * (y i - y j)) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, x i * y i) -
        (∑ i ∈ s, x i) * (∑ i ∈ s, y i)) := by
  have hp (i j : ι) : (x i - x j) * (y i - y j) =
      x i * y i - x i * y j - x j * y i + x j * y j := by ring
  simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

/-- Strict covariance follows from nonnegative pair differences and one strict pair. -/
theorem strict_covariance {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (x i - x j) * (y i - y j))
    (hs : ∃ i ∈ s, ∃ j ∈ s, 0 < (x i - x j) * (y i - y j)) :
    (∑ i ∈ s, x i) * (∑ i ∈ s, y i) <
      (s.card : ℝ) * ∑ i ∈ s, x i * y i := by
  obtain ⟨i, hi, j, hj, hp⟩ := hs
  have hn (a : ι) (ha : a ∈ s) :
      0 ≤ ∑ b ∈ s, (x a - x b) * (y a - y b) :=
    Finset.sum_nonneg fun b hb => h a ha b hb
  have hr : 0 < ∑ b ∈ s, (x i - x b) * (y i - y b) :=
    (Finset.sum_pos_iff_of_nonneg (fun b hb => h i hi b hb)).2 ⟨j, hj, hp⟩
  have ht : 0 < ∑ a ∈ s, ∑ b ∈ s, (x a - x b) * (y a - y b) :=
    (Finset.sum_pos_iff_of_nonneg hn).2 ⟨i, hi, hr⟩
  rw [covariance_identity] at ht
  linarith

end TensorStability

