/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import TensorStability.Foundations

/-! # Exact quartic variance, lower bound, and flatness equality case -/
public section
namespace TensorStability
open Finset

theorem quartic_variance {ι : Type*} (s : Finset ι) (u : ι → ℝ) (a : ℝ)
    (hmass : (∑ i ∈ s, (u i) ^ 2) = (s.card : ℝ) * a) :
    (∑ i ∈ s, ((u i) ^ 2 - a) ^ 2) =
      (∑ i ∈ s, (u i) ^ 4) - (s.card : ℝ) * a ^ 2 := by
  have h := variance_expansion s (fun i => (u i) ^ 2) a
  have hp : (∑ i ∈ s, ((u i) ^ 2) ^ 2) = ∑ i ∈ s, (u i) ^ 4 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hp, hmass] at h
  calc
    _ = (∑ i ∈ s, (u i) ^ 4) - 2 * a * ((s.card : ℝ) * a) +
        (s.card : ℝ) * a ^ 2 := h
    _ = _ := by ring

theorem quartic_lower_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ) (a : ℝ)
    (hmass : (∑ i ∈ s, (u i) ^ 2) = (s.card : ℝ) * a) :
    (s.card : ℝ) * a ^ 2 ≤ ∑ i ∈ s, (u i) ^ 4 := by
  have hn : 0 ≤ ∑ i ∈ s, ((u i) ^ 2 - a) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [quartic_variance s u a hmass] at hn
  linarith

/-- Equality in the quartic energy lower bound is exactly entrywise flatness. -/
theorem quartic_eq_iff_flat {ι : Type*} (s : Finset ι) (u : ι → ℝ) (a : ℝ)
    (hmass : (∑ i ∈ s, (u i) ^ 2) = (s.card : ℝ) * a) :
    (∑ i ∈ s, (u i) ^ 4) = (s.card : ℝ) * a ^ 2 ↔
      ∀ i ∈ s, (u i) ^ 2 = a := by
  constructor
  · intro heq
    have hz : (∑ i ∈ s, ((u i) ^ 2 - a) ^ 2) = 0 := by
      rw [quartic_variance s u a hmass, heq]
      ring
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ s) => sq_nonneg ((u i) ^ 2 - a))).mp hz
    intro i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs i hi))
  · intro hf
    have hv : (∑ i ∈ s, ((u i) ^ 2 - a) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hf i hi]
      ring
    rw [quartic_variance s u a hmass] at hv
    linarith

end TensorStability
