/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Multiplicativity of real entrywise energies
The finite-family formulation applies to matrix entries after index reordering.
-/
public section
namespace TensorStability
open Finset

/-- Entrywise real-power energy is exactly multiplicative on product arrays. -/
theorem entry_energy_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (p : ℝ) :
    (∑ i, ∑ j, |a i * b j| ^ p) = (∑ i, |a i| ^ p) * (∑ j, |b j| ^ p) := by
  simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

end TensorStability

