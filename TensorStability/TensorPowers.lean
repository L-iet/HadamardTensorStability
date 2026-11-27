/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TensorAlgebra
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
@[expose] public section
namespace TensorStability
noncomputable def frameTensorPower {δ ι : Type*} (P : Matrix δ ι ℝ) (k : ℕ) :
    Matrix (Fin k → δ) (Fin k → ι) ℝ := fun a b => ∏ r, P (a r) (b r)

theorem frameTensorPower_row_gram {δ ι : Type*} [Fintype ι]
    (P : Matrix δ ι ℝ) (k : ℕ) (a c : Fin k → δ) :
    (∑ b : Fin k → ι, frameTensorPower P k a b * frameTensorPower P k c b) =
      ∏ r, (∑ j, P (a r) j * P (c r) j) := by
  simp only [frameTensorPower, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin k) (j : ι) => P (a r) j * P (c r) j)).symm


theorem frameTensorPower_row_orthonormal {δ ι : Type*} [Fintype ι]
    [DecidableEq δ] (P : Matrix δ ι ℝ)
    (hP : ∀ a c, (∑ j, P a j * P c j) = if a = c then 1 else 0)
    (k : ℕ) (a c : Fin k → δ) :
    (∑ b : Fin k → ι, frameTensorPower P k a b * frameTensorPower P k c b) =
      if a = c then 1 else 0 := by
  rw [frameTensorPower_row_gram]
  simp_rw [hP]
  by_cases hac : a = c
  · subst c; simp
  · rw [ite_eq_right hac]
    obtain ⟨r, hr⟩ : ∃ r, a r ≠ c r := by
      by_contra hn
      push Not at hn
      exact hac (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

theorem frameTensorPower_energy {δ ι : Type*} [Fintype δ] [Fintype ι]
    (P : Matrix δ ι ℝ) (k : ℕ) (p : ℝ) :
    (∑ a : Fin k → δ, ∑ b : Fin k → ι, |frameTensorPower P k a b| ^ p) =
      (∑ i, ∑ j, |P i j| ^ p) ^ k := by
  have hr (a : Fin k → δ) (b : Fin k → ι) :
      |frameTensorPower P k a b| ^ p = ∏ r, |P (a r) (b r)| ^ p := by
    simp only [frameTensorPower, Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ (fun r => |P (a r) (b r)|)
      (fun r _ => abs_nonneg _) p).symm
  simp_rw [hr]
  have hb (a : Fin k → δ) := (Fintype.prod_sum
    (fun (r : Fin k) (j : ι) => |P (a r) j| ^ p)).symm
  simp_rw [hb]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : δ) => ∑ j, |P i j| ^ p)]
  simp

end TensorStability
