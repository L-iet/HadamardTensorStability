/-
Copyright (c) 2026 Joshua Mark. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Joshua Mark
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # Exact algebraic certificates for the five-dimensional reflection
These are actual matrix identities over the reals, not asserted differential
identifications. The Hessian interpretation is a separate pending obligation.
-/
public section
namespace TensorStability
noncomputable section
open Matrix

@[expose] def reflection5 : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => 2 / 5 - if i = j then 1 else 0

@[expose] def triangle5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,-1,0,0; -1,0,1,0,0; 1,-1,0,0,0; 0,0,0,0,0; 0,0,0,0,0]

@[expose] def cycle5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,0,-1,0; 1,0,-1,0,0; 0,-1,0,1,0; -1,0,1,0,0; 0,0,0,0,0]

@[expose] def entryCube {m n : Type*} (U : Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j => (U i j) ^ 3

def quarticT (U X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  ∑ i, ∑ j, (U i j) ^ 2 * ((U * X) i j) ^ 2

def quarticS (U X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  Matrix.trace ((U.transpose * entryCube U) * (X.transpose * X))

theorem reflection5_orthogonal : reflection5 * reflection5.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection5, Matrix.mul_apply, Fin.sum_univ_succ]

theorem reflection5_critical_matrix :
    reflection5.transpose * entryCube reflection5 =
      fun i j => (if i = j then (7 / 25 : ℝ) else 0) - 6 / 125 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection5, entryCube, Matrix.mul_apply, Fin.sum_univ_succ]

theorem triangle5_skew : triangle5.transpose = -triangle5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle5]

theorem cycle5_symmetric : cycle5.transpose = cycle5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cycle5]

theorem reflection5_triangle_values :
    quarticT reflection5 triangle5 = 24 / 25 ∧
    quarticS reflection5 triangle5 = 42 / 25 := by
  norm_num [quarticT, quarticS, reflection5, triangle5, entryCube,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]

theorem reflection5_cycle_values :
    quarticT reflection5 cycle5 = 32 / 25 ∧
    quarticS reflection5 cycle5 = 56 / 25 := by
  norm_num [quarticT, quarticS, reflection5, cycle5, entryCube,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Exact algebraic value of the contracted quartic tensor certificate. -/
theorem reflection5_tensor_certificate :
    4 * (3 * quarticT reflection5 triangle5 * quarticT reflection5 cycle5 -
      quarticS reflection5 triangle5 * quarticS reflection5 cycle5) = -192 / 625 := by
  rw [reflection5_triangle_values.1, reflection5_triangle_values.2,
    reflection5_cycle_values.1, reflection5_cycle_values.2]
  norm_num

theorem cubic_activation_threshold :
    (13 / 10 : ℝ) ^ 2 < 2 ∧ 2 < (13 / 10 : ℝ) ^ 3 := by norm_num

end
end TensorStability



