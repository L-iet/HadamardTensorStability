/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RectangularTrace
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem rectangular_trace_negative_rotation {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hgap : (p-1) * framePowerSum U (p-2) <
      ((Fintype.card ι : ℝ) + p - 2) * framePowerSum U p) :
    ∃ a b : ι, a ≠ b ∧ deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 < 0 := by
  have hs := rectangular_ordered_rotation_curvature U p hp hrow
  have hneg : (∑ a, ∑ b, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0) < 0 := by
    rw [hs]
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hgap)
  have hex : ∃ a b : ι, deriv (deriv (fun t : ℝ => framePowerSum
      (U * NormedSpace.exp (t • (Matrix.single a b (1 : ℝ) - Matrix.single b a 1))) p)) 0 < 0 := by
    by_contra hn
    push Not at hn
    have hnon := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => hn a b))
    linarith
  obtain ⟨a,b,hab⟩ := hex
  refine ⟨a,b,?_,hab⟩
  intro he
  subst b
  simp at hab


theorem rectangular_local_min_trace_test {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hmin : IsLocalMinOn (fun Q : Matrix δ ι ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = U * U.transpose} U) :
    ((Fintype.card ι : ℝ) + p - 2) * framePowerSum U p ≤
      (p-1) * framePowerSum U (p-2) := by
  by_contra hn
  obtain ⟨a,b,hab,hneg⟩ := rectangular_trace_negative_rotation U p hp hrow (lt_of_not_ge hn)
  let K : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hk : K.transpose = -K := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_single]
    abel
  have h := rectangular_local_min_curvature_nonneg U K p hp hk hmin
  have hc := (real_rectangular_exponential_curvature U K p hp hk).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • K)) p)) 0 < 0 at hneg
  rw [hc] at hneg
  have hnon : 0 ≤ p * ((p-1) * (∑ i, ∑ j, |U i j| ^ (p-2) * (U * K) i j ^ 2) -
      tangentContraction (U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr h)
  exact (not_lt_of_ge hnon) hneg

end TensorStability
