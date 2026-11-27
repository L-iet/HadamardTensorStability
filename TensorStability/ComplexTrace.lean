/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ComplexGram
@[expose] public section
namespace TensorStability

theorem norm_rpow_weight_identity (z : ℂ) (p : ℝ) (hp : p ≠ 0) :
    ‖z‖ ^ (p-2) * ‖z‖ ^ 2 = ‖z‖ ^ p := by
  calc
    _ = ‖z‖ ^ (p-2) * ‖z‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = ‖z‖ ^ ((p-2)+2) := (Real.rpow_add' (norm_nonneg z) (by simpa using hp)).symm
    _ = _ := by congr 1; ring

theorem complex_scalar_trace_algebra (z : ℂ) (p n : ℝ) (hp : p ≠ 0) (hp2 : p ≠ 2) :
    p * ‖z‖ ^ (p-2) * (1 - n * ‖z‖ ^ 2) +
      p * (p-2) * ‖z‖ ^ (p-4) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) / 2) =
      p / 2 * (p * ‖z‖ ^ (p-2) - (2*n+p-2) * ‖z‖ ^ p) := by
  have h0 := norm_rpow_weight_identity z p hp
  have h2 : ‖z‖ ^ (p-4) * ‖z‖ ^ 2 = ‖z‖ ^ (p-2) := by
    convert norm_rpow_weight_identity z (p-2) (sub_ne_zero.mpr hp2) using 1 <;> congr 1 <;> ring
  calc
    _ = p * ‖z‖ ^ (p-2) - p*n*(‖z‖ ^ (p-2) * ‖z‖ ^ 2) +
      p*(p-2)/2 * (‖z‖ ^ (p-4) * ‖z‖ ^ 2) -
      p*(p-2)/2 * ((‖z‖ ^ (p-4) * ‖z‖ ^ 2) * ‖z‖ ^ 2) := by ring
    _ = _ := by rw [h2,h0]; ring

theorem complex_skew_basis_entry_energy_trace {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : p ≠ 0) (hp2 : p ≠ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (i : δ) (j : ι) :
    (∑ s, (p * ‖U i j‖ ^ (p-2) *
      (‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2 +
        (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re) +
      p*(p-2)*‖U i j‖ ^ (p-4) * ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2)) =
      p/2 * (p * ‖U i j‖ ^ (p-2) -
        (2*(Fintype.card ι : ℝ)+p-2) * ‖U i j‖ ^ p) := by
  have ht := complex_skew_basis_norm_trace B (U i) j
  have ha := complex_skew_basis_angle_trace B (U i) j
  have hs := complex_skew_basis_second_entry_trace B U i j
  rw [hrow i] at ht ha
  change (∑ s, ‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2) = 1 at ht
  change (∑ s, ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2) =
    ‖U i j‖ ^ 2 * (1 - ‖U i j‖ ^ 2) / 2 at ha
  have he (s : β) : p * ‖U i j‖ ^ (p-2) *
      (‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2 +
        (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re) +
      p*(p-2)*‖U i j‖ ^ (p-4) * ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2 =
      p * ‖U i j‖ ^ (p-2) * ‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2 +
      p * ‖U i j‖ ^ (p-2) *
        (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re +
      p*(p-2)*‖U i j‖ ^ (p-4) * ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [ht, ha, hs]
  convert complex_scalar_trace_algebra (U i j) p (Fintype.card ι) hp hp2 using 1 <;> ring


theorem complex_skew_basis_total_energy_trace {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : p ≠ 0) (hp2 : p ≠ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    (∑ s, ∑ i : δ, ∑ j : ι, (p * ‖U i j‖ ^ (p-2) *
      (‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2 +
        (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re) +
      p*(p-2)*‖U i j‖ ^ (p-4) * ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2)) =
      p/2 * (p * complexFramePowerSum U (p-2) -
        (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : δ, ∑ j : ι, ∑ s, (p * ‖U i j‖ ^ (p-2) *
      (‖(U * complexSkewBasisMatrix B s) i j‖ ^ 2 +
        (star (U i j) * (U * (complexSkewBasisMatrix B s * complexSkewBasisMatrix B s)) i j).re) +
      p*(p-2)*‖U i j‖ ^ (p-4) * ((star (U i j) * (U * complexSkewBasisMatrix B s) i j).re) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
    _ = _ := by
      simp_rw [complex_skew_basis_entry_energy_trace B U p hp hp2 hrow]
      simp only [complexFramePowerSum, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_assoc]

open scoped Matrix.Norms.Operator

theorem complex_exponential_tangent_trace {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : 2 < p) (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    (∑ s, deriv (deriv (fun t : ℝ => complexFramePowerSum
      (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0) =
      p/2 * (p * complexFramePowerSum U (p-2) -
        (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p) := by
  simp_rw [(complex_rectangular_exponential_curvature U _ p hp).deriv]
  exact complex_skew_basis_total_energy_trace B U p (by linarith) (by linarith) hrow

theorem complex_exponential_tangent_trace_nonzero {δ ι β : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (U : Matrix δ ι ℂ)
    (p : ℝ) (hp : p ≠ 0) (hp2 : p ≠ 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (hz : ∀ i j, U i j ≠ 0) :
    (∑ s, deriv (deriv (fun t : ℝ => complexFramePowerSum
      (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0) =
      p/2 * (p * complexFramePowerSum U (p-2) -
        (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p) := by
  simp_rw [(complex_rectangular_exponential_curvature_nonzero U _ p hz).deriv]
  exact complex_skew_basis_total_energy_trace B U p hp hp2 hrow

end TensorStability
