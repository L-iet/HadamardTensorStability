/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TangentTrace
public import TensorStability.PowerMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
namespace TensorStability

def frobeniusParitySpace (ι : Type*) [Fintype ι] (ε : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (ι × ι)) where
  carrier := {X | ∀ i j, X (j,i) = ε * X (i,j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro X Y hX hY i j
    change X (j,i) + Y (j,i) = ε * (X (i,j) + Y (i,j))
    rw [hX i j, hY i j]
    ring
  smul_mem' := by
    intro c X hX i j
    change c * X (j,i) = ε * (c * X (i,j))
    rw [hX i j]
    ring

noncomputable def frobeniusParityProjection {ι : Type*} [Fintype ι]
    (ε : ℝ) (X : EuclideanSpace ℝ (ι × ι)) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun p => (X p + ε * X (p.2,p.1)) / 2)

theorem frobeniusParityProjection_mem {ι : Type*} [Fintype ι]
    (ε : ℝ) (hε : ε ^ 2 = 1) (X : EuclideanSpace ℝ (ι × ι)) :
    frobeniusParityProjection ε X ∈ frobeniusParitySpace ι ε := by
  intro i j
  change (X (j,i) + ε * X (i,j)) / 2 = ε * ((X (i,j) + ε * X (j,i)) / 2)
  ring_nf
  rw [hε]
  ring

theorem frobenius_inner_eq_sum {ι : Type*} [Fintype ι]
    (X Y : EuclideanSpace ℝ (ι × ι)) :
    inner ℝ X Y = ∑ p, X p * Y p := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem frobenius_flip_inner {ι : Type*} [Fintype ι]
    (ε : ℝ) (X Y : EuclideanSpace ℝ (ι × ι))
    (hY : Y ∈ frobeniusParitySpace ι ε) :
    (∑ p, X (p.2,p.1) * Y p) = ε * ∑ p, X p * Y p := by
  classical
  calc
    _ = ∑ p, X p * Y (p.2,p.1) := by
      apply Fintype.sum_equiv (Equiv.prodComm ι ι)
      intro p
      rfl
    _ = ∑ p, X p * (ε * Y p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hY p.1 p.2]
    _ = _ := by simp_rw [← mul_assoc, mul_comm _ ε, mul_assoc]; rw [Finset.mul_sum]

theorem frobeniusParityProjection_inner {ι : Type*} [Fintype ι]
    (ε : ℝ) (hε : ε ^ 2 = 1) (X Y : EuclideanSpace ℝ (ι × ι))
    (hY : Y ∈ frobeniusParitySpace ι ε) :
    inner ℝ (frobeniusParityProjection ε X) Y = inner ℝ X Y := by
  rw [frobenius_inner_eq_sum, frobenius_inner_eq_sum]
  have hterm (p : ι × ι) :
      frobeniusParityProjection ε X p * Y p =
        (X p * Y p + ε * (X (p.2,p.1) * Y p)) / 2 := by
    change ((X p + ε * X (p.2,p.1)) / 2) * Y p = _
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    frobenius_flip_inner ε X Y hY]
  ring_nf
  rw [hε]
  ring

theorem frobenius_basis_covariance {ι β : Type*} [Fintype ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε))
    (X Y : EuclideanSpace ℝ (ι × ι)) :
    (∑ k, inner ℝ X (b k).val * inner ℝ Y (b k).val) =
      inner ℝ (frobeniusParityProjection ε X) (frobeniusParityProjection ε Y) := by
  let x : frobeniusParitySpace ι ε := ⟨_, frobeniusParityProjection_mem ε hε X⟩
  let y : frobeniusParitySpace ι ε := ⟨_, frobeniusParityProjection_mem ε hε Y⟩
  have hleft (k : β) : inner ℝ X (b k).val = inner ℝ x (b k) :=
    (frobeniusParityProjection_inner ε hε X (b k).val (b k).property).symm
  have hright (k : β) : inner ℝ Y (b k).val = inner ℝ (b k) y := by
    change inner ℝ Y (b k).val = inner ℝ (b k).val (frobeniusParityProjection ε Y)
    exact (frobeniusParityProjection_inner ε hε Y (b k).val (b k).property).symm.trans
      (real_inner_comm _ _)
  simp_rw [hleft, hright]
  exact b.sum_inner_mul_inner x y

theorem frobenius_projection_covariance {ι : Type*} [Fintype ι]
    (ε : ℝ) (hε : ε ^ 2 = 1) (X Y : EuclideanSpace ℝ (ι × ι)) :
    inner ℝ (frobeniusParityProjection ε X) (frobeniusParityProjection ε Y) =
      (inner ℝ X Y + ε * ∑ p, X p * Y (p.2,p.1)) / 2 := by
  rw [frobeniusParityProjection_inner ε hε X _ (frobeniusParityProjection_mem ε hε Y)]
  rw [frobenius_inner_eq_sum, frobenius_inner_eq_sum]
  have ht (p : ι × ι) : X p * frobeniusParityProjection ε Y p =
      (X p * Y p + ε * (X p * Y (p.2,p.1))) / 2 := by
    change X p * ((Y p + ε * Y (p.2,p.1)) / 2) = _
    ring
  simp_rw [ht]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

noncomputable def frobeniusColumnProbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (j : ι) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun p => if p.2 = j then u p.1 else 0)

theorem frobeniusColumnProbe_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (j : ι) (X : EuclideanSpace ℝ (ι × ι)) :
    inner ℝ (frobeniusColumnProbe u j) X = ∑ a, u a * X (a,j) := by
  rw [frobenius_inner_eq_sum]
  simp [frobeniusColumnProbe, Fintype.sum_prod_type, ite_mul]

theorem frobeniusColumnProbe_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (j k : ι) :
    inner ℝ (frobeniusColumnProbe u j) (frobeniusColumnProbe v k) =
      if j = k then ∑ a, u a * v a else 0 := by
  rw [frobeniusColumnProbe_inner]
  by_cases h : j = k <;> simp [frobeniusColumnProbe, h, mul_ite]

theorem frobeniusColumnProbe_flip_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (j k : ι) :
    (∑ p, frobeniusColumnProbe u j p * frobeniusColumnProbe v k (p.2,p.1)) = u k * v j := by
  simp [frobeniusColumnProbe, Fintype.sum_prod_type, mul_ite, ite_mul]

theorem frobenius_basis_probe_covariance {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε))
    (u v : ι → ℝ) (j k : ι) :
    (∑ s, (∑ a, u a * (b s).val (a,j)) * (∑ a, v a * (b s).val (a,k))) =
      ((if j = k then ∑ a, u a * v a else 0) + ε * (u k * v j)) / 2 := by
  have h := frobenius_basis_covariance ε hε b (frobeniusColumnProbe u j) (frobeniusColumnProbe v k)
  rw [frobenius_projection_covariance ε hε, frobeniusColumnProbe_cross,
    frobeniusColumnProbe_flip_cross] at h
  simpa only [frobeniusColumnProbe_inner] using h

theorem frobenius_basis_row_coordinate_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (u : ι → ℝ) (j : ι) :
    (∑ s, (∑ a, u a * (b s).val (a,j)) ^ 2) =
      ((∑ a, u a ^ 2) + ε * u j ^ 2) / 2 := by
  simpa only [ite_true, pow_two] using frobenius_basis_probe_covariance ε hε b u u j j

noncomputable def frobeniusBasisMatrix {ι β : Type*} [Fintype ι] [Fintype β]
    {ε : ℝ} (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (s : β) : Matrix ι ι ℝ :=
  fun i j => (b s).val (i,j)

theorem frobenius_basis_entry_covariance {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (j a c : ι) :
    (∑ s, frobeniusBasisMatrix b s j a * frobeniusBasisMatrix b s j c) =
      ((if a = c then 1 else 0) + ε * ((if c = j then 1 else 0) * (if a = j then 1 else 0))) / 2 := by
  simpa [frobeniusBasisMatrix, mul_ite, ite_mul] using
    frobenius_basis_probe_covariance ε hε b
      (fun i => if i = j then 1 else 0) (fun i => if i = j then 1 else 0) a c

theorem frobenius_basis_gram_sum {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (a c : ι) :
    (∑ s, ∑ j, frobeniusBasisMatrix b s j a * frobeniusBasisMatrix b s j c) =
      ((Fintype.card ι : ℝ) + ε) / 2 * (if a = c then 1 else 0) := by
  rw [Finset.sum_comm]
  simp_rw [frobenius_basis_entry_covariance ε hε b]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases h : a = c
  · subst c
    simp [ite_mul, mul_ite]
  · simp [h, Ne.symm h, ite_mul, mul_ite]

theorem frobenius_basis_contraction_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (M : Matrix ι ι ℝ) :
    (∑ s, (M * ((frobeniusBasisMatrix b s).transpose * frobeniusBasisMatrix b s)).trace) =
      ((Fintype.card ι : ℝ) + ε) / 2 * M.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, ∑ c, M a c *
        (∑ s, ∑ j, frobeniusBasisMatrix b s j c * frobeniusBasisMatrix b s j a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [frobenius_basis_gram_sum ε hε b]
      simp [mul_ite, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem frobenius_basis_weighted_trace {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε)) (U w : Matrix ι ι ℝ)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ s, ∑ i, ∑ j, w i j * (U * frobeniusBasisMatrix b s) i j ^ 2) =
      ((∑ i, ∑ j, w i j) + ε * (∑ i, ∑ j, w i j * U i j ^ 2)) / 2 := by
  classical
  have hcoord (i j : ι) : (∑ s, (U * frobeniusBasisMatrix b s) i j ^ 2) =
      (1 + ε * U i j ^ 2) / 2 := by
    simpa only [Matrix.mul_apply, frobeniusBasisMatrix, hrow] using
      frobenius_basis_row_coordinate_trace ε hε b (U i) j
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ j, w i j * ∑ s, (U * frobeniusBasisMatrix b s) i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [hcoord]
      have ht (i j : ι) : w i j * ((1 + ε * U i j ^ 2) / 2) =
          (w i j + ε * (w i j * U i j ^ 2)) / 2 := by ring
      simp_rw [ht, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

noncomputable def entryPowerSum {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (p : ℝ) : ℝ :=
  ∑ i, ∑ j, |U i j| ^ p

noncomputable def tangentEnergy {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (V : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, |U i j| ^ (p-2) * (U * V) i j ^ 2

noncomputable def powerMomentMatrix {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)

noncomputable def tangentContraction {ι : Type*} [Fintype ι]
    (M V : Matrix ι ι ℝ) : ℝ := (M * (V.transpose * V)).trace

theorem rpow_weight_identity (u p : ℝ) (hp : p ≠ 0) :
    |u| ^ (p-2) * u ^ 2 = |u| ^ p := by
  calc
    _ = |u| ^ (p-2) * |u| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
    _ = |u| ^ ((p-2) + 2) := (Real.rpow_add' (abs_nonneg u) (by simpa using hp)).symm
    _ = _ := by congr 1; ring

theorem powerMomentMatrix_trace {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0) :
    (powerMomentMatrix U p).trace = entryPowerSum U p := by
  let W : Matrix ι ι ℝ := fun i j => |U i j| ^ (p-2) * U i j
  change (U.transpose * W).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change U i j * (|U i j| ^ (p-2) * U i j) = |U i j| ^ p
  calc
    _ = |U i j| ^ (p-2) * U i j ^ 2 := by ring
    _ = _ := rpow_weight_identity _ _ hp

theorem frobenius_basis_power_energy {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε))
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ s, tangentEnergy U p (frobeniusBasisMatrix b s)) =
      (entryPowerSum U (p-2) + ε * entryPowerSum U p) / 2 := by
  have h := frobenius_basis_weighted_trace ε hε b U (fun i j => |U i j| ^ (p-2)) hrow
  simpa only [tangentEnergy, entryPowerSum, rpow_weight_identity _ p hp] using h

theorem orthonormal_tangent_trace_sums {ι β γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype γ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 0 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (bplus : OrthonormalBasis β ℝ (frobeniusParitySpace ι 1))
    (bminus : OrthonormalBasis γ ℝ (frobeniusParitySpace ι (-1))) :
    (∑ s, tangentEnergy U p (frobeniusBasisMatrix bplus s)) =
      (entryPowerSum U (p-2) + entryPowerSum U p) / 2 ∧
    (∑ s, tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix bplus s)) =
      ((Fintype.card ι : ℝ) + 1) * entryPowerSum U p / 2 ∧
    (∑ s, tangentEnergy U p (frobeniusBasisMatrix bminus s)) =
      (entryPowerSum U (p-2) - entryPowerSum U p) / 2 ∧
    (∑ s, tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix bminus s)) =
      ((Fintype.card ι : ℝ) - 1) * entryPowerSum U p / 2 := by
  have hp0 := ne_of_gt hp
  have hplus := frobenius_basis_power_energy 1 (by norm_num) bplus U p hp0 hrow
  have hminus := frobenius_basis_power_energy (-1) (by norm_num) bminus U p hp0 hrow
  have hsplus := frobenius_basis_contraction_trace 1 (by norm_num) bplus (powerMomentMatrix U p)
  have hsminus := frobenius_basis_contraction_trace (-1) (by norm_num) bminus (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p hp0] at hsplus hsminus
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hplus
  · simpa only [tangentContraction, div_mul_eq_mul_div] using hsplus
  · simpa only [neg_mul, one_mul, sub_eq_add_neg] using hminus
  · simpa only [tangentContraction, sub_eq_add_neg, div_mul_eq_mul_div] using hsminus

end TensorStability
