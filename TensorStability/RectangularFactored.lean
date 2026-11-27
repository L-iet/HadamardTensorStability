/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.FactoredDirections
public import TensorStability.RectangularTrace
@[expose] public section
namespace TensorStability
open scoped Kronecker

noncomputable def rectangularTangentEnergy {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (V : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, |U i j| ^ (p-2) * (U * V) i j ^ 2

noncomputable def rectangularPowerMomentMatrix {δ ι : Type*} [Fintype δ]
    (U : Matrix δ ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  U.transpose * Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)

theorem rectangular_momentMatrix_trace {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0) :
    (rectangularPowerMomentMatrix U p).trace = framePowerSum U p :=
  rectangular_moment_trace U p hp

theorem rectangular_frameTensorPower_mul {δ ι κ : Type*} [Fintype ι]
    (U : Matrix δ ι ℝ) (Z : Matrix ι κ ℝ) (k : ℕ) :
    frameTensorPower U k * frameTensorPower Z k = frameTensorPower (U * Z) k := by
  ext a b
  simp only [Matrix.mul_apply, frameTensorPower, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin k) (j : ι) => U (a r) j * Z j (b r))).symm

theorem rectangular_frameTensorPower_transpose {δ ι : Type*}
    (U : Matrix δ ι ℝ) (k : ℕ) :
    (frameTensorPower U k).transpose = frameTensorPower U.transpose k := rfl

theorem rectangular_matrix_ordered_symmetric_coordinate_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (i : δ) (j : ι) :
    (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) : Matrix δ ι ℝ) i j) ^ 2) =
      2 * ((∑ a, (U i a) ^ 2) + (U i j) ^ 2) := by
  have heq (a b : ι) :
      (U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) : Matrix δ ι ℝ) i j =
        U i a * (if b = j then 1 else 0) + U i b * (if a = j then 1 else 0) := by
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [Matrix.mul_apply, Matrix.single, ha, hb, mul_add, Finset.sum_add_distrib]
  simp_rw [heq]
  exact ordered_symmetric_coordinate_trace (U i) j

/-- Weighted symmetric tangent trace for a matrix whose rows have squared norm one. -/

theorem rectangular_weighted_symmetric_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (U w : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, (U i j) ^ 2) = 1) :
    (∑ i, ∑ j, w i j *
      (∑ a, ∑ b, ((U * (Matrix.single a b (1 : ℝ) + Matrix.single b a 1) :
        Matrix δ ι ℝ) i j) ^ 2)) =
      2 * ((∑ i, ∑ j, w i j) + ∑ i, ∑ j, w i j * (U i j) ^ 2) := by
  simp_rw [rectangular_matrix_ordered_symmetric_coordinate_trace, hrow]
  have hp (i : δ) (j : ι) : w i j * (2 * (1 + U i j ^ 2)) =
      2 * w i j + 2 * (w i j * U i j ^ 2) := by ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem rectangular_powerMomentMatrix_kronecker {δ ι ε κ : Type*} [Fintype δ] [Fintype ι] [Fintype ε] [Fintype κ]
    (U : Matrix δ ι ℝ) (V : Matrix ε κ ℝ) (p : ℝ) :
    rectangularPowerMomentMatrix (U ⊗ₖ V) p = rectangularPowerMomentMatrix U p ⊗ₖ rectangularPowerMomentMatrix V p := by
  have hw : (Matrix.of (fun i j => |(U ⊗ₖ V) i j| ^ (p-2) * (U ⊗ₖ V) i j)) =
      (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) ⊗ₖ
      (Matrix.of (fun i j => |V i j| ^ (p-2) * V i j)) := by
    ext i j
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,b⟩
    simp only [Matrix.of_apply, Matrix.kronecker_apply, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  unfold rectangularPowerMomentMatrix
  rw [hw, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]

theorem rectangular_tangentEnergy_kronecker {δ ι ε κ : Type*} [Fintype δ] [Fintype ι] [Fintype ε] [Fintype κ]
    (U : Matrix δ ι ℝ) (Y : Matrix ι ι ℝ) (V : Matrix ε κ ℝ) (Z : Matrix κ κ ℝ) (p : ℝ) :
    rectangularTangentEnergy (U ⊗ₖ V) p (Y ⊗ₖ Z) = rectangularTangentEnergy U p Y * rectangularTangentEnergy V p Z := by
  unfold rectangularTangentEnergy
  simp only [← Matrix.mul_kronecker_mul, Fintype.sum_prod_type, Matrix.kronecker_apply,
    abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_pow]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem rectangular_tangentEnergy_tensorPower {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (Z : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) :
    rectangularTangentEnergy (frameTensorPower U k) p (frameTensorPower Z k) = rectangularTangentEnergy U p Z ^ k := by
  have hr (a : Fin k → δ) (b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) = ∏ r, |U (a r) (b r)| ^ (p-2) := by
    simp only [frameTensorPower, Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ _ (fun r _ => abs_nonneg _) _).symm
  have he (a : Fin k → δ) (b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) * frameTensorPower (U * Z) k a b ^ 2 =
        ∏ r, (|U (a r) (b r)| ^ (p-2) * (U * Z) (a r) (b r) ^ 2) := by
    rw [hr, Finset.prod_mul_distrib, Finset.prod_pow]
    rfl
  simp only [rectangularTangentEnergy, rectangular_frameTensorPower_mul]
  simp_rw [he]
  have hb (a : Fin k → δ) := (Fintype.prod_sum
    (fun (r : Fin k) (j : ι) => |U (a r) j| ^ (p-2) * (U * Z) (a r) j ^ 2)).symm
  simp_rw [hb]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : δ) => ∑ j, |U i j| ^ (p-2) * (U * Z) i j ^ 2)]
  simp

theorem rectangular_powerMomentMatrix_tensorPower {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (k : ℕ) :
    rectangularPowerMomentMatrix (frameTensorPower U k) p = frameTensorPower (rectangularPowerMomentMatrix U p) k := by
  have hr (a : Fin k → δ) (b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) = ∏ r, |U (a r) (b r)| ^ (p-2) := by
    simp only [frameTensorPower, Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ _ (fun r _ => abs_nonneg _) _).symm
  have hw : (Matrix.of (fun a b => |frameTensorPower U k a b| ^ (p-2) * frameTensorPower U k a b)) =
      frameTensorPower (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) k := by
    ext a b
    simp only [Matrix.of_apply]
    rw [hr]
    simp only [frameTensorPower, Matrix.of_apply, Finset.prod_mul_distrib]
  unfold rectangularPowerMomentMatrix
  rw [hw, rectangular_frameTensorPower_transpose, rectangular_frameTensorPower_mul]

theorem rectangular_tangentContraction_tensorPower_moment {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (Z : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) :
    tangentContraction (rectangularPowerMomentMatrix (frameTensorPower U k) p) (frameTensorPower Z k) =
      tangentContraction (rectangularPowerMomentMatrix U p) Z ^ k := by
  rw [rectangular_powerMomentMatrix_tensorPower, tangentContraction_tensorPower]

theorem rectangular_elementary_pair_sum_reorder {δ ι : Type*} [Fintype δ] [Fintype ι] (f : ι → ι → δ → ι → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by
      apply Finset.sum_congr rfl; intro a ha; exact Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro a ha; exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro i hi; exact Finset.sum_comm

theorem rectangular_elementary_skew_energy_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, rectangularTangentEnergy U p (Matrix.single a b 1 - Matrix.single b a 1)) =
      2 * (framePowerSum U (p-2) - framePowerSum U p) := by
  unfold rectangularTangentEnergy
  rw [rectangular_elementary_pair_sum_reorder]
  simp_rw [← Finset.mul_sum]
  simpa only [rpow_weight_identity _ p hp, framePowerSum] using
    rectangular_weighted_skew_trace U (fun i j => |U i j| ^ (p-2)) hrow

theorem rectangular_elementary_symmetric_energy_trace {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, rectangularTangentEnergy U p (Matrix.single a b 1 + Matrix.single b a 1)) =
      2 * (framePowerSum U (p-2) + framePowerSum U p) := by
  unfold rectangularTangentEnergy
  rw [rectangular_elementary_pair_sum_reorder]
  simp_rw [← Finset.mul_sum]
  simpa only [rpow_weight_identity _ p hp, framePowerSum] using
    rectangular_weighted_symmetric_trace U (fun i j => |U i j| ^ (p-2)) hrow

theorem rectangular_elementary_skew_ratio_witness {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hD : 0 < ((Fintype.card ι : ℝ)-1) * framePowerSum U p) :
    ∃ a b, 0 < tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single a b 1 - Matrix.single b a 1) ∧
      rectangularTangentEnergy U p (Matrix.single a b 1 - Matrix.single b a 1) ≤
        ((framePowerSum U (p-2) - framePowerSum U p) /
          (((Fintype.card ι : ℝ)-1) * framePowerSum U p)) *
          tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single a b 1 - Matrix.single b a 1) := by
  have ht := rectangular_elementary_skew_energy_trace U p hp hrow
  have hs := ordered_skew_contraction_trace (rectangularPowerMomentMatrix U p)
  rw [rectangular_momentMatrix_trace U p hp] at hs
  obtain ⟨⟨a,b⟩,hS,hB⟩ := finite_ratio_witness
    (fun s : ι × ι => rectangularTangentEnergy U p (Matrix.single s.1 s.2 1 - Matrix.single s.2 s.1 1))
    (fun s : ι × ι => tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single s.1 s.2 1 - Matrix.single s.2 s.1 1))
    (framePowerSum U (p-2) - framePowerSum U p) (((Fintype.card ι : ℝ)-1) * framePowerSum U p)
    (fun s => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))) hD
    (by simpa only [Fintype.sum_prod_type] using ht)
    (by simpa only [Fintype.sum_prod_type, tangentContraction, mul_assoc] using hs)
  exact ⟨a,b,hS,hB⟩

theorem rectangular_elementary_symmetric_ratio_witness {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hD : 0 < ((Fintype.card ι : ℝ)+1) * framePowerSum U p) :
    ∃ a b, 0 < tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single a b 1 + Matrix.single b a 1) ∧
      rectangularTangentEnergy U p (Matrix.single a b 1 + Matrix.single b a 1) ≤
        ((framePowerSum U (p-2) + framePowerSum U p) /
          (((Fintype.card ι : ℝ)+1) * framePowerSum U p)) *
          tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single a b 1 + Matrix.single b a 1) := by
  have ht := rectangular_elementary_symmetric_energy_trace U p hp hrow
  have hs := ordered_symmetric_contraction_trace (rectangularPowerMomentMatrix U p)
  rw [rectangular_momentMatrix_trace U p hp] at hs
  obtain ⟨⟨a,b⟩,hS,hB⟩ := finite_ratio_witness
    (fun s : ι × ι => rectangularTangentEnergy U p (Matrix.single s.1 s.2 1 + Matrix.single s.2 s.1 1))
    (fun s : ι × ι => tangentContraction (rectangularPowerMomentMatrix U p) (Matrix.single s.1 s.2 1 + Matrix.single s.2 s.1 1))
    (framePowerSum U (p-2) + framePowerSum U p) (((Fintype.card ι : ℝ)+1) * framePowerSum U p)
    (fun s => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))) hD
    (by simpa only [Fintype.sum_prod_type] using ht)
    (by simpa only [Fintype.sum_prod_type, tangentContraction, mul_assoc] using hs)
  exact ⟨a,b,hS,hB⟩

theorem rectangular_factored_actual_negative_curvature {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (Y Z : Matrix ι ι ℝ) (p b : ℝ) (hp : 2 < p)
    (hY : Y.transpose = -Y) (hZ : Z.transpose = Z)
    (hSY : 0 < tangentContraction (rectangularPowerMomentMatrix U p) Y)
    (hSZ : 0 < tangentContraction (rectangularPowerMomentMatrix U p) Z)
    (hTY : rectangularTangentEnergy U p Y ≤ tangentContraction (rectangularPowerMomentMatrix U p) Y)
    (hTZ : rectangularTangentEnergy U p Z ≤ b * tangentContraction (rectangularPowerMomentMatrix U p) Z)
    (hb0 : 0 < b) (hb1 : b < 1) (k : ℕ)
    (hk : Real.log (p-1) / Real.log (1/b) < (k : ℝ)) :
    deriv (deriv (fun t : ℝ => framePowerSum
      ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) p)) 0 < 0 := by
  have hsk := skew_symmetric_kronecker Y (frameTensorPower Z k) hY (symmetric_tensorPower Z hZ k)
  rw [(real_rectangular_exponential_curvature (U ⊗ₖ frameTensorPower U k)
    (Y ⊗ₖ frameTensorPower Z k) p hp hsk).deriv]
  change p * ((p-1) * rectangularTangentEnergy (U ⊗ₖ frameTensorPower U k) p (Y ⊗ₖ frameTensorPower Z k) -
    tangentContraction (rectangularPowerMomentMatrix (U ⊗ₖ frameTensorPower U k) p) (Y ⊗ₖ frameTensorPower Z k)) < 0
  rw [rectangular_tangentEnergy_kronecker, rectangular_tangentEnergy_tensorPower, rectangular_powerMomentMatrix_kronecker,
    tangentContraction_kronecker, rectangular_tangentContraction_tensorPower_moment]
  have hT0 : 0 ≤ rectangularTangentEnergy U p Z := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))
  have hpow := pow_le_pow_left₀ hT0 hTZ k
  have hprod := mul_le_mul hTY hpow (pow_nonneg hT0 k) hSY.le
  rw [mul_pow] at hprod
  have hcut := logarithmic_power_cutoff p b k hp hb0 hb1 hk
  have hpos : 0 < tangentContraction (rectangularPowerMomentMatrix U p) Y *
      tangentContraction (rectangularPowerMomentMatrix U p) Z ^ k := mul_pos hSY (pow_pos hSZ k)
  have hle : rectangularTangentEnergy U p Y * rectangularTangentEnergy U p Z ^ k ≤
      b ^ k * (tangentContraction (rectangularPowerMomentMatrix U p) Y *
        tangentContraction (rectangularPowerMomentMatrix U p) Z ^ k) := by nlinarith [hprod]
  have hlt : (p-1) * (rectangularTangentEnergy U p Y * rectangularTangentEnergy U p Z ^ k) <
      tangentContraction (rectangularPowerMomentMatrix U p) Y * tangentContraction (rectangularPowerMomentMatrix U p) Z ^ k := by
    calc
      _ ≤ (p-1) * (b ^ k * (tangentContraction (rectangularPowerMomentMatrix U p) Y *
        tangentContraction (rectangularPowerMomentMatrix U p) Z ^ k)) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_right hcut hpos]
  exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith [hlt])

theorem rectangular_elementary_factored_negative_direction {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty δ] [Nonempty ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ)
    (hk : Real.log (p-1) / Real.log (1 /
      ((framePowerSum U (p-2) + framePowerSum U p) /
        (((Fintype.card ι : ℝ)+1) * framePowerSum U p))) < (k : ℝ)) :
    ∃ a b c d : ι,
      let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
      let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
      (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
      deriv (deriv (fun t : ℝ => framePowerSum
        ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) p)) 0 < 0 := by
  let q := framePowerSum U p
  let r := framePowerSum U (p-2)
  let n : ℝ := Fintype.card ι
  let B := (r+q)/((n+1)*q)
  have hq : 0 < q := framePowerSum_pos U p hrow
  have hr : 0 ≤ r := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hnR : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hD : 0 < (n-1)*q := mul_pos (by linarith) hq
  have hDplus : 0 < (n+1)*q := mul_pos (by linarith) hq
  have hstrict : r < n*q := rectangular_strict_moment_comparison U p hp hrow hflat
  have hB0 : 0 < B := div_pos (by linarith) hDplus
  have hB1 : B < 1 := (div_lt_one hDplus).mpr (by nlinarith)
  obtain ⟨a,b,hSY,hTY⟩ := rectangular_elementary_skew_ratio_witness U p (by linarith) hrow hD
  obtain ⟨c,d,hSZ,hTZ⟩ := rectangular_elementary_symmetric_ratio_witness U p (by linarith) hrow hDplus
  let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
  have hY : Y.transpose = -Y := by
    dsimp [Y]; simp only [Matrix.transpose_sub, Matrix.transpose_single]; abel
  have hZ : Z.transpose = Z := by
    dsimp [Z]; simp only [Matrix.transpose_add, Matrix.transpose_single]; abel
  have hA : (r-q)/((n-1)*q) < 1 := (div_lt_one hD).mpr (by nlinarith)
  have hTY' : rectangularTangentEnergy U p Y ≤ tangentContraction (rectangularPowerMomentMatrix U p) Y := by
    change rectangularTangentEnergy U p Y ≤ ((r-q)/((n-1)*q)) * tangentContraction (rectangularPowerMomentMatrix U p) Y at hTY
    change 0 < tangentContraction (rectangularPowerMomentMatrix U p) Y at hSY
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.le) hSY.le]
  have hd := rectangular_factored_actual_negative_curvature U Y Z p B hp hY hZ hSY hSZ hTY' hTZ hB0 hB1 k hk
  refine ⟨a,b,c,d,?_,skew_symmetric_kronecker Y (frameTensorPower Z k) hY (symmetric_tensorPower Z hZ k),hd⟩
  intro hzero
  change (Y ⊗ₖ frameTensorPower Z k) = 0 at hzero
  simp [hzero] at hd

theorem rectangular_factored_tensor_preserves_moment_symmetry {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hM : (rectangularPowerMomentMatrix U p).transpose = rectangularPowerMomentMatrix U p)
    (k : ℕ) :
    (rectangularPowerMomentMatrix (U ⊗ₖ frameTensorPower U k) p).transpose =
      rectangularPowerMomentMatrix (U ⊗ₖ frameTensorPower U k) p := by
  rw [rectangular_powerMomentMatrix_kronecker, rectangular_powerMomentMatrix_tensorPower]
  exact symmetric_kronecker _ _ hM (symmetric_tensorPower _ hM k)

theorem rectangular_factored_tensor_orthogonal {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (hU : U * U.transpose = 1) (k : ℕ) :
    (U ⊗ₖ frameTensorPower U k) * (U ⊗ₖ frameTensorPower U k).transpose = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    hU, frameTensorPower_gram U hU k, Matrix.one_kronecker_one]

theorem rectangular_stationary_implies_symmetric_moment {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p)
    (hc : ∀ V : Matrix ι ι ℝ, V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0) :
    (rectangularPowerMomentMatrix U p).transpose = rectangularPowerMomentMatrix U p := by
  ext a b
  let V : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hV : V.transpose = -V := by
    dsimp [V]; simp only [Matrix.transpose_sub, Matrix.transpose_single]; abel
  have h := hc V hV
  rw [(rectangular_exponential_first_variation U V p hp).deriv] at h
  have he := rectangular_first_variation_trace U
    (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) V
  change (∑ i, ∑ j, |U i j| ^ (p-2) * U i j * (U * V) i j) = _ at he
  rw [he] at h
  change p * ((rectangularPowerMomentMatrix U p).transpose * V).trace = 0 at h
  dsimp [V] at h
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single] at h
  simp only [Matrix.transpose_apply, MulOpposite.op_one, one_smul] at h
  change rectangularPowerMomentMatrix U p b a = rectangularPowerMomentMatrix U p a b
  nlinarith

theorem rectangular_factored_tensor_stationary {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 1 < p)
    (hc : ∀ V : Matrix ι ι ℝ, V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0) (k : ℕ)
    (V : Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) (hV : V.transpose = -V) :
    deriv (fun t : ℝ => framePowerSum
      ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • V)) p) 0 = 0 := by
  exact symmetric_moment_implies_stationary _ V p hp hV
    (rectangular_factored_tensor_preserves_moment_symmetry U p (rectangular_stationary_implies_symmetric_moment U p hp hc) k)

theorem rectangular_factored_ratio_range {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty δ] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    0 < (framePowerSum U (p-2) + framePowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * framePowerSum U p) ∧
    (framePowerSum U (p-2) + framePowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * framePowerSum U p) < 1 := by
  have hq : 0 < framePowerSum U p := framePowerSum_pos U p hrow
  have hr : 0 ≤ framePowerSum U (p-2) := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < ((Fintype.card ι : ℝ)+1)*framePowerSum U p := mul_pos (by linarith) hq
  refine ⟨div_pos (by linarith) hD, (div_lt_one hD).mpr ?_⟩
  have hs := rectangular_strict_moment_comparison U p hp hrow hflat
  change framePowerSum U (p-2) < (Fintype.card ι : ℝ) * framePowerSum U p at hs
  nlinarith

theorem rectangular_elementary_factored_ceiling_direction {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty δ] [Nonempty ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    let B := (framePowerSum U (p-2) + framePowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * framePowerSum U p)
    let k := 1 + Nat.ceil (Real.log (p-1) / Real.log (1/B))
    ∃ a b c d : ι,
      let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
      let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
      (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
      deriv (deriv (fun t : ℝ => framePowerSum
        ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) p)) 0 < 0 := by
  dsimp only
  exact rectangular_elementary_factored_negative_direction U p hp hn hrow hflat _ (factored_ceiling_cutoff _)

theorem rectangular_negative_curvature_nonzero_tangent {δ ι : Type*}
    [Fintype δ] [Fintype ι] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (X : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hX : X.transpose = -X)
    (hd : deriv (deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • X)) p)) 0 < 0) :
    U * X ≠ 0 := by
  intro hz
  have hc := rectangular_skew_curve_contraction U
    (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) X hX
  have hzz : U * (X * X) = 0 := by rw [← Matrix.mul_assoc, hz, Matrix.zero_mul]
  rw [hzz] at hc
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at hc
  have hs : tangentContraction (rectangularPowerMomentMatrix U p) X = 0 := by
    change (0 : ℝ) = -tangentContraction (rectangularPowerMomentMatrix U p) X at hc
    linarith
  rw [(real_rectangular_exponential_curvature U X p hp hX).deriv] at hd
  change p * ((p-1) * rectangularTangentEnergy U p X -
    tangentContraction (rectangularPowerMomentMatrix U p) X) < 0 at hd
  have ht : rectangularTangentEnergy U p X = 0 := by
    simp [rectangularTangentEnergy, hz]
  rw [ht,hs] at hd
  norm_num at hd

theorem flat_frame_scales_to_partial_hadamard {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty ι] [DecidableEq δ]
    (U : Matrix δ ι ℝ) (hU : U * U.transpose = 1)
    (hf : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (∀ i j, (Real.sqrt (Fintype.card ι : ℝ) • U) i j = 1 ∨
      (Real.sqrt (Fintype.card ι : ℝ) • U) i j = -1) ∧
    (Real.sqrt (Fintype.card ι : ℝ) • U) *
      (Real.sqrt (Fintype.card ι : ℝ) • U).transpose =
        (Fintype.card ι : ℝ) • (1 : Matrix δ δ ℝ) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro i j
    apply sq_eq_one_iff.mp
    change (Real.sqrt (Fintype.card ι : ℝ) * U i j) ^ 2 = 1
    rw [mul_pow,Real.sq_sqrt hn.le,hf]
    field_simp
  · simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
    rw [← pow_two, Real.sq_sqrt hn.le]

theorem rectangular_ceiling_direction_nonzero_tangent {δ ι : Type*}
    [Fintype δ] [Fintype ι] [Nonempty δ] [Nonempty ι] [DecidableEq δ] [DecidableEq ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    let B := (framePowerSum U (p-2) + framePowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * framePowerSum U p)
    let k := 1 + Nat.ceil (Real.log (p-1) / Real.log (1/B))
    ∃ a b c d : ι,
      let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
      let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
      (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
      (U ⊗ₖ frameTensorPower U k) * (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      deriv (deriv (fun t : ℝ => framePowerSum
        ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) p)) 0 < 0 := by
  dsimp only
  obtain ⟨a,b,c,d,hne,hsk,hd⟩ := rectangular_elementary_factored_ceiling_direction U p hp hn hrow hflat
  exact ⟨a,b,c,d,hne,hsk,rectangular_negative_curvature_nonzero_tangent _ _ p hp hsk hd,hd⟩

end TensorStability
