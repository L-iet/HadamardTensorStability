/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TensorTraceTest
public import TensorStability.FrobeniusTrace
public import TensorStability.Foundations
public import TensorStability.TensorPowers
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TensorStability.ExponentialCurves
public import TensorStability.FirstVariation
public import TensorStability.UnifiedStability
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
namespace TensorStability
open scoped Kronecker

theorem factored_activation_at_power (p α β b : ℝ) (k : ℕ)
    (hp : 2 < p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβb : β ≤ b) (hb0 : 0 < b) (hb1 : b < 1)
    (hk : Real.log (p-1) / Real.log (1/b) < (k : ℝ)) :
    (p-1) * α * β ^ k < 1 := by
  have hpow : β ^ k ≤ b ^ k := pow_le_pow_left₀ hβ0 hβb k
  have hle : α * β ^ k ≤ b ^ k :=
    (mul_le_mul_of_nonneg_right hα1 (pow_nonneg hβ0 k)).trans (by simpa using hpow)
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ p-1)).trans_lt
    (logarithmic_power_cutoff p b k hp hb0 hb1 hk)

theorem factored_hessian_negative (p α β b Sy Sz : ℝ) (k : ℕ)
    (hp : 2 < p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβb : β ≤ b) (hb0 : 0 < b) (hb1 : b < 1)
    (hSy : 0 < Sy) (hSz : 0 < Sz)
    (hk : Real.log (p-1) / Real.log (1/b) < (k : ℝ)) :
    p * Sy * Sz ^ k * ((p-1) * α * β ^ k - 1) < 0 := by
  exact mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr (factored_activation_at_power p α β b k hp hα0 hα1 hβ0 hβb hb0 hb1 hk))

theorem frobenius_positive_ratio_witness {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (b : OrthonormalBasis β ℝ (frobeniusParitySpace ι ε))
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hden : 0 < ((Fintype.card ι : ℝ) + ε) * entryPowerSum U p) :
    ∃ s, 0 < tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix b s) ∧
      tangentEnergy U p (frobeniusBasisMatrix b s) ≤
        ((entryPowerSum U (p-2) + ε * entryPowerSum U p) /
          (((Fintype.card ι : ℝ) + ε) * entryPowerSum U p)) *
          tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix b s) := by
  have hT (s : β) : 0 ≤ tangentEnergy U p (frobeniusBasisMatrix b s) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))
  have ht := frobenius_basis_power_energy ε hε b U p hp hrow
  have hs := frobenius_basis_contraction_trace ε hε b (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p hp] at hs
  change (∑ s, tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix b s)) = _ at hs
  have hnum : 0 ≤ entryPowerSum U (p-2) + ε * entryPowerSum U p := by
    have hz := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => hT s)
    rw [ht] at hz
    linarith
  have hneq := mul_ne_zero_iff.mp (ne_of_gt hden)
  obtain ⟨s, _, hS, hbound⟩ := signed_trace_witness Finset.univ
    (fun s => tangentEnergy U p (frobeniusBasisMatrix b s))
    (fun s => tangentContraction (powerMomentMatrix U p) (frobeniusBasisMatrix b s))
    (fun s _ => hT s) (by rw [hs]; nlinarith [hden]) (div_nonneg hnum hden.le)
    (by rw [ht, hs]; field_simp [hneq.1, hneq.2]; ring_nf <;> exact le_rfl)
  exact ⟨s, hS, hbound⟩

open scoped Kronecker

theorem tangentContraction_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M V : Matrix ι ι ℝ) (N W : Matrix κ κ ℝ) :
    tangentContraction (M ⊗ₖ N) (V ⊗ₖ W) = tangentContraction M V * tangentContraction N W := by
  unfold tangentContraction
  rw [← Matrix.kroneckerMap_transpose]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem powerMomentMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) (p : ℝ) :
    powerMomentMatrix (U ⊗ₖ V) p = powerMomentMatrix U p ⊗ₖ powerMomentMatrix V p := by
  have hw : (Matrix.of (fun i j => |(U ⊗ₖ V) i j| ^ (p-2) * (U ⊗ₖ V) i j)) =
      (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) ⊗ₖ
      (Matrix.of (fun i j => |V i j| ^ (p-2) * V i j)) := by
    ext i j
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,b⟩
    simp only [Matrix.of_apply, Matrix.kronecker_apply, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  unfold powerMomentMatrix
  rw [hw, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]

theorem tangentEnergy_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U Y : Matrix ι ι ℝ) (V Z : Matrix κ κ ℝ) (p : ℝ) :
    tangentEnergy (U ⊗ₖ V) p (Y ⊗ₖ Z) = tangentEnergy U p Y * tangentEnergy V p Z := by
  unfold tangentEnergy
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

theorem skew_symmetric_kronecker {ι κ : Type*} (Y : Matrix ι ι ℝ) (Z : Matrix κ κ ℝ)
    (hY : Y.transpose = -Y) (hZ : Z.transpose = Z) :
    (Y ⊗ₖ Z).transpose = -(Y ⊗ₖ Z) := by
  rw [← Matrix.kroneckerMap_transpose, hY, hZ]
  ext i j
  simp [Matrix.kroneckerMap_apply]

theorem symmetric_kronecker {ι κ : Type*} (Y : Matrix ι ι ℝ) (Z : Matrix κ κ ℝ)
    (hY : Y.transpose = Y) (hZ : Z.transpose = Z) :
    (Y ⊗ₖ Z).transpose = Y ⊗ₖ Z := by
  rw [← Matrix.kroneckerMap_transpose, hY, hZ]

theorem frameTensorPower_mul {ι : Type*} [Fintype ι]
    (U Z : Matrix ι ι ℝ) (k : ℕ) :
    frameTensorPower U k * frameTensorPower Z k = frameTensorPower (U * Z) k := by
  ext a b
  simp only [Matrix.mul_apply, frameTensorPower, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin k) (j : ι) => U (a r) j * Z j (b r))).symm

theorem frameTensorPower_transpose {ι : Type*} (U : Matrix ι ι ℝ) (k : ℕ) :
    (frameTensorPower U k).transpose = frameTensorPower U.transpose k := rfl

theorem frameTensorPower_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (k : ℕ) :
    (frameTensorPower M k).trace = M.trace ^ k := by
  unfold Matrix.trace Matrix.diag frameTensorPower
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : ι) => M i i)]
  simp

theorem tangentContraction_tensorPower {ι : Type*} [Fintype ι]
    (M Z : Matrix ι ι ℝ) (k : ℕ) :
    tangentContraction (frameTensorPower M k) (frameTensorPower Z k) = tangentContraction M Z ^ k := by
  unfold tangentContraction
  rw [frameTensorPower_transpose, frameTensorPower_mul, frameTensorPower_mul,
    frameTensorPower_trace]

theorem tangentEnergy_tensorPower {ι : Type*} [Fintype ι]
    (U Z : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) :
    tangentEnergy (frameTensorPower U k) p (frameTensorPower Z k) = tangentEnergy U p Z ^ k := by
  have hr (a b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) = ∏ r, |U (a r) (b r)| ^ (p-2) := by
    simp only [frameTensorPower, Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ _ (fun r _ => abs_nonneg _) _).symm
  have he (a b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) * frameTensorPower (U * Z) k a b ^ 2 =
        ∏ r, (|U (a r) (b r)| ^ (p-2) * (U * Z) (a r) (b r) ^ 2) := by
    rw [hr, Finset.prod_mul_distrib, Finset.prod_pow]
    rfl
  simp only [tangentEnergy, frameTensorPower_mul]
  simp_rw [he]
  have hb (a : Fin k → ι) := (Fintype.prod_sum
    (fun (r : Fin k) (j : ι) => |U (a r) j| ^ (p-2) * (U * Z) (a r) j ^ 2)).symm
  simp_rw [hb]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : ι) => ∑ j, |U i j| ^ (p-2) * (U * Z) i j ^ 2)]
  simp

theorem powerMomentMatrix_tensorPower {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) :
    powerMomentMatrix (frameTensorPower U k) p = frameTensorPower (powerMomentMatrix U p) k := by
  have hr (a b : Fin k → ι) :
      |frameTensorPower U k a b| ^ (p-2) = ∏ r, |U (a r) (b r)| ^ (p-2) := by
    simp only [frameTensorPower, Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ _ (fun r _ => abs_nonneg _) _).symm
  have hw : (Matrix.of (fun a b => |frameTensorPower U k a b| ^ (p-2) * frameTensorPower U k a b)) =
      frameTensorPower (Matrix.of (fun i j => |U i j| ^ (p-2) * U i j)) k := by
    ext a b
    simp only [Matrix.of_apply]
    rw [hr]
    simp only [frameTensorPower, Matrix.of_apply, Finset.prod_mul_distrib]
  unfold powerMomentMatrix
  rw [hw, frameTensorPower_transpose, frameTensorPower_mul]

theorem symmetric_tensorPower {ι : Type*} (Z : Matrix ι ι ℝ) (hZ : Z.transpose = Z) (k : ℕ) :
    (frameTensorPower Z k).transpose = frameTensorPower Z k := by
  rw [frameTensorPower_transpose, hZ]

theorem tangentContraction_tensorPower_moment {ι : Type*} [Fintype ι]
    (U Z : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) :
    tangentContraction (powerMomentMatrix (frameTensorPower U k) p) (frameTensorPower Z k) =
      tangentContraction (powerMomentMatrix U p) Z ^ k := by
  rw [powerMomentMatrix_tensorPower, tangentContraction_tensorPower]


theorem factored_actual_negative_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y Z : Matrix ι ι ℝ) (p b : ℝ) (hp : 2 < p)
    (hY : Y.transpose = -Y) (hZ : Z.transpose = Z)
    (hSY : 0 < tangentContraction (powerMomentMatrix U p) Y)
    (hSZ : 0 < tangentContraction (powerMomentMatrix U p) Z)
    (hTY : tangentEnergy U p Y ≤ tangentContraction (powerMomentMatrix U p) Y)
    (hTZ : tangentEnergy U p Z ≤ b * tangentContraction (powerMomentMatrix U p) Z)
    (hb0 : 0 < b) (hb1 : b < 1) (k : ℕ)
    (hk : Real.log (p-1) / Real.log (1/b) < (k : ℝ)) :
    deriv (deriv (fun t : ℝ => entryPowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0 := by
  have hsk := skew_symmetric_kronecker Y (frameTensorPower Z k) hY (symmetric_tensorPower Z hZ k)
  rw [(real_exponential_energy_curvature (U ⊗ₖ frameTensorPower U k)
    (Y ⊗ₖ frameTensorPower Z k) p hp hsk).deriv]
  rw [tangentEnergy_kronecker, tangentEnergy_tensorPower, powerMomentMatrix_kronecker,
    tangentContraction_kronecker, tangentContraction_tensorPower_moment]
  have hT0 : 0 ≤ tangentEnergy U p Z := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))
  have hpow := pow_le_pow_left₀ hT0 hTZ k
  have hprod := mul_le_mul hTY hpow (pow_nonneg hT0 k) hSY.le
  rw [mul_pow] at hprod
  have hcut := logarithmic_power_cutoff p b k hp hb0 hb1 hk
  have hpos : 0 < tangentContraction (powerMomentMatrix U p) Y *
      tangentContraction (powerMomentMatrix U p) Z ^ k := mul_pos hSY (pow_pos hSZ k)
  have hle : tangentEnergy U p Y * tangentEnergy U p Z ^ k ≤
      b ^ k * (tangentContraction (powerMomentMatrix U p) Y *
        tangentContraction (powerMomentMatrix U p) Z ^ k) := by nlinarith [hprod]
  have hlt : (p-1) * (tangentEnergy U p Y * tangentEnergy U p Z ^ k) <
      tangentContraction (powerMomentMatrix U p) Y * tangentContraction (powerMomentMatrix U p) Z ^ k := by
    calc
      _ ≤ (p-1) * (b ^ k * (tangentContraction (powerMomentMatrix U p) Y *
        tangentContraction (powerMomentMatrix U p) Z ^ k)) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_right hcut hpos]
  exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith [hlt])

theorem elementary_pair_sum_reorder {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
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

theorem elementary_skew_energy_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, tangentEnergy U p (Matrix.single a b 1 - Matrix.single b a 1)) =
      2 * (entryPowerSum U (p-2) - entryPowerSum U p) := by
  unfold tangentEnergy
  rw [elementary_pair_sum_reorder]
  simp_rw [← Finset.mul_sum]
  simpa only [rpow_weight_identity _ p hp, entryPowerSum] using
    weighted_skew_trace U (fun i j => |U i j| ^ (p-2)) hrow

theorem elementary_symmetric_energy_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∑ a, ∑ b, tangentEnergy U p (Matrix.single a b 1 + Matrix.single b a 1)) =
      2 * (entryPowerSum U (p-2) + entryPowerSum U p) := by
  unfold tangentEnergy
  rw [elementary_pair_sum_reorder]
  simp_rw [← Finset.mul_sum]
  simpa only [rpow_weight_identity _ p hp, entryPowerSum] using
    weighted_symmetric_trace U (fun i j => |U i j| ^ (p-2)) hrow

theorem finite_ratio_witness {β : Type*} [Fintype β] (T S : β → ℝ) (A D : ℝ)
    (hT : ∀ s, 0 ≤ T s) (hD : 0 < D)
    (ht : (∑ s, T s) = 2 * A) (hs : (∑ s, S s) = 2 * D) :
    ∃ s, 0 < S s ∧ T s ≤ (A / D) * S s := by
  have hA : 0 ≤ A := by
    have h := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => hT s)
    rw [ht] at h; linarith
  obtain ⟨s, _, hS, hb⟩ := signed_trace_witness Finset.univ T S
    (fun s _ => hT s) (by rw [hs]; positivity) (div_nonneg hA hD.le)
    (by rw [ht,hs]; field_simp [ne_of_gt hD] <;> first | exact le_rfl | nlinarith)
  exact ⟨s,hS,hb⟩

theorem elementary_skew_ratio_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hD : 0 < ((Fintype.card ι : ℝ)-1) * entryPowerSum U p) :
    ∃ a b, 0 < tangentContraction (powerMomentMatrix U p) (Matrix.single a b 1 - Matrix.single b a 1) ∧
      tangentEnergy U p (Matrix.single a b 1 - Matrix.single b a 1) ≤
        ((entryPowerSum U (p-2) - entryPowerSum U p) /
          (((Fintype.card ι : ℝ)-1) * entryPowerSum U p)) *
          tangentContraction (powerMomentMatrix U p) (Matrix.single a b 1 - Matrix.single b a 1) := by
  have ht := elementary_skew_energy_trace U p hp hrow
  have hs := ordered_skew_contraction_trace (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p hp] at hs
  obtain ⟨⟨a,b⟩,hS,hB⟩ := finite_ratio_witness
    (fun s : ι × ι => tangentEnergy U p (Matrix.single s.1 s.2 1 - Matrix.single s.2 s.1 1))
    (fun s : ι × ι => tangentContraction (powerMomentMatrix U p) (Matrix.single s.1 s.2 1 - Matrix.single s.2 s.1 1))
    (entryPowerSum U (p-2) - entryPowerSum U p) (((Fintype.card ι : ℝ)-1) * entryPowerSum U p)
    (fun s => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))) hD
    (by simpa only [Fintype.sum_prod_type] using ht)
    (by simpa only [Fintype.sum_prod_type, tangentContraction, mul_assoc] using hs)
  exact ⟨a,b,hS,hB⟩

theorem elementary_symmetric_ratio_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hD : 0 < ((Fintype.card ι : ℝ)+1) * entryPowerSum U p) :
    ∃ a b, 0 < tangentContraction (powerMomentMatrix U p) (Matrix.single a b 1 + Matrix.single b a 1) ∧
      tangentEnergy U p (Matrix.single a b 1 + Matrix.single b a 1) ≤
        ((entryPowerSum U (p-2) + entryPowerSum U p) /
          (((Fintype.card ι : ℝ)+1) * entryPowerSum U p)) *
          tangentContraction (powerMomentMatrix U p) (Matrix.single a b 1 + Matrix.single b a 1) := by
  have ht := elementary_symmetric_energy_trace U p hp hrow
  have hs := ordered_symmetric_contraction_trace (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p hp] at hs
  obtain ⟨⟨a,b⟩,hS,hB⟩ := finite_ratio_witness
    (fun s : ι × ι => tangentEnergy U p (Matrix.single s.1 s.2 1 + Matrix.single s.2 s.1 1))
    (fun s : ι × ι => tangentContraction (powerMomentMatrix U p) (Matrix.single s.1 s.2 1 + Matrix.single s.2 s.1 1))
    (entryPowerSum U (p-2) + entryPowerSum U p) (((Fintype.card ι : ℝ)+1) * entryPowerSum U p)
    (fun s => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))) hD
    (by simpa only [Fintype.sum_prod_type] using ht)
    (by simpa only [Fintype.sum_prod_type, tangentContraction, mul_assoc] using hs)
  exact ⟨a,b,hS,hB⟩

theorem elementary_factored_negative_direction {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) (k : ℕ)
    (hk : Real.log (p-1) / Real.log (1 /
      ((entryPowerSum U (p-2) + entryPowerSum U p) /
        (((Fintype.card ι : ℝ)+1) * entryPowerSum U p))) < (k : ℝ)) :
    ∃ a b c d : ι,
      let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
      let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
      (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
      deriv (deriv (fun t : ℝ => entryPowerSum
        (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0 := by
  let q := entryPowerSum U p
  let r := entryPowerSum U (p-2)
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
  obtain ⟨a,b,hSY,hTY⟩ := elementary_skew_ratio_witness U p (by linarith) hrow hD
  obtain ⟨c,d,hSZ,hTZ⟩ := elementary_symmetric_ratio_witness U p (by linarith) hrow hDplus
  let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
  have hY : Y.transpose = -Y := by
    dsimp [Y]; simp only [Matrix.transpose_sub, Matrix.transpose_single]; abel
  have hZ : Z.transpose = Z := by
    dsimp [Z]; simp only [Matrix.transpose_add, Matrix.transpose_single]; abel
  have hA : (r-q)/((n-1)*q) < 1 := (div_lt_one hD).mpr (by nlinarith)
  have hTY' : tangentEnergy U p Y ≤ tangentContraction (powerMomentMatrix U p) Y := by
    change tangentEnergy U p Y ≤ ((r-q)/((n-1)*q)) * tangentContraction (powerMomentMatrix U p) Y at hTY
    change 0 < tangentContraction (powerMomentMatrix U p) Y at hSY
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.le) hSY.le]
  have hd := factored_actual_negative_curvature U Y Z p B hp hY hZ hSY hSZ hTY' hTZ hB0 hB1 k hk
  refine ⟨a,b,c,d,?_,skew_symmetric_kronecker Y (frameTensorPower Z k) hY (symmetric_tensorPower Z hZ k),hd⟩
  intro hzero
  change (Y ⊗ₖ frameTensorPower Z k) = 0 at hzero
  simp [hzero, realExponentialCurve] at hd

theorem factored_ceiling_cutoff (x : ℝ) : x < ((1 + Nat.ceil x : ℕ) : ℝ) := by
  have h := Nat.le_ceil x
  push_cast
  linarith

theorem factored_tensor_preserves_moment_symmetry {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hM : (powerMomentMatrix U p).transpose = powerMomentMatrix U p)
    (k : ℕ) :
    (powerMomentMatrix (U ⊗ₖ frameTensorPower U k) p).transpose =
      powerMomentMatrix (U ⊗ₖ frameTensorPower U k) p := by
  rw [powerMomentMatrix_kronecker, powerMomentMatrix_tensorPower]
  exact symmetric_kronecker _ _ hM (symmetric_tensorPower _ hM k)

theorem factored_tensor_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (k : ℕ) :
    (U ⊗ₖ frameTensorPower U k) * (U ⊗ₖ frameTensorPower U k).transpose = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    hU, frameTensorPower_gram U hU k, Matrix.one_kronecker_one]

theorem stationary_implies_symmetric_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 1 < p)
    (hc : ∀ V : Matrix ι ι ℝ, V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0) :
    (powerMomentMatrix U p).transpose = powerMomentMatrix U p := by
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
  change p * ((powerMomentMatrix U p).transpose * V).trace = 0 at h
  dsimp [V] at h
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single] at h
  simp only [Matrix.transpose_apply, MulOpposite.op_one, one_smul] at h
  change powerMomentMatrix U p b a = powerMomentMatrix U p a b
  nlinarith

theorem factored_tensor_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 1 < p)
    (hc : ∀ V : Matrix ι ι ℝ, V.transpose = -V →
      deriv (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • V)) p) 0 = 0) (k : ℕ)
    (V : Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) (hV : V.transpose = -V) :
    deriv (fun t : ℝ => framePowerSum
      ((U ⊗ₖ frameTensorPower U k) * NormedSpace.exp (t • V)) p) 0 = 0 := by
  exact symmetric_moment_implies_stationary _ V p hp hV
    (factored_tensor_preserves_moment_symmetry U p (stationary_implies_symmetric_moment U p hp hc) k)

theorem factored_ratio_range {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    0 < (entryPowerSum U (p-2) + entryPowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * entryPowerSum U p) ∧
    (entryPowerSum U (p-2) + entryPowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * entryPowerSum U p) < 1 := by
  have hq : 0 < entryPowerSum U p := framePowerSum_pos U p hrow
  have hr : 0 ≤ entryPowerSum U (p-2) := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < ((Fintype.card ι : ℝ)+1)*entryPowerSum U p := mul_pos (by linarith) hq
  refine ⟨div_pos (by linarith) hD, (div_lt_one hD).mpr ?_⟩
  have hs := rectangular_strict_moment_comparison U p hp hrow hflat
  change entryPowerSum U (p-2) < (Fintype.card ι : ℝ) * entryPowerSum U p at hs
  nlinarith

theorem elementary_factored_ceiling_direction {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    let B := (entryPowerSum U (p-2) + entryPowerSum U p) /
      (((Fintype.card ι : ℝ)+1) * entryPowerSum U p)
    let k := 1 + Nat.ceil (Real.log (p-1) / Real.log (1/B))
    ∃ a b c d : ι,
      let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
      let Z : Matrix ι ι ℝ := Matrix.single c d 1 + Matrix.single d c 1
      (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
      (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
      deriv (deriv (fun t : ℝ => entryPowerSum
        (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0 := by
  dsimp only
  exact elementary_factored_negative_direction U p hp hn hrow hflat _ (factored_ceiling_cutoff _)

end TensorStability
