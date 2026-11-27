/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ReflectionThreshold
@[expose] public section
namespace TensorStability
open Finset

theorem ordered_tracefree_symmetric_coordinate_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (j : ι) :
    (∑ a, ∑ b, (u a * (if b = j then 1 else 0) +
      u b * (if a = j then 1 else 0) -
      (if a = b then 2 / (Fintype.card ι : ℝ) else 0) * u j) ^ 2) =
    2 * ((∑ a, (u a) ^ 2) +
      (1 - 2 / (Fintype.card ι : ℝ)) * (u j) ^ 2) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [ordered_symmetric_coordinate_trace]
  simp [mul_ite, ite_mul, ← Finset.mul_sum]
  field_simp [hn]
  simp [mul_ite, ite_mul]
  field_simp [hn]
  ring_nf
  simp [mul_ite, ite_mul]
  field_simp [hn]
  <;> ring

noncomputable def tracefreeSymmetricGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) : Matrix ι ι ℝ :=
  Matrix.single a b 1 + Matrix.single b a 1 -
    (if a = b then 2 / (Fintype.card ι : ℝ) else 0) • 1

theorem tracefreeSymmetricGenerator_symmetric {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b : ι) :
    (tracefreeSymmetricGenerator a b).transpose = tracefreeSymmetricGenerator a b := by
  by_cases hab : a = b <;>
    simp [tracefreeSymmetricGenerator, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_smul, hab, add_comm]

theorem tracefreeSymmetricGenerator_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ι) :
    (tracefreeSymmetricGenerator a b).trace = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  by_cases hab : a = b
  · subst b
    norm_num [tracefreeSymmetricGenerator, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, hn]
  · simp [tracefreeSymmetricGenerator, hab, Ne.symm hab, Matrix.trace_add]

theorem tracefreeSymmetricGenerator_mul_apply {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (a b i j : ι) :
    (U * tracefreeSymmetricGenerator a b : Matrix ι ι ℝ) i j =
      U i a * (if b = j then 1 else 0) +
      U i b * (if a = j then 1 else 0) -
      (if a = b then 2 / (Fintype.card ι : ℝ) else 0) * U i j := by
  unfold tracefreeSymmetricGenerator
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hab : a = b <;>
    simp_all [Matrix.mul_apply, Matrix.single] <;> ring

theorem matrix_ordered_tracefree_symmetric_coordinate_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (i j : ι) :
    (∑ a, ∑ b, ((U * tracefreeSymmetricGenerator a b : Matrix ι ι ℝ) i j)^2) =
      2 * ((∑ a, (U i a)^2) +
        (1 - 2 / (Fintype.card ι : ℝ)) * (U i j)^2) := by
  simp_rw [tracefreeSymmetricGenerator_mul_apply]
  exact ordered_tracefree_symmetric_coordinate_trace (U i) j

theorem weighted_tracefree_symmetric_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U w : Matrix ι ι ℝ) (hrow : ∀ i, (∑ j, (U i j)^2) = 1) :
    (∑ i, ∑ j, w i j *
      (∑ a, ∑ b, ((U * tracefreeSymmetricGenerator a b : Matrix ι ι ℝ) i j)^2)) =
      2 * ((∑ i, ∑ j, w i j) +
        (1 - 2 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, w i j * (U i j)^2) := by
  simp_rw [matrix_ordered_tracefree_symmetric_coordinate_trace, hrow]
  have heq (i j : ι) :
      w i j * (2 * (1 + (1 - 2 / (Fintype.card ι : ℝ)) * U i j^2)) =
      2 * w i j + 2 * (1 - 2 / (Fintype.card ι : ℝ)) * (w i j * U i j^2) := by ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem elementary_tracefree_symmetric_energy_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j^2) = 1) :
    (∑ a, ∑ b, tangentEnergy U p (tracefreeSymmetricGenerator a b)) =
      2 * (entryPowerSum U (p-2) +
        (1 - 2 / (Fintype.card ι : ℝ)) * entryPowerSum U p) := by
  unfold tangentEnergy
  rw [elementary_pair_sum_reorder]
  simp_rw [← Finset.mul_sum]
  simpa only [rpow_weight_identity _ p hp, entryPowerSum] using
    weighted_tracefree_symmetric_trace U (fun i j => |U i j|^(p-2)) hrow

theorem tracefree_symmetric_contraction_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a b : ι) :
    tangentContraction M (tracefreeSymmetricGenerator a b) =
      M a a + M b b + (if a = b then 2 * M a a else 0) -
      (if a = b then 8 / (Fintype.card ι : ℝ) * M a a -
        (2 / (Fintype.card ι : ℝ))^2 * M.trace else 0) := by
  by_cases hab : a = b
  · subst b
    simp [tracefreeSymmetricGenerator, tangentContraction,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_single,
      Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, Matrix.single_mul_single_same,
      Matrix.trace_mul_single, smul_smul]
    ring
  · simpa [tracefreeSymmetricGenerator, hab, tangentContraction] using
      symmetric_contraction_trace M a b

theorem ordered_tracefree_symmetric_contraction_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ) :
    (∑ a, ∑ b, tangentContraction M (tracefreeSymmetricGenerator a b)) =
      2 * ((Fintype.card ι : ℝ) + 1 - 2 / (Fintype.card ι : ℝ)) * M.trace := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp_rw [tracefree_symmetric_contraction_trace, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
  field_simp [hn]
  <;> ring

theorem elementary_tracefree_symmetric_ratio_witness {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hrow : ∀ i, (∑ j, U i j^2) = 1)
    (hD : 0 < ((Fintype.card ι : ℝ)+1-2/(Fintype.card ι : ℝ)) * entryPowerSum U p) :
    ∃ a b, 0 < tangentContraction (powerMomentMatrix U p) (tracefreeSymmetricGenerator a b) ∧
      tangentEnergy U p (tracefreeSymmetricGenerator a b) ≤
        ((entryPowerSum U (p-2) + (1-2/(Fintype.card ι : ℝ))*entryPowerSum U p) /
          (((Fintype.card ι : ℝ)+1-2/(Fintype.card ι : ℝ))*entryPowerSum U p)) *
          tangentContraction (powerMomentMatrix U p) (tracefreeSymmetricGenerator a b) := by
  have ht := elementary_tracefree_symmetric_energy_trace U p hp hrow
  have hs := ordered_tracefree_symmetric_contraction_trace (powerMomentMatrix U p)
  rw [powerMomentMatrix_trace U p hp] at hs
  obtain ⟨⟨a,b⟩,hS,hB⟩ := finite_ratio_witness
    (fun s : ι × ι => tangentEnergy U p (tracefreeSymmetricGenerator s.1 s.2))
    (fun s : ι × ι => tangentContraction (powerMomentMatrix U p) (tracefreeSymmetricGenerator s.1 s.2))
    (entryPowerSum U (p-2) + (1-2/(Fintype.card ι : ℝ))*entryPowerSum U p)
    (((Fintype.card ι : ℝ)+1-2/(Fintype.card ι : ℝ))*entryPowerSum U p)
    (fun s => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))) hD
    (by simpa only [Fintype.sum_prod_type] using ht)
    (by simpa only [Fintype.sum_prod_type, mul_assoc] using hs)
  exact ⟨a,b,hS,hB⟩

theorem tracefree_ratio_strict_bounds (n q r : ℝ)
    (hn : 2 ≤ n) (hq : 0 < q) (hr : 0 < r) (hrn : r < n*q) :
    0 < (n*r+(n-2)*q)/((n+2)*(n-1)*q) ∧
    (n*r+(n-2)*q)/((n+2)*(n-1)*q) < (r+q)/((n+1)*q) ∧
    (r+q)/((n+1)*q) < 1 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hn2 : 0 < n+2 := by linarith
  have hnp : 0 < n+1 := by linarith
  have hd : 0 < (n+2)*(n-1)*q := by positivity
  have hd' : 0 < (n+1)*q := by positivity
  refine ⟨div_pos ?_ hd, (div_lt_div_iff₀ hd hd').2 ?_, (div_lt_one hd').2 ?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos hn0 hr) (mul_nonneg (by linarith) hq.le)
  · nlinarith [mul_pos hq (sub_pos.mpr hrn)]
  · nlinarith

open scoped Kronecker
theorem factored_actual_curvature_of_ratio {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U Y Z : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hY : Y.transpose = -Y) (hZ : Z.transpose = Z)
    (hSY : 0 < tangentContraction (powerMomentMatrix U p) Y)
    (hSZ : 0 < tangentContraction (powerMomentMatrix U p) Z) (k : ℕ)
    (hk : (p-1) *
      (tangentEnergy U p Y / tangentContraction (powerMomentMatrix U p) Y) *
      (tangentEnergy U p Z / tangentContraction (powerMomentMatrix U p) Z)^k < 1) :
    deriv (deriv (fun t : ℝ => entryPowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0 := by
  have hsk := skew_symmetric_kronecker Y (frameTensorPower Z k) hY (symmetric_tensorPower Z hZ k)
  rw [(real_exponential_energy_curvature (U ⊗ₖ frameTensorPower U k)
    (Y ⊗ₖ frameTensorPower Z k) p hp hsk).deriv]
  rw [tangentEnergy_kronecker, tangentEnergy_tensorPower, powerMomentMatrix_kronecker,
    tangentContraction_kronecker, tangentContraction_tensorPower_moment]
  have hd : 0 < tangentContraction (powerMomentMatrix U p) Y *
      tangentContraction (powerMomentMatrix U p) Z^k := mul_pos hSY (pow_pos hSZ k)
  rw [div_pow] at hk
  have heq : (p-1) *
      (tangentEnergy U p Y / tangentContraction (powerMomentMatrix U p) Y) *
      (tangentEnergy U p Z^k / tangentContraction (powerMomentMatrix U p) Z^k) =
      ((p-1) * (tangentEnergy U p Y * tangentEnergy U p Z^k)) /
      (tangentContraction (powerMomentMatrix U p) Y * tangentContraction (powerMomentMatrix U p) Z^k) := by ring
  rw [heq, div_lt_one hd] at hk
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

theorem tracefree_ratio_formula (n q r : ℝ) (hn : 2 ≤ n) (hq : 0 < q) :
    (r+(1-2/n)*q)/((n+1-2/n)*q) =
      (n*r+(n-2)*q)/((n+2)*(n-1)*q) := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n-1 ≠ 0 := by linarith
  have hn2 : n+2 ≠ 0 := by linarith
  have hm : n+1-2/n ≠ 0 := by
    have he : (n+1-2/n)*n = (n+2)*(n-1) := by field_simp; ring
    intro hz
    rw [hz, zero_mul] at he
    exact (mul_ne_zero hn2 hn1) he.symm
  apply (div_eq_div_iff (mul_ne_zero hm hq.ne')
    (mul_ne_zero (mul_ne_zero hn2 hn1) hq.ne')).2
  field_simp [hn0]
  <;> ring

theorem tracefree_activation_ratio_selection {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j^2) = 1)
    (hflat : ¬ ∀ i j, U i j^2 = 1/(Fintype.card ι : ℝ)) :
    let n : ℝ := Fintype.card ι
    let q := entryPowerSum U p
    let r := entryPowerSum U (p-2)
    let b0 := (n*r+(n-2)*q)/((n+2)*(n-1)*q)
    ∃ Y Z : Matrix ι ι ℝ,
      Y.transpose = -Y ∧ Z.transpose = Z ∧ Z.trace = 0 ∧
      0 < tangentContraction (powerMomentMatrix U p) Y ∧
      0 < tangentContraction (powerMomentMatrix U p) Z ∧
      tangentEnergy U p Y / tangentContraction (powerMomentMatrix U p) Y ≤
        (r-q)/((n-1)*q) ∧ (r-q)/((n-1)*q) < 1 ∧
      tangentEnergy U p Z / tangentContraction (powerMomentMatrix U p) Z ≤ b0 ∧
      0 < b0 ∧ b0 < (r+q)/((n+1)*q) ∧ (r+q)/((n+1)*q) < 1 := by
  let n : ℝ := Fintype.card ι
  let q := entryPowerSum U p
  let r := entryPowerSum U (p-2)
  have hnR : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hq : 0 < q := framePowerSum_pos U p hrow
  have hr : 0 < r := framePowerSum_pos U (p-2) hrow
  have hs : r < n*q := rectangular_strict_moment_comparison U p hp hrow hflat
  have hD : 0 < (n-1)*q := mul_pos (by linarith) hq
  have hm : 0 < n+1-2/n := by
    apply (lt_sub_iff_add_lt).2
    have hdiv : 2/n ≤ 1 := (div_le_one hn0).2 hnR
    linarith
  obtain ⟨a,b,hSY,hTY⟩ := elementary_skew_ratio_witness U p (by linarith) hrow hD
  obtain ⟨c,d,hSZ,hTZ⟩ := elementary_tracefree_symmetric_ratio_witness U p
    (by linarith) hrow (mul_pos hm hq)
  let Y : Matrix ι ι ℝ := Matrix.single a b 1 - Matrix.single b a 1
  let Z : Matrix ι ι ℝ := tracefreeSymmetricGenerator c d
  have hY : Y.transpose = -Y := by
    dsimp [Y]; simp only [Matrix.transpose_sub, Matrix.transpose_single]; abel
  change tangentEnergy U p Z ≤ ((r+(1-2/n)*q)/((n+1-2/n)*q)) *
    tangentContraction (powerMomentMatrix U p) Z at hTZ
  rw [tracefree_ratio_formula n q r hnR hq] at hTZ
  refine ⟨Y,Z,hY,tracefreeSymmetricGenerator_symmetric c d,
    tracefreeSymmetricGenerator_trace c d,hSY,hSZ,
    (div_le_iff₀ hSY).2 hTY, (div_lt_one hD).2 ?_,
    (div_le_iff₀ hSZ).2 hTZ, tracefree_ratio_strict_bounds n q r hnR hq hr hs⟩
  nlinarith

theorem tracefree_activation {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hn : 2 ≤ Fintype.card ι) (hrow : ∀ i, (∑ j, U i j^2) = 1)
    (hflat : ¬ ∀ i j, U i j^2 = 1/(Fintype.card ι : ℝ)) :
    let n : ℝ := Fintype.card ι
    let q := entryPowerSum U p
    let r := entryPowerSum U (p-2)
    let b0 := (n*r+(n-2)*q)/((n+2)*(n-1)*q)
    ∃ Y Z : Matrix ι ι ℝ,
      Y.transpose = -Y ∧ Z.transpose = Z ∧ Z.trace = 0 ∧
      0 < tangentContraction (powerMomentMatrix U p) Y ∧
      0 < tangentContraction (powerMomentMatrix U p) Z ∧
      tangentEnergy U p Y / tangentContraction (powerMomentMatrix U p) Y ≤
        (r-q)/((n-1)*q) ∧ (r-q)/((n-1)*q) < 1 ∧
      tangentEnergy U p Z / tangentContraction (powerMomentMatrix U p) Z ≤ b0 ∧
      0 < b0 ∧ b0 < (r+q)/((n+1)*q) ∧ (r+q)/((n+1)*q) < 1 ∧
      (∀ k : ℕ, (p-1) *
        (tangentEnergy U p Y / tangentContraction (powerMomentMatrix U p) Y) *
        (tangentEnergy U p Z / tangentContraction (powerMomentMatrix U p) Z)^k < 1 →
        (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
        (Y ⊗ₖ frameTensorPower Z k).transpose = -(Y ⊗ₖ frameTensorPower Z k) ∧
        deriv (deriv (fun t : ℝ => entryPowerSum
          (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0) ∧
      (let k := 1 + Nat.ceil (Real.log (p-1)/Real.log (1/b0))
       (Y ⊗ₖ frameTensorPower Z k) ≠ 0 ∧
       deriv (deriv (fun t : ℝ => entryPowerSum
         (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0) := by
  dsimp only
  obtain ⟨Y,Z,hY,hZ,htr,hSY,hSZ,hα,hA,hβ,hB0,hBb,hb1⟩ :=
    tracefree_activation_ratio_selection U p hp hn hrow hflat
  let b0 := ((Fintype.card ι : ℝ)*entryPowerSum U (p-2)+
    ((Fintype.card ι : ℝ)-2)*entryPowerSum U p) /
    (((Fintype.card ι : ℝ)+2)*((Fintype.card ι : ℝ)-1)*entryPowerSum U p)
  have hB1 : b0 < 1 := hBb.trans hb1
  have hTY : tangentEnergy U p Y ≤ tangentContraction (powerMomentMatrix U p) Y :=
    (div_le_one hSY).1 (hα.trans hA.le)
  have hTZ : tangentEnergy U p Z ≤ b0*tangentContraction (powerMomentMatrix U p) Z :=
    (div_le_iff₀ hSZ).1 hβ
  have hnz (k : ℕ)
      (hd : deriv (deriv (fun t : ℝ => entryPowerSum
        (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0 < 0) :
      Y ⊗ₖ frameTensorPower Z k ≠ 0 := by
    intro hz
    rw [hz] at hd
    simp [realExponentialCurve] at hd
  refine ⟨Y,Z,hY,hZ,htr,hSY,hSZ,hα,hA,hβ,hB0,hBb,hb1,?_,?_⟩
  · intro k hk
    have hd := factored_actual_curvature_of_ratio U Y Z p hp hY hZ hSY hSZ k hk
    exact ⟨hnz k hd,skew_symmetric_kronecker Y _ hY (symmetric_tensorPower Z hZ k),hd⟩
  · have hd := factored_actual_negative_curvature U Y Z p b0 hp hY hZ hSY hSZ
      hTY hTZ hB0 hB1 _ (factored_ceiling_cutoff _)
    exact ⟨hnz _ hd,hd⟩

end TensorStability
