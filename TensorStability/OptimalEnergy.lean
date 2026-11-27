/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.UnifiedStability
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
namespace TensorStability

theorem isCompact_orthogonal_frames (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact {U : Matrix ι ι ℝ | U * U.transpose = 1} := by
  let box : Set (Matrix ι ι ℝ) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1))
  have hb0 : IsCompact {U : Matrix ι ι ℝ | ∀ i j, U i j ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun i : ι => isCompact_pi_infinite (fun j : ι => isCompact_Icc))
  have he : box = {U : Matrix ι ι ℝ | ∀ i j, U i j ∈ Set.Icc (-1 : ℝ) 1} := by
    ext U
    simp [box, Set.pi]
    rfl
  have hb : IsCompact box := by rw [he]; exact hb0
  have hc : IsClosed {U : Matrix ι ι ℝ | U * U.transpose = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  apply hb.of_isClosed_subset hc
  intro U hU
  intro i hi j hj
  have hr : (∑ a, U i a ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hs : U i j ^ 2 ≤ 1 := by
    rw [← hr]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (U i a)) (Finset.mem_univ j)
  constructor <;> nlinarith [sq_nonneg (U i j - 1), sq_nonneg (U i j + 1)]

theorem continuous_framePowerSum {δ ι : Type*} [Fintype δ] [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) : Continuous (fun U : Matrix δ ι ℝ => framePowerSum U p) := by
  unfold framePowerSum
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  exact ((continuous_apply j).comp (continuous_apply i)).abs.rpow_const (fun _ => Or.inr hp)

theorem exists_orthogonal_energy_minimizer (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ U : Matrix ι ι ℝ, U * U.transpose = 1 ∧
      IsMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p) {Q | Q * Q.transpose = 1} U := by
  exact (isCompact_orthogonal_frames ι).exists_isMinOn
    ⟨1,by simp⟩ (continuous_framePowerSum p hp).continuousOn

noncomputable def optimalOrthogonalEnergy (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ U : Matrix ι ι ℝ, U * U.transpose = 1 ∧ r = framePowerSum U p}

theorem optimalOrthogonalEnergy_eq_minimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1)
    (hmin : IsMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p) {Q | Q * Q.transpose = 1} U) :
    optimalOrthogonalEnergy ι p = framePowerSum U p := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨U,hU,rfl⟩
  · rintro r ⟨Q,hQ,rfl⟩
    exact hmin hQ

theorem optimalOrthogonalEnergy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp : 0 ≤ p) (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1) :
    optimalOrthogonalEnergy ι p ≤ framePowerSum U p := by
  obtain ⟨V,hV,hm⟩ := exists_orthogonal_energy_minimizer ι p hp
  rw [optimalOrthogonalEnergy_eq_minimizer p V hV hm]
  exact hm hU

theorem nonflat_tensor_strict_energy_improvement {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (p : ℝ) (hp : 2 < p)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      Q * Q.transpose = 1 ∧ framePowerSum Q p < framePowerSum U p ^ k := by
  have hrow (i : ι) : (∑ j, U i j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hn : ¬ ∀ k : ℕ, 0 < k → IsLocalMinOn
      (fun Q : Matrix (Fin k → ι) (Fin k → ι) ℝ => framePowerSum Q p)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k) := by
    intro h
    exact hflat (real_tensor_stable_minimum_is_flat U p hp hrow h)
  push Not at hn
  obtain ⟨k,hk,hn⟩ := hn
  have hex : ∃ Q : Matrix (Fin k → ι) (Fin k → ι) ℝ,
      Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose ∧
      framePowerSum Q p < framePowerSum (frameTensorPower U k) p := by
    by_contra hx
    push Not at hx
    apply hn
    apply IsMinOn.isLocalMinOn
    intro Q hQ
    exact hx Q hQ
  obtain ⟨Q,hQ,hlt⟩ := hex
  refine ⟨k,hk,Q,?_,?_⟩
  · simpa only [frameTensorPower_gram U hU k] using hQ
  · simpa only [framePowerSum,frameTensorPower_energy] using hlt

theorem optimal_energy_strict_if_no_hadamard {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ℝ) (hp : 2 < p)
    (hH : ¬ ∃ H : Matrix ι ι ℝ, Matrix.IsHadamard H) :
    ∃ k : ℕ, 0 < k ∧ optimalOrthogonalEnergy (Fin k → ι) p < optimalOrthogonalEnergy ι p ^ k := by
  obtain ⟨U,hU,hm⟩ := exists_orthogonal_energy_minimizer ι p (by linarith)
  have hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    intro hf
    exact hH ⟨_,flat_orthogonal_scaled_hadamard U hU hf⟩
  obtain ⟨k,hk,Q,hQ,hlt⟩ := nonflat_tensor_strict_energy_improvement U hU p hp hflat
  refine ⟨k,hk,?_⟩
  rw [optimalOrthogonalEnergy_eq_minimizer p U hU hm]
  exact (optimalOrthogonalEnergy_le p (by linarith) Q hQ).trans_lt hlt

theorem hadamard_normalizes_to_flat_orthogonal {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : Matrix.IsHadamard H) :
    ∃ U : Matrix ι ι ℝ, U * U.transpose = 1 ∧
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  let a : ℝ := 1 / Real.sqrt (Fintype.card ι : ℝ)
  have ha : a ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt hn.le]
  refine ⟨a • H,?_,?_⟩
  · have hg := hH.mul_conjTranspose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hg
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul]
    rw [← mul_assoc, ← pow_two, ha]
    have he : (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) = 1 := by field_simp
    rw [he,one_smul]
  · intro i j
    have he : H i j ^ 2 = 1 := by
      rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h
      all_goals rw [h]; norm_num
    change (a * H i j) ^ 2 = _
    rw [mul_pow,ha,he,mul_one]

theorem flat_orthogonal_energy_is_minimum {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (p : ℝ) (hp : 2 ≤ p)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    optimalOrthogonalEnergy ι p = framePowerSum U p := by
  apply optimalOrthogonalEnergy_eq_minimizer p U hU
  intro Q hQ
  apply flat_frame_global_minimum U Q p hp _ hflat (hQ.trans hU.symm)
  intro i
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h

theorem optimal_energy_all_powers_equality_iff_hadamard {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ℝ) (hp : 2 < p) :
    (∀ k : ℕ, 0 < k → optimalOrthogonalEnergy (Fin k → ι) p = optimalOrthogonalEnergy ι p ^ k) ↔
      ∃ H : Matrix ι ι ℝ, Matrix.IsHadamard H := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨k,hk,hlt⟩ := optimal_energy_strict_if_no_hadamard p hp hn
    rw [he k hk] at hlt
    exact (lt_irrefl _) hlt
  · rintro ⟨H,hH⟩ k hk
    obtain ⟨U,hU,hflat⟩ := hadamard_normalizes_to_flat_orthogonal H hH
    rw [flat_orthogonal_energy_is_minimum U hU p hp.le hflat,
      flat_orthogonal_energy_is_minimum (frameTensorPower U k) (frameTensorPower_gram U hU k)
        p hp.le (frameTensorPower_flat U hflat k)]
    exact frameTensorPower_energy U k p

end TensorStability
