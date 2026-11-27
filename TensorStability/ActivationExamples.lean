/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ReflectionThreshold
@[expose] public section
namespace TensorStability
open scoped Topology

set_option maxRecDepth 4096 in
theorem hundredth_root_lower_integer : 2*(1004062 : ℕ)^100 < 3*(1000000 : ℕ)^100 := by decide +kernel
set_option maxRecDepth 4096 in
theorem hundredth_root_upper_integer : 3*(1000000 : ℕ)^100 < 2*(1004063 : ℕ)^100 := by decide +kernel

theorem hundredth_root_exact_bounds :
    (1004062/1000000 : ℝ) < (3/2 : ℝ)^(1/100 : ℝ) ∧
    (3/2 : ℝ)^(1/100 : ℝ) < (1004063/1000000 : ℝ) := by
  have hr : ((3/2 : ℝ)^(1/100 : ℝ))^100 = 3/2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3/2)]
    norm_num
  have hl : (1004062/1000000 : ℝ)^100 < 3/2 := by
    have hi : 2*(1004062 : ℝ)^100 < 3*(1000000 : ℝ)^100 := by exact_mod_cast hundredth_root_lower_integer
    rw [div_pow]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ)^100)).mpr
    nlinarith
  have hu : (3/2 : ℝ) < (1004063/1000000 : ℝ)^100 := by
    have hi : 3*(1000000 : ℝ)^100 < 2*(1004063 : ℝ)^100 := by exact_mod_cast hundredth_root_upper_integer
    rw [div_pow]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ)^100)).mpr
    nlinarith
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1004062/1000000)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3/2) _) (by decide : (100 : ℕ) ≠ 0)).mp
    rwa [hr]
  · apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3/2) _)
      (by norm_num : (0 : ℝ) ≤ 1004063/1000000) (by decide : (100 : ℕ) ≠ 0)).mp
    rwa [hr]

theorem reflection_p3_ratio_bounds : reflectionRatio 3^2 < 2 ∧ 2 < reflectionRatio 3^3 := by
  norm_num [reflectionRatio]

theorem reflection_p201_ratio_bounds : reflectionRatio (201/100)^4 < 101/100 ∧
    (101/100 : ℝ) < reflectionRatio (201/100)^5 := by
  have hb := hundredth_root_exact_bounds
  have hL : (3/5 : ℝ)*(1004062/1000000)+2/5 < reflectionRatio (201/100) := by
    dsimp [reflectionRatio]
    norm_num only [show (201/100 : ℝ)-2 = 1/100 by norm_num]
    linarith [hb.1]
  have hU : reflectionRatio (201/100) < (3/5 : ℝ)*(1004063/1000000)+2/5 := by
    dsimp [reflectionRatio]
    norm_num only [show (201/100 : ℝ)-2 = 1/100 by norm_num]
    linarith [hb.2]
  have hz : ((3/5 : ℝ)*(1004063/1000000)+2/5)^4 < 101/100 := by norm_num
  have ha : (101/100 : ℝ) < ((3/5 : ℝ)*(1004062/1000000)+2/5)^5 := by norm_num
  have hR0 : 0 ≤ reflectionRatio (201/100) := (reflectionRatio_gt_one (201/100) (by norm_num)).le.trans' (by norm_num)
  exact ⟨(pow_lt_pow_left₀ hU hR0 (by decide : (4 : ℕ) ≠ 0)).trans hz,
    ha.trans (pow_lt_pow_left₀ hL (by norm_num) (by decide : (5 : ℕ) ≠ 0))⟩

theorem reflection_initial_strict_minima (p : ℝ) (hp : 2 < p) (m : ℕ)
    (hR : reflectionRatio p^m < p-1) (k : ℕ) (hk : k ≤ m) :
    ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k →
      framePowerSum (frameTensorPower reflection5 k) p < framePowerSum Q p := by
  exact reflection5_strict_minimum_of_ratio p hp k
    ((pow_le_pow_right₀ (reflectionRatio_gt_one p hp).le hk).trans_lt hR)

theorem reflection_activation_examples :
    (∀ k : ℕ, 0 < k → k ≤ 2 → ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k → framePowerSum (frameTensorPower reflection5 k) 3 < framePowerSum Q 3) ∧
    (∃ X : Matrix (Fin 3 → Fin 5) (Fin 3 → Fin 5) ℝ, X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature 3 3 X < 0) ∧
    (∀ k : ℕ, 0 < k → k ≤ 4 → ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k →
      framePowerSum (frameTensorPower reflection5 k) (201/100) < framePowerSum Q (201/100)) ∧
    (∃ X : Matrix (Fin 5 → Fin 5) (Fin 5 → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature (201/100) 5 X < 0) := by
  have h3 := reflection_p3_ratio_bounds
  have h201 := reflection_p201_ratio_bounds
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk hkm
    exact reflection_initial_strict_minima 3 (by norm_num) 2 (by simpa only [show (3 : ℝ)-1=2 from by norm_num] using h3.1) k hkm
  · apply ((reflection5_negative_direction_iff_coefficient 3 (by norm_num) 3 (by norm_num)).trans
      (reflection_hessian_coefficient_neg_iff 3 (by norm_num) 3)).mpr
    simpa only [show (3 : ℝ)-1=2 from by norm_num] using h3.2
  · intro k hk hkm
    exact reflection_initial_strict_minima (201/100) (by norm_num) 4 (by norm_num at h201 ⊢;exact h201.1) k hkm
  · apply ((reflection5_negative_direction_iff_coefficient (201/100) (by norm_num) 5 (by norm_num)).trans
      (reflection_hessian_coefficient_neg_iff (201/100) (by norm_num) 5)).mpr
    norm_num at h201 ⊢
    exact h201.2

end TensorStability
