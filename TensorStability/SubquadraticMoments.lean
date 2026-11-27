/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ZeroEntries
@[expose] public section
namespace TensorStability
theorem real_rectangular_subquadratic_moment_comparison {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hentry : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * framePowerSum U p < framePowerSum U (p-2) := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card δ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hne : ∃ x ∈ (Finset.univ : Finset (δ × ι)), ∃ y ∈ (Finset.univ : Finset (δ × ι)),
      U x.1 x.2 ^ 2 ≠ U y.1 y.2 ^ 2 := by
    by_contra h
    push Not at h
    let z : δ × ι := Classical.arbitrary (δ × ι)
    have hc (i : δ) (j : ι) : U i j ^ 2 = U z.1 z.2 ^ 2 := h (i,j) (by simp) z (by simp)
    have hm := hrow z.1
    simp_rw [hc] at hm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
    apply hflat
    intro i j
    rw [hc]
    apply (eq_div_iff (ne_of_gt hn)).mpr
    nlinarith
  have hmass : (∑ x : δ × ι, U x.1 x.2 ^ 2) = (Fintype.card δ : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    simp
  have h := strict_negative_power_moment Finset.univ
    (fun x : δ × ι => U x.1 x.2 ^ 2) ((p-2)/2) (by linarith)
    (fun x _ => sq_pos_of_ne_zero (hentry x.1 x.2)) hne
  rw [hmass] at h
  have h1 : 2 * ((p-2)/2) = p-2 := by ring
  have h2 : 2 * ((p-2)/2+1) = p := by ring
  simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    square_rpow_abs, h1, h2] at h
  change ((Fintype.card δ : ℝ) * (Fintype.card ι : ℝ)) * framePowerSum U p <
    (Fintype.card δ : ℝ) * framePowerSum U (p-2) at h
  nlinarith


theorem complex_rectangular_subquadratic_moment_comparison {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (hentry : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * complexFramePowerSum U p < complexFramePowerSum U (p-2) := by
  have h := real_rectangular_subquadratic_moment_comparison
    (Matrix.of (fun i j => ‖U i j‖)) p hp hrow
    (fun i j => norm_ne_zero_iff.mpr (hentry i j)) hflat
  simpa only [framePowerSum, complexFramePowerSum, Matrix.of_apply, abs_norm] using h

theorem real_flat_frame_moment_identity {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : p ≠ 0)
    (hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    framePowerSum U (p-2) = (Fintype.card ι : ℝ) * framePowerSum U p := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he (i : δ) (j : ι) : |U i j| ^ (p-2) = (Fintype.card ι : ℝ) * |U i j| ^ p := by
    have h := rpow_weight_identity (U i j) p hp
    rw [hflat i j] at h
    calc
      _ = (Fintype.card ι : ℝ) * (|U i j| ^ (p-2) * (1/(Fintype.card ι : ℝ))) := by
        field_simp
      _ = _ := by rw [h]
  simp only [framePowerSum, he, ← Finset.mul_sum]

theorem complex_flat_frame_moment_identity {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : p ≠ 0)
    (hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    complexFramePowerSum U (p-2) = (Fintype.card ι : ℝ) * complexFramePowerSum U p := by
  have h := real_flat_frame_moment_identity (Matrix.of (fun i j => ‖U i j‖)) p hp hflat
  simpa only [framePowerSum, complexFramePowerSum, Matrix.of_apply, abs_norm] using h


theorem real_moment_ratio_superquadratic {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    let ρ := framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)
    0 < ρ ∧ ρ ≤ 1 ∧
      (ρ = 1 ↔ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) := by
  let ρ := framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)
  change 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ = 1 ↔ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq := framePowerSum_pos U p hrow
  have hr := framePowerSum_pos U (p-2) hrow
  have hden : 0 < (Fintype.card ι : ℝ) * framePowerSum U p := mul_pos hn hq
  by_cases hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)
  · have he := real_flat_frame_moment_identity U p (by linarith : p ≠ 0) hflat
    have hρ : ρ = 1 := by
      dsimp [ρ]
      rw [he]
      exact div_self (ne_of_gt hden)
    rw [hρ]
    exact ⟨zero_lt_one, le_rfl, ⟨fun _ => hflat, fun _ => rfl⟩⟩
  · have hs := rectangular_strict_moment_comparison U p hp hrow hflat
    have hρ : ρ < 1 := (div_lt_one hden).mpr hs
    exact ⟨div_pos hr hden, hρ.le, iff_of_false (ne_of_lt hρ) hflat⟩

theorem real_moment_ratio_subquadratic {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hentry : ∀ i j, U i j ≠ 0) :
    let ρ := framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)
    0 < ρ ∧ 1 ≤ ρ ∧
      (ρ = 1 ↔ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) := by
  let ρ := framePowerSum U (p-2) / ((Fintype.card ι : ℝ) * framePowerSum U p)
  change 0 < ρ ∧ 1 ≤ ρ ∧
    (ρ = 1 ↔ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq := framePowerSum_pos U p hrow
  have hr := framePowerSum_pos U (p-2) hrow
  have hden : 0 < (Fintype.card ι : ℝ) * framePowerSum U p := mul_pos hn hq
  by_cases hflat : ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)
  · have he := real_flat_frame_moment_identity U p (by linarith : p ≠ 0) hflat
    have hρ : ρ = 1 := by
      dsimp [ρ]
      rw [he]
      exact div_self (ne_of_gt hden)
    rw [hρ]
    exact ⟨zero_lt_one, le_rfl, ⟨fun _ => hflat, fun _ => rfl⟩⟩
  · have hs := real_rectangular_subquadratic_moment_comparison U p hp2 hrow hentry hflat
    have hρ : 1 < ρ := (one_lt_div hden).mpr hs
    exact ⟨div_pos hr hden, hρ.le, iff_of_false (ne_of_gt hρ) hflat⟩

theorem complex_moment_ratio_superquadratic {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) :
    let ρ := complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)
    0 < ρ ∧ ρ ≤ 1 ∧
      (ρ = 1 ↔ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) := by
  let ρ := complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)
  change 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ = 1 ↔ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq := complex_framePowerSum_pos U p hrow
  have hr := complex_framePowerSum_pos U (p-2) hrow
  have hden : 0 < (Fintype.card ι : ℝ) * complexFramePowerSum U p := mul_pos hn hq
  by_cases hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)
  · have he := complex_flat_frame_moment_identity U p (by linarith : p ≠ 0) hflat
    have hρ : ρ = 1 := by
      dsimp [ρ]
      rw [he]
      exact div_self (ne_of_gt hden)
    rw [hρ]
    exact ⟨zero_lt_one, le_rfl, ⟨fun _ => hflat, fun _ => rfl⟩⟩
  · have hs := complex_rectangular_strict_moment_comparison U p hp hrow hflat
    have hρ : ρ < 1 := (div_lt_one hden).mpr hs
    exact ⟨div_pos hr hden, hρ.le, iff_of_false (ne_of_lt hρ) hflat⟩

theorem complex_moment_ratio_subquadratic {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hentry : ∀ i j, U i j ≠ 0) :
    let ρ := complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)
    0 < ρ ∧ 1 ≤ ρ ∧
      (ρ = 1 ↔ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) := by
  let ρ := complexFramePowerSum U (p-2) / ((Fintype.card ι : ℝ) * complexFramePowerSum U p)
  change 0 < ρ ∧ 1 ≤ ρ ∧
    (ρ = 1 ↔ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq := complex_framePowerSum_pos U p hrow
  have hr := complex_framePowerSum_pos U (p-2) hrow
  have hden : 0 < (Fintype.card ι : ℝ) * complexFramePowerSum U p := mul_pos hn hq
  by_cases hflat : ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)
  · have he := complex_flat_frame_moment_identity U p (by linarith : p ≠ 0) hflat
    have hρ : ρ = 1 := by
      dsimp [ρ]
      rw [he]
      exact div_self (ne_of_gt hden)
    rw [hρ]
    exact ⟨zero_lt_one, le_rfl, ⟨fun _ => hflat, fun _ => rfl⟩⟩
  · have hs := complex_rectangular_subquadratic_moment_comparison U p hp2 hrow hentry hflat
    have hρ : 1 < ρ := (one_lt_div hden).mpr hs
    exact ⟨div_pos hr hden, hρ.le, iff_of_false (ne_of_gt hρ) hflat⟩

end TensorStability
