/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RealSubquadratic
public import TensorStability.QuarticFlatness
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section
namespace TensorStability

noncomputable def normalizedQuarticEnergy {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) : ℝ := (Fintype.card ι : ℝ) * framePowerSum U 4 / (Fintype.card δ : ℝ)

noncomputable def squaredEntryVariance {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) : ℝ := ∑ i, ∑ j, (U i j ^ 2 - 1 / (Fintype.card ι : ℝ)) ^ 2

theorem framePowerSum_four_eq_sum {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) : framePowerSum U 4 = ∑ i, ∑ j, U i j ^ 4 := by
  have h (x : ℝ) : |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    calc
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  simp only [framePowerSum,h]

theorem normalized_quartic_variance_identity {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    squaredEntryVariance U = (Fintype.card δ : ℝ) / (Fintype.card ι : ℝ) *
      (normalizedQuarticEnergy U - 1) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card δ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : (∑ x : δ × ι, U x.1 x.2 ^ 2) = (Fintype.card δ : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    simp
  have hc : ((Finset.univ : Finset (δ × ι)).card : ℝ) =
      (Fintype.card δ : ℝ) * (Fintype.card ι : ℝ) := by simp [Fintype.card_prod]
  have hmass : (∑ x : δ × ι, U x.1 x.2 ^ 2) =
      ((Finset.univ : Finset (δ × ι)).card : ℝ) * (1 / (Fintype.card ι : ℝ)) := by
    rw [hm,hc]
    field_simp
  have hv := quartic_variance Finset.univ (fun x : δ × ι => U x.1 x.2)
    (1 / (Fintype.card ι : ℝ)) hmass
  rw [hc] at hv
  simp only [Fintype.sum_prod_type] at hv
  change squaredEntryVariance U = _ at hv
  rw [← framePowerSum_four_eq_sum U] at hv
  rw [hv]
  dsimp [normalizedQuarticEnergy]
  field_simp <;> ring

theorem normalizedQuarticEnergy_ge_one {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    1 ≤ normalizedQuarticEnergy U := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card δ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnon : 0 ≤ squaredEntryVariance U :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  rw [normalized_quartic_variance_identity U hrow] at hnon
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (div_pos hd hn)).mp hnon)

theorem framePowerSum_two_eq_rows {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    framePowerSum U 2 = (Fintype.card δ : ℝ) := by
  have h (x : ℝ) : |x| ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, sq_abs]
  simp only [framePowerSum, h, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem quartic_local_min_power_bound {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q 4)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    (1 + 2 / (Fintype.card ι : ℝ) ^ k) * normalizedQuarticEnergy U ^ k ≤ 3 := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card δ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := tensor_local_min_trace_polynomial U 4 (by norm_num) hrow k hmin
  norm_num only [show (4 : ℝ)-2 = 2 from by norm_num,
    show (4 : ℝ)-1 = 3 from by norm_num] at h
  rw [framePowerSum_two_eq_rows U hrow] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hd k)).mp
  convert h using 1 <;> dsimp [normalizedQuarticEnergy] <;>
    simp only [div_pow, mul_pow]
  all_goals field_simp
  all_goals nlinarith [h]

noncomputable def roundedSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem roundedSign_is_sign (x : ℝ) : roundedSign x = -1 ∨ roundedSign x = 1 := by
  unfold roundedSign
  split_ifs <;> simp

theorem roundedSign_distance (x a : ℝ) :
    (x - a * roundedSign x) ^ 2 = (|x| - a) ^ 2 := by
  unfold roundedSign
  split_ifs with hx
  · rw [abs_of_neg hx]; ring
  · rw [abs_of_nonneg (le_of_not_gt hx)]; ring

theorem roundedSign_nearest (x a h : ℝ) (ha : 0 ≤ a) (hh : h = -1 ∨ h = 1) :
    (x - a * roundedSign x) ^ 2 ≤ (x - a * h) ^ 2 := by
  rw [roundedSign_distance]
  rcases hh with rfl | rfl <;> rcases le_total x 0 with hx | hx
  all_goals simp only [abs_of_nonpos, abs_of_nonneg, hx, mul_neg, mul_one]
  all_goals nlinarith

theorem quartic_model_envelope_bound (k : ℕ) (hk : 0 < k) :
    (3 : ℝ) ^ (1 / (k : ℝ)) - 1 ≤ 2 / (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht : 0 ≤ 1 / (k : ℝ) := by positivity
  have ht1 : 1 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
  have h := (convexOn_rpow_left (b := 3) (by norm_num)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht1) ht (by ring : (1 - 1 / (k : ℝ)) + 1 / (k : ℝ) = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.rpow_zero, Real.rpow_one] at h
  have he : (1 : ℝ) - 1 / (k : ℝ) + 1 / (k : ℝ) * 3 = 1 + 2 / (k : ℝ) := by ring
  rw [he] at h
  linarith

noncomputable def roundedFrameDistance {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) : ℝ :=
  ∑ i, ∑ j, (U i j - (1 / Real.sqrt (Fintype.card ι : ℝ)) * roundedSign (U i j)) ^ 2

theorem roundedFrameDistance_le_variance {δ ι : Type*} [Fintype δ]
    [Fintype ι] [Nonempty ι] (U : Matrix δ ι ℝ) :
    roundedFrameDistance U ≤ (Fintype.card ι : ℝ) * squaredEntryVariance U := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have ha : (1 / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn.le]
  dsimp [roundedFrameDistance, squaredEntryVariance]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [roundedSign_distance]
  have h := matching_sign_square_bound (U i j) (1 / Real.sqrt (Fintype.card ι : ℝ)) (by positivity)
  rw [ha] at h
  have hb := (div_le_iff₀ hn).mp (show
    (|U i j| - 1 / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 / (Fintype.card ι : ℝ) ≤
      (U i j ^ 2 - 1 / (Fintype.card ι : ℝ)) ^ 2 by simpa [div_eq_mul_inv] using h)
  simpa only [mul_comm] using hb

theorem normalized_roundedFrameDistance_bound {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    roundedFrameDistance U / (Fintype.card δ : ℝ) ≤ normalizedQuarticEnergy U - 1 := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card δ : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hd).mpr
  have h := roundedFrameDistance_le_variance U
  rw [normalized_quartic_variance_identity U hrow] at h
  convert h using 1 <;> field_simp <;> ring

theorem quartic_energy_root_bound {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ) (hk : 0 < k)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q 4)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    normalizedQuarticEnergy U ≤
      (3 / (1 + 2 / (Fintype.card ι : ℝ) ^ k)) ^ (1 / (k : ℝ)) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have he : 0 ≤ normalizedQuarticEnergy U := (normalizedQuarticEnergy_ge_one U hrow).trans' (by norm_num)
  have ha : 0 < 1 + 2 / (Fintype.card ι : ℝ) ^ k := by positivity
  have h : normalizedQuarticEnergy U ^ k ≤ 3 / (1 + 2 / (Fintype.card ι : ℝ) ^ k) := (le_div_iff₀ ha).mpr (by
    simpa only [mul_comm] using quartic_local_min_power_bound U hrow k hmin)
  have hr := Real.rpow_le_rpow (pow_nonneg he k) h (by positivity : 0 ≤ 1 / (k : ℝ))
  rw [← Real.rpow_natCast_mul he, mul_one_div_cancel hkR, Real.rpow_one] at hr
  exact hr

noncomputable def signFrameDistance {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U H : Matrix δ ι ℝ) : ℝ :=
  ∑ i, ∑ j, (U i j - (1 / Real.sqrt (Fintype.card ι : ℝ)) * H i j) ^ 2

theorem roundedFrameDistance_isLeast {δ ι : Type*} [Fintype δ] [Fintype ι]
    (U : Matrix δ ι ℝ) :
    IsLeast {r : ℝ | ∃ H : Matrix δ ι ℝ,
      (∀ i j, H i j = -1 ∨ H i j = 1) ∧ r = signFrameDistance U H}
      (roundedFrameDistance U) := by
  constructor
  · exact ⟨fun i j => roundedSign (U i j), fun i j => roundedSign_is_sign _, rfl⟩
  · rintro r ⟨H, hH, rfl⟩
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact roundedSign_nearest _ _ _ (by positivity) (hH i j)

theorem quartic_root_strict_envelope (n : ℝ) (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    (3 / (1 + 2 / n ^ k) : ℝ) ^ (1 / (k : ℝ)) < 3 ^ (1 / (k : ℝ)) := by
  have ha : 1 < 1 + 2 / n ^ k := by
    have : 0 < (2 : ℝ) / n ^ k := by positivity
    linarith
  have hb : 0 ≤ (3 / (1 + 2 / n ^ k) : ℝ) := by positivity
  have hc : (3 / (1 + 2 / n ^ k) : ℝ) < 3 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact Real.rpow_lt_rpow hb hc (by positivity)

theorem quartic_local_min_distance_rate {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) (k : ℕ) (hk : 0 < k)
    (hmin : IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q 4)
      {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
      (frameTensorPower U k)) :
    1 ≤ normalizedQuarticEnergy U ∧
    normalizedQuarticEnergy U ≤ (3 / (1 + 2 / (Fintype.card ι : ℝ) ^ k)) ^ (1 / (k : ℝ)) ∧
    normalizedQuarticEnergy U < (3 : ℝ) ^ (1 / (k : ℝ)) ∧
    roundedFrameDistance U / (Fintype.card δ : ℝ) ≤ normalizedQuarticEnergy U - 1 ∧
    roundedFrameDistance U / (Fintype.card δ : ℝ) < 2 / (k : ℝ) := by
  have hb := quartic_energy_root_bound U hrow k hk hmin
  have hs := quartic_root_strict_envelope (Fintype.card ι : ℝ)
    (by exact_mod_cast Fintype.card_pos) k hk
  have hd := normalized_roundedFrameDistance_bound U hrow
  have he := quartic_model_envelope_bound k hk
  refine ⟨normalizedQuarticEnergy_ge_one U hrow, hb, hb.trans_lt hs, hd, ?_⟩
  linarith

end TensorStability
