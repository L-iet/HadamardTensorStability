/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RectangularCurvature
public import TensorStability.PowerMoments
@[expose] public section
namespace TensorStability

theorem framePowerSum_pos {δ ι : Type*} [Fintype δ] [Nonempty δ] [Fintype ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    0 < framePowerSum U p := by
  classical
  let i : δ := Classical.arbitrary δ
  obtain ⟨j,hj⟩ : ∃ j, U i j ≠ 0 := by
    by_contra hn
    push Not at hn
    have h := hrow i
    simp only [hn, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
    norm_num at h
  have hentry : 0 < |U i j| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hj) p
  have hr : 0 < ∑ j, |U i j| ^ p :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)).mpr
      ⟨j, Finset.mem_univ j, hentry⟩
  exact (Finset.sum_pos_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))).mpr ⟨i, Finset.mem_univ i, hr⟩

theorem rectangular_strict_moment_comparison {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hflat : ¬ ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    framePowerSum U (p-2) < (Fintype.card ι : ℝ) * framePowerSum U p := by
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
  have h := nonnegative_positive_power_moment Finset.univ
    (fun x : δ × ι => U x.1 x.2 ^ 2) ((p-2)/2) (by linarith)
    (fun x _ => sq_nonneg _) hne
  rw [hmass] at h
  have h1 : 2 * ((p-2)/2) = p-2 := by ring
  have h2 : 2 * ((p-2)/2+1) = p := by ring
  simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    square_rpow_abs, h1, h2] at h
  change (Fintype.card δ : ℝ) * framePowerSum U (p-2) <
    ((Fintype.card δ : ℝ) * (Fintype.card ι : ℝ)) * framePowerSum U p at h
  nlinarith

end TensorStability
