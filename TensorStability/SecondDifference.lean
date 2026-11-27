/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import Mathlib.Analysis.Calculus.Taylor
public import TensorStability.ScalarCurvature
@[expose] public section
namespace TensorStability
open Filter Asymptotics Set
open scoped Topology

theorem twice_smooth_taylor_remainder (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) :
    ∃ a b : ℝ, (fun t : ℝ => g t - (g 0 + a*t + b*t^2)) =o[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨u,hu,hgu⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Ioo (-ε) ε
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hsu : s ⊆ u := by
    intro t ht
    apply hsub
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hgs := hgu.mono hsu
  have ht := taylor_isLittleO (convex_Ioo (-ε) ε) (by constructor <;> linarith : (0 : ℝ) ∈ s) hgs
  have hp (t : ℝ) : taylorWithinEval g 2 s 0 t =
      g 0 + iteratedDerivWithin 1 g s 0 * t + (iteratedDerivWithin 2 g s 0 / 2) * t^2 := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, smul_eq_mul]
    ring
  refine ⟨iteratedDerivWithin 1 g s 0, iteratedDerivWithin 2 g s 0 / 2, ?_⟩
  change (fun t : ℝ => g t - taylorWithinEval g 2 s 0 t) =o[𝓝[s] (0 : ℝ)]
    (fun t : ℝ => (t-0)^2) at ht
  rw [nhdsWithin_eq_nhds.mpr hs] at ht
  simpa only [sub_zero, hp] using ht


theorem twice_smooth_central_difference_isBigO (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) :
    (fun t : ℝ => g t + g (-t) - 2*g 0) =O[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨a,b,hr⟩ := twice_smooth_taylor_remainder g hg
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hrn : (fun t : ℝ => g (-t) - (g 0 + a*(-t) + b*(-t)^2)) =o[𝓝 0]
      (fun t : ℝ => t^2) := by
    simpa only [Function.comp_def, neg_sq] using hr.comp_tendsto hn
  have hp : (fun t : ℝ => (2*b)*t^2) =O[𝓝 0] (fun t : ℝ => t^2) :=
    (isBigO_refl (fun t : ℝ => t^2) (𝓝 (0 : ℝ))).const_mul_left (2*b)
  have h := (hr.add hrn).isBigO.add hp
  convert h using 1
  funext t
  ring


theorem quadratic_isLittleO_subquadratic (p : ℝ) (hp : 0 < p) (hp2 : p < 2) :
    (fun t : ℝ => t^2) =o[𝓝 0] (fun t : ℝ => |t| ^ p) := by
  have he (t : ℝ) : t^2 / |t| ^ p = |t| ^ (2-p) := by
    by_cases ht : t = 0
    · subst t
      simp [Real.zero_rpow (ne_of_gt hp), Real.zero_rpow (by linarith : 2-p ≠ 0)]
    · rw [Real.rpow_sub (abs_pos.mpr ht), Real.rpow_two, sq_abs]
  have hz : ∀ t : ℝ, |t| ^ p = 0 → t^2 = 0 := by
    intro t ht
    by_contra hn
    have htne : t ≠ 0 := by intro he; exact hn (by simp [he])
    exact (ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr htne) p)) ht
  apply (isLittleO_iff_tendsto hz).mpr
  simp_rw [he]
  have hc : ContinuousAt (fun t : ℝ => |t| ^ (2-p)) (0 : ℝ) :=
    continuousAt_id.abs.rpow_const (.inr (by linarith : 0 ≤ 2-p))
  simpa only [abs_zero, Real.zero_rpow (by linarith : 2-p ≠ 0)] using hc.tendsto


theorem zero_curve_norm_power_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (p : ℝ) (hf : HasDerivAt f v 0) (hz : f 0 = 0) (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => ‖f t‖ ^ p / |t| ^ p) (𝓝[≠] (0 : ℝ)) (𝓝 (‖v‖ ^ p)) := by
  have h := hf.tendsto_slope.norm.rpow_const (p := p) (.inl (norm_ne_zero_iff.mpr hv))
  have he (t : ℝ) : ‖slope f 0 t‖ = ‖f t‖ / |t| := by
    simp [slope_def_module, hz, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm]
  simpa only [he, Real.div_rpow (norm_nonneg _) (abs_nonneg _)] using h

theorem subquadratic_zero_activation_not_local_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F g : ℝ → ℝ) (f : ℝ → E) (v : E) (p : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hg : ContDiffAt ℝ 2 g 0)
    (hf : HasDerivAt f v 0) (hz : f 0 = 0) (hv : v ≠ 0)
    (hbound : ∀ t : ℝ, g t + g (-t) - 2*g 0 + ‖f t‖ ^ p ≤
      F t + F (-t) - 2*F 0) : ¬ IsLocalMax F 0 := by
  intro hmax
  have hsmall := (twice_smooth_central_difference_isBigO g hg).trans_isLittleO
    (quadratic_isLittleO_subquadratic p hp hp2)
  have hlim := hsmall.tendsto_div_nhds_zero
  have hlimneg : Tendsto (fun t : ℝ => -(g t + g (-t) - 2*g 0) / |t| ^ p)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_div, neg_zero] using (hlim.mono_left nhdsWithin_le_nhds).neg
  have hact := zero_curve_norm_power_ratio f v p hf hz hv
  change ∀ᶠ t in 𝓝 (0 : ℝ), F t ≤ F 0 at hmax
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hmaxneg : ∀ᶠ t in 𝓝 (0 : ℝ), F (-t) ≤ F 0 := by
    exact hn.eventually hmax
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖f t‖ ^ p / |t| ^ p ≤
      -(g t + g (-t) - 2*g 0) / |t| ^ p := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds,
      hmaxneg.filter_mono nhdsWithin_le_nhds] with t ht hnt
    have hb := hbound t
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg t) p)
    linarith
  have hle := le_of_tendsto_of_tendsto hact hlimneg he
  exact (not_le_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p)) hle

end TensorStability
