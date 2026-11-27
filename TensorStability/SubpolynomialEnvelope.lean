/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.InteractionTangents
@[expose] public section
namespace TensorStability
open Filter
open scoped Topology

theorem subpolynomial_gap_envelope (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (D*(Real.log (n : ℝ)/Real.log (Real.log (n : ℝ)))) < (n : ℝ)^ε := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hloglog.eventually (eventually_gt_atTop (D/ε+1))] with n hn hll
  change D/ε+1 < Real.log (Real.log (n : ℝ)) at hll
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn
  have hll0 : 0 < Real.log (Real.log (n : ℝ)) := by
    have : 0 < D/ε := div_pos hD hε
    linarith
  have hrat : D / Real.log (Real.log (n : ℝ)) < ε := by
    apply (div_lt_iff₀ hll0).2
    have hx : D/ε < Real.log (Real.log (n : ℝ)) := by linarith
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hx
  rw [Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ))]
  apply Real.exp_lt_exp.mpr
  have hb := mul_lt_mul_of_pos_right hrat hln
  convert hb using 1 <;> ring

end TensorStability
