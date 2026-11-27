/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.SubpolynomialEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace TensorStability
open Filter
open scoped Topology

theorem eventually_log_square_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x)^2 ≤ ε*x := by
  have h := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [h.bound hε, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonneg hx0] using hx

theorem eventually_logarithm_factor_absorbed (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, K*(Real.log (n : ℝ)+1) ≤
      Real.exp (ε*(Real.log (n : ℝ)/Real.log (Real.log (n : ℝ)))) := by
  let C := |Real.log K|+|Real.log (2 : ℝ)|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually (eventually_log_square_le (ε/C) (div_pos hε hC)),
    hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    hll.eventually (eventually_ge_atTop (1 : ℝ))] with n hs hn hln
  change 1 ≤ Real.log (Real.log (n : ℝ)) at hln
  have hln0 : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hnp : 0 < Real.log (n : ℝ)+1 := by linarith
  have hsplit : Real.log (Real.log (n : ℝ)+1) ≤ Real.log 2+Real.log (Real.log (n : ℝ)) := by
    have hh := Real.log_le_log hnp (show Real.log (n : ℝ)+1 ≤ 2*Real.log (n : ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : Real.log (n : ℝ) ≠ 0)] at hh
    exact hh
  have hcoeff : Real.log K+Real.log (Real.log (n : ℝ)+1) ≤
      C*Real.log (Real.log (n : ℝ)) := by
    have hnon : 0 ≤ (|Real.log K|+|Real.log (2 : ℝ)|)*
        (Real.log (Real.log (n : ℝ))-1) := mul_nonneg (by positivity) (by linarith)
    dsimp [C]
    nlinarith [le_abs_self (Real.log K),le_abs_self (Real.log (2 : ℝ))]
  have hsmall : (C*Real.log (Real.log (n : ℝ)))*Real.log (Real.log (n : ℝ)) ≤
      ε*Real.log (n : ℝ) := by
    calc
      _ = C*(Real.log (Real.log (n : ℝ)))^2 := by ring
      _ ≤ C*((ε/C)*Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hs hC.le
      _ = _ := by field_simp
  have hexp : Real.log K+Real.log (Real.log (n : ℝ)+1) ≤
      ε*(Real.log (n : ℝ)/Real.log (Real.log (n : ℝ))) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hln0).2
    exact (mul_le_mul_of_nonneg_right hcoeff hln0.le).trans hsmall
  have hout := Real.exp_le_exp.mpr hexp
  rwa [Real.exp_add,Real.exp_log hK,Real.exp_log hnp] at hout

end TensorStability
