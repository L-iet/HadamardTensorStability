/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.FlatGlobal
public import TensorStability.Foundations
@[expose] public section
namespace TensorStability

theorem real_tensor_stable_minimum_is_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1)
    (hstable : ∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) :
    ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  by_contra hflat
  let n : ℝ := Fintype.card ι
  let ρ := framePowerSum U (p-2) / (n * framePowerSum U p)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < framePowerSum U p := framePowerSum_pos U p hrow
  have hρ : ρ < 1 := (div_lt_one (mul_pos hn hq)).mpr
    (rectangular_strict_moment_comparison U p hp hrow hflat)
  have hone := real_trace_forces_ratio_one hp hρ.le hn
    (fun k hk => tensor_local_min_trace_test U p hp hrow k (hstable k hk))
  exact (ne_of_lt hρ) hone


theorem real_tensor_stable_minimum_iff_flat {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℝ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, U i j ^ 2) = 1) :
    (∀ k : ℕ, 0 < k →
      IsLocalMinOn (fun Q : Matrix (Fin k → δ) (Fin k → ι) ℝ => framePowerSum Q p)
        {Q | Q * Q.transpose = frameTensorPower U k * (frameTensorPower U k).transpose}
        (frameTensorPower U k)) ↔
      ∀ i j, U i j ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · exact real_tensor_stable_minimum_is_flat U p hp hrow
  · intro hflat k hk
    exact flat_frame_tensor_stable_minimum U p hp.le hrow hflat k

end TensorStability
