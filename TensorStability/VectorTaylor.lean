/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Asymptotics.Arith
@[expose] public section
namespace TensorStability
open Filter Asymptotics Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vector_twice_smooth_taylor_remainder (g : ℝ → E) (hg : ContDiffAt ℝ 2 g 0) :
    (fun t : ℝ => g t-(g 0+t • deriv g 0+t^2 • ((1/2 : ℝ) • deriv (deriv g) 0)))
      =o[nhds 0] (fun t : ℝ => t^2) := by
  obtain ⟨u,hu,hgu⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Ioo (-ε) ε
  have hs : s ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hx : (0 : ℝ) ∈ s := by constructor <;> linarith
  have hsu : s ⊆ u := by
    intro t ht
    apply hsub
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  have huq : UniqueDiffOn ℝ s := isOpen_Ioo.uniqueDiffOn
  have h1 : iteratedDerivWithin 1 g s 0 = deriv g 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) huq (hg.of_le (by norm_num)) hx,
      iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 g s 0 = deriv (deriv g) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2) huq hg hx]
    simp only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
  have ht := taylor_isLittleO (convex_Ioo (-ε) ε) hx (hgu.mono hsu)
  have hp (t : ℝ) : taylorWithinEval g 2 s 0 t =
      g 0+t • deriv g 0+t^2 • ((1/2 : ℝ) • deriv (deriv g) 0) := by
    simp [taylorWithinEval_succ,taylor_within_zero_eval,h1,h2,smul_smul,mul_comm]
    norm_num
  change (fun t : ℝ => g t-taylorWithinEval g 2 s 0 t) =o[nhdsWithin (0 : ℝ) s]
    (fun t : ℝ => (t-0)^2) at ht
  rw [nhdsWithin_eq_nhds.mpr hs] at ht
  simpa only [hp,sub_zero] using ht

theorem stationary_twice_smooth_curve_quadratic_bound (g : ℝ → E)
    (hg : ContDiffAt ℝ 2 g 0) (hd : deriv g 0 = 0) :
    (fun t : ℝ => g t-g 0) =O[nhds 0] (fun t : ℝ => t^2) := by
  have hr := vector_twice_smooth_taylor_remainder g hg
  simp only [hd,smul_zero,add_zero] at hr
  have hc := (isBigO_refl (fun t : ℝ => t^2) (nhds 0)).smul
    (isBigO_const_const ((1/2 : ℝ) • deriv (deriv g) 0) (c' := (1 : ℝ)) one_ne_zero (nhds 0))
  have hc' : (fun t : ℝ => t^2 • ((1/2 : ℝ) • deriv (deriv g) 0))
      =O[nhds 0] (fun t : ℝ => t^2) := by
    simpa only [smul_eq_mul,mul_one] using hc
  have hh := hr.isBigO.add hc'
  convert! hh using 1
  funext t
  abel

end TensorStability
