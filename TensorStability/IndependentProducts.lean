/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.InteractionTangents
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

noncomputable def independentTensor {σ ι : Type*} [Fintype σ]
    (V : σ → Matrix ι ι ℝ) : Matrix (σ → ι) (σ → ι) ℝ :=
  fun a b => ∏ r, V r (a r) (b r)

theorem independentTensor_energy {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (V : σ → Matrix ι ι ℝ) (p : ℝ) :
    framePowerSum (independentTensor V) p = ∏ r, framePowerSum (V r) p := by
  have hr (a b : σ → ι) : |independentTensor V a b|^p =
      ∏ r, |V r (a r) (b r)|^p := by
    simp only [independentTensor,Finset.abs_prod]
    exact (Real.finsetProd_rpow Finset.univ _ (fun r _ => abs_nonneg _) p).symm
  simp only [framePowerSum,hr]
  have hb (a : σ → ι) : (∑ b : σ → ι, ∏ r, |V r (a r) (b r)|^p) =
      ∏ r, ∑ j, |V r (a r) j|^p := (Fintype.prod_sum (fun r j => |V r (a r) j|^p)).symm
  simp_rw [hb]
  exact (Fintype.prod_sum (fun r i => ∑ j, |V r i j|^p)).symm

theorem independentTensor_parameter_local_minimum {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U) :
    IsLocalMinOn (fun V : σ → Matrix ι ι ℝ => framePowerSum (independentTensor V) p)
      {V | ∀ r, (V r)*(V r).transpose=1} (fun _ => U) := by
  let S : Set (σ → Matrix ι ι ℝ) := {V | ∀ r, (V r)*(V r).transpose=1}
  have hr (r : σ) : ∀ᶠ V in nhdsWithin (fun _ : σ => U) S,
      framePowerSum U p ≤ framePowerSum (V r) p := by
    exact hmin.comp_continuousOn (s := S) (g := fun V : σ → Matrix ι ι ℝ => V r)
      (b := fun _ => U) (by intro V hV; exact hV r)
      (continuous_apply r).continuousOn (by intro r; exact hU)
  have hall := Filter.eventually_all.mpr hr
  filter_upwards [hall] with V hV
  rw [independentTensor_energy,independentTensor_energy]
  exact Finset.prod_le_prod₀ (fun r _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)))
    (fun r _ => hV r)


theorem stationary_product_second_derivative {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g g' : σ → ℝ → ℝ) (g'' : σ → ℝ) (q : ℝ)
    (hg : ∀ r t, HasDerivAt (g r) (g' r t) t)
    (hgg : ∀ r, HasDerivAt (g' r) (g'' r) 0)
    (hzero : ∀ r, g' r 0 = 0) (hval : ∀ r, g r 0 = q) :
    deriv (deriv (fun t : ℝ => ∏ r, g r t)) 0 =
      q^(Fintype.card σ-1) * ∑ r, g'' r := by
  have hd1 : deriv (fun t : ℝ => ∏ r, g r t) =
      fun t => ∑ r, (∏ j ∈ Finset.univ.erase r, g j t)*g' r t := by
    funext t
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun r _ => hg r t)).deriv
  have hh (r : σ) : HasDerivAt
      (fun t => (∏ j ∈ Finset.univ.erase r, g j t)*g' r t)
      ((∏ j ∈ Finset.univ.erase r, q)*g'' r) 0 := by
    have ho := HasDerivAt.fun_finsetProd (u := Finset.univ.erase r) (fun j _ => hg j 0)
    convert! ho.mul (hgg r) using 1 <;>
      simp only [Pi.mul_apply,hzero,hval,mul_zero,zero_mul,zero_add]
  rw [hd1]
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => hh r)).deriv
  rw [hs]
  simp [← Finset.mul_sum]


theorem real_exponential_energy_derivative_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℝ) (p : ℝ) (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => framePowerSum (realExponentialCurve U A s) p)
      (p * ∑ i, ∑ j, |realExponentialCurve U A t i j|^(p-2) *
        realExponentialCurve U A t i j * (realExponentialCurve U A t * A) i j) t := by
  have he (i j : ι) :=
    (hasDerivAt_abs_rpow (realExponentialCurve U A t i j) hp).comp t
      (realExponentialCurve_entry_deriv U A i j t)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he i j))
  convert! hs using 1
  simp only [Finset.mul_sum, mul_assoc]

theorem independent_tensor_energy_second_derivative {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (A : σ → Matrix ι ι ℝ) (p : ℝ) (hp : 2 < p)
    (hA : ∀ r, (A r).transpose = -A r)
    (hM : (powerMomentMatrix U p).transpose = powerMomentMatrix U p) :
    deriv (deriv (fun t : ℝ => framePowerSum
      (independentTensor (fun r => realExponentialCurve U (A r) t)) p)) 0 =
      framePowerSum U p^(Fintype.card σ-1) *
        ∑ r, p*((p-1)*tangentEnergy U p (A r)-tangentContraction (powerMomentMatrix U p) (A r)) := by
  have heq : (fun t : ℝ => framePowerSum
      (independentTensor (fun r => realExponentialCurve U (A r) t)) p) =
      fun t => ∏ r, framePowerSum (realExponentialCurve U (A r) t) p := by
    funext t; exact independentTensor_energy _ p
  rw [heq]
  apply stationary_product_second_derivative
    (g' := fun r => deriv (fun t => framePowerSum (realExponentialCurve U (A r) t) p))
  · intro r t
    exact (real_exponential_energy_derivative_all U (A r) p (by linarith) t).differentiableAt.hasDerivAt
  · intro r
    exact real_exponential_energy_curvature U (A r) p hp (hA r)
  · intro r
    exact symmetric_moment_implies_stationary U (A r) p (by linarith) (hA r) hM
  · intro r
    simp [realExponentialCurve_zero]

end TensorStability
