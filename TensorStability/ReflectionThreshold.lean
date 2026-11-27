/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.CoordinateSaddle
public import TensorStability.SecondDifference
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator
open scoped Kronecker

noncomputable def reflectionCoefficient (p : ℝ) : ℝ := (3/5 : ℝ) ^ (p-1) + (2/5 : ℝ) ^ (p-1)
noncomputable def reflectionRankCoefficient (p : ℝ) : ℝ :=
  (2 * (3/5 : ℝ) ^ (p-1) - 3 * (2/5 : ℝ) ^ (p-1)) / 5

theorem positive_rpow_weight (x p : ℝ) (hx : 0 < x) : x ^ (p-2) * x = x ^ (p-1) := by
  rw [show p-1=(p-2)+1 by ring,Real.rpow_add hx,Real.rpow_one]

theorem reflection5_power_weight_matrix (p : ℝ) :
    Matrix.of (fun i j => |reflection5 i j| ^ (p-2) * reflection5 i j) =
      Matrix.of (fun i j => (2/5 : ℝ) ^ (p-1) - if i=j then reflectionCoefficient p else 0) := by
  have h2 := positive_rpow_weight (2/5) p (by norm_num)
  have h3 := positive_rpow_weight (3/5) p (by norm_num)
  ext i j
  by_cases hij : i=j
  all_goals norm_num [reflection5,reflectionCoefficient,hij]
  all_goals nlinarith

set_option maxHeartbeats 2000000 in
theorem reflection5_general_moment (p : ℝ) :
    powerMomentMatrix reflection5 p = Matrix.of (fun i j =>
      (if i=j then reflectionCoefficient p else 0) - reflectionRankCoefficient p) := by
  unfold powerMomentMatrix
  rw [reflection5_power_weight_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [reflection5,reflectionCoefficient,reflectionRankCoefficient,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem reflection5_triangle_general_energy (p : ℝ) :
    tangentEnergy reflection5 p triangle5 = 6 * (2/5 : ℝ) ^ (p-2) := by
  norm_num [tangentEnergy,reflection5,triangle5,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem reflection5_cycle_general_energy (p : ℝ) :
    tangentEnergy reflection5 p cycle5 = 8 * (2/5 : ℝ) ^ (p-2) := by
  norm_num [tangentEnergy,reflection5,cycle5,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem reflection5_triangle_general_contraction (p : ℝ) :
    tangentContraction (powerMomentMatrix reflection5 p) triangle5 = 6 * reflectionCoefficient p := by
  rw [reflection5_general_moment]
  norm_num [tangentContraction,triangle5,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem reflection5_cycle_general_contraction (p : ℝ) :
    tangentContraction (powerMomentMatrix reflection5 p) cycle5 = 8 * reflectionCoefficient p := by
  rw [reflection5_general_moment]
  norm_num [tangentContraction,cycle5,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem reflection5_coefficient_bounds (p : ℝ) (hp : 2 < p) :
    0 < reflectionCoefficient p ∧ 0 < reflectionRankCoefficient p ∧
    -(reflectionCoefficient p) < reflectionCoefficient p-5*reflectionRankCoefficient p ∧
    reflectionCoefficient p-5*reflectionRankCoefficient p < reflectionCoefficient p := by
  have he : 0 < (2/5 : ℝ) ^ (p-1) := Real.rpow_pos_of_pos (by norm_num) _
  have hd : 0 < (3/5 : ℝ) ^ (p-1) := Real.rpow_pos_of_pos (by norm_num) _
  have hf : (3/5 : ℝ) ^ (p-1) = (3/2 : ℝ) ^ (p-1) * (2/5 : ℝ) ^ (p-1) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num : (0 : ℝ) ≤ 2/5)]
    norm_num
  have hr : (3/2 : ℝ) < (3/2 : ℝ) ^ (p-1) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 3/2) (by linarith : (1 : ℝ) < p-1)
  have h := mul_lt_mul_of_pos_right hr he
  rw [← hf] at h
  dsimp [reflectionCoefficient,reflectionRankCoefficient]
  constructor
  · positivity
  constructor <;> (try constructor) <;> nlinarith

theorem rank_one_moment_vector_norm_identity (c g : ℝ) (x : Fin 5 → ℝ) :
    (∑ i : Fin 5, (∑ j : Fin 5, ((if i=j then c else 0)-g)*x j) ^ 2) =
      c^2 * (∑ i : Fin 5, x i ^ 2) - g*(2*c-5*g)*(∑ i : Fin 5, x i)^2 := by
  have he (i : Fin 5) : (∑ j : Fin 5, ((if i=j then c else 0)-g)*x j) = c*x i-g*(∑ j, x j) := by
    simp [sub_mul,ite_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  have ht (i : Fin 5) : (c*x i-g*(∑ j, x j))^2 =
      c^2*x i^2-(2*c*g*(∑ j, x j))*x i+g^2*(∑ j, x j)^2 := by ring
  simp_rw [he,ht,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem reflection5_moment_vector_norm_bound (p : ℝ) (hp : 2 < p) (x : Fin 5 → ℝ) :
    (∑ i : Fin 5, (∑ j : Fin 5, powerMomentMatrix reflection5 p i j*x j) ^ 2) ≤
      reflectionCoefficient p ^ 2 * (∑ i : Fin 5, x i ^ 2) := by
  rw [reflection5_general_moment]
  simp only [Matrix.of_apply]
  rw [rank_one_moment_vector_norm_identity]
  have h := reflection5_coefficient_bounds p hp
  have hpositive : 0 < 2*reflectionCoefficient p-5*reflectionRankCoefficient p := by linarith [h.2.2.1]
  have hn := mul_nonneg (mul_nonneg h.2.1.le hpositive.le) (sq_nonneg (∑ i : Fin 5, x i))
  linarith

theorem kronecker_vector_norm_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a b : ℝ)
    (hA : ∀ x : ι → ℝ, (∑ i, (∑ j, A i j*x j)^2) ≤ a^2*(∑ i, x i^2))
    (hB : ∀ x : κ → ℝ, (∑ i, (∑ j, B i j*x j)^2) ≤ b^2*(∑ i, x i^2))
    (x : ι × κ → ℝ) :
    (∑ i : ι × κ, (∑ j : ι × κ, (A ⊗ₖ B) i j*x j)^2) ≤
      (a*b)^2*(∑ i : ι × κ, x i^2) := by
  let y : ι → κ → ℝ := fun j q => ∑ r, B q r*x (j,r)
  have hv (i : ι) (q : κ) : (∑ j : ι × κ, (A ⊗ₖ B) (i,q) j*x j) = ∑ j : ι, A i j*y j q := by
    simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,y,Finset.mul_sum,mul_assoc]
  have hl : (∑ i : ι × κ, (∑ j : ι × κ, (A ⊗ₖ B) i j*x j)^2) =
      ∑ q : κ, ∑ i : ι, (∑ j : ι, A i j*y j q)^2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hv]
    exact Finset.sum_comm
  have hr : (∑ i : ι × κ, x i^2) = ∑ j : ι, ∑ r : κ, x (j,r)^2 := by rw [Fintype.sum_prod_type]
  rw [hl,hr]
  calc
    _ ≤ ∑ q : κ, a^2*(∑ j : ι, y j q^2) := Finset.sum_le_sum (fun q _ => hA (fun j => y j q))
    _ = a^2*(∑ j : ι, ∑ q : κ, y j q^2) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ a^2*(∑ j : ι, b^2*(∑ r : κ, x (j,r)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
      exact Finset.sum_le_sum (fun j _ => hB (fun r => x (j,r)))
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem vector_norm_bound_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (a : ℝ)
    (hA : ∀ x : ι → ℝ, (∑ i, (∑ j, A i j*x j)^2) ≤ a^2*(∑ i, x i^2)) (x : κ → ℝ) :
    (∑ i : κ, (∑ j : κ, A (e.symm i) (e.symm j)*x j)^2) ≤ a^2*(∑ i : κ, x i^2) := by
  have hs (f : κ → ℝ) : (∑ j : κ, f j) = ∑ j : ι, f (e j) :=
    (Fintype.sum_equiv e (fun j => f (e j)) f (fun j => rfl)).symm
  have hl : (∑ i : κ, (∑ j : κ, A (e.symm i) (e.symm j)*x j)^2) =
      ∑ i : ι, (∑ j : ι, A i j*x (e j))^2 := by
    rw [hs (fun i : κ => (∑ j : κ, A (e.symm i) (e.symm j)*x j)^2)]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [hs (fun j : κ => A (e.symm (e i)) (e.symm j)*x j)]
    simp
  rw [hl,hs (fun i : κ => x i^2)]
  exact hA (fun i => x (e i))

theorem tensorPower_vector_norm_bound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (a : ℝ)
    (hA : ∀ x : ι → ℝ, (∑ i, (∑ j, A i j*x j)^2) ≤ a^2*(∑ i, x i^2)) (k : ℕ)
    (x : (Fin k → ι) → ℝ) :
    (∑ i : Fin k → ι, (∑ j : Fin k → ι, frameTensorPower A k i j*x j)^2) ≤
      (a^k)^2*(∑ i : Fin k → ι, x i^2) := by
  induction k with
  | zero =>
    letI : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩,fun f => by funext i;exact Fin.elim0 i⟩
    simp [frameTensorPower]
  | succ k ih =>
    let e : ι × (Fin k → ι) ≃ (Fin (k+1) → ι) := Fin.consEquiv (fun _ => ι)
    have he (i j : Fin (k+1) → ι) :
        (A ⊗ₖ frameTensorPower A k) (e.symm i) (e.symm j) = frameTensorPower A (k+1) i j := by
      change A (i 0) (j 0) * (∏ r : Fin k, A (i r.succ) (j r.succ)) = ∏ r : Fin (k+1), A (i r) (j r)
      exact (Fin.prod_univ_succ (fun r : Fin (k+1) => A (i r) (j r))).symm
    have hh := vector_norm_bound_reindex e (A ⊗ₖ frameTensorPower A k) (a*a^k)
      (fun y => kronecker_vector_norm_bound A (frameTensorPower A k) a (a^k) hA ih y) x
    simp_rw [he] at hh
    have hc : a*a^k = a^(k+1) := by rw [pow_succ];ring
    rwa [hc] at hh

theorem vector_norm_bound_quadratic {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x : ι → ℝ, (∑ i, (∑ j, A i j*x j)^2) ≤ a^2*(∑ i, x i^2)) (x : ι → ℝ) :
    (∑ i, (∑ j, A i j*x j)*x i) ≤ a*(∑ i, x i^2) := by
  have hn : 0 ≤ ∑ i, x i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ∑ j, A i j*x j) x
  have hh := mul_le_mul_of_nonneg_right (hA x) hn
  apply le_of_sq_le_sq _ (mul_nonneg ha hn)
  exact hc.trans (by convert hh using 1 <;> ring)

theorem norm_bound_tangent_contraction {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x : ι → ℝ, (∑ i, (∑ j, A i j*x j)^2) ≤ a^2*(∑ i, x i^2))
    (D : Matrix ι ι ℝ) : tangentContraction A D ≤ a*(∑ i, ∑ j, D i j^2) := by
  rw [tangentContraction_row_quadratic,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hh := vector_norm_bound_quadratic A a ha hA (D r)
  simpa only [Finset.sum_mul,mul_assoc] using hh

theorem reflection5_tensor_moment_contraction_upper (p : ℝ) (hp : 2 < p) (k : ℕ)
    (D : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) :
    tangentContraction (powerMomentMatrix (frameTensorPower reflection5 k) p) D ≤
      reflectionCoefficient p ^ k * (∑ i, ∑ j, D i j^2) := by
  rw [powerMomentMatrix_tensorPower]
  exact norm_bound_tangent_contraction _ _ (pow_nonneg (reflection5_coefficient_bounds p hp).1.le k)
    (tensorPower_vector_norm_bound (powerMomentMatrix reflection5 p) (reflectionCoefficient p)
      (reflection5_moment_vector_norm_bound p hp) k) D

theorem reflection5_entry_abs_lower (i j : Fin 5) : (2/5 : ℝ) ≤ |reflection5 i j| := by
  by_cases hij : i=j <;> norm_num [reflection5,hij]

theorem reflection5_tensor_entry_abs_lower (k : ℕ) (i j : Fin k → Fin 5) :
    (2/5 : ℝ)^k ≤ |frameTensorPower reflection5 k i j| := by
  simp only [frameTensorPower,Finset.abs_prod]
  have h := Finset.prod_le_prod₀ (fun r (_ : r ∈ (Finset.univ : Finset (Fin k))) =>
    (by norm_num : (0 : ℝ) ≤ 2/5)) (fun r _ => reflection5_entry_abs_lower (i r) (j r))
  simpa [div_pow] using h

theorem reflection5_tensor_weight_lower (p : ℝ) (hp : 2 < p) (k : ℕ) (i j : Fin k → Fin 5) :
    (2/5 : ℝ)^((k : ℝ)*(p-2)) ≤ |frameTensorPower reflection5 k i j|^(p-2) := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2/5 : ℝ)^k)
    (reflection5_tensor_entry_abs_lower k i j) (by linarith : (0 : ℝ) ≤ p-2)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2/5)] at h
  exact h

theorem reflection5_tensor_weighted_energy_lower (p : ℝ) (hp : 2 < p) (k : ℕ)
    (X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) :
    (2/5 : ℝ)^((k : ℝ)*(p-2))*(∑ i, ∑ j, X i j^2) ≤
      tangentEnergy (frameTensorPower reflection5 k) p X := by
  rw [← orthogonal_left_frobenius_isometry (frameTensorPower reflection5 k) X
    (frameTensorPower_gram reflection5 reflection5_orthogonal k)]
  unfold tangentEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (reflection5_tensor_weight_lower p hp k i j) (sq_nonneg _)

theorem reflection5_tensor_hessian_lower (p : ℝ) (hp : 2 < p) (k : ℕ)
    (X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) (hX : X.transpose = -X) :
    p*((p-1)*(2/5 : ℝ)^((k : ℝ)*(p-2))-reflectionCoefficient p^k)*(∑ i, ∑ j, X i j^2) ≤
      deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower reflection5 k * NormedSpace.exp (t • X)) p)) 0 := by
  have hc := (real_exponential_energy_curvature (frameTensorPower reflection5 k) X p hp hX).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum
    (frameTensorPower reflection5 k * NormedSpace.exp (t • X)) p)) 0 = _ at hc
  rw [hc]
  have ht := mul_le_mul_of_nonneg_left (reflection5_tensor_weighted_energy_lower p hp k X)
    (by linarith : 0 ≤ p-1)
  have hs := reflection5_tensor_moment_contraction_upper p hp k X
  calc
    _ = p*((p-1)*((2/5 : ℝ)^((k : ℝ)*(p-2))*(∑ i, ∑ j, X i j^2))-
      reflectionCoefficient p^k*(∑ i, ∑ j, X i j^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ p)

theorem framePowerSum_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (p : ℝ) :
    framePowerSum (A ⊗ₖ B) p = framePowerSum A p * framePowerSum B p := by
  simp only [framePowerSum,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  calc
    _ = ∑ i : ι, ∑ j : ι, ∑ q : κ, ∑ r : κ, |A i j|^p*|B q r|^p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul]


theorem framePowerSum_two_eq_squares {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : framePowerSum A 2 = ∑ i, ∑ j, A i j^2 := by
  simp only [framePowerSum,Real.rpow_two,sq_abs]

theorem reflection5_attainer_norm (k : ℕ) :
    (∑ i, ∑ j, (triangle5 ⊗ₖ frameTensorPower cycle5 k) i j^2) = 6*8^k := by
  rw [← framePowerSum_two_eq_squares,framePowerSum_kronecker]
  have hTP : framePowerSum (frameTensorPower cycle5 k) 2 = framePowerSum cycle5 2^k :=
    frameTensorPower_energy cycle5 k 2
  rw [hTP]
  norm_num [framePowerSum,triangle5,cycle5,Real.rpow_two,Fin.sum_univ_succ]

theorem reflection5_attainer_nonzero (k : ℕ) : triangle5 ⊗ₖ frameTensorPower cycle5 k ≠ 0 := by
  have hn : 0 < ∑ i, ∑ j, (triangle5 ⊗ₖ frameTensorPower cycle5 k) i j^2 := by
    rw [reflection5_attainer_norm]
    positivity
  intro hz
  rw [hz] at hn
  norm_num at hn

theorem reflection5_attainer_skew (k : ℕ) :
    (triangle5 ⊗ₖ frameTensorPower cycle5 k).transpose = -(triangle5 ⊗ₖ frameTensorPower cycle5 k) :=
  skew_symmetric_kronecker triangle5 (frameTensorPower cycle5 k) triangle5_skew
    (symmetric_tensorPower cycle5 cycle5_symmetric k)

theorem reflection5_attainer_curvature (p : ℝ) (hp : 2 < p) (k : ℕ) :
    deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ frameTensorPower reflection5 k) *
      NormedSpace.exp (t • (triangle5 ⊗ₖ frameTensorPower cycle5 k))) p)) 0 =
      p*((p-1)*(2/5 : ℝ)^(((k+1 : ℕ) : ℝ)*(p-2))-reflectionCoefficient p^(k+1))*(6*8^k) := by
  have hc := (real_exponential_energy_curvature (reflection5 ⊗ₖ frameTensorPower reflection5 k)
    (triangle5 ⊗ₖ frameTensorPower cycle5 k) p hp (reflection5_attainer_skew k)).deriv
  change deriv (deriv (fun t : ℝ => framePowerSum ((reflection5 ⊗ₖ frameTensorPower reflection5 k) *
    NormedSpace.exp (t • (triangle5 ⊗ₖ frameTensorPower cycle5 k))) p)) 0 = _ at hc
  rw [hc,tangentEnergy_kronecker,tangentEnergy_tensorPower,powerMomentMatrix_kronecker,
    tangentContraction_kronecker,tangentContraction_tensorPower_moment,
    reflection5_triangle_general_energy,reflection5_cycle_general_energy,
    reflection5_triangle_general_contraction,reflection5_cycle_general_contraction]
  have hb : (2/5 : ℝ)^(((k+1 : ℕ) : ℝ)*(p-2)) =
      (2/5 : ℝ)^(p-2)*((2/5 : ℝ)^(p-2))^k := by
    rw [mul_comm (((k+1 : ℕ) : ℝ)) (p-2),Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2/5),pow_succ]
    ring
  rw [hb]
  simp only [mul_pow,pow_succ]
  ring

open Filter Asymptotics Set
open scoped Topology

theorem explicit_twice_smooth_taylor_remainder (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) :
    (fun t : ℝ => g t - (g 0 + deriv g 0*t + (deriv (deriv g) 0/2)*t^2)) =o[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨u,hu,hgu⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Ioo (-ε) ε
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hx : (0 : ℝ) ∈ s := by constructor <;> linarith
  have hsu : s ⊆ u := by
    intro t ht
    apply hsub
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  have huq : UniqueDiffOn ℝ s := isOpen_Ioo.uniqueDiffOn
  have h1 : iteratedDerivWithin 1 g s 0 = deriv g 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) huq (hg.of_le (by norm_num)) hx,iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 g s 0 = deriv (deriv g) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2) huq hg hx]
    simp only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
  have ht := taylor_isLittleO (convex_Ioo (-ε) ε) hx (hgu.mono hsu)
  have hp (t : ℝ) : taylorWithinEval g 2 s 0 t =
      g 0+deriv g 0*t+(deriv (deriv g) 0/2)*t^2 := by
    simp [taylorWithinEval_succ,taylor_within_zero_eval,h1,h2,smul_eq_mul]
    ring
  change (fun t : ℝ => g t-taylorWithinEval g 2 s 0 t) =o[𝓝[s] (0 : ℝ)] (fun t : ℝ => (t-0)^2) at ht
  rw [nhdsWithin_eq_nhds.mpr hs] at ht
  simpa only [hp,sub_zero] using ht

theorem smooth_scalar_quadratic_lower (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝 0, g 0+deriv g 0*t+(deriv (deriv g) 0/2-η)*t^2 ≤ g t := by
  have hb := (explicit_twice_smooth_taylor_remainder g hg).bound hη
  filter_upwards [hb] with t ht
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)] at ht
  have hl := (abs_le.mp ht).1
  nlinarith

theorem shifted_abs_rpow_contDiffAt (u p : ℝ) (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ => |u+t|^p) 0 := by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ => u+t) 0 := contDiffAt_const.add contDiffAt_id
  have hn : u+(0 : ℝ) ≠ 0 := by simpa using hu
  have hh := (hf.norm ℝ hn).rpow_const_of_ne (norm_ne_zero_iff.mpr hn) (p := p)
  simpa only [Real.norm_eq_abs] using hh

theorem shifted_abs_rpow_deriv (u p : ℝ) (hp : 1 < p) :
    deriv (fun t : ℝ => |u+t|^p) = fun t : ℝ => p*|u+t|^(p-2)*(u+t) := by
  funext t
  have h := (hasDerivAt_abs_rpow (u+t) (p := p) hp).comp t
    ((hasDerivAt_const t u).add (hasDerivAt_id t))
  simpa only [zero_add,mul_one,Function.comp_def] using h.deriv

theorem shifted_abs_rpow_second_deriv (u p : ℝ) (hp : 2 < p) :
    deriv (deriv (fun t : ℝ => |u+t|^p)) 0 = p*(p-1)*|u|^(p-2) := by
  rw [shifted_abs_rpow_deriv u p (by linarith)]
  have hh : HasDerivAt (fun t : ℝ => u+t) 1 0 := by
    convert! (hasDerivAt_const (0 : ℝ) u).add (hasDerivAt_id (0 : ℝ)) using 1 <;> norm_num
  have hd := (signedPower_hasDerivAt (u+0) p hp).comp 0 hh
  simpa only [add_zero,mul_one,Function.comp_def] using hd.deriv

theorem abs_rpow_local_quadratic_lower (u p η : ℝ) (hp : 2 < p) (hu : u ≠ 0) (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝 0, |u|^p+(p*|u|^(p-2)*u)*t+
      (p*(p-1)*|u|^(p-2)/2-η)*t^2 ≤ |u+t|^p := by
  have h := smooth_scalar_quadratic_lower (fun t : ℝ => |u+t|^p)
    (shifted_abs_rpow_contDiffAt u p hu) η hη
  rw [shifted_abs_rpow_second_deriv u p hp] at h
  simpa only [shifted_abs_rpow_deriv u p (by linarith),add_zero] using h

theorem orthogonal_linear_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q M W : Matrix ι ι ℝ) (hU : U * U.transpose = 1) (hQ : Q * Q.transpose = 1)
    (hM : M.transpose = M) (hW : W = U * M) :
    2*(∑ i, ∑ j, W i j*(Q i j-U i j)) = -tangentContraction M (Q-U) := by
  let D := Q-U
  have hUc : U.transpose * U = 1 := mul_eq_one_comm.mp hU
  have hQc : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hg : D.transpose * D + U.transpose * D + D.transpose * U = 0 := by
    calc
      _ = Q.transpose * Q-U.transpose * U := by
        dsimp [D];simp only [Matrix.transpose_sub];noncomm_ring
      _ = 0 := by rw [hQc,hUc];abel
  have ht := congrArg (fun N : Matrix ι ι ℝ => (M*N).trace) hg
  simp only [Matrix.mul_add,Matrix.trace_add,Matrix.mul_zero,Matrix.trace_zero] at ht
  have hk : (U.transpose * D-D.transpose * U).transpose = -(U.transpose * D-D.transpose * U) := by
    simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose];abel
  have hs := symmetric_skew_trace_zero M (U.transpose * D-D.transpose * U) hM hk
  simp only [Matrix.mul_sub,Matrix.trace_sub] at hs
  have hl : (∑ i, ∑ j, W i j*(Q i j-U i j)) = (W.transpose * D).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
    change (∑ i, ∑ j, W i j*D i j) = ∑ j, ∑ i, W i j*D i j
    exact Finset.sum_comm
  rw [hW,Matrix.transpose_mul,hM,Matrix.mul_assoc] at hl
  change 2*_ = -(M*(D.transpose * D)).trace
  rw [hW]
  linarith

theorem power_strict_local_minimum_of_weight_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U M : Matrix ι ι ℝ) (p a m : ℝ) (hp : 2 < p) (hU : U * U.transpose = 1)
    (hM : M.transpose = M)
    (hW : Matrix.of (fun i j => |U i j|^(p-2)*U i j) = U*M)
    (hz : ∀ i j, U i j ≠ 0) (ha : ∀ i j, a ≤ |U i j|^(p-2))
    (hS : ∀ D : Matrix ι ι ℝ, tangentContraction M D ≤ m*(∑ i, ∑ j, D i j^2))
    (hgap : m < (p-1)*a) :
    ∀ᶠ Q : Matrix ι ι ℝ in 𝓝 U, Q * Q.transpose = 1 → Q ≠ U → framePowerSum U p < framePowerSum Q p := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  let η := p*((p-1)*a-m)/4
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr hgap)) (by norm_num)
  have he (i j : ι) : ∀ᶠ Q : Matrix ι ι ℝ in 𝓝 U,
      |U i j|^p+p*(|U i j|^(p-2)*U i j*(Q i j-U i j))+
        (p*(p-1)*a/2-η)*(Q i j-U i j)^2 ≤ |Q i j|^p := by
    have hc : Continuous (fun Q : Matrix ι ι ℝ => Q i j-U i j) :=
      (continuous_id.matrix_elem i j).sub continuous_const
    have ht : Tendsto (fun Q : Matrix ι ι ℝ => Q i j-U i j) (𝓝 U) (𝓝 (0 : ℝ)) := by
      simpa using hc.tendsto U
    have h := ht.eventually (abs_rpow_local_quadratic_lower (U i j) p η hp (hz i j) hη)
    filter_upwards [h] with Q hQ
    have hcoef : p*(p-1)*a/2 ≤ p*(p-1)*|U i j|^(p-2)/2 := by
      convert mul_le_mul_of_nonneg_left (ha i j) (by positivity : 0 ≤ p*(p-1)/2) using 1 <;> ring
    have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Q i j-U i j))
    simp only [add_sub_cancel] at hQ
    nlinarith
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => he i j))
  filter_upwards [hall] with Q hQ hgram hne
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hQ i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  change framePowerSum U p+p*(∑ i, ∑ j, |U i j|^(p-2)*U i j*(Q i j-U i j))+
    (p*(p-1)*a/2-η)*(∑ i, ∑ j, (Q i j-U i j)^2) ≤ framePowerSum Q p at hsum
  have hl := orthogonal_linear_identity U Q M (Matrix.of (fun i j => |U i j|^(p-2)*U i j)) hU hgram hM hW
  change 2*(∑ i, ∑ j, |U i j|^(p-2)*U i j*(Q i j-U i j)) = -tangentContraction M (Q-U) at hl
  have hL : p*(∑ i, ∑ j, |U i j|^(p-2)*U i j*(Q i j-U i j)) =
      -(p/2)*tangentContraction M (Q-U) := by
    rw [show (∑ i, ∑ j, |U i j|^(p-2)*U i j*(Q i j-U i j)) = -tangentContraction M (Q-U)/2 by linarith]
    ring
  rw [hL] at hsum
  have hs := mul_le_mul_of_nonneg_left (hS (Q-U)) (by positivity : 0 ≤ p/2)
  have hf : framePowerSum U p+(p*(p-1)*a/2-η-p*m/2)*(∑ i, ∑ j, (Q i j-U i j)^2) ≤ framePowerSum Q p := by
    change (p/2)*tangentContraction M (Q-U) ≤ (p/2)*(m*(∑ i, ∑ j, (Q i j-U i j)^2)) at hs
    nlinarith
  have hcoeff : 0 < p*(p-1)*a/2-η-p*m/2 := by
    have hh : p*(p-1)*a/2-η-p*m/2 = η := by dsimp [η];ring
    rw [hh];exact hη
  have hpos := mul_pos hcoeff (matrix_square_distance_pos U Q hne)
  linarith


theorem reflection5_tensor_moment_symmetric (p : ℝ) (k : ℕ) :
    (powerMomentMatrix (frameTensorPower reflection5 k) p).transpose =
      powerMomentMatrix (frameTensorPower reflection5 k) p := by
  rw [powerMomentMatrix_tensorPower]
  apply symmetric_tensorPower
  rw [reflection5_general_moment]
  ext i j
  simp only [Matrix.transpose_apply,Matrix.of_apply,eq_comm]

theorem reflection5_tensor_strict_local_minimum (p : ℝ) (hp : 2 < p) (k : ℕ)
    (hgap : reflectionCoefficient p^k < (p-1)*(2/5 : ℝ)^((k : ℝ)*(p-2))) :
    ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k →
      framePowerSum (frameTensorPower reflection5 k) p < framePowerSum Q p := by
  have hU := frameTensorPower_gram reflection5 reflection5_orthogonal k
  have hW : Matrix.of (fun i j => |frameTensorPower reflection5 k i j|^(p-2)*frameTensorPower reflection5 k i j) =
      frameTensorPower reflection5 k * powerMomentMatrix (frameTensorPower reflection5 k) p := by
    rw [powerMomentMatrix,← Matrix.mul_assoc,hU,Matrix.one_mul]
  apply power_strict_local_minimum_of_weight_gap _ _ p ((2/5 : ℝ)^((k : ℝ)*(p-2)))
    (reflectionCoefficient p^k) hp hU (reflection5_tensor_moment_symmetric p k) hW
  · intro i j hz
    have h := reflection5_tensor_entry_abs_lower k i j
    rw [hz,abs_zero] at h
    exact not_le_of_gt (by positivity : (0 : ℝ) < (2/5 : ℝ)^k) h
  · exact reflection5_tensor_weight_lower p hp k
  · exact reflection5_tensor_moment_contraction_upper p hp k
  · exact hgap

theorem reflection5_tensor_hessian_nonneg (p : ℝ) (hp : 2 < p) (k : ℕ)
    (hgap : reflectionCoefficient p^k ≤ (p-1)*(2/5 : ℝ)^((k : ℝ)*(p-2)))
    (X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) (hX : X.transpose = -X) :
    0 ≤ deriv (deriv (fun t : ℝ => framePowerSum
      (frameTensorPower reflection5 k * NormedSpace.exp (t • X)) p)) 0 := by
  have h0 : 0 ≤ p*((p-1)*(2/5 : ℝ)^((k : ℝ)*(p-2))-reflectionCoefficient p^k) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hgap)
  exact (mul_nonneg h0 (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))).trans
    (reflection5_tensor_hessian_lower p hp k X hX)

open scoped Matrix.Norms.Operator

theorem framePowerSum_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) (p : ℝ) :
    framePowerSum (Matrix.reindex e e A) p = framePowerSum A p := by
  have hs (f : κ → ℝ) : (∑ i : κ, f i) = ∑ i : ι, f (e i) :=
    (Fintype.sum_equiv e (fun i => f (e i)) f (fun i => rfl)).symm
  unfold framePowerSum
  rw [hs]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hs]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

theorem reindex_exponential_energy_curve {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (U X : Matrix ι ι ℝ) (p t : ℝ) :
    framePowerSum (Matrix.reindex e e U * NormedSpace.exp (t • Matrix.reindex e e X)) p =
      framePowerSum (U * NormedSpace.exp (t • X)) p := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  have hc : Continuous φ := continuous_id.matrix_submatrix e.symm e.symm
  have he := NormedSpace.map_exp φ hc (t • X)
  change Matrix.reindex e e (NormedSpace.exp (t • X)) = NormedSpace.exp (φ (t • X)) at he
  have hm : φ (t • X) = t • Matrix.reindex e e X := by rfl
  rw [hm] at he
  rw [← he]
  have hh : Matrix.reindex e e U * Matrix.reindex e e (NormedSpace.exp (t • X)) =
      Matrix.reindex e e (U * NormedSpace.exp (t • X)) := (φ.map_mul _ _).symm
  rw [hh,framePowerSum_reindex]

noncomputable def reflectionRatio (p : ℝ) : ℝ := (3/5 : ℝ)*(3/2 : ℝ)^(p-2)+2/5

theorem reflectionRatio_gt_one (p : ℝ) (hp : 2 < p) : 1 < reflectionRatio p := by
  have h : (1 : ℝ) < (3/2 : ℝ)^(p-2) := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 3/2) (by linarith : (0 : ℝ) < p-2)
  dsimp [reflectionRatio]
  linarith

theorem reflection_power_threshold_iff (p : ℝ) (hp : 2 < p) (k : ℕ) :
    p-1 < reflectionRatio p^k ↔ Real.log (p-1)/Real.log (reflectionRatio p) < (k : ℝ) := by
  have hR := reflectionRatio_gt_one p hp
  have h0 : 0 < reflectionRatio p := by linarith
  rw [← Real.log_lt_log_iff (by linarith : 0 < p-1) (pow_pos h0 k),Real.log_pow]
  exact (div_lt_iff₀ (Real.log_pos hR)).symm

theorem reflection_first_negative_power_arithmetic (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    p-1 < reflectionRatio p^k ↔ Nat.floor (Real.log (p-1)/Real.log (reflectionRatio p))+1 ≤ k := by
  rw [reflection_power_threshold_iff p hp k,← Nat.floor_lt' (Nat.ne_of_gt hk)]
  omega


noncomputable def reflectionHessianCoefficient (p : ℝ) (k : ℕ) : ℝ :=
  p*((p-1)*(2/5 : ℝ)^((k : ℝ)*(p-2))-reflectionCoefficient p^k)

theorem reflection5_canonical_attainer (p : ℝ) (hp : 2 < p) (k : ℕ) :
    ∃ X : Matrix (Fin (k+1) → Fin 5) (Fin (k+1) → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ (∑ i, ∑ j, X i j^2) = 6*8^k ∧
      deriv (deriv (fun t : ℝ => framePowerSum
        (frameTensorPower reflection5 (k+1) * NormedSpace.exp (t • X)) p)) 0 =
        reflectionHessianCoefficient p (k+1)*(∑ i, ∑ j, X i j^2) := by
  let e : Fin 5 × (Fin k → Fin 5) ≃ (Fin (k+1) → Fin 5) := Fin.consEquiv (fun _ => Fin 5)
  let U := reflection5 ⊗ₖ frameTensorPower reflection5 k
  let Y := triangle5 ⊗ₖ frameTensorPower cycle5 k
  let X := Matrix.reindex e e Y
  have hU : Matrix.reindex e e U = frameTensorPower reflection5 (k+1) := by
    ext i j
    change reflection5 (i 0) (j 0)*(∏ r : Fin k, reflection5 (i r.succ) (j r.succ)) =
      ∏ r : Fin (k+1), reflection5 (i r) (j r)
    exact (Fin.prod_univ_succ (fun r : Fin (k+1) => reflection5 (i r) (j r))).symm
  have hne : X ≠ 0 := by
    intro hz
    apply reflection5_attainer_nonzero k
    apply (Matrix.reindexAlgEquiv ℝ ℝ e).injective
    change Matrix.reindex e e Y = (Matrix.reindexAlgEquiv ℝ ℝ e) 0
    simpa only [map_zero] using hz
  have hsk : X.transpose = -X := by
    change (Matrix.reindex e e Y).transpose = -(Matrix.reindex e e Y)
    rw [Matrix.transpose_reindex,reflection5_attainer_skew]
    rfl
  have hn : (∑ i, ∑ j, X i j^2) = 6*8^k := by
    change (∑ i, ∑ j, (Matrix.reindex e e Y) i j^2) = 6*8^k
    rw [← framePowerSum_two_eq_squares,framePowerSum_reindex,framePowerSum_two_eq_squares]
    exact reflection5_attainer_norm k
  have hcurve : (fun t : ℝ => framePowerSum (frameTensorPower reflection5 (k+1) * NormedSpace.exp (t • X)) p) =
      (fun t : ℝ => framePowerSum (U * NormedSpace.exp (t • Y)) p) := by
    funext t
    rw [← hU]
    exact reindex_exponential_energy_curve e U Y p t
  refine ⟨X,hne,hsk,hn,?_⟩
  rw [hcurve,reflection5_attainer_curvature p hp k,hn]
  rfl

theorem reflection_ratio_coefficient_identity (p : ℝ) :
    reflectionCoefficient p/(2/5 : ℝ)^(p-2) = reflectionRatio p := by
  have hb : (2/5 : ℝ)^(p-2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have h2 := positive_rpow_weight (2/5) p (by norm_num)
  have h3 := positive_rpow_weight (3/5) p (by norm_num)
  have hm : (3/2 : ℝ)^(p-2)*(2/5 : ℝ)^(p-2) = (3/5 : ℝ)^(p-2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num : (0 : ℝ) ≤ 2/5)]
    norm_num
  apply (div_eq_iff hb).mpr
  dsimp [reflectionCoefficient,reflectionRatio]
  nlinarith

theorem reflection_hessian_coefficient_factor (p : ℝ) (k : ℕ) :
    reflectionHessianCoefficient p k = p*((2/5 : ℝ)^(p-2))^k*((p-1)-reflectionRatio p^k) := by
  have hb : (2/5 : ℝ)^(p-2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hc := (div_eq_iff hb).mp (reflection_ratio_coefficient_identity p)
  have he : (2/5 : ℝ)^((k : ℝ)*(p-2)) = ((2/5 : ℝ)^(p-2))^k := by
    rw [mul_comm (k : ℝ) (p-2),Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2/5)]
  dsimp [reflectionHessianCoefficient]
  rw [hc,mul_pow,he]
  ring

noncomputable def reflectionPowerCurvature (p : ℝ) (k : ℕ)
    (X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) : ℝ :=
  deriv (deriv (fun t : ℝ => framePowerSum (frameTensorPower reflection5 k * NormedSpace.exp (t • X)) p)) 0

theorem reflection5_positive_power_attainer (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    ∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X =
        reflectionHessianCoefficient p k*(∑ i, ∑ j, X i j^2) := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨X,hne,hsk,hn,hh⟩ := reflection5_canonical_attainer p hp m
    exact ⟨X,hne,hsk,hh⟩

theorem reflection5_least_rayleigh_value (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    IsLeast {r : ℝ | ∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ r = reflectionPowerCurvature p k X/(∑ i, ∑ j, X i j^2)}
      (reflectionHessianCoefficient p k) := by
  constructor
  · obtain ⟨X,hne,hsk,hh⟩ := reflection5_positive_power_attainer p hp k hk
    have hn : 0 < ∑ i, ∑ j, X i j^2 := by
      simpa only [Matrix.zero_apply,sub_zero] using matrix_square_distance_pos (0 : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) X hne
    refine ⟨X,hne,hsk,(eq_div_iff (ne_of_gt hn)).mpr hh.symm⟩
  · rintro r ⟨X,hne,hsk,rfl⟩
    have hn : 0 < ∑ i, ∑ j, X i j^2 := by
      simpa only [Matrix.zero_apply,sub_zero] using matrix_square_distance_pos (0 : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) X hne
    exact (le_div_iff₀ hn).mpr (reflection5_tensor_hessian_lower p hp k X hsk)

theorem reflection5_hessian_nonneg_of_coefficient (p : ℝ) (hp : 2 < p) (k : ℕ)
    (hcoef : 0 ≤ reflectionHessianCoefficient p k)
    (X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) (hX : X.transpose = -X) :
    0 ≤ reflectionPowerCurvature p k X := by
  exact (mul_nonneg hcoef (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))).trans
    (reflection5_tensor_hessian_lower p hp k X hX)

theorem reflection5_negative_direction_iff_coefficient (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    (∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X < 0) ↔ reflectionHessianCoefficient p k < 0 := by
  constructor
  · rintro ⟨X,hne,hsk,hh⟩
    by_contra hn
    have h0 := reflection5_hessian_nonneg_of_coefficient p hp k (le_of_not_gt hn) X hsk
    linarith
  · intro hcoef
    obtain ⟨X,hne,hsk,hh⟩ := reflection5_positive_power_attainer p hp k hk
    have hn : 0 < ∑ i, ∑ j, X i j^2 := by
      simpa only [Matrix.zero_apply,sub_zero] using matrix_square_distance_pos (0 : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ) X hne
    exact ⟨X,hne,hsk,hh.trans_lt (mul_neg_of_neg_of_pos hcoef hn)⟩

theorem reflection_hessian_coefficient_neg_iff (p : ℝ) (hp : 2 < p) (k : ℕ) :
    reflectionHessianCoefficient p k < 0 ↔ p-1 < reflectionRatio p^k := by
  rw [reflection_hessian_coefficient_factor]
  have h0 : 0 < p*((2/5 : ℝ)^(p-2))^k :=
    mul_pos (by linarith) (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) k)
  constructor
  · intro h
    by_contra hn
    have hh := mul_nonneg h0.le (sub_nonneg.mpr (le_of_not_gt hn))
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg h0 (sub_neg.mpr h)

theorem reflection5_strict_minimum_of_ratio (p : ℝ) (hp : 2 < p) (k : ℕ)
    (hR : reflectionRatio p^k < p-1) :
    ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k →
      framePowerSum (frameTensorPower reflection5 k) p < framePowerSum Q p := by
  have hcoef : 0 < reflectionHessianCoefficient p k := by
    rw [reflection_hessian_coefficient_factor]
    exact mul_pos (mul_pos (by linarith) (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) k)) (sub_pos.mpr hR)
  apply reflection5_tensor_strict_local_minimum p hp k
  by_contra hn
  have h0 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ p) (sub_nonpos.mpr (le_of_not_gt hn))
  exact not_le_of_gt hcoef h0

theorem reflection5_singular_of_ratio_equality (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k)
    (hR : reflectionRatio p^k = p-1) :
    (∀ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ, X.transpose = -X → 0 ≤ reflectionPowerCurvature p k X) ∧
    ∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X = 0 := by
  have hcoef : reflectionHessianCoefficient p k = 0 := by rw [reflection_hessian_coefficient_factor,hR,sub_self,mul_zero]
  constructor
  · exact reflection5_hessian_nonneg_of_coefficient p hp k hcoef.ge
  · obtain ⟨X,hne,hsk,hh⟩ := reflection5_positive_power_attainer p hp k hk
    exact ⟨X,hne,hsk,by simpa only [hcoef,zero_mul] using hh⟩

theorem reflection5_exact_threshold (p : ℝ) (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    IsLeast {r : ℝ | ∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ,
      X ≠ 0 ∧ X.transpose = -X ∧ r = reflectionPowerCurvature p k X/(∑ i, ∑ j, X i j^2)} (reflectionHessianCoefficient p k) ∧
    (reflectionRatio p^k < p-1 → ∀ᶠ Q : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ in 𝓝 (frameTensorPower reflection5 k),
      Q * Q.transpose = 1 → Q ≠ frameTensorPower reflection5 k → framePowerSum (frameTensorPower reflection5 k) p < framePowerSum Q p) ∧
    (reflectionRatio p^k = p-1 →
      (∀ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ, X.transpose = -X → 0 ≤ reflectionPowerCurvature p k X) ∧
      ∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ, X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X = 0) ∧
    ((∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ, X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X < 0) ↔ p-1 < reflectionRatio p^k) ∧
    ((∃ X : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℝ, X ≠ 0 ∧ X.transpose = -X ∧ reflectionPowerCurvature p k X < 0) ↔
      Nat.floor (Real.log (p-1)/Real.log (reflectionRatio p))+1 ≤ k) := by
  have hn := (reflection5_negative_direction_iff_coefficient p hp k hk).trans (reflection_hessian_coefficient_neg_iff p hp k)
  exact ⟨reflection5_least_rayleigh_value p hp k hk,reflection5_strict_minimum_of_ratio p hp k,
    reflection5_singular_of_ratio_equality p hp k hk,hn,hn.trans (reflection_first_negative_power_arithmetic p hp k hk)⟩

end TensorStability
