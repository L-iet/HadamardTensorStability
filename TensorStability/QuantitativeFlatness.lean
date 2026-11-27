/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import HadamardMultibase.CompleteResults
public import TensorStability.SubpolynomialEnvelope
@[expose] public section
namespace TensorStability
open Filter
open scoped Topology

noncomputable def quantitativeGapEnvelope (D : ℝ) (n : ℕ) : ℝ :=
  Real.exp (D*(Real.log (n : ℝ)/Real.log (Real.log (n : ℝ))))

theorem reciprocal_gap_relative_bound (s g : ℝ) (hs : 0 < s) (hg : 0 ≤ g)
    (hgap : 2*g < s) :
    1/(s-g) ≤ (1/s)*(1+2*g/s) := by
  have hd : 0 < s-g := by linarith
  have heq : ((1/s)*(1+2*g/s))*(s-g)-1 = g*(s-2*g)/s^2 := by
    field_simp [hs.ne']
    <;> ring
  have hz : 0 ≤ g*(s-2*g)/s^2 := div_nonneg
    (mul_nonneg hg (by linarith)) (sq_nonneg s)
  rw [← heq] at hz
  apply (div_le_iff₀ hd).2
  linarith

theorem eventually_gapEnvelope_half (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in Filter.atTop, 2*quantitativeGapEnvelope D n < Real.sqrt n := by
  filter_upwards [subpolynomial_gap_envelope (2*D) (1/2) (by positivity) (by norm_num),
    eventually_ge_atTop (16 : ℕ)] with n hsmall hn16
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hs4 : 4 ≤ Real.sqrt (n : ℝ) := by
    calc
      4 = Real.sqrt (16 : ℝ) := by
        rw [show (16 : ℝ) = (4 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnr
  have hgpos : 0 < quantitativeGapEnvelope D n := Real.exp_pos _
  have hgsq : (quantitativeGapEnvelope D n)^2 =
      Real.exp ((2*D)*(Real.log (n : ℝ)/Real.log (Real.log (n : ℝ)))) := by
    unfold quantitativeGapEnvelope
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hsmalln : (quantitativeGapEnvelope D n)^2 < Real.sqrt (n : ℝ) := by
    rw [hgsq]
    simpa only [Real.sqrt_eq_rpow] using hsmall
  have hsq : (2*quantitativeGapEnvelope D n)^2 < (Real.sqrt (n : ℝ))^2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (n : ℝ)-4 by linarith) (Real.sqrt_nonneg (n : ℝ))]
  exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg (n : ℝ))).1 hsq

theorem quantitative_flat_orthogonal_bound :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < Real.sqrt n-quantitativeGapEnvelope D n ∧
      ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q*Q.transpose = 1 ∧
        (∀ i j, |Q i j| ≤ 1/(Real.sqrt n-quantitativeGapEnvelope D n)) ∧
        (∀ i j, |Q i j| ≤ (1/Real.sqrt n)*
          (1+2*quantitativeGapEnvelope D n/Real.sqrt n)) := by
  obtain ⟨D,hD,N₀,hgap⟩ := HadamardMultibase.Complete.quantitative_gap_bound
  obtain ⟨N₁,hsmall⟩ := eventually_atTop.mp
    (eventually_gapEnvelope_half D hD)
  refine ⟨D,hD,max N₀ (max N₁ 16),?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := by omega
  have hn₁ : N₁ ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hs4 : 4 ≤ Real.sqrt (n : ℝ) := by
    calc
      4 = Real.sqrt (16 : ℝ) := by
        rw [show (16 : ℝ) = (4 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnr
  have hgpos : 0 < quantitativeGapEnvelope D n := Real.exp_pos _
  have hhalf : 2*quantitativeGapEnvelope D n < Real.sqrt (n : ℝ) := hsmall n hn₁
  have hsmallg : quantitativeGapEnvelope D n < Real.sqrt (n : ℝ) := by linarith
  obtain ⟨d,hd,hdb⟩ := hgap n hn₀
  obtain ⟨m,hm,hnm,hmd⟩ := hd n le_rfl
  have hk : ((m-n : ℕ) : ℝ) ≤ quantitativeGapEnvelope D n :=
    (Nat.cast_le.mpr (by omega : m-n ≤ d)).trans hdb
  have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hnm.le)
  obtain ⟨Q,hQ,hentry⟩ := HadamardMultibase.flat_orthogonal_of_hadamardOrder hm hnm
    (hk.trans_lt (hsmallg.trans_le hsqrt))
  have hb (i j) : |Q i j| ≤ 1/(Real.sqrt n-quantitativeGapEnvelope D n) := by
    apply (hentry i j).trans
    apply one_div_le_one_div_of_le (by linarith : 0 < Real.sqrt n-quantitativeGapEnvelope D n)
    linarith
  exact ⟨by linarith,Q,mul_eq_one_comm.mp hQ,hb,
    fun i j => (hb i j).trans (reciprocal_gap_relative_bound _ _ (by linarith) hgpos.le hhalf)⟩

theorem quantitative_flat_relative_error_isBigO (D : ℝ) :
    Asymptotics.IsBigOWith 2 Filter.atTop
      (fun n : ℕ => 2*quantitativeGapEnvelope D n/Real.sqrt n)
      (fun n : ℕ => quantitativeGapEnvelope D n/Real.sqrt n) := by
  apply Asymptotics.IsBigOWith.of_bound
  exact Filter.Eventually.of_forall (fun n => by
    rw [show 2*quantitativeGapEnvelope D n/Real.sqrt n =
      2*(quantitativeGapEnvelope D n/Real.sqrt n) by ring,norm_mul]
    norm_num)

end TensorStability
