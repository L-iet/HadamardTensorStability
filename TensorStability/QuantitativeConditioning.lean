/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.QuantitativeFlatness
public import TensorStability.EnvelopeAbsorption
@[expose] public section
namespace TensorStability
open HadamardMultibase Filter
open scoped Topology Matrix.Norms.L2Operator ENNReal

noncomputable def gapFlatScale (n : ℕ) (g : ℝ) : ℝ := 1/(Real.sqrt n-g)

theorem finite_conditioning_of_gap {n d : ℕ} (hn : 0 < n)
    (hgap : HadamardGapBound n d) {g : ℝ} (hd : (d : ℝ) ≤ g)
    (hg : g < Real.sqrt n)
    (hsmall : 4*gapFlatScale n g*roundingErrorBound n (gapFlatScale n g) ≤ 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      matrixConditionNumber A ≤ ENNReal.ofReal
        (1+4*gapFlatScale n g*roundingErrorBound n (gapFlatScale n g)) := by
  obtain ⟨m,hm,hnm,hmd⟩ := hgap n le_rfl
  have hk : ((m-n : ℕ) : ℝ) ≤ g := (Nat.cast_le.mpr (by omega : m-n ≤ d)).trans hd
  have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hnm.le)
  obtain ⟨Q,hQ,hentries⟩ := flat_orthogonal_of_hadamardOrder hm hnm
    (hk.trans_lt (hg.trans_le hsqrt))
  have hu : 0 < gapFlatScale n g := one_div_pos.mpr (by linarith)
  have hentry : ∀ i j, |Q i j| ≤ gapFlatScale n g := by
    intro i j
    apply (hentries i j).trans
    apply one_div_le_one_div_of_le (by linarith : 0 < Real.sqrt n-g)
    linarith
  obtain ⟨A,hsign,herror⟩ := exists_sign_rounding_error_bound hn Q hQ hu hentry
  exact ⟨A,hsign,matrixConditionNumber_le_of_scaled_error hn A Q hQ hu
    (roundingErrorBound_nonneg _ _) hsmall herror le_rfl⟩

theorem rounding_sqrt_variance_gap_le (n : ℕ) (g : ℝ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    Real.sqrt (max 1 ((n : ℝ)-1/(gapFlatScale n g)^2)) ≤
      2*(n : ℝ)^(1/4 : ℝ)*Real.sqrt g := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hpow : ((n : ℝ)^(1/4 : ℝ))^2 = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_mul hnpos.le,Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hvar : (n : ℝ)-1/(gapFlatScale n g)^2 ≤ 2*Real.sqrt (n : ℝ)*g := by
    unfold gapFlatScale
    simp only [one_div,inv_pow,inv_inv]
    nlinarith [Real.sq_sqrt hnpos.le,sq_nonneg g]
  have hmax : max 1 ((n : ℝ)-1/(gapFlatScale n g)^2) ≤ 2*Real.sqrt (n : ℝ)*g :=
    max_le (by nlinarith) hvar
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow,mul_pow,hpow,Real.sq_sqrt (by linarith : 0 ≤ g)]
    nlinarith

theorem gapFlatScale_bound (n : ℕ) (g : ℝ) (hn : 1 ≤ n) (hg : 0 ≤ g)
    (hhalf : 2*g < Real.sqrt n) :
    0 < gapFlatScale n g ∧ gapFlatScale n g ≤ 2/Real.sqrt n := by
  have hs : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hd : 0 < Real.sqrt n-g := by linarith
  refine ⟨one_div_pos.mpr hd,?_⟩
  unfold gapFlatScale
  apply (div_le_div_iff₀ hd hs).2
  linarith

theorem rounding_gap_relative_error_le (n : ℕ) (g : ℝ) (hn : 1 ≤ n)
    (hg : 1 ≤ g) (hhalf : 2*g < Real.sqrt n) :
    4*gapFlatScale n g*roundingErrorBound n (gapFlatScale n g) ≤
      64*(5+2/Real.log 4)*(Real.log n+1)*(n : ℝ)^(-1/4 : ℝ)*Real.sqrt g := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < (5+2/Real.log (4 : ℝ)) := by positivity
  have hlog : 0 < Real.log (n : ℝ)+1 := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  have hu := gapFlatScale_bound n g hn (by linarith) hhalf
  have hcoef := concentration_coefficient_le hn
  have hvar := rounding_sqrt_variance_gap_le n g hn hg
  have hround : roundingErrorBound n (gapFlatScale n g) ≤
      (4*((5+2/Real.log 4)*(Real.log n+1)))*
        (2*(n : ℝ)^(1/4 : ℝ)*Real.sqrt g) := by
    unfold roundingErrorBound
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hvar
      (Real.sqrt_nonneg _) (by positivity)
  have herror := mul_le_mul (mul_le_mul_of_nonneg_left hu.2 (by norm_num : (0 : ℝ) ≤ 4))
    hround (roundingErrorBound_nonneg _ _) (by positivity : 0 ≤ 4*(2/Real.sqrt (n : ℝ)))
  have hpow : (n : ℝ)^(1/4 : ℝ)/Real.sqrt n = (n : ℝ)^(-1/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub hnpos]
    congr 1
    ring
  calc
    _ ≤ 4*(2/Real.sqrt n)*
        ((4*((5+2/Real.log 4)*(Real.log n+1)))*
          (2*(n : ℝ)^(1/4 : ℝ)*Real.sqrt g)) := herror
    _ = 64*(5+2/Real.log 4)*(Real.log n+1)*
        ((n : ℝ)^(1/4 : ℝ)/Real.sqrt n)*Real.sqrt g := by ring
    _ = _ := by rw [hpow]

theorem quantitativeGapEnvelope_sqrt (D : ℝ) (n : ℕ) :
    Real.sqrt (quantitativeGapEnvelope D n) = quantitativeGapEnvelope (D/2) n := by
  unfold quantitativeGapEnvelope
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

theorem quantitativeGapEnvelope_mul (D E : ℝ) (n : ℕ) :
    quantitativeGapEnvelope D n*quantitativeGapEnvelope E n = quantitativeGapEnvelope (D+E) n := by
  unfold quantitativeGapEnvelope
  rw [← Real.exp_add]
  congr 1
  ring

theorem eventually_rounding_gap_endpoint (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      4*gapFlatScale n (quantitativeGapEnvelope D n)*
        roundingErrorBound n (gapFlatScale n (quantitativeGapEnvelope D n)) ≤
      (n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope (D/2+1) n := by
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < (64*(5+2/Real.log (4 : ℝ))) := by positivity
  filter_upwards [eventually_gapEnvelope_half D hD,
    eventually_logarithm_factor_absorbed (64*(5+2/Real.log 4)) 1 hK (by norm_num),
    eventually_ge_atTop (3 : ℕ)] with n hhalf hab hn
  have hg : 1 ≤ quantitativeGapEnvelope D n := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg hD.le (logScale_pos_of_gt_two (by omega : 2 < n)).le
  have he := rounding_gap_relative_error_le n (quantitativeGapEnvelope D n) (by omega) hg hhalf
  change 64*(5+2/Real.log 4)*(Real.log n+1) ≤ quantitativeGapEnvelope 1 n at hab
  have hm := mul_le_mul_of_nonneg_right hab
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-1/4 : ℝ))
      (Real.sqrt_nonneg (quantitativeGapEnvelope D n)))
  calc
    _ ≤ 64*(5+2/Real.log 4)*(Real.log n+1)*(n : ℝ)^(-1/4 : ℝ)*
        Real.sqrt (quantitativeGapEnvelope D n) := he
    _ = (64*(5+2/Real.log 4)*(Real.log n+1))*
        ((n : ℝ)^(-1/4 : ℝ)*Real.sqrt (quantitativeGapEnvelope D n)) := by ring
    _ ≤ quantitativeGapEnvelope 1 n*
        ((n : ℝ)^(-1/4 : ℝ)*Real.sqrt (quantitativeGapEnvelope D n)) := hm
    _ = (n : ℝ)^(-1/4 : ℝ)*
        (quantitativeGapEnvelope (D/2) n*quantitativeGapEnvelope 1 n) := by
      rw [quantitativeGapEnvelope_sqrt]
      ring
    _ = _ := by rw [quantitativeGapEnvelope_mul]

theorem eventually_negative_power_envelope_lt_one (D α : ℝ) (hD : 0 < D) (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)^(-α)*quantitativeGapEnvelope D n < 1 := by
  filter_upwards [subpolynomial_gap_envelope D (α/2) hD (by positivity),
    eventually_ge_atTop (1 : ℕ)] with n hb hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change quantitativeGapEnvelope D n < (n : ℝ)^(α/2) at hb
  have hprod := mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hnpos (-α))
  have heq : (n : ℝ)^(-α)*(n : ℝ)^(α/2) = (n : ℝ)^(-α/2) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    ring
  rw [heq] at hprod
  exact hprod.trans_le (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn) (by linarith : -α/2 ≤ 0))

theorem quantitative_conditioning_endpoint :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
        matrixConditionNumber A ≤ ENNReal.ofReal
          (1+(n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope E n) := by
  obtain ⟨D,hD,N₀,hgap⟩ := HadamardMultibase.Complete.quantitative_gap_bound
  let E := D/2+1
  have hE : 0 < E := by dsimp [E]; linarith
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
        matrixConditionNumber A ≤ ENNReal.ofReal
          (1+(n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope E n) := by
    filter_upwards [eventually_rounding_gap_endpoint D hD,
      eventually_negative_power_envelope_lt_one E (1/4) hE (by norm_num),
      eventually_gapEnvelope_half D hD, eventually_ge_atTop N₀,
      eventually_ge_atTop (3 : ℕ)] with n he herr hhalf hn₀ hn3
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hg : quantitativeGapEnvelope D n < Real.sqrt (n : ℝ) := by linarith
    have hsmall : 4*gapFlatScale n (quantitativeGapEnvelope D n)*
        roundingErrorBound n (gapFlatScale n (quantitativeGapEnvelope D n)) ≤ 1 := by
      rw [show -(1/4 : ℝ) = (-1/4 : ℝ) by ring] at herr
      exact he.trans herr.le
    obtain ⟨d,hd,hdb⟩ := hgap n hn₀
    obtain ⟨A,hsign,hcond⟩ := finite_conditioning_of_gap (by omega : 0 < n) hd hdb hg hsmall
    refine ⟨A,hsign,hcond.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change 1+4*gapFlatScale n (quantitativeGapEnvelope D n)*
      roundingErrorBound n (gapFlatScale n (quantitativeGapEnvelope D n)) ≤
        1+(n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope E n
    simpa only [E,add_comm] using add_le_add_left he 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨E,hE,N,hN⟩

theorem conditioning_endpoint_scale_eq_rpow (E : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope E n =
      (n : ℝ)^(-1/4+E/Real.log (Real.log (n : ℝ)) : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold quantitativeGapEnvelope
  rw [Real.rpow_def_of_pos hnpos,Real.rpow_def_of_pos hnpos,← Real.exp_add]
  congr 1
  ring

theorem conditioning_endpoint_exponent_isBigO (E : ℝ) :
    Asymptotics.IsBigOWith |E| Filter.atTop
      (fun n : ℕ => E/Real.log (Real.log (n : ℝ)))
      (fun n : ℕ => 1/Real.log (Real.log (n : ℝ))) := by
  apply Asymptotics.IsBigOWith.of_bound
  exact Filter.Eventually.of_forall (fun n => by
    simp [div_eq_mul_inv,norm_mul,Real.norm_eq_abs])

theorem quantitative_optimal_conditioning_endpoint :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      optimalConditionNumber n ≤ ENNReal.ofReal
        (1+(n : ℝ)^(-1/4 : ℝ)*quantitativeGapEnvelope E n) := by
  obtain ⟨E,hE,N,hN⟩ := quantitative_conditioning_endpoint
  refine ⟨E,hE,N,?_⟩
  intro n hn
  obtain ⟨A,hsign,hcond⟩ := hN n hn
  exact (optimalConditionNumber_le n ⟨A,hsign⟩).trans hcond

end TensorStability
