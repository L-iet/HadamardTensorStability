/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
namespace TensorStability
open scoped Topology
open Filter
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem gram_operator_isInvertible [FiniteDimensional ℝ E]
    (L : E →L[ℝ] H) (hL : Function.Injective L) :
    (L.adjoint ∘L L).IsInvertible := by
  have hk : (L.adjoint ∘L L).ker = ⊥ := by
    rw [L.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hL
  have hi : Function.Injective (L.adjoint ∘L L) := LinearMap.ker_eq_bot.mp hk
  have hs : Function.Surjective (L.adjoint ∘L L) :=
    (LinearMap.injective_iff_surjective (f := (L.adjoint ∘L L).toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective _ hk (LinearMap.range_eq_top.mpr hs),rfl⟩

noncomputable def realAdjointCLM : (E →L[ℝ] H) →L[ℝ] (H →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint : (E →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

theorem realAdjointCLM_apply (L : E →L[ℝ] H) : realAdjointCLM L = L.adjoint := rfl

noncomputable def distanceStationarity (f : E → H) (p : H × E) : E :=
  (fderiv ℝ f p.2).adjoint (f p.2-p.1)

theorem distanceStationarity_contDiffAt (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 (distanceStationarity f) (f x,x) := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have ha : ContDiffAt ℝ 2 (fun p : H × E => (fderiv ℝ f p.2).adjoint) (f x,x) :=
    by
      simpa only [Function.comp_def,realAdjointCLM_apply] using
        (realAdjointCLM (E := E) (H := H)).contDiff.contDiffAt.comp (f x,x)
          (hd.comp (f x,x) contDiffAt_snd)
  have hv : ContDiffAt ℝ 2 (fun p : H × E => f p.2-p.1) (f x,x) :=
    ((hf.of_le (by norm_num)).comp _ contDiffAt_snd).sub contDiffAt_fst
  exact ha.clm_apply hv


theorem distanceStationarity_hasFDerivAt (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (distanceStationarity f)
      ((fderiv ℝ f x).adjoint ∘L
        ((fderiv ℝ f x) ∘L ContinuousLinearMap.snd ℝ H E - ContinuousLinearMap.fst ℝ H E))
      (f x,x) := by
  let L := fderiv ℝ f x
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have ha : ContDiffAt ℝ 2 (fun p : H × E => (fderiv ℝ f p.2).adjoint) (f x,x) := by
    simpa only [Function.comp_def,realAdjointCLM_apply] using
      (realAdjointCLM (E := E) (H := H)).contDiff.contDiffAt.comp (f x,x)
        (hd.comp (f x,x) contDiffAt_snd)
  have hva : HasFDerivAt (fun p : H × E => f p.2-p.1)
      (L ∘L ContinuousLinearMap.snd ℝ H E - ContinuousLinearMap.fst ℝ H E) (f x,x) :=
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp (f x,x) hasFDerivAt_snd).sub
      hasFDerivAt_fst
  have hh := (ha.differentiableAt (by norm_num)).hasFDerivAt.clm_apply hva
  change HasFDerivAt (fun p : H × E => (fderiv ℝ f p.2).adjoint (f p.2-p.1)) _ (f x,x)
  simpa [L] using hh


theorem distanceStationarity_partial_param (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (distanceStationarity f) (f x,x) ∘L ContinuousLinearMap.inr ℝ H E =
      (fderiv ℝ f x).adjoint ∘L fderiv ℝ f x := by
  rw [(distanceStationarity_hasFDerivAt f x hf).fderiv]
  ext y
  simp

theorem exists_smooth_distance_critical_map [FiniteDimensional ℝ E]
    (f : E → H) (x : E) (hf : ContDiffAt ℝ 3 f x)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ ψ : H → E, ψ (f x) = x ∧ ContDiffAt ℝ 2 ψ (f x) ∧
      ∀ᶠ p in nhds (f x,x), distanceStationarity f p = 0 ↔ ψ p.1 = p.2 := by
  have hg := distanceStationarity_contDiffAt f x hf
  have hInv : (fderiv ℝ (distanceStationarity f) (f x,x) ∘L
      ContinuousLinearMap.inr ℝ H E).IsInvertible := by
    rw [distanceStationarity_partial_param f x hf]
    exact gram_operator_isInvertible _ hinj
  let ψ := hg.implicitFunction (by norm_num) hInv
  refine ⟨ψ, hg.implicitFunction_apply_self (by norm_num) hInv,
    hg.contDiffAt_implicitFunction (by norm_num) hInv, ?_⟩
  have hzero : distanceStationarity f (f x,x) = 0 := by simp [distanceStationarity]
  simpa only [hzero] using hg.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv


theorem distanceStationarity_partial_ambient (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (distanceStationarity f) (f x,x) ∘L ContinuousLinearMap.inl ℝ H E =
      -(fderiv ℝ f x).adjoint := by
  rw [(distanceStationarity_hasFDerivAt f x hf).fderiv]
  ext y
  simp

theorem exists_smooth_distance_critical_map_with_derivative [FiniteDimensional ℝ E]
    (f : E → H) (x : E) (hf : ContDiffAt ℝ 3 f x)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ ψ : H → E, ψ (f x) = x ∧ ContDiffAt ℝ 2 ψ (f x) ∧
      HasFDerivAt ψ
        (((fderiv ℝ f x).adjoint ∘L fderiv ℝ f x).inverse ∘L (fderiv ℝ f x).adjoint)
        (f x) ∧
      ∀ᶠ p in nhds (f x,x), distanceStationarity f p = 0 ↔ ψ p.1 = p.2 := by
  have hg := distanceStationarity_contDiffAt f x hf
  have hInv : (fderiv ℝ (distanceStationarity f) (f x,x) ∘L
      ContinuousLinearMap.inr ℝ H E).IsInvertible := by
    rw [distanceStationarity_partial_param f x hf]
    exact gram_operator_isInvertible _ hinj
  let ψ := hg.implicitFunction (by norm_num) hInv
  refine ⟨ψ, hg.implicitFunction_apply_self (by norm_num) hInv,
    hg.contDiffAt_implicitFunction (by norm_num) hInv, ?_, ?_⟩
  · have hder := (hg.hasStrictFDerivAt_implicitFunction (by norm_num) hInv).hasFDerivAt
    simpa only [distanceStationarity_partial_param f x hf,
      distanceStationarity_partial_ambient f x hf,ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg,neg_neg] using hder
  · have hzero : distanceStationarity f (f x,x) = 0 := by simp [distanceStationarity]
    simpa only [hzero] using hg.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv


theorem gram_pseudoinverse_normal_equation [FiniteDimensional ℝ E]
    (L : E →L[ℝ] H) (hL : Function.Injective L) (y : H) :
    L.adjoint (y-L ((L.adjoint ∘L L).inverse (L.adjoint y))) = 0 := by
  have hInv := gram_operator_isInvertible L hL
  have he := hInv.self_apply_inverse (L.adjoint y)
  change L.adjoint (L ((L.adjoint ∘L L).inverse (L.adjoint y))) = L.adjoint y at he
  rw [map_sub,he,sub_self]

theorem gram_pseudoinverse_best_approximation [FiniteDimensional ℝ E]
    (L : E →L[ℝ] H) (hL : Function.Injective L) (y : H) :
    ∀ z : E, ‖y-L ((L.adjoint ∘L L).inverse (L.adjoint y))‖ ≤ ‖y-L z‖ := by
  exact (L.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero y
    ((L.adjoint ∘L L).inverse (L.adjoint y))).mpr
    (gram_pseudoinverse_normal_equation L hL y)

theorem gram_pseudoinverse_annihilates_normal (L : E →L[ℝ] H) (v : H)
    (hv : L.adjoint v = 0) :
    L ((L.adjoint ∘L L).inverse (L.adjoint v)) = 0 := by simp [hv]


theorem injective_gram_coercive [FiniteDimensional ℝ E]
    (L : E →L[ℝ] H) (hL : Function.Injective L) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : E, α*‖v‖^2 ≤ inner ℝ v ((L.adjoint ∘L L) v) := by
  let G := L.adjoint ∘L L
  have hG := gram_operator_isInvertible L hL
  let C := ‖G.inverse‖*‖L.adjoint‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1/C^2,by positivity,?_⟩
  intro v
  have hv : G.inverse (L.adjoint (L v)) = v := hG.inverse_apply_self v
  have hb : ‖v‖ ≤ C*‖L v‖ := by
    calc
      _ = ‖G.inverse (L.adjoint (L v))‖ := congrArg norm hv.symm
      _ ≤ ‖G.inverse‖*‖L.adjoint (L v)‖ := G.inverse.le_opNorm _
      _ ≤ ‖G.inverse‖*(‖L.adjoint‖*‖L v‖) :=
        mul_le_mul_of_nonneg_left (L.adjoint.le_opNorm _) (norm_nonneg _)
      _ ≤ C*‖L v‖ := by dsimp [C]; nlinarith [norm_nonneg (L v)]
  have hs : ‖v‖^2 ≤ C^2*‖L v‖^2 := by
    nlinarith [norm_nonneg v,norm_nonneg (L v),sq_nonneg (‖v‖-C*‖L v‖)]
  change (1/C^2)*‖v‖^2 ≤ inner ℝ v (L.adjoint (L v))
  rw [L.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have hd : ‖v‖^2/C^2 ≤ ‖L v‖^2 :=
    (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by simpa only [mul_comm] using hs)
  simpa [div_eq_mul_inv,mul_comm] using hd

theorem coercivity_stable_under_norm (G T : E →L[ℝ] E) (α : ℝ)
    (hG : ∀ v : E, α*‖v‖^2 ≤ inner ℝ v (G v))
    (hT : ‖T-G‖ ≤ α/2) :
    ∀ v : E, (α/2)*‖v‖^2 ≤ inner ℝ v (T v) := by
  intro v
  have hb : |inner ℝ v ((T-G) v)| ≤ ‖T-G‖*‖v‖^2 := by
    calc
      _ ≤ ‖v‖*‖(T-G) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖*(‖T-G‖*‖v‖) :=
        mul_le_mul_of_nonneg_left ((T-G).le_opNorm v) (norm_nonneg v)
      _ = _ := by ring
  have hi := (abs_le.mp hb).1
  have ht := mul_le_mul_of_nonneg_right hT (sq_nonneg ‖v‖)
  have hg := hG v
  simp only [sub_apply,inner_sub_right] at hi
  nlinarith


theorem distanceStationarity_eventually_coercive [FiniteDimensional ℝ E]
    (f : E → H) (x : E) (hf : ContDiffAt ℝ 3 f x)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ p in nhds (f x,x),
      ∀ v : E, α*‖v‖^2 ≤ inner ℝ v
        ((fderiv ℝ (distanceStationarity f) p ∘L ContinuousLinearMap.inr ℝ H E) v) := by
  let G := (fderiv ℝ f x).adjoint ∘L fderiv ℝ f x
  obtain ⟨α,hα,hG⟩ := injective_gram_coercive (fderiv ℝ f x) hinj
  have hc : ContinuousAt (fun p : H × E =>
      fderiv ℝ (distanceStationarity f) p ∘L ContinuousLinearMap.inr ℝ H E) (f x,x) :=
    (((distanceStationarity_contDiffAt f x hf).fderiv_right (m := 1) (by norm_num)).continuousAt).clm_comp
      continuousAt_const
  have hn := (hc.sub (continuousAt_const (y := G))).norm
  have he : ∀ᶠ p in nhds (f x,x),
      ‖(fderiv ℝ (distanceStationarity f) p ∘L ContinuousLinearMap.inr ℝ H E)-G‖ < α/2 :=
    hn.eventually (gt_mem_nhds (by
      simp only [Pi.sub_apply,distanceStationarity_partial_param f x hf,G,sub_self,norm_zero]
      exact half_pos hα))
  refine ⟨α/2,half_pos hα,?_⟩
  exact he.mono (fun p hp => coercivity_stable_under_norm G _ α hG hp.le)


theorem strict_endpoint_minimum_of_positive_second_derivative (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 1))
    (hd : ContinuousOn (deriv g) (Set.Icc 0 1))
    (hzero : deriv g 0 = 0)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) t) :
    g 0 < g 1 := by
  have hm : StrictMonoOn (deriv g) (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hd (by
      intro t ht
      exact hpos t (by simpa only [interior_Icc] using ht))
  have hmg : StrictMonoOn g (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg (by
      intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
      have hp := hm (by constructor <;> norm_num) ⟨ht'.1.le,ht'.2.le⟩ ht'.1
      simpa only [hzero] using hp)
  exact hmg (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)


theorem distance_segment_hasDerivAt (f : E → H) (W : H) (a v : E) (t : ℝ)
    (hf : DifferentiableAt ℝ f (a+t • v)) :
    HasDerivAt (fun s : ℝ => ‖f (a+s • v)-W‖^2)
      (2*inner ℝ (distanceStationarity f (W,a+t • v)) v) t := by
  have hl : HasDerivAt (fun s : ℝ => a+s • v) v t := by
    convert! (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const v) using 1 <;>
      simp [Pi.add_apply]
  have hh := ((hf.hasFDerivAt.comp_hasDerivAt t hl).sub_const W).norm_sq
  change HasDerivAt (fun s : ℝ => ‖f (a+s • v)-W‖^2)
    (2*inner ℝ ((fderiv ℝ f (a+t • v)).adjoint (f (a+t • v)-W)) v) t
  rw [(fderiv ℝ f (a+t • v)).adjoint_inner_left]
  simpa only [Function.comp_def] using hh

theorem distance_segment_second_hasDerivAt (f : E → H) (W : H) (a v : E) (t : ℝ)
    (hf : ContDiffAt ℝ 3 f (a+t • v))
    (hG : DifferentiableAt ℝ (distanceStationarity f) (W,a+t • v)) :
    HasDerivAt (deriv (fun s : ℝ => ‖f (a+s • v)-W‖^2))
      (2*inner ℝ v ((fderiv ℝ (distanceStationarity f) (W,a+t • v) ∘L
        ContinuousLinearMap.inr ℝ H E) v)) t := by
  have hl : HasDerivAt (fun s : ℝ => a+s • v) v t := by
    convert! (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const v) using 1 <;>
      simp [Pi.add_apply]
  have hp : HasDerivAt (fun s : ℝ => (W,a+s • v)) (0,v) t :=
    (hasDerivAt_const t W).prodMk hl
  have hg := hG.hasFDerivAt.comp_hasDerivAt t hp
  have hh := (hg.inner ℝ (hasDerivAt_const t v)).const_mul 2
  have hfn : ∀ᶠ s in nhds t, DifferentiableAt ℝ f (a+s • v) :=
    hl.continuousAt.tendsto ((hf.eventually (by norm_num)).mono
      (fun y hy => hy.differentiableAt (by norm_num)))
  have heq : deriv (fun s : ℝ => ‖f (a+s • v)-W‖^2) =ᶠ[nhds t]
      (fun s => 2*inner ℝ (distanceStationarity f (W,a+s • v)) v) :=
    hfn.mono (fun s hs => (distance_segment_hasDerivAt f W a v s hs).deriv)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    inner_zero_right,add_zero,zero_add,real_inner_comm] using hh.congr_of_eventuallyEq heq


theorem distance_strict_minimum_on_segment (f : E → H) (W : H) (a v : E)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (a+t • v))
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (distanceStationarity f) (W,a+t • v))
    (hzero : distanceStationarity f (W,a) = 0)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < inner ℝ v ((fderiv ℝ (distanceStationarity f) (W,a+t • v) ∘L
        ContinuousLinearMap.inr ℝ H E) v)) :
    ‖f a-W‖^2 < ‖f (a+v)-W‖^2 := by
  let g := fun t : ℝ => ‖f (a+t • v)-W‖^2
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    intro t ht
    exact (distance_segment_hasDerivAt f W a v t
      ((hf t ht).differentiableAt (by norm_num))).continuousAt.continuousWithinAt
  have hdcont : ContinuousOn (deriv g) (Set.Icc 0 1) := by
    intro t ht
    exact (distance_segment_second_hasDerivAt f W a v t (hf t ht) (hG t ht)).continuousAt.continuousWithinAt
  have hd0 : deriv g 0 = 0 := by
    have hh := (distance_segment_hasDerivAt f W a v 0
      ((hf 0 (by constructor <;> norm_num)).differentiableAt (by norm_num))).deriv
    simpa only [g,zero_smul,add_zero,hzero,inner_zero_left,mul_zero] using hh
  have hpos' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) t := by
    intro t ht
    have htc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    change 0 < deriv (deriv (fun s : ℝ => ‖f (a+s • v)-W‖^2)) t
    rw [(distance_segment_second_hasDerivAt f W a v t (hf t htc) (hG t htc)).deriv]
    exact mul_pos (by norm_num) (hpos t ht)
  have hh := strict_endpoint_minimum_of_positive_second_derivative g hcont hdcont hd0 hpos'
  simpa only [g,zero_smul,add_zero,one_smul] using hh


theorem exists_smooth_local_nearest_chart_map [FiniteDimensional ℝ E]
    (f : E → H) (x : E) (hf : ContDiffAt ℝ 3 f x)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ ψ : H → E, ψ (f x) = x ∧ ContDiffAt ℝ 2 ψ (f x) ∧
      HasFDerivAt ψ
        (((fderiv ℝ f x).adjoint ∘L fderiv ℝ f x).inverse ∘L (fderiv ℝ f x).adjoint)
        (f x) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ W in nhds (f x),
          ψ W ∈ Metric.ball x ε ∧ ∀ a ∈ Metric.ball x ε, a ≠ ψ W →
            ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by
  obtain ⟨ψ,hbase,hψc,hψd,hψeq⟩ := exists_smooth_distance_critical_map_with_derivative f x hf hinj
  obtain ⟨α,hα,hcoerce⟩ := distanceStationarity_eventually_coercive f x hf hinj
  have hfn : ∀ᶠ p in nhds (f x,x), ContDiffAt ℝ 3 f p.2 :=
    (continuous_snd.tendsto (f x,x)).eventually (hf.eventually (by norm_num))
  have hgn : ∀ᶠ p in nhds (f x,x), DifferentiableAt ℝ (distanceStationarity f) p :=
    ((distanceStationarity_contDiffAt f x hf).eventually (by norm_num)).mono
      (fun p hp => hp.differentiableAt (by norm_num))
  have hregular := hfn.and (hgn.and hcoerce)
  obtain ⟨U,hU,V,hV,hbox⟩ := mem_nhds_prod_iff.mp hregular
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hV
  have hψt : Tendsto ψ (nhds (f x)) (nhds x) := by
    simpa only [hbase] using hψc.continuousAt.tendsto
  have hpair : Tendsto (fun W => (W,ψ W)) (nhds (f x)) (nhds (f x,x)) :=
    tendsto_id.prodMk_nhds hψt
  have hroot : ∀ᶠ W in nhds (f x), distanceStationarity f (W,ψ W)=0 :=
    (hpair.eventually hψeq).mono (fun W hW => hW.mpr rfl)
  have hψball : ∀ᶠ W in nhds (f x), ψ W ∈ Metric.ball x ε :=
    hψt (Metric.ball_mem_nhds x hε)
  refine ⟨ψ,hbase,hψc,hψd,ε,hε,?_⟩
  filter_upwards [hU,hψball,hroot] with W hWU hWball hWroot
  refine ⟨hWball,?_⟩
  intro a ha hne
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ψ W+t • (a-ψ W) ∈ Metric.ball x ε :=
    (convex_ball x ε).add_smul_sub_mem hWball ha ht
  have hreg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    hbox (show (W,ψ W+t • (a-ψ W)) ∈ Set.prod U V from ⟨hWU,hball (hz t ht)⟩)
  have hstrict := distance_strict_minimum_on_segment f W (ψ W) (a-ψ W)
    (fun t ht => (hreg t ht).1) (fun t ht => (hreg t ht).2.1) hWroot (by
      intro t ht
      have hlow := (hreg t ⟨ht.1.le,ht.2.le⟩).2.2 (a-ψ W)
      have hv : 0 < α*‖a-ψ W‖^2 :=
        mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      exact hv.trans_le hlow)
  have hend : ψ W+(a-ψ W)=a := by abel
  simpa only [hend] using hstrict

end TensorStability
