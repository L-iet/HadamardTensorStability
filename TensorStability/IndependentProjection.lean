/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductNormal
public import TensorStability.NearestEmbedding
@[expose] public section
namespace TensorStability
open Filter Asymptotics Set
open scoped Matrix.Norms.Operator Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem independent_product_projection_loses_quadratic_gain {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U Y Z : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (hY : Y.transpose= -Y) (hZ : Z.transpose=Z) (htr : Z.trace=0) (k : ℕ) (hk : 0<k)
    (hneg : deriv (deriv (fun t : ℝ => framePowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0<0) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    let W0 := familyTensor (fun _ : Option (Fin k) => U)
    let f := productCayleyEmbedding (σ := Option (Fin k)) U
    let w := fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve W0 X t)
    ∃ (ψ : EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι)) →
        ProductSkewParameters ι (Option (Fin k)))
      (s : Set (ProductSkewParameters ι (Option (Fin k)))) (c : ℝ),
      0<c ∧ IsOpen s ∧ 0 ∈ s ∧ Topology.IsEmbedding (fun a : s => f a.val) ∧
      IsLocalMinOn (fun W : EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι)) =>
        ∑ ij,|W ij|^p) (f '' s) (f 0) ∧
      ψ (f 0)=0 ∧ ContDiffAt ℝ 2 ψ (f 0) ∧ (∀ a ∈ s,ψ (f a)=a) ∧
      (∀ᶠ W in nhds (f 0),ψ W ∈ s ∧ ∀ a ∈ s,a ≠ ψ W → ‖f (ψ W)-W‖^2 < ‖f a-W‖^2) ∧
      (fun t : ℝ => framePowerSum (realExponentialCurve W0 X t) p-
        ((framePowerSum U p)^(k+1)-c*t^2))=o[nhds 0] (fun t : ℝ => t^2) ∧
      (fun t : ℝ => framePowerSum (productCayleyMatrix U (ψ (w t))) p-
        (framePowerSum U p)^(k+1))=O[nhds 0] (fun t : ℝ => t^4) ∧
      (∀ᶠ t in nhds (0 : ℝ),(framePowerSum U p)^(k+1) ≤
        framePowerSum (productCayleyMatrix U (ψ (w t))) p) := by
  dsimp only
  let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
  let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
  let W0 := familyTensor (fun _ : Option (Fin k) => U)
  let f := productCayleyEmbedding (σ := Option (Fin k)) U
  let w := fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve W0 X t)
  have hnormal (A : Option (Fin k) → Matrix ι ι ℝ) (_ : ∀ r,(A r).transpose= -A r) :
      (X.transpose*(∑ r,factorInsertion r (A r))).trace=0 :=
    interaction_option_trace_pairing_zero Y Z hY htr k hk A
  obtain ⟨ψ,hbase,hψc,hcoord,henergy,hsign,ε,hε,hnear⟩ :=
    exists_independent_exponential_nearest_energy_quartic_bound U p hp hU hmin X hnormal
  obtain ⟨s,hs,h0,hEmb,hleft,hNear⟩ := embedded_local_chart_of_nearest_coordinates
    f 0 (productCayleyEmbedding_contDiffAt_zero U 3) ψ hbase hψc ε hε hnear
  obtain ⟨c,hc,ht⟩ := interaction_negative_quadratic_expansion U Y Z p hp hU hmin hY hZ k hneg
  have hEq (t : ℝ) : framePowerSum (realExponentialCurve W0 X t) p=
      framePowerSum (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p :=
    interaction_option_energy_curve_eq U Y Z p k t
  have hG : (fun a : ProductSkewParameters ι (Option (Fin k)) => ∑ ij,|(f a) ij|^p) =
      fun a => framePowerSum (productCayleyMatrix U a) p := by
    funext a
    simp only [f,productCayleyEmbedding,framePowerSum,Fintype.sum_prod_type,matrixAsFrobeniusCLM]
    rfl
  have hq : IsLocalMin (fun a : ProductSkewParameters ι (Option (Fin k)) => ∑ ij,|(f a) ij|^p) 0 := by
    rw [hG]
    exact productCayley_energy_local_minimum U p hU hmin
  have hImage := local_min_on_chart_image_of_left_inverse f ψ 0 s
    (fun W => ∑ ij,|W ij|^p) hbase hψc.continuousAt hleft hq
  refine ⟨ψ,s,c,hc,hs,h0,hEmb,hImage,hbase,hψc,hleft,hNear,?_,?_,?_⟩
  · change (fun t : ℝ => framePowerSum (realExponentialCurve W0 X t) p-
      ((framePowerSum U p)^(k+1)-c*t^2))=o[nhds 0] (fun t : ℝ => t^2)
    have hfun : (fun t : ℝ => framePowerSum (realExponentialCurve W0 X t) p-
        ((framePowerSum U p)^(k+1)-c*t^2)) =
        (fun t : ℝ => framePowerSum (realExponentialCurve (U ⊗ₖ frameTensorPower U k)
          (Y ⊗ₖ frameTensorPower Z k) t) p-((framePowerSum U p)^(k+1)-c*t^2)) := by
      funext t
      rw [hEq]
    rw [hfun]
    exact ht
  · simpa only [Fintype.card_option,Fintype.card_fin] using henergy
  · simpa only [Fintype.card_option,Fintype.card_fin] using hsign

end TensorStability
