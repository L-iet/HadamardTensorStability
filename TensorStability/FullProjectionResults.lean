/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.FullProductImage
public import TensorStability.IndependentProjection
@[expose] public section
namespace TensorStability
open Filter Asymptotics Set
open scoped Matrix.Norms.Operator Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

theorem local_nearest_implies_eventual_global_nearest {H : Type*} [NormedAddCommGroup H]
    (P : H → H) (z : H) (M : Set H) (η : ℝ) (hη : 0<η)
    (hP0 : P z=z) (hc : ContinuousAt P z)
    (hn : ∀ᶠ W in nhds z,P W ∈ M ∩ Metric.ball z η ∧
      ∀ A ∈ M ∩ Metric.ball z η,A ≠ P W → ‖P W-W‖^2 < ‖A-W‖^2) :
    ∀ᶠ W in nhds z,P W ∈ M ∧ ∀ A ∈ M,A ≠ P W → ‖P W-W‖^2 < ‖A-W‖^2 := by
  have hq : 0<η/4 := by linarith
  have ht : Tendsto P (nhds z) (nhds z) := by simpa only [hP0] using hc.tendsto
  filter_upwards [hn,Metric.ball_mem_nhds z hq,ht.eventually (Metric.ball_mem_nhds z hq)] with W hN hW hP
  refine ⟨hN.1.1,?_⟩
  intro A hAM hne
  by_cases ha : A ∈ Metric.ball z η
  · exact hN.2 A ⟨hAM,ha⟩ hne
  · have hfar : η ≤ ‖A-z‖ := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using ha
    have hWn : ‖W-z‖<η/4 := by simpa only [Metric.mem_ball,dist_eq_norm] using hW
    have hPn : ‖P W-z‖<η/4 := by simpa only [Metric.mem_ball,dist_eq_norm] using hP
    have htri := dist_triangle (P W) z W
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev z W] at htri
    have hfarTri := dist_triangle A W z
    simp only [dist_eq_norm] at hfarTri
    have hd : ‖P W-W‖ < ‖A-W‖ := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd

theorem full_product_projection_loses_quadratic_gain {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U Y Z : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (hY : Y.transpose= -Y) (hZ : Z.transpose=Z) (htr : Z.trace=0) (k : ℕ) (hk : 0<k)
    (hneg : deriv (deriv (fun t : ℝ => framePowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0<0) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    let B := familyTensor (fun _ : Option (Fin k) => U)
    let z := matrixAsFrobeniusCLM B
    let w := fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve B X t)
    let M := Set.range (fun V : Option (Fin k) → unitary (Matrix ι ι ℝ) =>
      matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)))
    let g := fun W : EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι)) => ∑ ij,|W ij|^p
    ∃ (P : EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι)) →
        EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι))) (c : ℝ),
      0<c ∧ P z=z ∧ ContDiffAt ℝ 2 P z ∧ IsLocalMinOn g M z ∧
      (∀ᶠ W in nhds z,P W ∈ M ∧
        ∀ A ∈ M,A ≠ P W → ‖P W-W‖^2 < ‖A-W‖^2) ∧
      (fun t : ℝ => g (w t)-((framePowerSum U p)^(k+1)-c*t^2))=o[nhds 0] (fun t : ℝ => t^2) ∧
      (fun t : ℝ => g (P (w t))-(framePowerSum U p)^(k+1))=O[nhds 0] (fun t : ℝ => t^4) ∧
      (∀ᶠ t in nhds (0 : ℝ),(framePowerSum U p)^(k+1) ≤ g (P (w t))) := by
  dsimp only
  let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
  let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
  let B := familyTensor (fun _ : Option (Fin k) => U)
  let z := matrixAsFrobeniusCLM B
  let w := fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve B X t)
  let M := Set.range (fun V : Option (Fin k) → unitary (Matrix ι ι ℝ) =>
    matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)))
  let g := fun W : EuclideanSpace ℝ ((Option (Fin k) → ι) × (Option (Fin k) → ι)) => ∑ ij,|W ij|^p
  let f := productCayleyEmbedding (σ := Option (Fin k)) U
  let u : unitary (Matrix ι ι ℝ) := ⟨U,by
    rw [Unitary.mem_iff]
    change U.conjTranspose*U=1 ∧ U*U.conjTranspose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp hU,hU⟩⟩
  obtain ⟨ψ,s,c,hc,hs,h0,hEmb,hImage,hbase,hψc,hleft,hNear,hNeg,hQuartic,hSign⟩ :=
    independent_product_projection_loses_quadratic_gain U Y Z p hp hU hmin hY hZ htr k hk hneg
  have hf0 : f 0=z := by
    dsimp only [f,z,B,productCayleyEmbedding]
    rw [productCayleyMatrix_zero]
  have hcover : f '' s ∈ nhdsWithin (f 0) M := by
    rw [hf0]
    exact productCayley_image_neighborhood_full u s (hs.mem_nhds h0)
  have hMin : IsLocalMinOn g M (f 0) :=
    local_min_on_larger_set_of_neighborhood g (f 0) (f '' s) M hcover hImage
  have hfA : ContinuousAt f 0 := (productCayleyEmbedding_contDiffAt_zero (σ := Option (Fin k)) U 1).continuousAt
  have hmem : ∀ᶠ a in nhds (0 : ProductSkewParameters ι (Option (Fin k))),f a ∈ M :=
    productCayleyEmbedding_eventually_mem_full_image u
  obtain ⟨η,hη,hFullNear⟩ := nearest_coordinates_full_image f 0 ψ s M hbase hfA hψc.continuousAt
    hcover hmem hNear
  let P := fun W => f (ψ W)
  have hPbase : P z=z := by
    rw [← hf0]
    change f (ψ (f 0))=f 0
    rw [hbase]
  have hfψ : ContDiffAt ℝ 2 f (ψ (f 0)) := by
    rw [hbase]
    exact productCayleyEmbedding_contDiffAt_zero (σ := Option (Fin k)) U 2
  have hPc : ContDiffAt ℝ 2 P z := by
    rw [← hf0]
    exact hfψ.comp (f 0) hψc
  have hEF (A : Matrix (Option (Fin k) → ι) (Option (Fin k) → ι) ℝ) :
      g (matrixAsFrobeniusCLM A)=framePowerSum A p := by
    simp only [g,framePowerSum,Fintype.sum_prod_type,matrixAsFrobeniusCLM]
    rfl
  have hIn (t : ℝ) : g (w t)=framePowerSum (realExponentialCurve B X t) p := hEF _
  have hOut (t : ℝ) : g (P (w t))=framePowerSum (productCayleyMatrix U (ψ (w t))) p := hEF _
  have hLocal : ∀ᶠ W in nhds z,P W ∈ M ∩ Metric.ball z η ∧
      ∀ A ∈ M ∩ Metric.ball z η,A ≠ P W → ‖P W-W‖^2 < ‖A-W‖^2 := by
    simpa only [P,hf0] using hFullNear
  have hGlobal := local_nearest_implies_eventual_global_nearest P z M η hη hPbase hPc.continuousAt hLocal
  refine ⟨P,c,hc,hPbase,hPc,?_,hGlobal,?_,?_,?_⟩
  · simpa only [hf0] using hMin
  · have he : (fun t : ℝ => g (w t)-((framePowerSum U p)^(k+1)-c*t^2))=
        (fun t : ℝ => framePowerSum (realExponentialCurve B X t) p-((framePowerSum U p)^(k+1)-c*t^2)) := by
      funext t; rw [hIn]
    rw [he]
    exact hNeg
  · have he : (fun t : ℝ => g (P (w t))-(framePowerSum U p)^(k+1))=
        (fun t : ℝ => framePowerSum (productCayleyMatrix U (ψ (w t))) p-(framePowerSum U p)^(k+1)) := by
      funext t; rw [hOut]
    rw [he]
    exact hQuartic
  · filter_upwards [hSign] with t ht
    change (framePowerSum U p)^(k+1) ≤ g (P (w t))
    rw [hOut]
    exact ht

end TensorStability
