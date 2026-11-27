/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductProjection
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem matrixAsFrobenius_inner_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    inner ℝ (matrixAsFrobeniusCLM A) (matrixAsFrobeniusCLM B) = (A.transpose*B).trace := by
  rw [frobenius_inner_eq_sum,Fintype.sum_prod_type]
  simp only [matrixAsFrobeniusCLM,Matrix.trace,
    Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  rfl

theorem productCayley_normal_of_trace_pairing {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (hU : U*U.transpose=1)
    (X : Matrix (σ → ι) (σ → ι) ℝ)
    (hX : ∀ A : σ → Matrix ι ι ℝ, (∀ r,(A r).transpose= -A r) →
      (X.transpose*(∑ r,factorInsertion r (A r))).trace=0) :
    (fderiv ℝ (productCayleyEmbedding (σ := σ) U) 0).adjoint
      (matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U)*X))=0 := by
  apply ext_inner_right ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
  have he : fderiv ℝ (productCayleyEmbedding (σ := σ) U) 0 a =
      matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U)*
        ∑ r,factorInsertion r (factorSkewCLM r a+factorSkewCLM r a)) := by
    apply PiLp.ext
    intro ij
    exact productCayleyEmbedding_fderiv_apply U a ij.1 ij.2
  rw [he,matrixAsFrobenius_inner_trace,
    orthogonal_left_trace_pairing _ _ _ (familyTensor_orthogonal (fun _ : σ => U) (fun _ => hU))]
  apply hX
  intro r
  simp only [Matrix.transpose_add,factorSkewCLM_skew,neg_add]

open scoped Kronecker

theorem familyTensor_option_reindex {ι σ : Type*} [Fintype σ]
    (M : Option σ → Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι)) (familyTensor M) =
      M none ⊗ₖ familyTensor (fun r => M (some r)) := by
  ext i j
  change (∏ r : Option σ, M r (Option.casesOn r i.1 i.2) (Option.casesOn r j.1 j.2)) = _
  rw [Fintype.prod_option]
  rfl

theorem factorInsertion_option_none_reindex {ι σ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (factorInsertion (σ := Option σ) none A) = A ⊗ₖ 1 := by
  unfold factorInsertion
  rw [familyTensor_option_reindex]
  simp only [ite_true,Option.some_ne_none,ite_false,familyTensor_one]

theorem factorInsertion_option_some_reindex {ι σ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (r : σ) (A : Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (factorInsertion (σ := Option σ) (some r) A) = 1 ⊗ₖ factorInsertion r A := by
  unfold factorInsertion
  rw [familyTensor_option_reindex]
  simp only [reduceCtorEq,ite_false,Option.some.injEq]

theorem sum_factorInsertion_option_reindex {ι σ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (A : Option σ → Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (Equiv.piOptionEquivProd (β := fun _ : Option σ => ι))
      (∑ r,factorInsertion r (A r)) =
      (A none ⊗ₖ 1)+(1 ⊗ₖ ∑ r,factorInsertion r (A (some r))) := by
  let e := Equiv.piOptionEquivProd (β := fun _ : Option σ => ι)
  change Matrix.reindexLinearEquiv ℝ ℝ e e (∑ r,factorInsertion r (A r)) = _
  rw [map_sum,Fintype.sum_option]
  dsimp only [e]
  simp only [Matrix.coe_reindexLinearEquiv,factorInsertion_option_none_reindex,
    factorInsertion_option_some_reindex]
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

theorem matrix_trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (Matrix.reindex e e A).trace=A.trace := by
  change (∑ i : κ,A (e.symm i) (e.symm i))=∑ i : ι,A i i
  exact e.symm.sum_comp (fun i => A i i)

theorem matrix_trace_pairing_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℝ) :
    ((Matrix.reindex e e A).transpose*Matrix.reindex e e B).trace=(A.transpose*B).trace := by
  have ht : (Matrix.reindex e e A).transpose=Matrix.reindex e e A.transpose := rfl
  rw [ht]
  change ((Matrix.reindexLinearEquiv ℝ ℝ e e A.transpose)*
    Matrix.reindexLinearEquiv ℝ ℝ e e B).trace=_
  rw [Matrix.reindexLinearEquiv_mul]
  simpa only [Matrix.coe_reindexLinearEquiv] using matrix_trace_reindex e (A.transpose*B)

theorem interaction_option_trace_pairing_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Y Z : Matrix ι ι ℝ)
    (hY : Y.transpose= -Y) (hZ : Z.trace=0) (k : ℕ) (hk : 0<k)
    (A : Option (Fin k) → Matrix ι ι ℝ) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    (X.transpose*(∑ r,factorInsertion r (A r))).trace=0 := by
  dsimp only
  let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
  let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
  change (X.transpose*(∑ r,factorInsertion r (A r))).trace=0
  rw [← matrix_trace_pairing_reindex e X (∑ r,factorInsertion r (A r))]
  have he : Matrix.reindex e e X=Y ⊗ₖ frameTensorPower Z k := by
    ext i j
    change (Y ⊗ₖ frameTensorPower Z k) (e (e.symm i)) (e (e.symm j)) = _
    simp only [Equiv.apply_symm_apply]
  rw [he]
  change ((Y ⊗ₖ frameTensorPower Z k).transpose*
    Matrix.reindex (Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι))
      (Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι))
      (∑ r,factorInsertion r (A r))).trace=0
  rw [sum_factorInsertion_option_reindex]
  exact interaction_block_tangent_orthogonal Y Z (A none) hY hZ k hk _

theorem interaction_productCayley_normal {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U Y Z : Matrix ι ι ℝ)
    (hU : U*U.transpose=1) (hY : Y.transpose= -Y) (hZ : Z.trace=0)
    (k : ℕ) (hk : 0<k) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    (fderiv ℝ (productCayleyEmbedding (σ := Option (Fin k)) U) 0).adjoint
      (matrixAsFrobeniusCLM (familyTensor (fun _ : Option (Fin k) => U)*X))=0 := by
  dsimp only
  apply productCayley_normal_of_trace_pairing U hU
  intro A _
  exact interaction_option_trace_pairing_zero Y Z hY hZ k hk A

theorem euclidean_exponential_curve_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X : Matrix ι ι ℝ) (m : ℕ) :
    ContDiffAt ℝ m (fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve U X t)) 0 := by
  have he : ContDiffAt ℝ m (fun t : ℝ => NormedSpace.exp (t • X)) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) ((0 : ℝ) • X)).contDiffAt.comp 0
      (contDiffAt_id.smul contDiffAt_const)
  have hc : ContDiffAt ℝ m (realExponentialCurve U X) 0 :=
    contDiffAt_const.mul he
  have hh := (matrixAsFrobeniusCLM (ι := ι)).contDiff.contDiffAt.comp 0 hc
  convert! hh using 1

theorem euclidean_exponential_curve_hasDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve U X t))
      (matrixAsFrobeniusCLM (U*X)) 0 := by
  have hd := (matrixAsFrobeniusCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt 0
    (realExponentialCurve_deriv U X 0)
  simpa only [Function.comp_def,realExponentialCurve_zero] using hd

open Filter Asymptotics

theorem exists_independent_exponential_nearest_energy_quartic_bound {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (X : Matrix (σ → ι) (σ → ι) ℝ)
    (hX : ∀ A : σ → Matrix ι ι ℝ, (∀ r,(A r).transpose= -A r) →
      (X.transpose*(∑ r,factorInsertion r (A r))).trace=0) :
    let W0 := familyTensor (fun _ : σ => U)
    let w := fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve W0 X t)
    ∃ ψ : EuclideanSpace ℝ ((σ → ι) × (σ → ι)) → ProductSkewParameters ι σ,
      ψ (productCayleyEmbedding U 0)=0 ∧ ContDiffAt ℝ 2 ψ (productCayleyEmbedding U 0) ∧
      (fun t : ℝ => ψ (w t)) =O[nhds 0] (fun t : ℝ => t^2) ∧
      (fun t : ℝ => framePowerSum (productCayleyMatrix U (ψ (w t))) p-
        (framePowerSum U p)^Fintype.card σ) =O[nhds 0] (fun t : ℝ => t^4) ∧
      (∀ᶠ t in nhds (0 : ℝ), (framePowerSum U p)^Fintype.card σ ≤
        framePowerSum (productCayleyMatrix U (ψ (w t))) p) ∧
      ∃ ε : ℝ, 0<ε ∧ ∀ᶠ W in nhds (productCayleyEmbedding U (0 : ProductSkewParameters ι σ)),
        ψ W ∈ Metric.ball 0 ε ∧ ∀ a ∈ Metric.ball 0 ε, a ≠ ψ W →
          ‖productCayleyEmbedding U (ψ W)-W‖^2 < ‖productCayleyEmbedding U a-W‖^2 := by
  dsimp only
  apply exists_independent_product_nearest_energy_quartic_bound U p hp hU hmin
    (fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve (familyTensor (fun _ : σ => U)) X t))
    (matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U)*X))
    (euclidean_exponential_curve_contDiffAt _ _ 2) _
    (euclidean_exponential_curve_hasDerivAt_zero _ _)
    (productCayley_normal_of_trace_pairing U hU X hX)
  simp only [realExponentialCurve_zero,productCayleyEmbedding,productCayleyMatrix_zero]

theorem realExponentialCurve_reindex {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (U X : Matrix ι ι ℝ) (t : ℝ) :
    Matrix.reindex e e (realExponentialCurve U X t)=
      realExponentialCurve (Matrix.reindex e e U) (Matrix.reindex e e X) t := by
  let R := Matrix.reindexAlgEquiv ℝ ℝ e
  have hR : Continuous R := R.toLinearEquiv.toContinuousLinearEquiv.continuous
  have he := NormedSpace.map_exp R hR (t • X)
  change R (U*NormedSpace.exp (t • X))=R U*NormedSpace.exp (t • R X)
  rw [map_mul,he,map_smul]

theorem stationary_negative_quadratic_expansion (g : ℝ → ℝ)
    (hg : ContDiffAt ℝ 2 g 0) (hd : deriv g 0=0)
    (hneg : deriv (deriv g) 0<0) :
    ∃ c : ℝ, 0<c ∧ (fun t : ℝ => g t-(g 0-c*t^2))=o[nhds 0] (fun t : ℝ => t^2) := by
  refine ⟨-(1/2 : ℝ)*deriv (deriv g) 0,by nlinarith,?_⟩
  have h := vector_twice_smooth_taylor_remainder g hg
  simp only [hd,smul_eq_mul,mul_zero,add_zero] at h
  convert! h using 1
  funext t
  ring

theorem interaction_option_energy_curve_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y Z : Matrix ι ι ℝ) (p : ℝ) (k : ℕ) (t : ℝ) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    framePowerSum (realExponentialCurve (familyTensor (fun _ : Option (Fin k) => U)) X t) p =
      framePowerSum (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p := by
  dsimp only
  let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
  let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
  let W0 := familyTensor (fun _ : Option (Fin k) => U)
  change framePowerSum (realExponentialCurve W0 X t) p=_
  have hW : Matrix.reindex e e W0=U ⊗ₖ frameTensorPower U k := by
    exact familyTensor_option_reindex (fun _ : Option (Fin k) => U)
  have hX : Matrix.reindex e e X=Y ⊗ₖ frameTensorPower Z k := by
    ext i j
    change (Y ⊗ₖ frameTensorPower Z k) (e (e.symm i)) (e (e.symm j)) = _
    simp only [Equiv.apply_symm_apply]
  rw [← framePowerSum_reindex e (realExponentialCurve W0 X t) p,realExponentialCurve_reindex,hW,hX]

theorem orthogonal_local_minimum_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (p : ℝ) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (A : Matrix ι ι ℝ) (hA : A.transpose= -A) :
    deriv (fun t : ℝ => framePowerSum (U*NormedSpace.exp (t • A)) p) 0=0 := by
  have hUU : U ∈ unitary (Matrix ι ι ℝ) := by
    rw [Unitary.mem_iff]
    change U.conjTranspose*U=1 ∧ U*U.conjTranspose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp hU,hU⟩
  have horth (t : ℝ) : (realExponentialCurve U A t)*(realExponentialCurve U A t).transpose=1 := by
    have hm := realExponentialCurve_unitary U A hUU hA t
    rw [Unitary.mem_iff] at hm
    have he := hm.2
    change (realExponentialCurve U A t)*(realExponentialCurve U A t).conjTranspose=1 at he
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using he
  have ht : Tendsto (realExponentialCurve U A) (nhds 0)
      (nhdsWithin U {Q : Matrix ι ι ℝ | Q*Q.transpose=1}) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.Eventually.of_forall horth⟩
    simpa only [realExponentialCurve_zero] using (realExponentialCurve_deriv U A 0).continuousAt.tendsto
  have hm : IsLocalMin (fun t : ℝ => framePowerSum (realExponentialCurve U A t) p) 0 := by
    change ∀ᶠ t in nhds (0 : ℝ), framePowerSum (realExponentialCurve U A 0) p ≤ _
    simpa only [realExponentialCurve_zero] using ht.eventually hmin
  exact hm.deriv_eq_zero

theorem exponential_energy_contDiffAt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) :
    ContDiffAt ℝ 2 (fun t : ℝ => framePowerSum (realExponentialCurve U X t) p) 0 := by
  have h := euclidean_entry_energy_contDiffAt_two
    (fun t : ℝ => matrixAsFrobeniusCLM (realExponentialCurve U X t)) 0
    (euclidean_exponential_curve_contDiffAt U X 2) p hp
  convert! h using 1
  funext t
  simp only [framePowerSum,Fintype.sum_prod_type,matrixAsFrobeniusCLM]
  rfl

theorem interaction_negative_quadratic_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y Z : Matrix ι ι ℝ) (p : ℝ) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Matrix ι ι ℝ => framePowerSum Q p)
      {Q | Q*Q.transpose=1} U)
    (hY : Y.transpose= -Y) (hZ : Z.transpose=Z) (k : ℕ)
    (hneg : deriv (deriv (fun t : ℝ => framePowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0<0) :
    ∃ c : ℝ, 0<c ∧ (fun t : ℝ => framePowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p-
        ((framePowerSum U p)^(k+1)-c*t^2))=o[nhds 0] (fun t : ℝ => t^2) := by
  have hc := factored_tensor_stationary U p (by linarith)
    (orthogonal_local_minimum_stationary U p hU hmin) k
    (Y ⊗ₖ frameTensorPower Z k) (skew_symmetric_kronecker Y _ hY (symmetric_tensorPower Z hZ k))
  obtain ⟨c,hcpos,ht⟩ := stationary_negative_quadratic_expansion
    (fun t : ℝ => framePowerSum
      (realExponentialCurve (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)
    (exponential_energy_contDiffAt_two (ι := ι × (Fin k → ι))
      (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) p hp) hc hneg
  refine ⟨c,hcpos,?_⟩
  have hbase : framePowerSum (U ⊗ₖ frameTensorPower U k) p=(framePowerSum U p)^(k+1) := by
    have hpow : framePowerSum (frameTensorPower U k) p=(framePowerSum U p)^k :=
      frameTensorPower_energy U k p
    rw [framePowerSum_kronecker,hpow,pow_succ]
    ring
  simpa only [realExponentialCurve_zero,hbase] using ht

end TensorStability
