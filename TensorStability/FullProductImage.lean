/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.ProductCoordinates
public import TensorStability.OptimalEnergy
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Separation.Hausdorff
@[expose] public section
namespace TensorStability
open Filter Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem compact_group_hom_open_range {G H : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H]
    (f : G →* H) (hf : Continuous f) : IsOpenMap f.rangeRestrict := by
  have hc : Continuous f.rangeRestrict := hf.subtype_mk _
  have hq := Topology.IsQuotientMap.of_surjective_continuous f.rangeRestrict_surjective hc
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap

theorem isCompact_real_unitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (unitary (Matrix ι ι ℝ) : Set (Matrix ι ι ℝ)) := by
  have he : (unitary (Matrix ι ι ℝ) : Set (Matrix ι ι ℝ)) =
      {U : Matrix ι ι ℝ | U*U.transpose=1} := by
    ext U
    change (U ∈ unitary (Matrix ι ι ℝ)) ↔ U*U.transpose=1
    rw [Unitary.mem_iff]
    change (U.conjTranspose*U=1 ∧ U*U.conjTranspose=1) ↔ U*U.transpose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨fun h => h.2,fun h => ⟨mul_eq_one_comm.mp h,h⟩⟩
  rw [he]
  exact isCompact_orthogonal_frames ι

noncomputable def orthogonalTensorHom {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] :
    (σ → unitary (Matrix ι ι ℝ)) →* unitary (Matrix (σ → ι) (σ → ι) ℝ) where
  toFun V := ⟨familyTensor (fun r => (V r).val),by
    have hV (r : σ) : (V r).val*((V r).val).transpose=1 := by
      have h := (V r).property
      rw [Unitary.mem_iff] at h
      have he := h.2
      change (V r).val*((V r).val).conjTranspose=1 at he
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using he
    have hW := familyTensor_orthogonal (fun r => (V r).val) hV
    rw [Unitary.mem_iff]
    change (familyTensor (fun r => (V r).val)).conjTranspose*familyTensor (fun r => (V r).val)=1 ∧
      familyTensor (fun r => (V r).val)*(familyTensor (fun r => (V r).val)).conjTranspose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp hW,hW⟩⟩
  map_one' := by
    apply Subtype.ext
    change familyTensor (fun _ : σ => (1 : Matrix ι ι ℝ))=1
    exact familyTensor_one
  map_mul' V W := by
    apply Subtype.ext
    change familyTensor (fun r => (V r).val*(W r).val)=
      familyTensor (fun r => (V r).val)*familyTensor (fun r => (W r).val)
    exact (familyTensor_mul _ _).symm

theorem orthogonalTensorHom_continuous {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] :
    Continuous (orthogonalTensorHom (ι := ι) (σ := σ)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun V : σ → unitary (Matrix ι ι ℝ) => ∏ r,(V r).val (i r) (j r))
  apply continuous_finsetProd
  intro r _
  exact (continuous_apply (j r)).comp ((continuous_apply (i r)).comp
    (continuous_subtype_val.comp (continuous_apply r)))

theorem orthogonalTensorHom_open_range {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] :
    IsOpenMap (orthogonalTensorHom (ι := ι) (σ := σ)).rangeRestrict := by
  letI : CompactSpace (unitary (Matrix ι ι ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_real_unitary ι)
  exact compact_group_hom_open_range _ orthogonalTensorHom_continuous

theorem compact_hom_image_neighborhood_of_local_lift {G H E A : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H]
    [TopologicalSpace E] [TopologicalSpace A]
    (π : G →* H) (hπ : Continuous π) (j : H → A) (hj : Topology.IsEmbedding j)
    (f : E → A) (x : E) (g0 : G) (r : G → E)
    (hr : ContinuousAt r g0) (hr0 : r g0=x)
    (hright : ∀ᶠ g in nhds g0,f (r g)=j (π g))
    (s : Set E) (hs : s ∈ nhds x) :
    f '' s ∈ nhdsWithin (j (π g0)) (Set.range (fun g => j (π g))) := by
  let J : π.range → A := fun h => j h.val
  have hJ : Topology.IsEmbedding J := hj.comp Topology.IsEmbedding.subtypeVal
  have hR : Continuous π.rangeRestrict := hπ.subtype_mk _
  have hmap : Filter.map (fun g => j (π g)) (nhds g0) =
      nhdsWithin (j (π g0)) (Set.range (fun g => j (π g))) := by
    have hrange : Set.range J=Set.range (fun g => j (π g)) := by
      ext a
      constructor
      · rintro ⟨h,rfl⟩
        obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective h
        exact ⟨g,rfl⟩
      · rintro ⟨g,rfl⟩
        exact ⟨π.rangeRestrict g,rfl⟩
    calc
      _ = Filter.map J (Filter.map π.rangeRestrict (nhds g0)) := by rw [Filter.map_map]; rfl
      _ = Filter.map J (nhds (π.rangeRestrict g0)) := by
        rw [(compact_group_hom_open_range π hπ).map_nhds_eq hR.continuousAt]
      _ = _ := by rw [hJ.map_nhds_eq,hrange]; rfl
  have hrt : Tendsto r (nhds g0) (nhds x) := by simpa only [hr0] using hr.tendsto
  have hm : f '' s ∈ Filter.map (fun g => j (π g)) (nhds g0) := by
    change ∀ᶠ g in nhds g0,j (π g) ∈ f '' s
    filter_upwards [hrt.eventually hs,hright] with g hgs hgr
    exact ⟨r g,hgs,hgr⟩
  rwa [hmap] at hm

open scoped Matrix.Norms.Operator
noncomputable def skewCoordinateCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] frobeniusParitySpace ι (-1) :=
  ({ toFun := fun A => ⟨WithLp.toLp 2 (fun ij => (A ij.1 ij.2-A ij.2 ij.1)/2),by
       intro i j
       change (A j i-A i j)/2= -1*((A i j-A j i)/2)
       ring⟩
     map_add' := by
       intro A B
       apply Subtype.ext
       ext ij
       change ((A ij.1 ij.2+B ij.1 ij.2)-(A ij.2 ij.1+B ij.2 ij.1))/2=
         (A ij.1 ij.2-A ij.2 ij.1)/2+(B ij.1 ij.2-B ij.2 ij.1)/2
       ring
     map_smul' := by
       intro c A
       apply Subtype.ext
       ext ij
       change (c*A ij.1 ij.2-c*A ij.2 ij.1)/2=c*((A ij.1 ij.2-A ij.2 ij.1)/2)
       ring } : Matrix ι ι ℝ →ₗ[ℝ] frobeniusParitySpace ι (-1)).toContinuousLinearMap

theorem skewCoordinateCLM_skew_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose= -A) :
    skewSpaceMatrixCLM (skewCoordinateCLM A)=A := by
  ext i j
  change (A i j-A j i)/2=A i j
  have he := congrArg (fun M : Matrix ι ι ℝ => M i j) hA
  simp only [Matrix.transpose_apply,Matrix.neg_apply] at he
  linarith

noncomputable def inverseProductCoordinates {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : Matrix ι ι ℝ) (V : σ → unitary (Matrix ι ι ℝ)) : ProductSkewParameters ι σ :=
  WithLp.toLp 2 (fun r => skewCoordinateCLM (inverseOrthogonalCayley (U.transpose*(V r).val)))

theorem real_unitary_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℝ)) : U.val.transpose*U.val=1 := by
  have h := U.property
  rw [Unitary.mem_iff] at h
  have he := h.1
  change U.val.conjTranspose*U.val=1 at he
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using he

theorem inverseProductCoordinates_seed {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : unitary (Matrix ι ι ℝ)) :
    inverseProductCoordinates U.val (fun _ : σ => U)=0 := by
  apply PiLp.ext
  intro r
  change skewCoordinateCLM (inverseOrthogonalCayley (U.val.transpose*U.val))=0
  rw [real_unitary_transpose_mul,inverseOrthogonalCayley_one,map_zero]

theorem inverseProductCoordinates_continuousAt_seed {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : unitary (Matrix ι ι ℝ)) :
    ContinuousAt (inverseProductCoordinates (σ := σ) U.val) (fun _ : σ => U) := by
  have hfun : ContinuousAt (fun V : σ → unitary (Matrix ι ι ℝ) =>
      fun r => skewCoordinateCLM (inverseOrthogonalCayley (U.val.transpose*(V r).val)))
      (fun _ : σ => U) := by
    apply continuousAt_pi.mpr
    intro r
    have hV : Continuous (fun V : σ → unitary (Matrix ι ι ℝ) => U.val.transpose*(V r).val) :=
      continuous_const.mul (continuous_subtype_val.comp (continuous_apply r))
    have hi : ContinuousAt (inverseOrthogonalCayley : Matrix ι ι ℝ → Matrix ι ι ℝ)
        (U.val.transpose*U.val) := by
      rw [real_unitary_transpose_mul]
      exact (inverseOrthogonalCayley_contDiffAt_one 1).continuousAt
    have hInv := hi.comp (x := fun _ : σ => U) (f := fun V : σ → unitary (Matrix ι ι ℝ) => U.val.transpose*(V r).val) hV.continuousAt
    exact (skewCoordinateCLM (ι := ι)).continuous.continuousAt.comp (x := fun _ : σ => U)
      (f := fun V : σ → unitary (Matrix ι ι ℝ) => inverseOrthogonalCayley (U.val.transpose*(V r).val)) hInv
  exact (PiLp.continuous_toLp 2 (fun _ : σ => frobeniusParitySpace ι (-1))).continuousAt.comp hfun

theorem inverseProductCoordinates_factor_recovery {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (U : unitary (Matrix ι ι ℝ)) (V : σ → unitary (Matrix ι ι ℝ)) (r : σ)
    (hn : IsUnit (U.val.transpose*(V r).val+1).det) :
    U.val*orthogonalCayley (factorSkewCLM r (inverseProductCoordinates U.val V))=(V r).val := by
  let Q := U.val.transpose*(V r).val
  have hQ : Q*Q.transpose=1 := by
    dsimp [Q]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = U.val.transpose*((V r).val*((V r).val).transpose)*U.val := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [mul_eq_one_comm.mp (real_unitary_transpose_mul (V r)),Matrix.mul_one,
        real_unitary_transpose_mul]
  have he : factorSkewCLM r (inverseProductCoordinates U.val V)=inverseOrthogonalCayley Q := by
    change skewSpaceMatrixCLM (skewCoordinateCLM (inverseOrthogonalCayley Q))=inverseOrthogonalCayley Q
    exact skewCoordinateCLM_skew_left_inverse _ (inverseOrthogonalCayley_skew Q hQ hn)
  rw [he,orthogonalCayley_inverseOrthogonalCayley Q hn]
  change U.val*(U.val.transpose*(V r).val)=(V r).val
  rw [← Matrix.mul_assoc,mul_eq_one_comm.mp (real_unitary_transpose_mul U),Matrix.one_mul]

theorem inverseProductCoordinates_eventually_recovers {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : unitary (Matrix ι ι ℝ)) :
    ∀ᶠ V in nhds (fun _ : σ => U),
      productCayleyEmbedding U.val (inverseProductCoordinates U.val V)=
        matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)) := by
  have hn (r : σ) : ∀ᶠ V in nhds (fun _ : σ => U), IsUnit (U.val.transpose*(V r).val+1).det := by
    have hd : Continuous (fun V : σ → unitary (Matrix ι ι ℝ) =>
        (U.val.transpose*(V r).val+1).det) :=
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply r))).add continuous_const).matrix_det
    have hb : (U.val.transpose*U.val+1).det ≠ 0 := by
      rw [real_unitary_transpose_mul]
      have he : (1 : Matrix ι ι ℝ)+1=(2 : ℝ) • (1 : Matrix ι ι ℝ) := by simp [two_smul]
      rw [he,Matrix.det_smul]
      simp
    have hd0 := hd.continuousAt (x := fun _ : σ => U)
    have hne := hd0.tendsto.eventually (eventually_ne_nhds hb)
    exact hne.mono (fun V h => isUnit_iff_ne_zero.mpr h)
  filter_upwards [Filter.eventually_all.mpr hn] with V hV
  have he : (fun r => U.val*orthogonalCayley (factorSkewCLM r (inverseProductCoordinates U.val V)))=
      fun r => (V r).val := funext (fun r => inverseProductCoordinates_factor_recovery U V r (hV r))
  exact congrArg (fun M : σ → Matrix ι ι ℝ => matrixAsFrobeniusCLM (familyTensor M)) he

theorem matrixAsFrobenius_isEmbedding {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Topology.IsEmbedding (matrixAsFrobeniusCLM (ι := ι)) := by
  have h : Function.LeftInverse (frobeniusAsMatrixCLM (ι := ι)) (matrixAsFrobeniusCLM (ι := ι)) :=
    matrix_frobenius_inverse
  exact h.isEmbedding (frobeniusAsMatrixCLM (ι := ι)).continuous (matrixAsFrobeniusCLM (ι := ι)).continuous

theorem productCayley_image_neighborhood_full {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : unitary (Matrix ι ι ℝ)) (s : Set (ProductSkewParameters ι σ))
    (hs : s ∈ nhds 0) :
    (productCayleyEmbedding U.val) '' s ∈
      nhdsWithin (matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U.val)))
        (Set.range (fun V : σ → unitary (Matrix ι ι ℝ) =>
          matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)))) := by
  letI : CompactSpace (unitary (Matrix ι ι ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_real_unitary ι)
  have hj : Topology.IsEmbedding (fun Q : unitary (Matrix (σ → ι) (σ → ι) ℝ) =>
      matrixAsFrobeniusCLM Q.val) := matrixAsFrobenius_isEmbedding.comp Topology.IsEmbedding.subtypeVal
  exact compact_hom_image_neighborhood_of_local_lift
    (orthogonalTensorHom (ι := ι) (σ := σ)) orthogonalTensorHom_continuous
    (fun Q => matrixAsFrobeniusCLM Q.val) hj
    (productCayleyEmbedding U.val) 0 (fun _ : σ => U)
    (inverseProductCoordinates U.val) (inverseProductCoordinates_continuousAt_seed U)
    (inverseProductCoordinates_seed U) (inverseProductCoordinates_eventually_recovers U) s hs

theorem local_min_on_larger_set_of_neighborhood {A : Type*} [TopologicalSpace A]
    (g : A → ℝ) (x : A) (S M : Set A) (hcover : S ∈ nhdsWithin x M)
    (hm : IsLocalMinOn g S x) : IsLocalMinOn g M x := by
  change {a | g x ≤ g a} ∈ nhdsWithin x S at hm
  have hb := mem_nhdsWithin_iff_eventually.mp hm
  filter_upwards [hcover,hb.filter_mono nhdsWithin_le_nhds] with a ha hbound
  exact hbound ha

theorem nearest_coordinates_full_image {E H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup H]
    (f : E → H) (x : E) (ψ : H → E) (s : Set E) (M : Set H)
    (hbase : ψ (f x)=x) (hf : ContinuousAt f x) (hψ : ContinuousAt ψ (f x))
    (hcover : f '' s ∈ nhdsWithin (f x) M)
    (hmem : ∀ᶠ a in nhds x,f a ∈ M)
    (hnear : ∀ᶠ W in nhds (f x),ψ W ∈ s ∧ ∀ a ∈ s,a ≠ ψ W →
      ‖f (ψ W)-W‖^2 < ‖f a-W‖^2) :
    ∃ η : ℝ,0<η ∧ ∀ᶠ W in nhds (f x),
      f (ψ W) ∈ M ∩ Metric.ball (f x) η ∧
      ∀ A ∈ M ∩ Metric.ball (f x) η,A ≠ f (ψ W) →
        ‖f (ψ W)-W‖^2 < ‖A-W‖^2 := by
  obtain ⟨T,hT,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcover
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hT
  have hψt : Tendsto ψ (nhds (f x)) (nhds x) := by simpa only [hbase] using hψ.tendsto
  have hf0 : ContinuousAt f (ψ (f x)) := by rw [hbase]; exact hf
  have hPt : Tendsto (fun W => f (ψ W)) (nhds (f x)) (nhds (f x)) := by
    simpa only [hbase,Function.comp_def] using (hf0.comp hψ).tendsto
  refine ⟨η,hη,?_⟩
  filter_upwards [hnear,hψt.eventually hmem,hPt.eventually (Metric.ball_mem_nhds _ hη)] with W hn hm hb
  refine ⟨⟨hm,hb⟩,?_⟩
  intro A hA hne
  obtain ⟨a,ha,hfa⟩ := hsub ⟨hball hA.2,hA.1⟩
  have haNe : a ≠ ψ W := by
    intro he
    exact hne (by rw [← hfa,he])
  simpa only [hfa] using hn.2 a ha haNe

theorem productCayleyEmbedding_eventually_mem_full_image {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : unitary (Matrix ι ι ℝ)) :
    ∀ᶠ a in nhds (0 : ProductSkewParameters ι σ), productCayleyEmbedding U.val a ∈
      Set.range (fun V : σ → unitary (Matrix ι ι ℝ) =>
        matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val))) := by
  have hn (r : σ) : ∀ᶠ a in nhds (0 : ProductSkewParameters ι σ),‖factorSkewCLM r a‖<1 :=
    (factorSkewCLM r).continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [Filter.eventually_all.mpr hn] with a ha
  have hQ (r : σ) : (U.val*orthogonalCayley (factorSkewCLM r a))*
      (U.val*orthogonalCayley (factorSkewCLM r a)).transpose=1 := by
    have hC := orthogonalCayley_orthogonal_near_zero _ (factorSkewCLM_skew a r) (ha r)
    rw [Matrix.transpose_mul]
    calc
      _ = U.val*(orthogonalCayley (factorSkewCLM r a)*
        (orthogonalCayley (factorSkewCLM r a)).transpose)*U.val.transpose := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hC,Matrix.mul_one,mul_eq_one_comm.mp (real_unitary_transpose_mul U)]
  let V : σ → unitary (Matrix ι ι ℝ) := fun r => ⟨U.val*orthogonalCayley (factorSkewCLM r a),by
    rw [Unitary.mem_iff]
    change _ ∧ _
    change (U.val*orthogonalCayley (factorSkewCLM r a)).conjTranspose*
        (U.val*orthogonalCayley (factorSkewCLM r a))=1 ∧
      (U.val*orthogonalCayley (factorSkewCLM r a))*
        (U.val*orthogonalCayley (factorSkewCLM r a)).conjTranspose=1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp (hQ r),hQ r⟩⟩
  exact ⟨V,rfl⟩

end TensorStability
