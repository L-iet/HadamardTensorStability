/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.InteractionTangents
public import HadamardMultibase.MatrixTraceMoments
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
namespace TensorStability
open scoped Kronecker Matrix.Norms.Operator

theorem odd_skew_trace_pow_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (m : ℕ) (hm : Odd m) :
    (Y^m).trace = 0 := by
  have hh : (Y^m).transpose = -(Y^m) := by
    rw [Matrix.transpose_pow,hY,hm.neg_pow]
  have ht := congrArg Matrix.trace hh
  rw [Matrix.trace_transpose,Matrix.trace_neg] at ht
  linarith

theorem odd_paired_eigenvalue_trace_pow_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) (e : ι ≃ ι)
    (he : ∀ i, hZ.eigenvalues (e i) = -hZ.eigenvalues i)
    (m : ℕ) (hm : Odd m) : (Z^m).trace = 0 := by
  have hs := e.sum_comp (fun i => hZ.eigenvalues i^m)
  simp_rw [he,hm.neg_pow] at hs
  rw [Finset.sum_neg_distrib] at hs
  rw [HadamardMultibase.hermitian_trace_pow_eq_sum hZ m]
  linarith

theorem frameTensorPower_identity_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    frameTensorPower (1 : Matrix ι ι ℝ) k = 1 := by
  classical
  ext a b
  by_cases hab : a = b
  · subst b
    simp [frameTensorPower]
  · have hex : ∃ r, a r ≠ b r := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨r,hr⟩ := hex
    simp only [frameTensorPower,Matrix.one_apply,ite_eq_right hab]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

theorem matrix_kronecker_pow {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι ι ℝ) (Z : Matrix κ κ ℝ) (m : ℕ) :
    (Y ⊗ₖ Z)^m = (Y^m) ⊗ₖ (Z^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,pow_zero,Matrix.one_kronecker_one]
  | succ m ih => rw [pow_succ,ih,← Matrix.mul_kronecker_mul,← pow_succ,← pow_succ]

theorem frameTensorPower_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℝ) (k m : ℕ) :
    (frameTensorPower Z k)^m = frameTensorPower (Z^m) k := by
  induction m with
  | zero => rw [pow_zero,pow_zero,frameTensorPower_identity_matrix]
  | succ m ih => rw [pow_succ,ih,frameTensorPower_mul,pow_succ]

theorem partialTraceSecond_tensor_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (k m : ℕ) :
    partialTraceSecond ((Y ⊗ₖ frameTensorPower Z k)^m) =
      ((Z^m).trace^k) • Y^m := by
  rw [matrix_kronecker_pow,partialTraceSecond_kronecker,frameTensorPower_pow,frameTensorPower_trace]

theorem partialTraceFirst_tensor_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (k m : ℕ) :
    partialTraceFirst ((Y ⊗ₖ frameTensorPower Z k)^m) =
      (Y^m).trace • frameTensorPower (Z^m) k := by
  rw [matrix_kronecker_pow,partialTraceFirst_kronecker,frameTensorPower_pow]

theorem partialTraceSecond_tensor_power_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y)
    (htrace : ∀ m : ℕ, Odd m → (Z^m).trace = 0) (k : ℕ) (hk : 0 < k) (m : ℕ) :
    (partialTraceSecond ((Y ⊗ₖ frameTensorPower Z k)^m)).transpose =
      partialTraceSecond ((Y ⊗ₖ frameTensorPower Z k)^m) := by
  rw [partialTraceSecond_tensor_power]
  by_cases hm : Odd m
  · rw [htrace m hm,zero_pow (Nat.ne_of_gt hk),zero_smul,Matrix.transpose_zero]
  · have heven : Even m := (Nat.even_or_odd m).resolve_right hm
    rw [Matrix.transpose_smul,Matrix.transpose_pow,hY,heven.neg_pow]

theorem partialTraceFirst_tensor_power_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hZ : Z.transpose = Z) (k m : ℕ) :
    (partialTraceFirst ((Y ⊗ₖ frameTensorPower Z k)^m)).transpose =
      partialTraceFirst ((Y ⊗ₖ frameTensorPower Z k)^m) := by
  rw [partialTraceFirst_tensor_power,Matrix.transpose_smul,
    frameTensorPower_transpose,Matrix.transpose_pow,hZ]

noncomputable def partialTraceSecondCLM {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Matrix (ι × κ) (ι × κ) ℝ →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := partialTraceSecond
     map_add' := by intro X W; ext i j; simp [partialTraceSecond,Finset.sum_add_distrib]
     map_smul' := by intro r X; ext i j; simp [partialTraceSecond,Finset.mul_sum] } :
    Matrix (ι × κ) (ι × κ) ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

noncomputable def partialTraceFirstCLM {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Matrix (ι × κ) (ι × κ) ℝ →L[ℝ] Matrix κ κ ℝ :=
  ({ toFun := partialTraceFirst
     map_add' := by intro X W; ext i j; simp [partialTraceFirst,Finset.sum_add_distrib]
     map_smul' := by intro r X; ext i j; simp [partialTraceFirst,Finset.mul_sum] } :
    Matrix (ι × κ) (ι × κ) ℝ →ₗ[ℝ] Matrix κ κ ℝ).toContinuousLinearMap

noncomputable def matrixTransposeCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := Matrix.transpose
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

theorem matrixTransposeCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) : matrixTransposeCLM X = X.transpose := rfl

theorem linear_image_exp_symmetric {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (L : Matrix σ σ ℝ →L[ℝ] Matrix ι ι ℝ) (X : Matrix σ σ ℝ)
    (hL : ∀ m : ℕ, (L (X^m)).transpose = L (X^m)) (t : ℝ) :
    (L (NormedSpace.exp (t • X))).transpose = L (NormedSpace.exp (t • X)) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)
  have hp := L.hasSum hs
  have ht := matrixTransposeCLM.hasSum hp
  have heq (m : ℕ) :
      ((L (((m.factorial : ℝ)⁻¹) • (t • X)^m))).transpose =
        L (((m.factorial : ℝ)⁻¹) • (t • X)^m) := by
    simp only [smul_pow,map_smul,Matrix.transpose_smul,hL]
  simp only [matrixTransposeCLM_apply,heq] at ht
  exact ht.unique hp

theorem partialTraceSecond_exp_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y)
    (htrace : ∀ m : ℕ, Odd m → (Z^m).trace = 0) (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (partialTraceSecond (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k)))).transpose =
      partialTraceSecond (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) := by
  exact linear_image_exp_symmetric partialTraceSecondCLM _
    (partialTraceSecond_tensor_power_symmetric Y Z hY htrace k hk) t

theorem partialTraceFirst_exp_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hZ : Z.transpose = Z) (k : ℕ) (t : ℝ) :
    (partialTraceFirst (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k)))).transpose =
      partialTraceFirst (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k))) := by
  exact linear_image_exp_symmetric partialTraceFirstCLM _
    (partialTraceFirst_tensor_power_symmetric Y Z hZ k) t

theorem partialTraceSecond_posDef {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (X : Matrix (ι × κ) (ι × κ) ℝ) (hX : X.PosDef) :
    (partialTraceSecond X).PosDef := by
  classical
  have heq : partialTraceSecond X =
      ∑ a : κ, X.submatrix (fun i => (i,a)) (fun i => (i,a)) := by
    ext i j
    simp [partialTraceSecond,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [heq]
  apply Matrix.posDef_sum (by simp)
  intro a ha
  apply hX.submatrix
  intro i j hij
  exact congrArg Prod.fst hij

theorem reindex_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (X : Matrix ι ι ℝ) (hX : X.PosDef) :
    (Matrix.reindex e e X).PosDef := by
  exact hX.submatrix e.symm.injective

theorem inner_positive_of_near_identity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ‖T-ContinuousLinearMap.id ℝ E‖ < 1)
    (x : E) (hx : x ≠ 0) : 0 < inner ℝ x (T x) := by
  let R := T-ContinuousLinearMap.id ℝ E
  have hb : |inner ℝ x (R x)| ≤ ‖R‖*‖x‖^2 := by
    calc
      _ ≤ ‖x‖*‖R x‖ := abs_real_inner_le_norm x (R x)
      _ ≤ ‖x‖*(‖R‖*‖x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg x)
      _ = _ := by ring
  have heq : inner ℝ x (T x) = ‖x‖^2+inner ℝ x (R x) := by
    dsimp [R]
    simp only [sub_apply,ContinuousLinearMap.id_apply,inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  have hp : 0 < (1-‖R‖)*‖x‖^2 :=
    mul_pos (sub_pos.mpr hT) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hl := (abs_le.mp hb).1
  rw [heq]
  nlinarith

noncomputable def matrixEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  ({ toFun := fun A => (Matrix.toEuclideanLin A).toContinuousLinearMap
     map_add' := by intro A B; ext x i; simp [map_add]
     map_smul' := by intro r A; ext x i; simp [map_smul] } :
    Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap

theorem matrixEuclideanCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixEuclideanCLM A x = Matrix.toEuclideanLin A x := rfl

theorem posDef_of_euclidean_norm_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hT : ‖matrixEuclideanCLM A-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ < 1) :
    A.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hA,?_⟩
  intro x hx
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv : v ≠ 0 := by
    intro hh
    apply hx
    funext i
    have hi := congrArg (fun y : EuclideanSpace ℝ ι => y i) hh
    simpa [v] using hi
  have hp := inner_positive_of_near_identity (matrixEuclideanCLM A) hT v hv
  rw [matrixEuclideanCLM_apply] at hp
  simpa only [v,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin,
    Matrix.toLpLin_toLp,Matrix.toLin'_apply,WithLp.ofLp_toLp, dotProduct_comm] using hp


theorem eventually_posDef_of_continuousAt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (hA : ContinuousAt A 0) (hzero : A 0 = 1)
    (hsym : ∀ t, (A t).IsHermitian) :
    ∀ᶠ t in nhds (0 : ℝ), (A t).PosDef := by
  have hid : matrixEuclideanCLM (1 : Matrix ι ι ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
    ext x i
    simp [matrixEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_toLp,
      Matrix.toLin'_apply]
  have hc : ContinuousAt (fun t => ‖matrixEuclideanCLM (A t) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖) 0 :=
    ((matrixEuclideanCLM.continuous.continuousAt.comp hA).sub continuousAt_const).norm
  have he : ∀ᶠ t in nhds (0 : ℝ), ‖matrixEuclideanCLM (A t) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ < 1 :=
    hc.eventually (gt_mem_nhds (by simp [hzero,hid]))
  exact he.mono (fun t ht => posDef_of_euclidean_norm_sub_one (A t) (hsym t) ht)


theorem eventually_posDef_of_continuousAt_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (c : ℝ) (hc : 0 < c)
    (hA : ContinuousAt A 0) (hzero : A 0 = c • 1)
    (hsym : ∀ t, (A t).IsHermitian) :
    ∀ᶠ t in nhds (0 : ℝ), (A t).PosDef := by
  have he := eventually_posDef_of_continuousAt_one (fun t => c⁻¹ • A t)
    ((continuousAt_const : ContinuousAt (fun _ : ℝ => c⁻¹) 0).smul hA)
    (by simp [hzero, smul_smul, hc.ne'])
    (fun t => (hsym t).smul (k := c⁻¹) (by simp [isSelfAdjoint_iff]))
  filter_upwards [he] with t ht
  have hp := ht.smul hc
  simpa [smul_smul, hc.ne'] using hp


theorem linear_image_exp_eventually_posDef {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (L : Matrix σ σ ℝ →L[ℝ] Matrix ι ι ℝ) (X : Matrix σ σ ℝ)
    (c : ℝ) (hc : 0 < c) (hL : L 1 = c • 1)
    (hsym : ∀ t : ℝ, (L (NormedSpace.exp (t • X))).IsHermitian) :
    ∀ᶠ t in nhds (0 : ℝ), (L (NormedSpace.exp (t • X))).PosDef := by
  apply eventually_posDef_of_continuousAt_scalar _ c hc
  · exact L.continuous.continuousAt.comp
      (NormedSpace.exp_continuous.continuousAt.comp
        (continuousAt_id.smul continuousAt_const))
  · simpa using hL
  · exact hsym

theorem partialTraceSecond_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    partialTraceSecond (1 : Matrix (ι × κ) (ι × κ) ℝ) =
      (Fintype.card κ : ℝ) • (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [partialTraceSecond]
  · simp [partialTraceSecond, Matrix.one_apply, h]

theorem partialTraceFirst_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    partialTraceFirst (1 : Matrix (ι × κ) (ι × κ) ℝ) =
      (Fintype.card ι : ℝ) • (1 : Matrix κ κ ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [partialTraceFirst]
  · simp [partialTraceFirst, Matrix.one_apply, h]

theorem tensor_partialTraces_eventually_posDef {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (hZ : Z.IsHermitian)
    (e : ι ≃ ι) (he : ∀ i, hZ.eigenvalues (e i) = -hZ.eigenvalues i)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ t in nhds (0 : ℝ),
      (partialTraceSecond (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k)))).PosDef ∧
      (partialTraceFirst (NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z k)))).PosDef := by
  have htrace := odd_paired_eigenvalue_trace_pow_zero Z hZ e he
  have hs := linear_image_exp_eventually_posDef partialTraceSecondCLM
    (Y ⊗ₖ frameTensorPower Z k) (Fintype.card (Fin k → ι) : ℝ)
    (by exact_mod_cast Fintype.card_pos)
    partialTraceSecond_one
    (fun t => by
      rw [Matrix.isHermitian_iff_isSymm]
      exact partialTraceSecond_exp_symmetric Y Z hY htrace k hk t)
  have hf := linear_image_exp_eventually_posDef partialTraceFirstCLM
    (Y ⊗ₖ frameTensorPower Z k) (Fintype.card ι : ℝ)
    (by exact_mod_cast Fintype.card_pos)
    partialTraceFirst_one
    (fun t => by
      rw [Matrix.isHermitian_iff_isSymm]
      exact partialTraceFirst_exp_symmetric Y Z (by simpa using hZ.eq) k t)
  exact hs.and hf

section Polar
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable def orthogonalPolarFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * (CFC.sqrt (A.transpose * A))⁻¹

theorem orthogonalPolarFactor_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) : orthogonalPolarFactor A = 1 := by
  have hs : A.transpose = A := by simpa using hA.isHermitian.eq
  unfold orthogonalPolarFactor
  rw [hs, CFC.sqrt_mul_self A hA.posSemidef.nonneg]
  exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')


theorem tensor_oneFactor_polar_stationary {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (hZ : Z.IsHermitian)
    (e : ι ≃ ι) (he : ∀ i, hZ.eigenvalues (e i) = -hZ.eigenvalues i)
    (r : ℕ) :
    ∀ᶠ t in nhds (0 : ℝ),
      let E := NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z (r+1)))
      let c : ℝ := ((Fintype.card ι : ℝ)^(r+1))⁻¹
      (c • partialTraceSecond E).PosDef ∧
      orthogonalPolarFactor (c • partialTraceSecond E) = 1 ∧
      (∀ U : Matrix ι ι ℝ, U * orthogonalPolarFactor (c • partialTraceSecond E) = U) ∧
      ∀ f : (Fin (r+1) → ι) ≃ ι × (Fin r → ι),
        let A := c • partialTraceSecond (Matrix.reindex f f (partialTraceFirst E))
        A.PosDef ∧ orthogonalPolarFactor A = 1 ∧
        ∀ U : Matrix ι ι ℝ, U * orthogonalPolarFactor A = U := by
  have hp := tensor_partialTraces_eventually_posDef Y Z hY hZ e he (r+1) (by omega)
  filter_upwards [hp] with t ht
  dsimp only
  have hc : 0 < ((Fintype.card ι : ℝ)^(r+1))⁻¹ := by
    positivity
  have hfirst := ht.1.smul hc
  have hpolar := orthogonalPolarFactor_of_posDef _ hfirst
  refine ⟨hfirst, hpolar, ?_, ?_⟩
  · intro U; rw [hpolar, Matrix.mul_one]
  · intro f
    have hrest := (partialTraceSecond_posDef _ (reindex_posDef f _ ht.2)).smul hc
    have hrestpolar := orthogonalPolarFactor_of_posDef _ hrest
    refine ⟨hrest, hrestpolar, ?_⟩
    intro U; rw [hrestpolar, Matrix.mul_one]

theorem orthogonalPolarFactor_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    let S := CFC.sqrt (A.transpose * A)
    S.PosDef ∧ orthogonalPolarFactor A * S = A ∧
      (orthogonalPolarFactor A).transpose * orthogonalPolarFactor A = 1 := by
  let P := A.transpose * A
  let S := CFC.sqrt P
  have hP : P.PosSemidef := by
    simpa [P] using Matrix.posSemidef_conjTranspose_mul_self A
  have hPunit : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det P).mpr
    simpa [P, Matrix.det_mul, Matrix.det_transpose] using hA.mul hA
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff P hP.nonneg).mpr hPunit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSps : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSpd : S.PosDef := hSps.posDef_iff_isUnit.mpr hSunit
  have hSs : S.transpose = S := by simpa using hSpd.isHermitian.eq
  have hSq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hSi : (S⁻¹).transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSs]
  change S.PosDef ∧ (A*S⁻¹)*S = A ∧ (A*S⁻¹).transpose*(A*S⁻¹) = 1
  refine ⟨hSpd, Matrix.nonsing_inv_mul_cancel_right S A hSdet, ?_⟩
  rw [Matrix.transpose_mul, hSi]
  calc
    S⁻¹ * A.transpose * (A * S⁻¹) = S⁻¹ * P * S⁻¹ := by simp [P, Matrix.mul_assoc]
    _ = S⁻¹ * (S*S) * S⁻¹ := by rw [hSq]
    _ = 1 := by simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet,
      Matrix.mul_nonsing_inv S hSdet]


end Polar

end TensorStability
