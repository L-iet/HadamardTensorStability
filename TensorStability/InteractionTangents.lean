/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.TraceFreeActivation
@[expose] public section
namespace TensorStability
open scoped Kronecker

noncomputable def partialTraceSecond {ι κ : Type*} [Fintype κ]
    (X : Matrix (ι × κ) (ι × κ) ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ a, X (i,a) (j,a)

noncomputable def partialTraceFirst {ι κ : Type*} [Fintype ι]
    (X : Matrix (ι × κ) (ι × κ) ℝ) : Matrix κ κ ℝ :=
  fun a b => ∑ i, X (i,a) (i,b)

theorem partialTraceSecond_kronecker {ι κ : Type*} [Fintype κ]
    (Y : Matrix ι ι ℝ) (Z : Matrix κ κ ℝ) :
    partialTraceSecond (Y ⊗ₖ Z) = Z.trace • Y := by
  ext i j
  simp [partialTraceSecond, Matrix.kronecker_apply, ← Finset.mul_sum,
    Matrix.trace, Matrix.diag, mul_comm]

theorem partialTraceFirst_kronecker {ι κ : Type*} [Fintype ι]
    (Y : Matrix ι ι ℝ) (Z : Matrix κ κ ℝ) :
    partialTraceFirst (Y ⊗ₖ Z) = Y.trace • Z := by
  ext a b
  simp [partialTraceFirst, Matrix.kronecker_apply, ← Finset.sum_mul,
    Matrix.trace, Matrix.diag]

theorem skew_trace_zero {ι : Type*} [Fintype ι]
    (Y : Matrix ι ι ℝ) (hY : Y.transpose = -Y) : Y.trace = 0 := by
  have ht := congrArg Matrix.trace hY
  rw [Matrix.trace_transpose, Matrix.trace_neg] at ht
  linarith

theorem interaction_bipartite_traces {ι : Type*} [Fintype ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (hZ : Z.trace = 0)
    (k : ℕ) (hk : 0 < k) :
    partialTraceSecond (Y ⊗ₖ frameTensorPower Z k) = 0 ∧
    partialTraceFirst (Y ⊗ₖ frameTensorPower Z k) = 0 := by
  rw [partialTraceSecond_kronecker, partialTraceFirst_kronecker,
    frameTensorPower_trace, skew_trace_zero Y hY, hZ, zero_pow (Nat.ne_of_gt hk)]
  simp

theorem interaction_first_factor_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z A : Matrix ι ι ℝ) (hZ : Z.trace = 0) (k : ℕ) (hk : 0 < k) :
    ((Y ⊗ₖ frameTensorPower Z k).transpose * (A ⊗ₖ 1)).trace = 0 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_transpose,
    frameTensorPower_trace, hZ, zero_pow (Nat.ne_of_gt hk), mul_zero]

theorem interaction_rest_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (k : ℕ)
    (B : Matrix (Fin k → ι) (Fin k → ι) ℝ) :
    ((Y ⊗ₖ frameTensorPower Z k).transpose * (1 ⊗ₖ B)).trace = 0 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_transpose,
    skew_trace_zero Y hY, zero_mul]

theorem interaction_block_tangent_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y Z A : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (hZ : Z.trace = 0)
    (k : ℕ) (hk : 0 < k) (B : Matrix (Fin k → ι) (Fin k → ι) ℝ) :
    ((Y ⊗ₖ frameTensorPower Z k).transpose * ((A ⊗ₖ 1) + (1 ⊗ₖ B))).trace = 0 := by
  rw [Matrix.mul_add, Matrix.trace_add,
    interaction_first_factor_orthogonal Y Z A hZ k hk,
    interaction_rest_orthogonal Y Z hY k B, add_zero]

theorem orthogonal_left_trace_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U X L : Matrix ι ι ℝ) (hU : U*U.transpose = 1) :
    ((U*X).transpose * (U*L)).trace = (X.transpose*L).trace := by
  have hUt : U.transpose*U = 1 := mul_eq_one_comm.mp hU
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose U L,
    hUt, Matrix.one_mul]

theorem interaction_actual_tangent_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y Z A : Matrix ι ι ℝ) (hU : U*U.transpose = 1)
    (hY : Y.transpose = -Y) (hZ : Z.trace = 0) (k : ℕ) (hk : 0 < k)
    (B : Matrix (Fin k → ι) (Fin k → ι) ℝ) :
    (((U ⊗ₖ frameTensorPower U k)*(Y ⊗ₖ frameTensorPower Z k)).transpose *
      ((U ⊗ₖ frameTensorPower U k)*((A ⊗ₖ 1)+(1 ⊗ₖ B)))).trace = 0 := by
  rw [orthogonal_left_trace_pairing _ _ _ (factored_tensor_orthogonal U hU k)]
  exact interaction_block_tangent_orthogonal Y Z A hY hZ k hk B

theorem interaction_remaining_partial_traces {ι κ τ : Type*}
    [Fintype ι] [Fintype τ]
    (Y Z : Matrix ι ι ℝ) (hY : Y.transpose = -Y) (k : ℕ)
    (e : (Fin k → ι) ≃ (κ × τ)) :
    partialTraceSecond (Matrix.reindex e e (partialTraceFirst (Y ⊗ₖ frameTensorPower Z k))) = 0 := by
  rw [partialTraceFirst_kronecker, skew_trace_zero Y hY, zero_smul]
  ext i j
  simp [partialTraceSecond, Matrix.reindex]

theorem two_factor_curve_entry_derivative {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U A : Matrix ι ι ℝ) (V B : Matrix κ κ ℝ) (i j : ι × κ) :
    HasDerivAt (fun t : ℝ =>
      (realExponentialCurve U A t ⊗ₖ realExponentialCurve V B t : Matrix (ι × κ) (ι × κ) ℝ) i j)
      (((U ⊗ₖ V)*((A ⊗ₖ 1)+(1 ⊗ₖ B)) : Matrix (ι × κ) (ι × κ) ℝ) i j) 0 := by
  have h := (realExponentialCurve_entry_deriv U A i.1 j.1 0).mul
    (realExponentialCurve_entry_deriv V B i.2 j.2 0)
  simp only [realExponentialCurve_zero] at h
  convert! h using 1 <;>
    simp [Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply]

theorem independent_factor_curve_entry_derivative {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (A : σ → Matrix ι ι ℝ) (i j : σ → ι) :
    HasDerivAt (fun t : ℝ => ∏ a, realExponentialCurve U (A a) t (i a) (j a))
      (∑ a, (∏ b ∈ Finset.univ.erase a, U (i b) (j b)) *
        (U*A a) (i a) (j a)) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset σ))
    (fun a _ => realExponentialCurve_entry_deriv U (A a) (i a) (j a) 0)
  simpa only [realExponentialCurve_zero, smul_eq_mul] using h

noncomputable def familyTensor {ι σ : Type*} [Fintype σ]
    (M : σ → Matrix ι ι ℝ) : Matrix (σ → ι) (σ → ι) ℝ :=
  fun i j => ∏ a, M a (i a) (j a)

theorem familyTensor_mul {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (M N : σ → Matrix ι ι ℝ) :
    familyTensor M * familyTensor N = familyTensor (fun a => M a*N a) := by
  ext i j
  simp only [Matrix.mul_apply, familyTensor, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (a : σ) (b : ι) => M a (i a) b * N a b (j a))).symm

noncomputable def factorInsertion {ι σ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (a : σ) (A : Matrix ι ι ℝ) : Matrix (σ → ι) (σ → ι) ℝ :=
  familyTensor (fun b => if b = a then A else 1)

theorem familyTensor_insertion_mul_apply {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U A : Matrix ι ι ℝ) (a : σ) (i j : σ → ι) :
    (familyTensor (fun _ : σ => U) * factorInsertion a A :
      Matrix (σ → ι) (σ → ι) ℝ) i j =
      (∏ b ∈ Finset.univ.erase a, U (i b) (j b)) * (U*A) (i a) (j a) := by
  unfold factorInsertion
  rw [familyTensor_mul]
  unfold familyTensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [if_pos rfl]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  simp [hba]

theorem independent_factor_relative_derivative {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (U : Matrix ι ι ℝ) (A : σ → Matrix ι ι ℝ) (i j : σ → ι) :
    HasDerivAt (fun t : ℝ => familyTensor (fun a => realExponentialCurve U (A a) t) i j)
      ((familyTensor (fun _ : σ => U) * ∑ a, factorInsertion a (A a) :
        Matrix (σ → ι) (σ → ι) ℝ) i j) 0 := by
  have h := independent_factor_curve_entry_derivative U A i j
  simp only [Matrix.mul_sum, Matrix.sum_apply, familyTensor_insertion_mul_apply]
  exact h

theorem independent_product_curve_derivative {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℝ) (k : ℕ)
    (B : Fin k → Matrix ι ι ℝ) (i j : ι × (Fin k → ι)) :
    HasDerivAt (fun t : ℝ =>
      (realExponentialCurve U A t ⊗ₖ
        familyTensor (fun a => realExponentialCurve U (B a) t) :
        Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) i j)
      (((U ⊗ₖ frameTensorPower U k)*
        ((A ⊗ₖ 1)+(1 ⊗ₖ ∑ a, factorInsertion a (B a))) :
        Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) i j) 0 := by
  have h := (realExponentialCurve_entry_deriv U A i.1 j.1 0).mul
    (independent_factor_relative_derivative U B i.2 j.2)
  simp only [realExponentialCurve_zero] at h
  convert! h using 1 <;>
    simp [Matrix.mul_add, ← Matrix.mul_kronecker_mul] <;> rfl

theorem interaction_only_descent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y Z : Matrix ι ι ℝ) (hU : U*U.transpose = 1)
    (hY : Y.transpose = -Y) (hZ : Z.trace = 0) (k : ℕ) (hk : 0 < k) :
    partialTraceSecond (Y ⊗ₖ frameTensorPower Z k) = 0 ∧
    partialTraceFirst (Y ⊗ₖ frameTensorPower Z k) = 0 ∧
    (∀ (κ τ : Type) [Fintype τ] (e : (Fin k → ι) ≃ (κ × τ)),
      partialTraceSecond (Matrix.reindex e e
        (partialTraceFirst (Y ⊗ₖ frameTensorPower Z k))) = 0) ∧
    (∀ (A : Matrix ι ι ℝ) (B : Fin k → Matrix ι ι ℝ),
      let L := (A ⊗ₖ 1)+(1 ⊗ₖ ∑ a, factorInsertion a (B a))
      ((Y ⊗ₖ frameTensorPower Z k).transpose * L).trace = 0 ∧
      (((U ⊗ₖ frameTensorPower U k)*(Y ⊗ₖ frameTensorPower Z k)).transpose *
        ((U ⊗ₖ frameTensorPower U k)*L)).trace = 0 ∧
      ∀ i j : ι × (Fin k → ι),
        HasDerivAt (fun t : ℝ =>
          (realExponentialCurve U A t ⊗ₖ
            familyTensor (fun a => realExponentialCurve U (B a) t) :
            Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) i j)
          (((U ⊗ₖ frameTensorPower U k)*L :
            Matrix (ι × (Fin k → ι)) (ι × (Fin k → ι)) ℝ) i j) 0) := by
  obtain ⟨hfirst,hrest⟩ := interaction_bipartite_traces Y Z hY hZ k hk
  refine ⟨hfirst,hrest,?_,?_⟩
  · intro κ τ _ e
    exact interaction_remaining_partial_traces Y Z hY k e
  · intro A B
    exact ⟨interaction_block_tangent_orthogonal Y Z A hY hZ k hk _,
      interaction_actual_tangent_orthogonal U Y Z A hU hY hZ k hk _,
      independent_product_curve_derivative U A k B⟩

end TensorStability
