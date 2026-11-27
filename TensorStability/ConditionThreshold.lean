/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.SubpolynomialEnvelope
@[expose] public section
namespace TensorStability

theorem even_sign_dot_product_separation (n : ℕ) (hn : Even n)
    (a b : Fin n → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1)
    (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hneq : (∑ j, a j*b j) ≠ 0) : 2 ≤ |∑ j, a j*b j| := by
  classical
  let m := (Finset.univ.filter (fun j : Fin n => a j*b j = -1)).card
  have heq (j : Fin n) : a j*b j =
      1-2*(if a j*b j = -1 then (1 : ℤ) else 0) := by
    rcases ha j with h | h <;> rcases hb j with h' | h' <;> simp [h,h']
  have hs : (∑ j, a j*b j) = (n : ℤ)-2*(m : ℤ) := by
    calc
      _ = ∑ j, (1-2*(if a j*b j = -1 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl (fun j _ => heq j)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [m, Finset.sum_boole]
  rcases hn with ⟨k,hk⟩
  have hncast : (n : ℤ) = (k : ℤ)+(k : ℤ) := by exact_mod_cast hk
  rw [hs,hncast] at hneq ⊢
  by_cases hp : 0 ≤ (k : ℤ)+(k : ℤ)-2*(m : ℤ)
  · rw [abs_of_nonneg hp]
    omega
  · rw [abs_of_neg (lt_of_not_ge hp)]
    omega

theorem condition_from_two_energy_tests {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) (x y : E) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ‖x‖^2 = 2) (hy : ‖y‖^2 = 2)
    (hLx : ‖L x‖^2 = 2*a) (hLy : ‖L y‖^2 = 2*b) :
    Real.sqrt (a/b) ≤ ‖L.toContinuousLinearMap‖*‖L.symm.toContinuousLinearMap‖ := by
  let c := ‖L.toContinuousLinearMap‖
  let d := ‖L.symm.toContinuousLinearMap‖
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hxc := L.toContinuousLinearMap.le_opNorm x
  have hyd := L.symm.toContinuousLinearMap.le_opNorm (L y)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hyd
  have hxc2 : ‖L x‖^2 ≤ c^2*‖x‖^2 := by
    have h := sq_le_sq₀ (norm_nonneg (L x)) (mul_nonneg hc (norm_nonneg x)) |>.2 hxc
    simpa only [mul_pow] using h
  have hyd2 : ‖y‖^2 ≤ d^2*‖L y‖^2 := by
    have h := sq_le_sq₀ (norm_nonneg y) (mul_nonneg hd (norm_nonneg (L y))) |>.2 hyd
    simpa only [mul_pow] using h
  rw [hLx,hx] at hxc2
  rw [hy,hLy] at hyd2
  have hca : a ≤ c^2 := by nlinarith
  have hdb : 1 ≤ d^2*b := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hca (sq_nonneg d)
  have hab : a ≤ (c*d)^2*b := by
    nlinarith [mul_le_mul_of_nonneg_left hdb ha.le,
      mul_le_mul_of_nonneg_right hprod hb.le]
  apply (Real.sqrt_le_iff).2
  exact ⟨mul_nonneg hc hd, (div_le_iff₀ hb).2 hab⟩

theorem euclidean_row_combination_energy {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (s : ℝ) :
    ‖(WithLp.toLp 2 (fun j => u j+s*v j) : EuclideanSpace ℝ ι)‖^2 =
      (∑ j, u j^2)+s^2*(∑ j, v j^2)+2*s*(∑ j, u j*v j) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ j, (u j+s*v j)^2) =
    (∑ j, u j^2)+s^2*(∑ j, v j^2)+2*s*(∑ j, u j*v j)
  have heq (j : ι) : (u j+s*v j)^2 = u j^2+s^2*v j^2+2*s*(u j*v j) := by ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem signed_integer_row_energy (n : ℕ) (a : Fin n → ℤ)
    (ha : ∀ j, a j = 1 ∨ a j = -1) :
    (∑ j, ((a j : ℝ)^2)) = (n : ℝ) := by
  have heq (j : Fin n) : (a j : ℝ)^2 = 1 := by
    rcases ha j with h | h <;> simp [h]
  simp_rw [heq]
  simp

noncomputable def twoCoordinateVector {ι : Type*} [DecidableEq ι]
    (i j : ι) (s : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun r => (if r = i then 1 else 0)+s*(if r = j then 1 else 0))

theorem twoCoordinateVector_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (s : ℝ) :
    ‖twoCoordinateVector i j s‖^2 = 1+s^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ r, ((if r = i then (1 : ℝ) else 0)+s*(if r = j then 1 else 0))^2) = 1+s^2
  simp_rw [add_sq, mul_pow, Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, hij, Ne.symm hij]

theorem transpose_twoCoordinateVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) (s : ℝ) :
    Matrix.toEuclideanLin A.transpose (twoCoordinateVector i j s) =
      WithLp.toLp 2 (fun r => A i r+s*A j r) := by
  ext r
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, twoCoordinateVector,
    Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul,
    Matrix.transpose_apply, mul_comm, mul_left_comm]

theorem condition_from_separated_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (hL : L.toLinearEquiv.toLinearMap = Matrix.toEuclideanLin A.transpose)
    (n : ℝ) (hn : 2 < n) (hrow : ∀ i, (∑ j, A i j^2) = n)
    (i j : ι) (hij : i ≠ j) (hgap : 2 ≤ |∑ r, A i r*A j r|) :
    Real.sqrt ((n+2)/(n-2)) ≤ ‖L.toContinuousLinearMap‖*‖L.symm.toContinuousLinearMap‖ := by
  let g := ∑ r, A i r*A j r
  let s : ℝ := if 0 ≤ g then 1 else -1
  have hs : s^2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsg : s*g = |g| := by
    dsimp [s]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have heq (x : EuclideanSpace ℝ ι) : L x = Matrix.toEuclideanLin A.transpose x :=
    congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι => f x) hL
  let x := twoCoordinateVector i j s
  let y := twoCoordinateVector i j (-s)
  have hx : ‖x‖^2 = 2 := by
    dsimp [x]; rw [twoCoordinateVector_norm_sq i j hij s,hs]; norm_num
  have hy : ‖y‖^2 = 2 := by
    dsimp [y]; rw [twoCoordinateVector_norm_sq i j hij (-s),neg_sq,hs]; norm_num
  have hhigh : ‖L x‖^2 = 2*(n+|g|) := by
    rw [heq,transpose_twoCoordinateVector,euclidean_row_combination_energy,hrow,hrow,hs]
    change n+1*n+2*s*g = _
    rw [show 2*s*g = 2*(s*g) by ring,hsg]
    ring
  have hlow : ‖L y‖^2 = 2*(n-|g|) := by
    rw [heq,transpose_twoCoordinateVector,euclidean_row_combination_energy,hrow,hrow,neg_sq,hs]
    change n+1*n+2*(-s)*g = _
    rw [show 2*(-s)*g = -2*(s*g) by ring,hsg]
    ring
  have hynz : y ≠ 0 := by intro hz; simp [hz] at hy
  have hLynz : L y ≠ 0 := by
    intro hz
    exact hynz (L.injective (by simpa using hz))
  have hlowpos : 0 < n-|g| := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr hLynz)
    rw [hlow] at h
    linarith
  have hhighpos : 0 < n+|g| := by linarith [abs_nonneg g]
  have hbound := condition_from_two_energy_tests L x y (n+|g|) (n-|g|)
    hhighpos hlowpos hx hy hhigh hlow
  apply le_trans (Real.sqrt_le_sqrt ?_) hbound
  apply (div_le_div_iff₀ (by linarith : 0 < n-2) hlowpos).2
  change 2 ≤ |g| at hgap
  nlinarith

theorem even_real_sign_dot_product_separation (n : ℕ) (hn : Even n)
    (a b : Fin n → ℝ) (ha : ∀ j, a j = 1 ∨ a j = -1)
    (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hneq : (∑ j, a j*b j) ≠ 0) : 2 ≤ |∑ j, a j*b j| := by
  classical
  let a' : Fin n → ℤ := fun j => if a j = 1 then 1 else -1
  let b' : Fin n → ℤ := fun j => if b j = 1 then 1 else -1
  have ha' (j) : a' j = 1 ∨ a' j = -1 := by dsimp [a']; split_ifs <;> simp
  have hb' (j) : b' j = 1 ∨ b' j = -1 := by dsimp [b']; split_ifs <;> simp
  have hca (j) : (a' j : ℝ) = a j := by
    rcases ha j with h | h <;> norm_num [a',h]
  have hcb (j) : (b' j : ℝ) = b j := by
    rcases hb j with h | h <;> norm_num [b',h]
  have heq : ((∑ j, a' j*b' j : ℤ) : ℝ) = ∑ j, a j*b j := by
    simp only [Int.cast_sum, Int.cast_mul, hca, hcb]
  have hneq' : (∑ j, a' j*b' j) ≠ 0 := by
    intro hz
    have hc : ((∑ j, a' j*b' j : ℤ) : ℝ) = 0 := by rw [hz]; norm_num
    rw [heq] at hc
    exact hneq hc
  have h := even_sign_dot_product_separation n hn a' b' ha' hb' hneq'
  have hc : (2 : ℝ) ≤ |((∑ j, a' j*b' j : ℤ) : ℝ)| := by exact_mod_cast h
  rwa [heq] at hc

theorem nonhadamard_sign_rows (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hnot : ¬ A.IsHadamard) :
    ∃ i j, i ≠ j ∧ (∑ r, A i r*A j r) ≠ 0 := by
  have hrow (i) : (∑ j, A i j^2) = (n : ℝ) := by
    have heq (j) : A i j^2 = 1 := by rcases ha i j with h | h <;> rw [h] <;> norm_num
    simp_rw [heq]
    simp
  by_contra h
  push Not at h
  apply hnot
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    rcases ha i j with hij | hij <;> rw [hij] <;> norm_num [Unitary.mem_iff]
  · ext i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.mul_apply, pow_two] using hrow i
    · simpa [Matrix.mul_apply, hij] using h i j hij
  · apply isRegular_iff_ne_zero.mpr
    simpa only [Fintype.card_fin, Nat.cast_ne_zero] using Nat.ne_of_gt hn

theorem nonsingular_real_sign_condition_threshold (n : ℕ) (hn : 2 < n) (heven : Even n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hnot : ¬ A.IsHadamard)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L.toLinearEquiv.toLinearMap = Matrix.toEuclideanLin A) :
    Real.sqrt (((n : ℝ)+2)/((n : ℝ)-2)) ≤
      ‖L.toContinuousLinearMap‖*‖L.symm.toContinuousLinearMap‖ := by
  have hnotT : ¬ A.transpose.IsHadamard := by
    intro hh
    apply hnot
    simpa using hh.conjTranspose
  have haT (i j) : A.transpose i j = 1 ∨ A.transpose i j = -1 := ha j i
  obtain ⟨i,j,hij,hgap⟩ := nonhadamard_sign_rows n (by omega) A.transpose haT hnotT
  have hsep := even_real_sign_dot_product_separation n heven _ _ (haT i) (haT j) hgap
  have hrow (i) : (∑ j, A.transpose i j^2) = (n : ℝ) := by
    have heq (j) : A.transpose i j^2 = 1 := by
      rcases haT i j with h | h <;> rw [h] <;> norm_num
    simp_rw [heq]
    simp
  apply condition_from_separated_rows A.transpose L _ (n : ℝ) (by exact_mod_cast hn) hrow i j hij hsep
  simpa only [Matrix.transpose_transpose] using hL

noncomputable def euclideanOperatorCondition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) : ENNReal := by
  classical
  exact if h : ∃ L : E ≃L[ℝ] E, L.toContinuousLinearMap = T then
    ENNReal.ofReal (‖T‖*‖(Classical.choose h).symm.toContinuousLinearMap‖)
  else ⊤

theorem euclideanOperatorCondition_of_equiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] E) :
    euclideanOperatorCondition L.toContinuousLinearMap =
      ENNReal.ofReal (‖L.toContinuousLinearMap‖*‖L.symm.toContinuousLinearMap‖) := by
  classical
  unfold euclideanOperatorCondition
  split_ifs with h
  · have heq : Classical.choose h = L := by
      apply ContinuousLinearEquiv.ext
      funext x
      exact congrArg (fun T : E →L[ℝ] E => T x) (Classical.choose_spec h)
    rw [heq]
  · exact (h ⟨L,rfl⟩).elim

noncomputable def realSpectralCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ENNReal :=
  euclideanOperatorCondition (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem real_sign_condition_threshold (n : ℕ) (hn : 2 < n) (heven : Even n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hnot : ¬ A.IsHadamard) :
    ENNReal.ofReal (Real.sqrt (((n : ℝ)+2)/((n : ℝ)-2))) ≤ realSpectralCondition A := by
  classical
  let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
  by_cases h : ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      L.toContinuousLinearMap = T
  · obtain ⟨L,hL⟩ := h
    have hlin : L.toLinearEquiv.toLinearMap = Matrix.toEuclideanLin A := by
      exact congrArg ContinuousLinearMap.toLinearMap hL
    have hb := nonsingular_real_sign_condition_threshold n hn heven A ha hnot L hlin
    change ENNReal.ofReal _ ≤ euclideanOperatorCondition T
    rw [← hL,euclideanOperatorCondition_of_equiv]
    exact ENNReal.ofReal_le_ofReal hb
  · change ENNReal.ofReal _ ≤ euclideanOperatorCondition T
    simp [euclideanOperatorCondition,h]

theorem realSpectralCondition_of_det_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det = 0) : realSpectralCondition A = ⊤ := by
  classical
  have hdet : (Matrix.toEuclideanLin A).det = 0 := by
    simpa only [Matrix.toEuclideanLin, LinearMap.det_toLpLin] using hA
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hdet
  have hn : ¬ ∃ L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι,
      L.toContinuousLinearMap = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    rintro ⟨L,hL⟩
    have heq : L.toLinearEquiv.toLinearMap = Matrix.toEuclideanLin A :=
      congrArg ContinuousLinearMap.toLinearMap hL
    have hinj : Function.Injective (Matrix.toEuclideanLin A) := by
      rw [← heq]
      exact L.injective
    rw [LinearMap.ker_eq_bot.mpr hinj] at hk
    exact (lt_irrefl _ hk)
  simp [realSpectralCondition,euclideanOperatorCondition,hn]

end TensorStability
