/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.QuantitativeFlatness
public import TensorStability.QuantitativeConditioning
public import Mathlib.Analysis.InnerProductSpace.Orientation
@[expose] public section
namespace TensorStability
open Filter
open scoped Topology

theorem exists_sign_minor_det_bound (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      |A.det| ≤ ((n+1 : ℕ) : ℝ)*|B.det| := by
  classical
  let minor (j : Fin (n+1)) : Matrix (Fin n) (Fin n) ℝ :=
    A.submatrix Fin.succ j.succAbove
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset (Fin (n+1))).exists_max_image
    (fun j => |(minor j).det|) (by simp)
  have hsum : |A.det| ≤ ∑ k, |(minor k).det| := by
    rw [Matrix.det_succ_row_zero]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    have he : |A 0 k| = 1 := by rcases hA 0 k with h | h <;> simp [h]
    simp [minor,abs_mul,abs_pow,he]
  have hconst : (∑ k, |(minor k).det|) ≤
      ∑ _ : Fin (n+1), |(minor j).det| :=
    Finset.sum_le_sum (fun k hk => hmax k hk)
  refine ⟨minor j,fun i k => hA _ _,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hsum.trans hconst

theorem exists_sign_smaller_det_bound (n k : ℕ)
    (A : Matrix (Fin (n+k)) (Fin (n+k)) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      |A.det| ≤ ((n+k : ℕ) : ℝ)^k*|B.det| := by
  induction k with
  | zero => exact ⟨A,hA,by simp⟩
  | succ k ih =>
    obtain ⟨C,hC,hAC⟩ := exists_sign_minor_det_bound (n+k) A hA
    obtain ⟨B,hB,hCB⟩ := ih C hC
    have hpow : ((n+k : ℕ) : ℝ)^k ≤ ((n+(k+1) : ℕ) : ℝ)^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n+k ≤ n+(k+1) by omega)) k
    have hmid := hCB.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg B.det))
    refine ⟨B,hB,?_⟩
    calc
      _ ≤ ((n+(k+1) : ℕ) : ℝ)*|C.det| := hAC
      _ ≤ ((n+(k+1) : ℕ) : ℝ)*
          (((n+(k+1) : ℕ) : ℝ)^k*|B.det|) :=
        mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ]; ring

theorem sign_det_hadamard_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    |A.det| ≤ (n : ℝ)^((n : ℝ)/2) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.basisFun _ _
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have hvol := o.abs_volumeForm_apply_le f
  rw [o.volumeForm_robust' b,Module.Basis.det_apply] at hvol
  have hb : b.toBasis.toMatrix f = A.transpose := by ext i j; rfl
  rw [hb,Matrix.det_transpose] at hvol
  have hnorm (i : Fin n) : ‖f i‖ = Real.sqrt (n : ℝ) := by
    have hs : ‖f i‖^2 = (n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ j, (A i j)^2) = (n : ℝ)
      have he (j : Fin n) : (A i j)^2 = 1 := by
        rcases hA i j with h | h <;> rw [h] <;> norm_num
      simp_rw [he]
      simp
    rw [← hs,Real.sqrt_sq (norm_nonneg (f i))]
  simp_rw [hnorm] at hvol
  have hp : (Real.sqrt (n : ℝ))^n = (n : ℝ)^((n : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hp] using hvol

noncomputable def normalizedMaximalDeterminant (n : ℕ) : ℝ :=
  sSup (Set.range (fun A : HadamardMultibase.SignMatrix n =>
    |A.val.det|/(n : ℝ)^((n : ℝ)/2)))

theorem normalizedMaximalDeterminant_attained (n : ℕ) :
    ∃ A : HadamardMultibase.SignMatrix n, normalizedMaximalDeterminant n =
      |A.val.det|/(n : ℝ)^((n : ℝ)/2) := by
  classical
  let f : HadamardMultibase.SignMatrix n → ℝ := fun A => |A.val.det|/(n : ℝ)^((n : ℝ)/2)
  letI : Fintype (HadamardMultibase.SignMatrix n) := Fintype.ofFinite _
  obtain ⟨A,hA,hmax⟩ := (Finset.univ : Finset (HadamardMultibase.SignMatrix n)).exists_max_image f (by simp)
  have hb : BddAbove (Set.range f) := by
    refine ⟨f A,?_⟩
    rintro x ⟨B,rfl⟩
    exact hmax B (Finset.mem_univ B)
  refine ⟨A,le_antisymm ?_ (le_csSup hb (Set.mem_range_self A))⟩
  apply csSup_le (Set.range_nonempty f)
  rintro x ⟨B,rfl⟩
  exact hmax B (Finset.mem_univ B)

theorem normalizedMaximalDeterminant_le_one (n : ℕ) (hn : 0 < n) :
    normalizedMaximalDeterminant n ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨A,rfl⟩
  apply (div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _)).2
  exact sign_det_hadamard_bound n A.val A.property

theorem normalizedMaximalDeterminant_ge (n : ℕ) (hn : 0 < n)
    (A : HadamardMultibase.SignMatrix n) :
    |A.val.det|/(n : ℝ)^((n : ℝ)/2) ≤ normalizedMaximalDeterminant n := by
  apply le_csSup ?_ (Set.mem_range_self A)
  refine ⟨1,?_⟩
  rintro x ⟨B,rfl⟩
  apply (div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _)).2
  exact sign_det_hadamard_bound n B.val B.property

theorem real_hadamard_det_magnitude (m : ℕ)
    (H : Matrix (Fin m) (Fin m) ℤ) (hH : H.IsHadamard) :
    |(H.map (fun z => (z : ℝ))).det| = (m : ℝ)^((m : ℝ)/2) := by
  have hZ := hH.det_mul_star_det
  simp only [Fintype.card_fin,star_trivial] at hZ
  have hs : ((H.map (fun z => (z : ℝ))).det)^2 = (m : ℝ)^m := by
    rw [← Int.cast_det,pow_two]
    exact_mod_cast hZ
  have hp : ((m : ℝ)^((m : ℝ)/2))^2 = (m : ℝ)^m := by
    rw [← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg m)]
    rw [show (m : ℝ)/2*2 = (m : ℝ) by ring,Real.rpow_natCast]
  apply (sq_eq_sq₀ (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)).1
  rw [sq_abs,hs,hp]

theorem normalized_determinant_from_larger_hadamard (n k : ℕ) (hn : 0 < n)
    (hH : HadamardMultibase.HadamardOrder (n+k)) :
    ((n+k : ℕ) : ℝ)^(-(k : ℝ)/2) ≤ normalizedMaximalDeterminant n := by
  obtain ⟨hm,H,hH⟩ := hH
  let A : Matrix (Fin (n+k)) (Fin (n+k)) ℝ := H.map (fun z => (z : ℝ))
  have hA (i j) : A i j = 1 ∨ A i j = -1 := by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [A,h]
  obtain ⟨B,hB,hdet⟩ := exists_sign_smaller_det_bound n k A hA
  have hdetA : |A.det| = ((n+k : ℕ) : ℝ)^(((n+k : ℕ) : ℝ)/2) :=
    real_hadamard_det_magnitude (n+k) H hH
  rw [hdetA] at hdet
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (n+k : ℕ) := by exact_mod_cast hm
  apply le_trans ?_ (normalizedMaximalDeterminant_ge n hn ⟨B,hB⟩)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hnR _)).2
  apply (mul_le_mul_iff_right₀ (pow_pos hmR k)).mp
  have hbase : (n : ℝ)^((n : ℝ)/2) ≤ ((n+k : ℕ) : ℝ)^((n : ℝ)/2) :=
    Real.rpow_le_rpow hnR.le (by exact_mod_cast (show n ≤ n+k by omega)) (by positivity)
  calc
    _ ≤ ((n+k : ℕ) : ℝ)^k*
        (((n+k : ℕ) : ℝ)^(-(k : ℝ)/2)*((n+k : ℕ) : ℝ)^((n : ℝ)/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (by positivity)) (by positivity)
    _ = ((n+k : ℕ) : ℝ)^(((n+k : ℕ) : ℝ)/2) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hmR,← Real.rpow_add hmR]
      congr 1
      push_cast
      ring
    _ ≤ _ := hdet

theorem quantitative_determinant_deficit :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (-quantitativeGapEnvelope E n) ≤ normalizedMaximalDeterminant n ∧
      normalizedMaximalDeterminant n ≤ 1 := by
  obtain ⟨D,hD,N₀,hgap⟩ := HadamardMultibase.Complete.quantitative_gap_bound
  let E := D+1
  have hE : 0 < E := by dsimp [E]; linarith
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-quantitativeGapEnvelope E n) ≤ normalizedMaximalDeterminant n ∧
      normalizedMaximalDeterminant n ≤ 1 := by
    filter_upwards [eventually_gapEnvelope_half D hD,
      eventually_logarithm_factor_absorbed 1 1 (by norm_num) (by norm_num),
      eventually_ge_atTop N₀,eventually_ge_atTop (3 : ℕ)] with n hhalf hab hn₀ hn3
    have hn : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hsn : Real.sqrt (n : ℝ) ≤ n := by
      nlinarith [Real.sq_sqrt hnR.le,sq_nonneg (Real.sqrt (n : ℝ)-1)]
    obtain ⟨d,hd,hdb⟩ := hgap n hn₀
    obtain ⟨m,hm,hnm,hmd⟩ := hd n le_rfl
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hk : ((m-n : ℕ) : ℝ) ≤ quantitativeGapEnvelope D n :=
      (Nat.cast_le.mpr (by omega : m-n ≤ d)).trans hdb
    have hmdR : (m : ℝ) ≤ (n : ℝ)+(d : ℝ) := by exact_mod_cast hmd
    have hm2 : (m : ℝ) ≤ 2*(n : ℝ) := by
      change (d : ℝ) ≤ quantitativeGapEnvelope D n at hdb
      linarith
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlogm : Real.log (m : ℝ) ≤ 2*(Real.log (n : ℝ)+1) := by
      have hh := Real.log_le_log hmR hm2
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne'] at hh
      have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    change 1*(Real.log (n : ℝ)+1) ≤ quantitativeGapEnvelope 1 n at hab
    rw [one_mul] at hab
    have hparam : (((m-n : ℕ) : ℝ)/2)*Real.log (m : ℝ) ≤ quantitativeGapEnvelope E n := by
      calc
        _ ≤ ((m-n : ℕ) : ℝ)*(Real.log (n : ℝ)+1) := by
          nlinarith [mul_le_mul_of_nonneg_left hlogm
            (show (0 : ℝ) ≤ ((m-n : ℕ) : ℝ)/2 by positivity)]
        _ ≤ quantitativeGapEnvelope D n*(Real.log (n : ℝ)+1) :=
          mul_le_mul_of_nonneg_right hk (by linarith)
        _ ≤ quantitativeGapEnvelope D n*quantitativeGapEnvelope 1 n :=
          mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
        _ = _ := quantitativeGapEnvelope_mul D 1 n
    have hEq : n+(m-n) = m := Nat.add_sub_of_le hnm.le
    have hfinite : (m : ℝ)^(-((m-n : ℕ) : ℝ)/2) ≤ normalizedMaximalDeterminant n := by
      simpa only [hEq] using normalized_determinant_from_larger_hadamard n (m-n) hn
        (by simpa only [hEq] using hm)
    refine ⟨le_trans ?_ hfinite,normalizedMaximalDeterminant_le_one n hn⟩
    rw [Real.rpow_def_of_pos hmR]
    apply Real.exp_le_exp.mpr
    nlinarith [hparam]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨E,hE,N,hN⟩

theorem quantitative_log_determinant_deficit :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < normalizedMaximalDeterminant n ∧
      0 ≤ -Real.log (normalizedMaximalDeterminant n) ∧
      -Real.log (normalizedMaximalDeterminant n) ≤ quantitativeGapEnvelope E n := by
  obtain ⟨E,hE,N,hN⟩ := quantitative_determinant_deficit
  refine ⟨E,hE,N,?_⟩
  intro n hn
  obtain ⟨hlo,hup⟩ := hN n hn
  have hpos := (Real.exp_pos _).trans_le hlo
  have hl := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hl
  have hu := Real.log_le_log hpos hup
  rw [Real.log_one] at hu
  exact ⟨hpos,by linarith,by linarith⟩

theorem subpolynomial_log_determinant_deficit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ -Real.log (normalizedMaximalDeterminant n) ∧
      -Real.log (normalizedMaximalDeterminant n) ≤ (n : ℝ)^ε := by
  obtain ⟨E,hE,N,hN⟩ := quantitative_log_determinant_deficit
  filter_upwards [eventually_ge_atTop N,subpolynomial_gap_envelope E ε hE hε] with n hn hb
  obtain ⟨_,hlo,hup⟩ := hN n hn
  exact ⟨hlo,hup.trans hb.le⟩

end TensorStability
