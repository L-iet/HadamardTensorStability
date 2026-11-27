/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.RealSubquadratic
@[expose] public section
namespace TensorStability
open scoped Matrix.Norms.Operator

theorem complexSkewBasisMatrix_conjTranspose {ι β : Type*} [Fintype ι] [Fintype β]
    (B : OrthonormalBasis β ℝ (complexSkewSpace ι)) (s : β) :
    (complexSkewBasisMatrix B s).conjTranspose = -(complexSkewBasisMatrix B s) := by
  apply Matrix.ext
  intro i j
  change star ((B s).val (j,i)) = -(B s).val (i,j)
  rw [(B s).property i j]
  simp

theorem complex_trace_negative_direction {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hgap : p * complexFramePowerSum U (p-2) <
      (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p) :
    ∃ X : Matrix ι ι ℂ, X ≠ 0 ∧ X.conjTranspose = -X ∧
      deriv (deriv (fun t : ℝ => complexFramePowerSum (U * NormedSpace.exp (t • X)) p)) 0 < 0 := by
  let B := stdOrthonormalBasis ℝ (complexSkewSpace ι)
  have hs := complex_exponential_tangent_trace B U p hp hrow
  have hneg : (∑ s, deriv (deriv (fun t : ℝ => complexFramePowerSum
      (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0) < 0 := by
    rw [hs]
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hgap)
  have hex : ∃ s : Fin (Module.finrank ℝ (complexSkewSpace ι)),
      deriv (deriv (fun t : ℝ => complexFramePowerSum
        (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0 < 0 := by
    by_contra hn
    push Not at hn
    have hnon := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => hn s)
    linarith
  obtain ⟨s,hd⟩ := hex
  let X := complexSkewBasisMatrix B s
  refine ⟨X,?_,complexSkewBasisMatrix_conjTranspose B s,hd⟩
  intro hx
  change deriv (deriv (fun t : ℝ => complexFramePowerSum (U * NormedSpace.exp (t • X)) p)) 0 < 0 at hd
  simp [hx] at hd

theorem complex_trace_positive_direction_nonzero {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p ≠ 2)
    (hz : ∀ i j, U i j ≠ 0) (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hgap : (2*(Fintype.card ι : ℝ)+p-2) * complexFramePowerSum U p <
      p * complexFramePowerSum U (p-2)) :
    ∃ X : Matrix ι ι ℂ, X ≠ 0 ∧ X.conjTranspose = -X ∧
      0 < deriv (deriv (fun t : ℝ => complexFramePowerSum (U * NormedSpace.exp (t • X)) p)) 0 := by
  let B := stdOrthonormalBasis ℝ (complexSkewSpace ι)
  have hs := complex_exponential_tangent_trace_nonzero B U p (ne_of_gt hp) hp2 hrow hz
  have hpos : 0 < (∑ s, deriv (deriv (fun t : ℝ => complexFramePowerSum
      (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0) := by
    rw [hs]
    exact mul_pos (by linarith) (sub_pos.mpr hgap)
  have hex : ∃ s : Fin (Module.finrank ℝ (complexSkewSpace ι)),
      0 < deriv (deriv (fun t : ℝ => complexFramePowerSum
        (U * NormedSpace.exp (t • complexSkewBasisMatrix B s)) p)) 0 := by
    by_contra hn
    push Not at hn
    have hnon := Finset.sum_nonpos (fun s (_ : s ∈ Finset.univ) => hn s)
    linarith
  obtain ⟨s,hd⟩ := hex
  let X := complexSkewBasisMatrix B s
  refine ⟨X,?_,complexSkewBasisMatrix_conjTranspose B s,hd⟩
  intro hx
  change 0 < deriv (deriv (fun t : ℝ => complexFramePowerSum (U * NormedSpace.exp (t • X)) p)) 0 at hd
  simp [hx] at hd


theorem complex_superquadratic_finite_negative_direction {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 2 < p)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)
    (hflat : ¬ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : Matrix (Fin k → ι) (Fin k → ι) ℂ,
      X ≠ 0 ∧ X.conjTranspose = -X ∧
      deriv (deriv (fun t : ℝ => complexFramePowerSum
        (complexFrameTensorPower U k * NormedSpace.exp (t • X)) p)) 0 < 0 := by
  let n : ℝ := Fintype.card ι
  let q := complexFramePowerSum U p
  let r := complexFramePowerSum U (p-2)
  let ρ := r/(n*q)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := complex_framePowerSum_pos U p hrow
  have hρ : ρ < 1 := (div_lt_one (mul_pos hn hq)).mpr
    (complex_rectangular_strict_moment_comparison U p hp hrow hflat)
  obtain ⟨k,hk⟩ := geometric_activation (c := p) (b := ρ) (ε := 2)
    (by linarith) (by norm_num) hρ
  have hkpos : 0 < k := by
    by_contra hh
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hh
    rw [hk0, pow_zero, mul_one] at hk
    linarith
  have hraw : p*r^k < 2*(n^k*q^k) := by
    change p*(r/(n*q))^k < 2 at hk
    rw [div_pow, mul_pow, ← mul_div_assoc] at hk
    exact (div_lt_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mp hk
  have hgap : p*r^k < (2*n^k+p-2)*q^k := by
    have hlt : 2*(n^k*q^k) < (2*n^k+p-2)*q^k := by
      nlinarith [mul_pos (by linarith : 0 < p-2) (pow_pos hq k)]
    exact hraw.trans hlt
  refine ⟨k,hkpos,?_⟩
  apply complex_trace_negative_direction (complexFrameTensorPower U k) p hp
    (complexFrameTensorPower_row_norm U hrow k)
  simpa only [n,q,r,complexFrameTensorPower_energy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hgap

theorem complex_subquadratic_finite_positive_direction {δ ι : Type*}
    [Fintype δ] [Nonempty δ] [Fintype ι] [Nonempty ι]
    [DecidableEq δ] [DecidableEq ι] (U : Matrix δ ι ℂ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (hrow : ∀ i, (∑ j, ‖U i j‖ ^ 2) = 1) (hz : ∀ i j, U i j ≠ 0)
    (hflat : ¬ ∀ i j, ‖U i j‖ ^ 2 = 1 / (Fintype.card ι : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : Matrix (Fin k → ι) (Fin k → ι) ℂ,
      X ≠ 0 ∧ X.conjTranspose = -X ∧
      0 < deriv (deriv (fun t : ℝ => complexFramePowerSum
        (complexFrameTensorPower U k * NormedSpace.exp (t • X)) p)) 0 := by
  let n : ℝ := Fintype.card ι
  let q := complexFramePowerSum U p
  let r := complexFramePowerSum U (p-2)
  let ρ := r/(n*q)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := complex_framePowerSum_pos U p hrow
  have hρ : 1 < ρ := (one_lt_div (mul_pos hn hq)).mpr
    (complex_rectangular_subquadratic_moment_comparison U p hp2 hrow hz hflat)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2/p) hρ
  have hth : 1 < 2/p := (one_lt_div hp).mpr hp2
  have hkpos : 0 < k := by
    by_contra hh
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hh
    rw [hk0, pow_zero] at hk
    linarith
  have hlarge : 2 < p*ρ^k := by
    have h := (div_lt_iff₀ hp).mp hk
    nlinarith
  have hraw : 2*(n^k*q^k) < p*r^k := by
    change 2 < p*(r/(n*q))^k at hlarge
    rw [div_pow, mul_pow, ← mul_div_assoc] at hlarge
    exact (lt_div_iff₀ (mul_pos (pow_pos hn k) (pow_pos hq k))).mp hlarge
  have hgap : (2*n^k+p-2)*q^k < p*r^k := by
    have hlt : (2*n^k+p-2)*q^k < 2*(n^k*q^k) := by
      nlinarith [mul_neg_of_neg_of_pos (by linarith : p-2 < 0) (pow_pos hq k)]
    exact hlt.trans hraw
  have hzW : ∀ a b, complexFrameTensorPower U k a b ≠ 0 := by
    intro a b
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hz (a r) (b r))
  refine ⟨k,hkpos,?_⟩
  apply complex_trace_positive_direction_nonzero (complexFrameTensorPower U k) p hp
    (by linarith) hzW (complexFrameTensorPower_row_norm U hrow k)
  simpa only [n,q,r,complexFrameTensorPower_energy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hgap

end TensorStability
