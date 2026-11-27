/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.InteractionTangents
@[expose] public section
namespace TensorStability

theorem factorInsertion_isolated_entry {ι σ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (base : ι) (a r : σ) (A : Matrix ι ι ℝ) (i j : ι) (hij : i ≠ j) :
    factorInsertion r A (Function.update (fun _ : σ => base) a i)
      (Function.update (fun _ : σ => base) a j) = if r=a then A i j else 0 := by
  by_cases hra : r=a
  · subst r
    rw [if_pos rfl]
    unfold factorInsertion familyTensor
    have he : (fun b : σ => (if b=a then A else 1)
        (Function.update (fun _ : σ => base) a i b)
        (Function.update (fun _ : σ => base) a j b)) =
        fun b => if b=a then A i j else 1 := by
      funext b
      by_cases hb : b=a
      · subst b; simp
      · simp [hb,Matrix.one_apply,Function.update_apply]
    rw [he]
    simp
  · rw [if_neg hra]
    unfold factorInsertion familyTensor
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [Ne.symm hra,Matrix.one_apply,hij]

theorem sum_factorInsertion_skew_injective {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (A : σ → Matrix ι ι ℝ) (hA : ∀ r, (A r).transpose = -A r)
    (hzero : (∑ r, factorInsertion r (A r))=0) : ∀ r, A r=0 := by
  let base : ι := Classical.choice inferInstance
  intro r
  ext i j
  by_cases hij : i=j
  · subst j
    have he := congrArg (fun M : Matrix ι ι ℝ => M i i) (hA r)
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at he
    change A r i i=0
    linarith
  · have he := congrArg (fun M : Matrix (σ → ι) (σ → ι) ℝ =>
        M (Function.update (fun _ : σ => base) r i)
          (Function.update (fun _ : σ => base) r j)) hzero
    have hiso (b : σ) : factorInsertion b (A b)
        (Function.update (fun _ : σ => base) r i) (Function.update (fun _ : σ => base) r j) =
        if b=r then A b i j else 0 := factorInsertion_isolated_entry base r b (A b) i j hij
    simp only [Matrix.sum_apply,Matrix.zero_apply] at he
    simp_rw [hiso] at he
    simpa using he

end TensorStability
