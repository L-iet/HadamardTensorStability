/- Intentional target specification placeholders only. This mathlib-only file
is excluded from default proof builds. Solution imports completed proofs. -/
module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
@[expose] public section
namespace HadamardMultibase
open Module
open scoped ENNReal
noncomputable section
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F]
noncomputable def linearConditionNumber (T:E →ₗ[ℝ] F):ℝ≥0∞ :=
 if T.singularValues (finrank ℝ E - 1)= 0 then ⊤
 else ENNReal.ofReal (T.singularValues 0 / T.singularValues (finrank ℝ E - 1))
end
noncomputable def matrixConditionNumber {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ):ℝ≥0∞ :=
 linearConditionNumber (Matrix.toEuclideanLin A)
def SignMatrix (n:ℕ):=
 {A:Matrix (Fin n) (Fin n) ℝ // ∀ i j,A i j = 1 ∨ A i j = -1}
noncomputable def optimalConditionNumber (n:ℕ):ℝ≥0∞ :=
 ⨅ A:SignMatrix n,matrixConditionNumber A.val
theorem optimalConditionNumber_attained (n :ℕ):
  ∃ A :SignMatrix n,optimalConditionNumber n = matrixConditionNumber A.val := by sorry
end
end HadamardMultibase
namespace TensorStability
local notation "FC" => Fintype.card
local notation "RR" => ℝ
local notation "CC" => ℂ
local notation "NE" => Nonempty
local notation "IPS" => InnerProductSpace
local notation "NACG" => NormedAddCommGroup
local notation "DEq" => DecidableEq
local notation "FT" => Fintype
open HadamardMultibase
noncomputable section
attribute [-instance] instCommCStarAlgebraComplex
local notation "ONB" => OrthonormalBasis
local notation "Mat" => Matrix
local notation "Exp" => NormedSpace.exp
local notation "RLog" => Real.log
local notation "RSqrt" => Real.sqrt
local notation "RExp" => Real.exp
open Finset Matrix
def reflection5:Matrix (Fin 5) (Fin 5) RR :=
 fun i j => 2 / 5 - if i = j then 1 else 0
def triangle5:Matrix (Fin 5) (Fin 5) RR :=
 !![0,1,-1,0,0; -1,0,1,0,0; 1,-1,0,0,0; 0,0,0,0,0; 0,0,0,0,0]
def cycle5:Matrix (Fin 5) (Fin 5) RR :=
 !![0,1,0,-1,0; 1,0,-1,0,0; 0,-1,0,1,0; -1,0,1,0,0; 0,0,0,0,0]
def entryCube {m n:Type*} (U:Matrix m n RR):Matrix m n RR :=
 fun i j => (U i j)^ 3
def quarticT (U X:Matrix (Fin 5) (Fin 5) RR):RR :=
 ∑ i,∑ j,(U i j)^ 2 * ((U * X) i j)^ 2
def quarticS (U X:Matrix (Fin 5) (Fin 5) RR):RR :=
 Matrix.trace ((Uᵀ * entryCube U)* (Xᵀ * X))
theorem signed_trace_witness {ι:Type*} (s:Finset ι) (T S:ι→ RR) (hT:∀ i ∈ s,0≤T i) (hS:0<∑ i ∈ s,S i) {c:RR} (hc:0≤c) (hbound:(∑ i ∈ s,T i)≤c*∑ i ∈ s,S i):∃ i ∈ s,0<S i∧T i≤c*S i := by sorry
theorem geometric_activation {c b ε:RR} (hc:0<c) (hε:0<ε) (hb:b<1):∃ k:ℕ,c*b ^ k<ε := by sorry
theorem real_trace_forces_ratio_one {p ρ n:RR} (hp:2<p) (hρ:ρ≤1) (hn:0<n) (htrace:∀ k:ℕ,0<k→ 1+(p - 2)/ n ^ k≤(p - 1)*ρ ^ k):ρ=1 := by sorry
theorem complex_trace_forces_ratio_one {p ρ n:RR} (hp:2<p) (hρ:ρ≤1) (hn:0<n) (htrace:∀ k:ℕ,0<k→ 2+(p - 2)/ n ^ k≤p*ρ ^ k):ρ=1 := by sorry
theorem matching_sign_square_bound (x a:RR) (ha:0≤a):(|x| - a)^ 2*a ^ 2≤(x ^ 2 - a ^ 2)^ 2 := by sorry
theorem variance_expansion {ι:Type*} (s:Finset ι) (x:ι→ RR) (a:RR):(∑ i ∈ s,(x i - a)^ 2)=(∑ i ∈ s,(x i)^ 2)- 2*a*(∑ i ∈ s,x i)+s.card*a ^ 2 := by sorry
theorem covariance_identity {ι:Type*} (s:Finset ι) (x y:ι→ RR):(∑ i ∈ s,∑ j ∈ s,(x i - x j)*(y i - y j))=2*((s.card:RR)*(∑ i ∈ s,x i*y i)- (∑ i ∈ s,x i)*(∑ i ∈ s,y i)):= by sorry
theorem strict_covariance {ι:Type*} (s:Finset ι) (x y:ι→ RR) (h:∀ i ∈ s,∀ j ∈ s,0≤(x i - x j)*(y i - y j)) (hs:∃ i ∈ s,∃ j ∈ s,0<(x i - x j)*(y i - y j)):(∑ i ∈ s,x i)*(∑ i ∈ s,y i)<(s.card:RR)*∑ i ∈ s,x i*y i := by sorry
theorem reflection5_orthogonal:reflection5*reflection5ᵀ=1 := by sorry
theorem reflection5_critical_matrix:reflection5ᵀ*entryCube reflection5=fun i j => (if i=j then (7 / 25:RR) else 0)- 6 / 125 := by sorry
theorem triangle5_skew:triangle5ᵀ=-triangle5 := by sorry
theorem cycle5_symmetric:cycle5ᵀ=cycle5 := by sorry
theorem reflection5_triangle_values:quarticT reflection5 triangle5=24 / 25∧quarticS reflection5 triangle5=42 / 25 := by sorry
theorem reflection5_cycle_values:quarticT reflection5 cycle5=32 / 25∧quarticS reflection5 cycle5=56 / 25 := by sorry
theorem reflection5_tensor_certificate:4*(3*quarticT reflection5 triangle5*quarticT reflection5 cycle5 - quarticS reflection5 triangle5*quarticS reflection5 cycle5)=-192 / 625 := by sorry
theorem cubic_activation_threshold:(13 / 10:RR)^ 2<2∧2<(13 / 10:RR)^ 3 := by sorry
theorem entry_energy_product {ι κ:Type*} [FT ι] [FT κ] (a:ι→ RR) (b:κ→ RR) (p:RR):(∑ i,∑ j,|a i*b j| ^ p)=(∑ i,|a i| ^ p)*(∑ j,|b j| ^ p):= by sorry
theorem quartic_variance {ι:Type*} (s:Finset ι) (u:ι→ RR) (a:RR) (hmass:(∑ i ∈ s,(u i)^ 2)=(s.card:RR)*a):(∑ i ∈ s,((u i)^ 2 - a)^ 2)=(∑ i ∈ s,(u i)^ 4)- (s.card:RR)*a ^ 2 := by sorry
theorem quartic_lower_bound {ι:Type*} (s:Finset ι) (u:ι→ RR) (a:RR) (hmass:(∑ i ∈ s,(u i)^ 2)=(s.card:RR)*a):(s.card:RR)*a ^ 2≤∑ i ∈ s,(u i)^ 4 := by sorry
theorem quartic_eq_iff_flat {ι:Type*} (s:Finset ι) (u:ι→ RR) (a:RR) (hmass:(∑ i ∈ s,(u i)^ 2)=(s.card:RR)*a):(∑ i ∈ s,(u i)^ 4)=(s.card:RR)*a ^ 2↔ ∀ i ∈ s,(u i)^ 2=a := by sorry
theorem monotone_pair_product_pos {x y:RR} {g:RR→ RR} (hg:StrictMonoOn g (Set.Ioi 0)) (hx:0<x) (hy:0<y) (hne:x ≠ y):0<(x - y)*(g x - g y):= by sorry
theorem strict_monotone_covariance {ι:Type*} (s:Finset ι) (x:ι→ RR) (g:RR→ RR) (hx:∀ i ∈ s,0<x i) (hg:StrictMonoOn g (Set.Ioi 0)) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(∑ i ∈ s,x i)*(∑ i ∈ s,g (x i))<(s.card:RR)*∑ i ∈ s,x i*g (x i):= by sorry
theorem strict_positive_power_moment {ι:Type*} (s:Finset ι) (x:ι→ RR) (a:RR) (ha:0<a) (hx:∀ i ∈ s,0<x i) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(∑ i ∈ s,x i)*(∑ i ∈ s,(x i)^ a)<(s.card:RR)*∑ i ∈ s,(x i)^ (a+1):= by sorry
theorem strict_negative_power_moment {ι:Type*} (s:Finset ι) (x:ι→ RR) (a:RR) (ha:a<0) (hx:∀ i ∈ s,0<x i) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(s.card:RR)*(∑ i ∈ s,(x i)^ (a+1))<(∑ i ∈ s,x i)*(∑ i ∈ s,(x i)^ a):= by sorry
theorem normalized_positive_power_moment {ι:Type*} (s:Finset ι) (x:ι→ RR) (a n:RR) (ha:0<a) (hn:0<n) (hcard:(s.card:RR)=n ^ 2) (hmass:(∑ i ∈ s,x i)=n) (hx:∀ i ∈ s,0<x i) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(∑ i ∈ s,(x i)^ a)<n*∑ i ∈ s,(x i)^ (a+1):= by sorry
theorem normalized_negative_power_moment {ι:Type*} (s:Finset ι) (x:ι→ RR) (a n:RR) (ha:a<0) (hn:0<n) (hcard:(s.card:RR)=n ^ 2) (hmass:(∑ i ∈ s,x i)=n) (hx:∀ i ∈ s,0<x i) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):n*(∑ i ∈ s,(x i)^ (a+1))<∑ i ∈ s,(x i)^ a := by sorry
theorem nonnegative_positive_power_moment {ι:Type*} (s:Finset ι) (x:ι→ RR) (a:RR) (ha:0<a) (hx:∀ i ∈ s,0≤x i) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(∑ i ∈ s,x i)*(∑ i ∈ s,(x i)^ a)<(s.card:RR)*∑ i ∈ s,(x i)^ (a+1):= by sorry
theorem bounded_normalized_power_moments {ι:Type*} (s:Finset ι) (x:ι→ RR) (a n:RR) (ha:0<a) (hn:0<n) (hcard:(s.card:RR)=n ^ 2) (hmass:(∑ i ∈ s,x i)=n) (hx:∀ i ∈ s,0≤x i) (hx1:∀ i ∈ s,x i≤1) (hne:∃ i ∈ s,∃ j ∈ s,x i ≠ x j):(∑ i ∈ s,(x i)^ (a+1))≤(∑ i ∈ s,(x i)^ a)∧(∑ i ∈ s,(x i)^ a)<n*∑ i ∈ s,(x i)^ (a+1):= by sorry
theorem ordered_skew_coordinate_trace {ι:Type*} [FT ι] [DEq ι] (u:ι→ RR) (j:ι):(∑ a,∑ b,(u a*(if b=j then 1 else 0)- u b*(if a=j then 1 else 0))^ 2)=2*((∑ a,(u a)^ 2)- (u j)^ 2):= by sorry
theorem ordered_symmetric_coordinate_trace {ι:Type*} [FT ι] [DEq ι] (u:ι→ RR) (j:ι):(∑ a,∑ b,(u a*(if b=j then 1 else 0)+u b*(if a=j then 1 else 0))^ 2)=2*((∑ a,(u a)^ 2)+(u j)^ 2):= by sorry
theorem skew_contraction_trace {ι:Type*} [FT ι] [DEq ι] (M:Mat ι ι RR) (a b:ι):(M*((Matrix.single a b (1:RR)- Matrix.single b a (1:RR)).transpose*(Matrix.single a b (1:RR)- Matrix.single b a (1:RR)))).trace=M a a+M b b - (if a=b then 2*M a a else 0):= by sorry
theorem ordered_skew_contraction_trace {ι:Type*} [FT ι] [DEq ι] (M:Mat ι ι RR):(∑ a,∑ b,(M*((Matrix.single a b (1:RR)- Matrix.single b a 1).transpose*(Matrix.single a b 1 - Matrix.single b a 1))).trace)=2*((FC ι:RR)- 1)*M.trace := by sorry
theorem matrix_ordered_skew_coordinate_trace {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (i j:ι):(∑ a,∑ b,((U*(Matrix.single a b (1:RR)- Matrix.single b a 1):Mat ι ι RR) i j)^ 2)=2*((∑ a,(U i a)^ 2)- (U i j)^ 2):= by sorry
theorem weighted_skew_trace {ι:Type*} [FT ι] [DEq ι] (U w:Mat ι ι RR) (hrow:∀ i,(∑ j,(U i j)^ 2)=1):(∑ i,∑ j,w i j*(∑ a,∑ b,((U*(Matrix.single a b (1:RR)- Matrix.single b a 1):Mat ι ι RR) i j)^ 2))=2*((∑ i,∑ j,w i j)- ∑ i,∑ j,w i j*(U i j)^ 2):= by sorry
theorem symmetric_contraction_trace {ι:Type*} [FT ι] [DEq ι] (M:Mat ι ι RR) (a b:ι):(M*((Matrix.single a b (1:RR)+Matrix.single b a (1:RR)).transpose*(Matrix.single a b (1:RR)+Matrix.single b a (1:RR)))).trace=M a a+M b b+(if a=b then 2*M a a else 0):= by sorry
theorem ordered_symmetric_contraction_trace {ι:Type*} [FT ι] [DEq ι] (M:Mat ι ι RR):(∑ a,∑ b,(M*((Matrix.single a b (1:RR)+Matrix.single b a 1).transpose*(Matrix.single a b 1+Matrix.single b a 1))).trace)=2*((FC ι:RR)+1)*M.trace := by sorry
theorem matrix_ordered_symmetric_coordinate_trace {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (i j:ι):(∑ a,∑ b,((U*(Matrix.single a b (1:RR)+Matrix.single b a 1):Mat ι ι RR) i j)^ 2)=2*((∑ a,(U i a)^ 2)+(U i j)^ 2):= by sorry
theorem weighted_symmetric_trace {ι:Type*} [FT ι] [DEq ι] (U w:Mat ι ι RR) (hrow:∀ i,(∑ j,(U i j)^ 2)=1):(∑ i,∑ j,w i j*(∑ a,∑ b,((U*(Matrix.single a b (1:RR)+Matrix.single b a 1):Mat ι ι RR) i j)^ 2))=2*((∑ i,∑ j,w i j)+∑ i,∑ j,w i j*(U i j)^ 2):= by sorry
theorem row_normalized_power_moments {ι:Type*} [FT ι] [NE ι] (U:Mat ι ι RR) (a:RR) (ha:0<a) (hrow:∀ i,(∑ j,(U i j)^ 2)=1) (hflat:¬ ∀ i j,(U i j)^ 2=1 / (FC ι:RR)):(∑ i,∑ j,((U i j)^ 2)^ (a+1))≤(∑ i,∑ j,((U i j)^ 2)^ a)∧(∑ i,∑ j,((U i j)^ 2)^ a)<(FC ι:RR)*∑ i,∑ j,((U i j)^ 2)^ (a+1):= by sorry
theorem square_rpow_abs (u a:RR):(u ^ 2)^ a=|u| ^ (2*a):= by sorry
theorem matrix_strict_moment_comparison {ι:Type*} [FT ι] [NE ι] (U:Mat ι ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,(U i j)^ 2)=1) (hflat:¬ ∀ i j,(U i j)^ 2=1 / (FC ι:RR)):(∑ i,∑ j,|U i j| ^ p)≤(∑ i,∑ j,|U i j| ^ (p - 2))∧(∑ i,∑ j,|U i j| ^ (p - 2))<(FC ι:RR)*∑ i,∑ j,|U i j| ^ p := by sorry
theorem matrix_subquadratic_moment_comparison {ι:Type*} [FT ι] [NE ι] (U:Mat ι ι RR) (p:RR) (hp:p<2) (hrow:∀ i,(∑ j,(U i j)^ 2)=1) (hentry:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,(U i j)^ 2=1 / (FC ι:RR)):(FC ι:RR)*(∑ i,∑ j,|U i j| ^ p)<∑ i,∑ j,|U i j| ^ (p - 2):= by sorry
theorem signed_ratio_witness {ι:Type*} (s:Finset ι) (T S:ι→ RR) (hT:∀ i ∈ s,0≤T i) (hS:0<∑ i ∈ s,S i):∃ i ∈ s,0<S i∧T i / S i≤(∑ j ∈ s,T j)/ (∑ j ∈ s,S j):= by sorry
theorem expanding_trace_forces_ratio_one {c d ρ n e:RR} (hc:0<c) (hcd:c<d) (hρ:1≤ρ) (hn:0<n) (he:e<0) (htrace:∀ k:ℕ,0<k→ c*ρ ^ k≤d+e / n ^ k):ρ=1 := by sorry
theorem real_subquadratic_trace_forces_ratio_one {p ρ n:RR} (hp:1<p) (hp2:p<2) (hρ:1≤ρ) (hn:0<n) (htrace:∀ k:ℕ,0<k→ (p - 1)*ρ ^ k≤1+(p - 2)/ n ^ k):ρ=1 := by sorry
theorem complex_subquadratic_trace_forces_ratio_one {p ρ n:RR} (hp:1<p) (hp2:p<2) (hρ:1≤ρ) (hn:0<n) (htrace:∀ k:ℕ,0<k→ p*ρ ^ k≤2+(p - 2)/ n ^ k):ρ=1 := by sorry
def frobeniusParitySpace (ι:Type*) [FT ι] (ε:RR):
  Submodule RR (EuclideanSpace RR (ι × ι)) where
 carrier := {X | ∀ i j,X (j,i)= ε * X (i,j)}
 zero_mem' := by intro i j; simp
 add_mem' := by
  intro X Y hX hY i j
  change X (j,i)+ Y (j,i)= ε * (X (i,j)+ Y (i,j))
  rw [hX i j,hY i j]
  ring
 smul_mem' := by
  intro c X hX i j
  change c * X (j,i)= ε * (c * X (i,j))
  rw [hX i j]
  ring
local notation "FPS" => frobeniusParitySpace

noncomputable def frobeniusBasisMatrix {ι β:Type*} [FT ι] [FT β]
  {ε:RR} (b:ONB β RR (FPS ι ε)) (s:β):Matrix ι ι RR :=
 fun i j => (b s).val (i,j)
local notation "FBM" => frobeniusBasisMatrix

noncomputable def entryPowerSum {ι:Type*} [FT ι] (U:Matrix ι ι RR) (p:RR):RR :=
 ∑ i,∑ j,|U i j| ^ p
noncomputable def tangentEnergy {ι:Type*} [FT ι]
  (U:Matrix ι ι RR) (p:RR) (V:Matrix ι ι RR):RR :=
 ∑ i,∑ j,|U i j| ^ (p-2)* (U * V) i j ^ 2
noncomputable def powerMomentMatrix {ι:Type*} [FT ι]
  (U:Matrix ι ι RR) (p:RR):Matrix ι ι RR :=
 Uᵀ * Matrix.of (fun i j => |U i j| ^ (p-2)* U i j)
noncomputable def tangentContraction {ι:Type*} [FT ι]
  (M V:Matrix ι ι RR):RR := (M * (Vᵀ * V)).trace
local notation "PMat" => powerMomentMatrix
local notation "TEn" => tangentEnergy
local notation "TCon" => tangentContraction
local notation "EPow" => entryPowerSum
theorem frobenius_basis_probe_covariance {ι β:Type*} [FT ι] [DEq ι] [FT β] (ε:RR) (hε:ε ^ 2=1) (b:ONB β RR (FPS ι ε)) (u v:ι→ RR) (j k:ι):(∑ s,(∑ a,u a*(b s).val (a,j))*(∑ a,v a*(b s).val (a,k)))=((if j=k then ∑ a,u a*v a else 0)+ε*(u k*v j))/ 2 := by sorry
theorem frobenius_basis_row_coordinate_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (ε:RR) (hε:ε ^ 2=1) (b:ONB β RR (FPS ι ε)) (u:ι→ RR) (j:ι):(∑ s,(∑ a,u a*(b s).val (a,j))^ 2)=((∑ a,u a ^ 2)+ε*u j ^ 2)/ 2 := by sorry
theorem frobenius_basis_contraction_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (ε:RR) (hε:ε ^ 2=1) (b:ONB β RR (FPS ι ε)) (M:Mat ι ι RR):(∑ s,(M*((FBM b s).transpose*FBM b s)).trace)=((FC ι:RR)+ε)/ 2*M.trace := by sorry
theorem frobenius_basis_weighted_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (ε:RR) (hε:ε ^ 2=1) (b:ONB β RR (FPS ι ε)) (U w:Mat ι ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∑ s,∑ i,∑ j,w i j*(U*FBM b s) i j ^ 2)=((∑ i,∑ j,w i j)+ε*(∑ i,∑ j,w i j*U i j ^ 2))/ 2 := by sorry
theorem rpow_weight_identity (u p:RR) (hp:p ≠ 0):|u| ^ (p-2)*u ^ 2=|u| ^ p := by sorry
theorem powerMomentMatrix_trace {ι:Type*} [FT ι] (U:Mat ι ι RR) (p:RR) (hp:p ≠ 0):(PMat U p).trace=EPow U p := by sorry
theorem frobenius_basis_power_energy {ι β:Type*} [FT ι] [DEq ι] [FT β] (ε:RR) (hε:ε ^ 2=1) (b:ONB β RR (FPS ι ε)) (U:Mat ι ι RR) (p:RR) (hp:p ≠ 0) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∑ s,TEn U p (FBM b s))=(EPow U (p-2)+ε*EPow U p)/ 2 := by sorry
theorem orthonormal_tangent_trace_sums {ι β γ:Type*} [FT ι] [DEq ι] [FT β] [FT γ] (U:Mat ι ι RR) (p:RR) (hp:0<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (bplus:ONB β RR (FPS ι 1)) (bminus:ONB γ RR (FPS ι (-1))):(∑ s,TEn U p (FBM bplus s))=(EPow U (p-2)+EPow U p)/ 2∧(∑ s,TCon (PMat U p) (FBM bplus s))=((FC ι:RR)+1)*EPow U p / 2∧(∑ s,TEn U p (FBM bminus s))=(EPow U (p-2)- EPow U p)/ 2∧(∑ s,TCon (PMat U p) (FBM bminus s))=((FC ι:RR)- 1)*EPow U p / 2 := by sorry
theorem signedPower_hasDerivAt_zero (p:RR) (hp:2<p):HasDerivAt (fun x:RR => p*|x| ^ (p-2)*x) 0 0 := by sorry
theorem signedPower_hasDerivAt_nonzero (x p:RR) (hx:x ≠ 0):HasDerivAt (fun y:RR => p*|y| ^ (p-2)*y) (p*(p-1)*|x| ^ (p-2)) x := by sorry
theorem signedPower_hasDerivAt (x p:RR) (hp:2<p):HasDerivAt (fun y:RR => p*|y| ^ (p-2)*y) (p*(p-1)*|x| ^ (p-2)) x := by sorry
theorem abs_rpow_second_derivative (x p:RR) (hp:2<p):HasDerivAt (deriv (fun y:RR => |y| ^ p)) (p*(p-1)*|x| ^ (p-2)) x := by sorry
theorem real_curve_power_second_derivative (f f':RR→ RR) (f'' p:RR) (hp:2<p) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t => |f t| ^ p)) (p*(p-1)*|f 0| ^ (p-2)*(f' 0)^ 2+p*|f 0| ^ (p-2)*f 0*f'') 0 := by sorry
theorem real_matrix_curve_second_derivative {ι:Type*} [FT ι] (C C':RR→ Mat ι ι RR) (C'':Mat ι ι RR) (p:RR) (hp:2<p) (hC:∀ i j t,HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ i j,HasDerivAt (fun s => C' s i j) (C'' i j) 0):HasDerivAt (deriv (fun t => EPow (C t) p)) (p*(p-1)*(∑ i,∑ j,|C 0 i j| ^ (p-2)*(C' 0 i j)^ 2)+p*(∑ i,∑ j,|C 0 i j| ^ (p-2)*C 0 i j*C'' i j)) 0 := by sorry
theorem skew_curve_contraction {ι:Type*} [FT ι] (U W V:Mat ι ι RR) (hV:Vᵀ=-V):(∑ i,∑ j,W i j*(U*(V*V)) i j)=-((Uᵀ*W)*(Vᵀ*V)).trace := by sorry
theorem real_skew_curve_curvature {ι:Type*} [FT ι] (U V:Mat ι ι RR) (p:RR) (hp:2<p) (hV:Vᵀ=-V) (C C':RR→ Mat ι ι RR) (hC0:C 0=U) (hC1:C' 0=U*V) (hC:∀ i j t,HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ i j,HasDerivAt (fun s => C' s i j) ((U*(V*V)) i j) 0):HasDerivAt (deriv (fun t => EPow (C t) p)) (p*((p-1)*TEn U p V - TCon (PMat U p) V)) 0 := by sorry
open scoped Matrix.Norms.Operator Topology
noncomputable def realExponentialCurve {ι:Type*} [FT ι] [DEq ι]
  (U V:Matrix ι ι RR) (t:RR):Matrix ι ι RR := U * NormedSpace.exp (t • V)
local notation "REC" => realExponentialCurve

theorem realExponentialCurve_zero {ι:Type*} [FT ι] [DEq ι] (U V:Mat ι ι RR):REC U V 0=U := by sorry
theorem realExponentialCurve_entry_deriv {ι:Type*} [FT ι] [DEq ι] (U V:Mat ι ι RR) (i j:ι) (t:RR):HasDerivAt (fun s => REC U V s i j) ((REC U V t*V) i j) t := by sorry
theorem realExponentialCurve_entry_second_deriv {ι:Type*} [FT ι] [DEq ι] (U V:Mat ι ι RR) (i j:ι):HasDerivAt (fun s => (REC U V s*V) i j) ((U*(V*V)) i j) 0 := by sorry
theorem real_exponential_energy_curvature {ι:Type*} [FT ι] [DEq ι] (U V:Mat ι ι RR) (p:RR) (hp:2<p) (hV:Vᵀ=-V):HasDerivAt (deriv (fun t => EPow (REC U V t) p)) (p*((p-1)*TEn U p V - TCon (PMat U p) V)) 0 := by sorry
theorem realExponentialCurve_unitary {ι:Type*} [FT ι] [DEq ι] (U V:Mat ι ι RR) (hU:U ∈ unitary (Mat ι ι RR)) (hV:Vᵀ=-V) (t:RR):REC U V t ∈ unitary (Mat ι ι RR):= by sorry
theorem real_exponential_tangent_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (U:Mat ι ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (b:ONB β RR (FPS ι (-1))):(∑ s,deriv (deriv (fun t => EPow (REC U (FBM b s) t) p)) 0)=p / 2*((p-1)*EPow U (p-2)- ((FC ι:RR)+p - 2)*EPow U p):= by sorry
theorem local_min_second_derivative_nonneg (f:RR→ RR) (z:RR) (hmin:IsLocalMin f 0) (hdiff:∀ᶠ t in 𝓝 (0:RR),DifferentiableAt RR f t) (hsecond:HasDerivAt (deriv f) z 0):0≤z := by sorry
noncomputable def framePowerSum {δ ι:Type*} [FT δ] [FT ι]
  (U:Matrix δ ι RR) (p:RR):RR := ∑ i,∑ j,|U i j| ^ p
local notation "𝓔" => framePowerSum
theorem real_rectangular_curve_second_derivative {δ ι:Type*} [FT δ] [FT ι] (C C':RR→ Mat δ ι RR) (C'':Mat δ ι RR) (p:RR) (hp:2<p) (hC:∀ i j t,HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ i j,HasDerivAt (fun s => C' s i j) (C'' i j) 0):HasDerivAt (deriv (fun t => 𝓔 (C t) p)) (p*(p-1)*(∑ i,∑ j,|C 0 i j| ^ (p-2)*(C' 0 i j)^ 2)+p*(∑ i,∑ j,|C 0 i j| ^ (p-2)*C 0 i j*C'' i j)) 0 := by sorry
theorem rectangular_skew_curve_contraction {δ ι:Type*} [FT δ] [FT ι] (U W:Mat δ ι RR) (V:Mat ι ι RR) (hV:Vᵀ=-V):(∑ i,∑ j,W i j*(U*(V*V)) i j)=-((Uᵀ*W)*(Vᵀ*V)).trace := by sorry
theorem rectangular_exp_entry_profile {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V B:Mat ι ι RR) (i:δ) (j:ι) (t:RR):HasDerivAt (fun s:RR => (P*(Exp (s • V)*B)) i j) ((P*((Exp (t • V)*V)*B)) i j) t := by sorry
theorem rectangular_exp_entry_deriv {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (i:δ) (j:ι) (t:RR):HasDerivAt (fun s:RR => (P*Exp (s • V)) i j) (((P*Exp (t • V))*V) i j) t := by sorry
theorem rectangular_exp_entry_second_deriv {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (i:δ) (j:ι):HasDerivAt (fun s:RR => ((P*Exp (s • V))*V) i j) ((P*(V*V)) i j) 0 := by sorry
theorem real_rectangular_exponential_curvature {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hp:2<p) (hV:Vᵀ=-V):HasDerivAt (deriv (fun t:RR => 𝓔 (P*Exp (t • V)) p)) (p*((p-1)*(∑ i,∑ j,|P i j| ^ (p-2)*(P*V) i j ^ 2)- TCon (Pᵀ*Matrix.of (fun i j => |P i j| ^ (p-2)*P i j)) V)) 0 := by sorry
noncomputable def frameTensorPower {δ ι:Type*} (P:Matrix δ ι RR) (k:ℕ):
  Matrix (Fin k → δ) (Fin k → ι) RR := fun a b => ∏ r,P (a r) (b r)
local notation "𝓣" => frameTensorPower
theorem frameTensorPower_row_gram {δ ι:Type*} [FT ι] (P:Mat δ ι RR) (k:ℕ) (a c:Fin k→ δ):(∑ b:Fin k→ ι,𝓣 P k a b*𝓣 P k c b)=∏ r,(∑ j,P (a r) j*P (c r) j):= by sorry
theorem frameTensorPower_row_orthonormal {δ ι:Type*} [FT ι] [DEq δ] (P:Mat δ ι RR) (hP:∀ a c,(∑ j,P a j*P c j)=if a=c then 1 else 0) (k:ℕ) (a c:Fin k→ δ):(∑ b:Fin k→ ι,𝓣 P k a b*𝓣 P k c b)=if a=c then 1 else 0 := by sorry
theorem frameTensorPower_energy {δ ι:Type*} [FT δ] [FT ι] (P:Mat δ ι RR) (k:ℕ) (p:RR):(∑ a:Fin k→ δ,∑ b:Fin k→ ι,|𝓣 P k a b| ^ p)=(∑ i,∑ j,|P i j| ^ p)^ k := by sorry
theorem rectangular_exp_row_gram {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (hV:Vᵀ=-V) (t:RR):(P*Exp (t • V))*(P*Exp (t • V)).transpose=P*Pᵀ := by sorry
theorem rectangular_exp_local_min {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hV:Vᵀ=-V) (hmin:IsLocalMinOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=P*Pᵀ} P):IsLocalMin (fun t:RR => 𝓔 (P*Exp (t • V)) p) 0 := by sorry
theorem rectangular_local_min_curvature_nonneg {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hp:2<p) (hV:Vᵀ=-V) (hmin:IsLocalMinOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=P*Pᵀ} P):TCon (Pᵀ*Matrix.of (fun i j => |P i j| ^ (p-2)*P i j)) V≤(p-1)*(∑ i,∑ j,|P i j| ^ (p-2)*(P*V) i j ^ 2):= by sorry
theorem rectangular_ordered_skew_coordinate_trace {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (i:δ) (j:ι):(∑ a,∑ b,((U*(Matrix.single a b (1:RR)- Matrix.single b a 1):Mat δ ι RR) i j)^ 2)=2*((∑ a,(U i a)^ 2)- (U i j)^ 2):= by sorry
theorem rectangular_weighted_skew_trace {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U w:Mat δ ι RR) (hrow:∀ i,(∑ j,(U i j)^ 2)=1):(∑ i,∑ j,w i j*(∑ a,∑ b,((U*(Matrix.single a b (1:RR)- Matrix.single b a 1):Mat δ ι RR) i j)^ 2))=2*((∑ i,∑ j,w i j)- ∑ i,∑ j,w i j*(U i j)^ 2):= by sorry
theorem rectangular_moment_trace {δ ι:Type*} [FT δ] [FT ι] (U:Mat δ ι RR) (p:RR) (hp:p ≠ 0):(Uᵀ*Matrix.of (fun i j => |U i j| ^ (p-2)*U i j)).trace=𝓔 U p := by sorry
theorem rectangular_ordered_rotation_energy {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:p ≠ 0) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∑ a,∑ b,∑ i,∑ j,|U i j| ^ (p-2)*(U*(Matrix.single a b (1:RR)- Matrix.single b a 1):Mat δ ι RR) i j ^ 2)=2*(𝓔 U (p-2)- 𝓔 U p):= by sorry
theorem rectangular_ordered_rotation_curvature {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∑ a,∑ b,deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0)=2*p*((p-1)*𝓔 U (p-2)- ((FC ι:RR)+p - 2)*𝓔 U p):= by sorry
theorem rectangular_trace_negative_rotation {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hgap:(p-1)*𝓔 U (p-2)<((FC ι:RR)+p - 2)*𝓔 U p):∃ a b:ι,a ≠ b∧deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0<0 := by sorry
theorem rectangular_local_min_trace_test {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hmin:IsLocalMinOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=U*Uᵀ} U):((FC ι:RR)+p - 2)*𝓔 U p≤(p-1)*𝓔 U (p-2):= by sorry
theorem tensor_local_min_trace_polynomial {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):((FC ι:RR)^ k+p - 2)*(𝓔 U p)^ k≤(p-1)*(𝓔 U (p-2))^ k := by sorry
theorem normalized_trace_inequality (n q r p:RR) (k:ℕ) (hn:0<n) (hq:0<q) (h:(n ^ k+p - 2)*q ^ k≤(p-1)*r ^ k):1+(p-2)/ n ^ k≤(p-1)*(r / (n*q))^ k := by sorry
theorem framePowerSum_pos {δ ι:Type*} [FT δ] [NE δ] [FT ι] (U:Mat δ ι RR) (p:RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):0<𝓔 U p := by sorry
theorem rectangular_strict_moment_comparison {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):𝓔 U (p-2)<(FC ι:RR)*𝓔 U p := by sorry
theorem logarithmic_power_cutoff (p ρ:RR) (k:ℕ) (hp:2<p) (hρ0:0<ρ) (hρ1:ρ<1) (hk:RLog (p-1)/ RLog (1/ρ)<(k:RR)):(p-1)*ρ ^ k<1 := by sorry
theorem tensor_local_min_trace_test {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):1+(p-2)/ (FC ι:RR)^ k≤(p-1)*(𝓔 U (p-2)/ ((FC ι:RR)*𝓔 U p))^ k := by sorry
theorem nonflat_tensor_negative_two_column_rotation {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)) (k:ℕ) (hk:RLog (p-1)/ RLog (1 / (𝓔 U (p-2)/ ((FC ι:RR)*𝓔 U p)))<(k:RR)):∃ a b:Fin k→ ι,a ≠ b∧deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0<0 := by sorry
theorem row_power_energy_lower_bound {ι:Type*} [FT ι] [NE ι] (u:ι→ RR) (p:RR) (hp:2≤p) (hrow:(∑ j,u j ^ 2)=1):(FC ι:RR)*(1 / (FC ι:RR))^ (p/2)≤∑ j,|u j| ^ p := by sorry
theorem flat_row_energy {δ ι:Type*} [FT ι] (U:Mat δ ι RR) (p:RR) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (i:δ):(∑ j,|U i j| ^ p)=(FC ι:RR)*(1 / (FC ι:RR))^ (p/2):= by sorry
theorem flat_frame_global_minimum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U Q:Mat δ ι RR) (p:RR) (hp:2≤p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (hgram:Q*Qᵀ=U*Uᵀ):𝓔 U p≤𝓔 Q p := by sorry
theorem frameTensorPower_flat {δ ι:Type*} [FT ι] (U:Mat δ ι RR) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (k:ℕ) (a:Fin k→ δ) (b:Fin k→ ι):𝓣 U k a b ^ 2=1 / (FC (Fin k→ ι):RR):= by sorry
theorem flat_frame_tensor_stable_minimum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:2≤p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (k:ℕ):IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k):= by sorry
theorem real_tensor_stable_minimum_is_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hstable:∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem real_tensor_stable_minimum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k))↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem tensor_nonnegative_curvature_is_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hpsd:∀ k:ℕ,0<k→ ∀ V:Mat (Fin k→ ι) (Fin k→ ι) RR,Vᵀ=-V→ 0≤deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • V)) p)) 0):∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem flat_frame_rotation_critical_psd {δ ι:Type*} [FT δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (hV:Vᵀ=-V):deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p) 0=0∧0≤deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p)) 0 := by sorry
theorem real_tensor_critical_psd_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∀ k:ℕ,0<k→ ∀ V:Mat (Fin k→ ι) (Fin k→ ι) RR,Vᵀ=-V→ deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • V)) p) 0=0∧0≤deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • V)) p)) 0)↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem real_tensor_local_min_iff_critical_psd {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k))↔ (∀ k:ℕ,0<k→ ∀ V:Mat (Fin k→ ι) (Fin k→ ι) RR,Vᵀ=-V→ deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • V)) p) 0=0∧0≤deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • V)) p)) 0):= by sorry
theorem flat_orthogonal_scaled_hadamard {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι RR) (hU:U*Uᵀ=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)):Matrix.IsHadamard (RSqrt (FC ι:RR)• U):= by sorry
theorem rectangular_exponential_first_variation {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hp:1<p):HasDerivAt (fun t:RR => 𝓔 (U*Exp (t • V)) p) (p*(∑ i,∑ j,|U i j| ^ (p-2)*U i j*(U*V) i j)) 0 := by sorry
theorem rectangular_first_variation_trace {δ ι:Type*} [FT δ] [FT ι] (U W:Mat δ ι RR) (V:Mat ι ι RR):(∑ i,∑ j,W i j*(U*V) i j)=((Uᵀ*W).transpose*V).trace := by sorry
theorem symmetric_skew_trace_zero {ι:Type*} [FT ι] (M V:Mat ι ι RR) (hM:Mᵀ=M) (hV:Vᵀ=-V):(M*V).trace=0 := by sorry
theorem symmetric_moment_implies_stationary {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hp:1<p) (hV:Vᵀ=-V) (hM:(Uᵀ*Matrix.of (fun i j => |U i j| ^ (p-2)*U i j)).transpose=Uᵀ*Matrix.of (fun i j => |U i j| ^ (p-2)*U i j)):deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p) 0=0 := by sorry
theorem norm_sq_rpow {E:Type*} [SeminormedAddCommGroup E] (x:E) (a:RR):(‖x‖ ^ 2)^ a=‖x‖ ^ (2*a):= by sorry
theorem norm_gradient_curve_zero {E:Type*} [NACG E] [NormedSpace RR E] (f:RR→ E) (v:E) (p:RR) (hp:2<p) (hf:HasDerivAt f v 0) (hz:f 0=0):HasDerivAt (fun t:RR => (p*‖f t‖ ^ (p-2))• f t) 0 0 := by sorry
theorem norm_gradient_curve_nonzero {E:Type*} [NACG E] [IPS RR E] (f:RR→ E) (v:E) (p:RR) (hf:HasDerivAt f v 0) (hz:f 0 ≠ 0):HasDerivAt (fun t:RR => (p*‖f t‖ ^ (p-2))• f t) ((p*(p-2)*‖f 0‖ ^ (p-4)*inner RR (f 0) v)• f 0+(p*‖f 0‖ ^ (p-2))• v) 0 := by sorry
theorem norm_gradient_curve_deriv {E:Type*} [NACG E] [IPS RR E] (f:RR→ E) (v:E) (p:RR) (hp:2<p) (hf:HasDerivAt f v 0):HasDerivAt (fun t:RR => (p*‖f t‖ ^ (p-2))• f t) ((p*(p-2)*‖f 0‖ ^ (p-4)*inner RR (f 0) v)• f 0+(p*‖f 0‖ ^ (p-2))• v) 0 := by sorry
theorem inner_curve_norm_first_derivative {E:Type*} [NACG E] [IPS RR E] (f:RR→ E) (v:E) (p:RR) (hp:1<p) (t:RR) (hf:HasDerivAt f v t):HasDerivAt (fun s:RR => ‖f s‖ ^ p) (inner RR ((p*‖f t‖ ^ (p-2))• f t) v) t := by sorry
theorem inner_curve_norm_second_derivative {E:Type*} [NACG E] [IPS RR E] (f f':RR→ E) (f'':E) (p:RR) (hp:2<p) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t:RR => ‖f t‖ ^ p)) (p*‖f 0‖ ^ (p-2)*(‖f' 0‖ ^ 2+inner RR (f 0) f'')+p*(p-2)*‖f 0‖ ^ (p-4)*(inner RR (f 0) (f' 0))^ 2) 0 := by sorry
theorem inner_curve_norm_first_derivative_nonzero {E:Type*} [NACG E] [IPS RR E] (f:RR→ E) (v:E) (p t:RR) (hf:HasDerivAt f v t) (hz:f t ≠ 0):HasDerivAt (fun s:RR => ‖f s‖ ^ p) (inner RR ((p*‖f t‖ ^ (p-2))• f t) v) t := by sorry
theorem inner_curve_norm_second_derivative_nonzero {E:Type*} [NACG E] [IPS RR E] (f f':RR→ E) (f'':E) (p:RR) (hz:f 0 ≠ 0) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t:RR => ‖f t‖ ^ p)) (p*‖f 0‖ ^ (p-2)*(‖f' 0‖ ^ 2+inner RR (f 0) f'')+p*(p-2)*‖f 0‖ ^ (p-4)*(inner RR (f 0) (f' 0))^ 2) 0 := by sorry
theorem complex_curve_norm_second_derivative (f f':RR→ CC) (f'':CC) (p:RR) (hp:2<p) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t:RR => ‖f t‖ ^ p)) (p*‖f 0‖ ^ (p-2)*(‖f' 0‖ ^ 2+(star (f 0)*f'').re)+p*(p-2)*‖f 0‖ ^ (p-4)*((star (f 0)*f' 0).re)^ 2) 0 := by sorry
theorem complex_curve_norm_second_derivative_nonzero (f f':RR→ CC) (f'':CC) (p:RR) (hz:f 0 ≠ 0) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t:RR => ‖f t‖ ^ p)) (p*‖f 0‖ ^ (p-2)*(‖f' 0‖ ^ 2+(star (f 0)*f'').re)+p*(p-2)*‖f 0‖ ^ (p-4)*((star (f 0)*f' 0).re)^ 2) 0 := by sorry
noncomputable def complexFramePowerSum {δ ι:Type*} [FT δ] [FT ι]
  (U:Matrix δ ι CC) (p:RR):RR := ∑ i,∑ j,‖U i j‖ ^ p
local notation "𝓔CC" => complexFramePowerSum
theorem complex_matrix_exp_curve_deriv {ι:Type*} [FT ι] [DEq ι] (V:Mat ι ι CC) (t:RR):HasDerivAt (fun s:RR => Exp (s • V)) (Exp (t • V)*V) t := by sorry
theorem complex_rectangular_exp_entry_profile {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V B:Mat ι ι CC) (i:δ) (j:ι) (t:RR):HasDerivAt (fun s:RR => (P*(Exp (s • V)*B)) i j) ((P*((Exp (t • V)*V)*B)) i j) t := by sorry
theorem complex_rectangular_exp_entry_deriv {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (i:δ) (j:ι) (t:RR):HasDerivAt (fun s:RR => (P*Exp (s • V)) i j) (((P*Exp (t • V))*V) i j) t := by sorry
theorem complex_rectangular_exp_entry_second_deriv {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (i:δ) (j:ι):HasDerivAt (fun s:RR => ((P*Exp (s • V))*V) i j) ((P*(V*V)) i j) 0 := by sorry
theorem complex_skew_exp_unitary {ι:Type*} [FT ι] [DEq ι] (V:Mat ι ι CC) (hV:Vᴴ=-V) (t:RR):Exp (t • V)∈ unitary (Mat ι ι CC):= by sorry
theorem complex_rectangular_exp_row_gram {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (hV:Vᴴ=-V) (t:RR):(P*Exp (t • V))*(P*Exp (t • V)).conjTranspose=P*Pᴴ := by sorry
theorem complex_matrix_curve_second_derivative {δ ι:Type*} [FT δ] [FT ι] (C C':RR→ Mat δ ι CC) (C'':Mat δ ι CC) (p:RR) (hp:2<p) (hC:∀ (i:δ) (j:ι) (t:RR),HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ (i:δ) (j:ι),HasDerivAt (fun s => C' s i j) (C'' i j) 0):HasDerivAt (deriv (fun t => 𝓔CC (C t) p)) (∑ i:δ,∑ j:ι,(p*‖C 0 i j‖ ^ (p-2)*(‖C' 0 i j‖ ^ 2+(star (C 0 i j)*(C'' i j):CC).re)+p*(p-2)*‖C 0 i j‖ ^ (p-4)*((star (C 0 i j)*(C' 0 i j):CC).re)^ 2)) 0 := by sorry
theorem complex_matrix_curve_second_derivative_nonzero {δ ι:Type*} [FT δ] [FT ι] (C C':RR→ Mat δ ι CC) (C'':Mat δ ι CC) (p:RR) (hz:∀ i j,C 0 i j ≠ 0) (hC:∀ (i:δ) (j:ι) (t:RR),HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ (i:δ) (j:ι),HasDerivAt (fun s => C' s i j) (C'' i j) 0):HasDerivAt (deriv (fun t => 𝓔CC (C t) p)) (∑ i:δ,∑ j:ι,(p*‖C 0 i j‖ ^ (p-2)*(‖C' 0 i j‖ ^ 2+(star (C 0 i j)*(C'' i j):CC).re)+p*(p-2)*‖C 0 i j‖ ^ (p-4)*((star (C 0 i j)*(C' 0 i j):CC).re)^ 2)) 0 := by sorry
theorem complex_rectangular_exponential_curvature {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hp:2<p):HasDerivAt (deriv (fun t:RR => 𝓔CC (P*Exp (t • V)) p)) (∑ i:δ,∑ j:ι,(p*‖P i j‖ ^ (p-2)*(‖(P*V) i j‖ ^ 2+(star (P i j)*(P*(V*V)) i j).re)+p*(p-2)*‖P i j‖ ^ (p-4)*((star (P i j)*(P*V) i j).re)^ 2)) 0 := by sorry
theorem complex_rectangular_exponential_curvature_nonzero {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hz:∀ i j,P i j ≠ 0):HasDerivAt (deriv (fun t:RR => 𝓔CC (P*Exp (t • V)) p)) (∑ i:δ,∑ j:ι,(p*‖P i j‖ ^ (p-2)*(‖(P*V) i j‖ ^ 2+(star (P i j)*(P*(V*V)) i j).re)+p*(p-2)*‖P i j‖ ^ (p-4)*((star (P i j)*(P*V) i j).re)^ 2)) 0 := by sorry
def complexSkewSpace (ι:Type*) [FT ι]:Submodule RR (EuclideanSpace CC (ι × ι)) where
 carrier := {X | ∀ i j,X (j,i)= -star (X (i,j))}
 zero_mem' := by intro i j; simp
 add_mem' := by
  intro X Y hX hY i j
  change X (j,i)+ Y (j,i)= -star (X (i,j)+ Y (i,j))
  rw [hX i j,hY i j]
  simp [add_comm]
 smul_mem' := by
  intro c X hX i j
  change (c:CC)* X (j,i)= -star ((c:CC)* X (i,j))
  rw [hX i j]
  simp
local notation "CSS" => complexSkewSpace

noncomputable def complexSkewProjection {ι:Type*} [FT ι]
  (X:EuclideanSpace CC (ι × ι)):EuclideanSpace CC (ι × ι):=
 WithLp.toLp 2 (fun p => (X p - star (X (p.2,p.1)))/ 2)
noncomputable def complexFrobeniusAdjoint {ι:Type*} [FT ι]
  (X:EuclideanSpace CC (ι × ι)):EuclideanSpace CC (ι × ι):=
 WithLp.toLp 2 (fun p => star (X (p.2,p.1)))
noncomputable def complexColumnProbe {ι:Type*} [FT ι] [DEq ι]
  (u:ι → CC) (j:ι) (z:CC):EuclideanSpace CC (ι × ι):=
 WithLp.toLp 2 (fun p => if p.2 = j then z * star (u p.1) else 0)
theorem complexSkewProjection_mem {ι:Type*} [FT ι] (X:EuclideanSpace CC (ι × ι)):complexSkewProjection X ∈ CSS ι := by sorry
theorem complex_frobenius_inner_eq_sum {ι:Type*} [FT ι] (X Y:EuclideanSpace CC (ι × ι)):inner RR X Y=∑ p,(Y p*star (X p)).re := by sorry
theorem complexSkewProjection_eq_smul {ι:Type*} [FT ι] (X:EuclideanSpace CC (ι × ι)):complexSkewProjection X=(1/2:RR)• (X - complexFrobeniusAdjoint X):= by sorry
theorem complex_adjoint_inner_skew {ι:Type*} [FT ι] (X Y:EuclideanSpace CC (ι × ι)) (hY:Y ∈ CSS ι):inner RR (complexFrobeniusAdjoint X) Y=-inner RR X Y := by sorry
theorem complexSkewProjection_inner {ι:Type*} [FT ι] (X Y:EuclideanSpace CC (ι × ι)) (hY:Y ∈ CSS ι):inner RR (complexSkewProjection X) Y=inner RR X Y := by sorry
theorem complex_skew_basis_covariance {ι β:Type*} [FT ι] [FT β] (b:ONB β RR (CSS ι)) (X Y:EuclideanSpace CC (ι × ι)):(∑ k,inner RR X (b k).val*inner RR Y (b k).val)=inner RR (complexSkewProjection X) (complexSkewProjection Y):= by sorry
theorem complex_skew_projection_covariance {ι:Type*} [FT ι] (X Y:EuclideanSpace CC (ι × ι)):inner RR (complexSkewProjection X) (complexSkewProjection Y)=(inner RR X Y - inner RR X (complexFrobeniusAdjoint Y))/ 2 := by sorry
theorem complexColumnProbe_inner {ι:Type*} [FT ι] [DEq ι] (u:ι→ CC) (j:ι) (z:CC) (X:EuclideanSpace CC (ι × ι)):inner RR (complexColumnProbe u j z) X=(star z*∑ a,u a*X (a,j)).re := by sorry
theorem complexColumnProbe_cross {ι:Type*} [FT ι] [DEq ι] (u v:ι→ CC) (j k:ι) (z w:CC):inner RR (complexColumnProbe u j z) (complexColumnProbe v k w)=if j=k then (star z*∑ a,u a*(w*star (v a))).re else 0 := by sorry
theorem complexColumnProbe_adjoint_cross {ι:Type*} [FT ι] [DEq ι] (u v:ι→ CC) (j k:ι) (z w:CC):inner RR (complexColumnProbe u j z) (complexFrobeniusAdjoint (complexColumnProbe v k w))=(star z*(u k*(star w*v j))).re := by sorry
theorem complex_skew_basis_probe_covariance {ι β:Type*} [FT ι] [DEq ι] [FT β] (b:ONB β RR (CSS ι)) (u v:ι→ CC) (j k:ι) (z w:CC):(∑ s,(star z*∑ a,u a*(b s).val (a,j)).re*(star w*∑ a,v a*(b s).val (a,k)).re)=((if j=k then (star z*∑ a,u a*(w*star (v a))).re else 0)- (star z*(u k*(star w*v j))).re)/ 2 := by sorry
theorem complex_skew_basis_probe_square {ι β:Type*} [FT ι] [DEq ι] [FT β] (b:ONB β RR (CSS ι)) (u:ι→ CC) (j:ι) (z:CC):(∑ s,((star z*∑ a,u a*(b s).val (a,j)).re)^ 2)=(‖z‖ ^ 2*(∑ a,‖u a‖ ^ 2)- ((star z*u j)^ 2).re)/ 2 := by sorry
theorem complex_skew_basis_angle_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (b:ONB β RR (CSS ι)) (u:ι→ CC) (j:ι):(∑ s,((star (u j)*∑ a,u a*(b s).val (a,j)).re)^ 2)=‖u j‖ ^ 2*((∑ a,‖u a‖ ^ 2)- ‖u j‖ ^ 2)/ 2 := by sorry
theorem complex_skew_basis_norm_trace {ι β:Type*} [FT ι] [DEq ι] [FT β] (b:ONB β RR (CSS ι)) (u:ι→ CC) (j:ι):(∑ s,‖∑ a,u a*(b s).val (a,j)‖ ^ 2)=∑ a,‖u a‖ ^ 2 := by sorry
noncomputable def complexSkewBasisMatrix {ι β:Type*} [FT ι] [FT β]
  (B:ONB β RR (CSS ι)) (s:β):Matrix ι ι CC :=
 fun i j => (B s).val (i,j)
local notation "CSB" => complexSkewBasisMatrix

theorem complex_skew_basis_entry_real_covariance {ι β:Type*} [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (a b c d:ι) (z w:CC):(∑ s,(star z*(B s).val (a,b)).re*(star w*(B s).val (c,d)).re)=((if b=d then (if c=a then (star z*w).re else 0) else 0)- (if b=c then (if d=a then (star z*star w).re else 0) else 0))/ 2 := by sorry
theorem complex_skew_basis_entry_covariance {ι β:Type*} [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (a b c d:ι):(∑ s,(B s).val (a,b)*(B s).val (c,d))=if d=a∧b=c then (-1:CC) else 0 := by sorry
theorem complex_skew_basis_square_sum {ι β:Type*} [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)):(∑ s,(CSB B s*CSB B s:Mat ι ι CC))=-(FC ι:CC)• (1:Mat ι ι CC):= by sorry
theorem complex_skew_basis_right_square_sum {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC):(∑ s,U*(CSB B s*CSB B s))=-(FC ι:CC)• U := by sorry
theorem complex_skew_basis_second_entry_trace {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC) (i:δ) (j:ι):(∑ s,(star (U i j)*(U*(CSB B s*CSB B s)) i j).re)=-(FC ι:RR)*‖U i j‖ ^ 2 := by sorry
theorem norm_rpow_weight_identity (z:CC) (p:RR) (hp:p ≠ 0):‖z‖ ^ (p-2)*‖z‖ ^ 2=‖z‖ ^ p := by sorry
theorem complex_scalar_trace_algebra (z:CC) (p n:RR) (hp:p ≠ 0) (hp2:p ≠ 2):p*‖z‖ ^ (p-2)*(1 - n*‖z‖ ^ 2)+p*(p-2)*‖z‖ ^ (p-4)*(‖z‖ ^ 2*(1 - ‖z‖ ^ 2)/ 2)=p / 2*(p*‖z‖ ^ (p-2)- (2*n+p-2)*‖z‖ ^ p):= by sorry
theorem complex_skew_basis_entry_energy_trace {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC) (p:RR) (hp:p ≠ 0) (hp2:p ≠ 2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (i:δ) (j:ι):(∑ s,(p*‖U i j‖ ^ (p-2)*(‖(U*CSB B s) i j‖ ^ 2+(star (U i j)*(U*(CSB B s*CSB B s)) i j).re)+p*(p-2)*‖U i j‖ ^ (p-4)*((star (U i j)*(U*CSB B s) i j).re)^ 2))=p/2*(p*‖U i j‖ ^ (p-2)- (2*(FC ι:RR)+p-2)*‖U i j‖ ^ p):= by sorry
theorem complex_skew_basis_total_energy_trace {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC) (p:RR) (hp:p ≠ 0) (hp2:p ≠ 2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):(∑ s,∑ i:δ,∑ j:ι,(p*‖U i j‖ ^ (p-2)*(‖(U*CSB B s) i j‖ ^ 2+(star (U i j)*(U*(CSB B s*CSB B s)) i j).re)+p*(p-2)*‖U i j‖ ^ (p-4)*((star (U i j)*(U*CSB B s) i j).re)^ 2))=p/2*(p*𝓔CC U (p-2)- (2*(FC ι:RR)+p-2)*𝓔CC U p):= by sorry
theorem complex_exponential_tangent_trace {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):(∑ s,deriv (deriv (fun t:RR => 𝓔CC (U*Exp (t • CSB B s)) p)) 0)=p/2*(p*𝓔CC U (p-2)- (2*(FC ι:RR)+p-2)*𝓔CC U p):= by sorry
theorem complex_exponential_tangent_trace_nonzero {δ ι β:Type*} [FT δ] [FT ι] [DEq ι] [FT β] (B:ONB β RR (CSS ι)) (U:Mat δ ι CC) (p:RR) (hp:p ≠ 0) (hp2:p ≠ 2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hz:∀ i j,U i j ≠ 0):(∑ s,deriv (deriv (fun t:RR => 𝓔CC (U*Exp (t • CSB B s)) p)) 0)=p/2*(p*𝓔CC U (p-2)- (2*(FC ι:RR)+p-2)*𝓔CC U p):= by sorry
noncomputable def complexFrameTensorPower {δ ι:Type*} (P:Matrix δ ι CC) (k:ℕ):
  Matrix (Fin k → δ) (Fin k → ι) CC := fun a b => ∏ r,P (a r) (b r)
local notation "𝓣CC" => complexFrameTensorPower
theorem complex_framePowerSum_pos {δ ι:Type*} [FT δ] [NE δ] [FT ι] (U:Mat δ ι CC) (p:RR) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):0<𝓔CC U p := by sorry
theorem complex_rectangular_strict_moment_comparison {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:¬ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):𝓔CC U (p-2)<(FC ι:RR)*𝓔CC U p := by sorry
theorem complexFrameTensorPower_energy {δ ι:Type*} [FT δ] [FT ι] (P:Mat δ ι CC) (k:ℕ) (p:RR):𝓔CC (𝓣CC P k) p=(𝓔CC P p)^ k := by sorry
theorem complexFrameTensorPower_row_norm {δ ι:Type*} [FT ι] (P:Mat δ ι CC) (hrow:∀ i,(∑ j,‖P i j‖ ^ 2)=1) (k:ℕ) (a:Fin k→ δ):(∑ b:Fin k→ ι,‖𝓣CC P k a b‖ ^ 2)=1 := by sorry
theorem complex_mul_star_self_re (z:CC):(z*star z).re=‖z‖ ^ 2 := by sorry
theorem complex_flat_frame_global_minimum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U Q:Mat δ ι CC) (p:RR) (hp:2≤p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)) (hgram:Q*Qᴴ=U*Uᴴ):𝓔CC U p≤𝓔CC Q p := by sorry
theorem complexFrameTensorPower_flat {δ ι:Type*} [FT ι] (U:Mat δ ι CC) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)) (k:ℕ) (a:Fin k→ δ) (b:Fin k→ ι):‖𝓣CC U k a b‖ ^ 2=1 / (FC (Fin k→ ι):RR):= by sorry
theorem complex_flat_frame_tensor_stable_minimum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι CC) (p:RR) (hp:2≤p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)) (k:ℕ):IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k):= by sorry
theorem complex_rectangular_exp_local_min {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hV:Vᴴ=-V) (hmin:IsLocalMinOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=P*Pᴴ} P):IsLocalMin (fun t:RR => 𝓔CC (P*Exp (t • V)) p) 0 := by sorry
theorem complex_local_min_rotation_curvature_nonneg {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hp:2<p) (hV:Vᴴ=-V) (hmin:IsLocalMinOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=P*Pᴴ} P):0≤deriv (deriv (fun t:RR => 𝓔CC (P*Exp (t • V)) p)) 0 := by sorry
theorem complex_local_min_trace_test {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hmin:IsLocalMinOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=U*Uᴴ} U):(2*(FC ι:RR)+p-2)*𝓔CC U p≤p*𝓔CC U (p-2):= by sorry
theorem complex_tensor_local_min_trace_polynomial {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (k:ℕ) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):(2*(FC ι:RR)^ k+p - 2)*(𝓔CC U p)^ k≤p*(𝓔CC U (p-2))^ k := by sorry
theorem complex_normalized_trace_inequality (n q r p:RR) (k:ℕ) (hn:0<n) (hq:0<q) (h:(2*n ^ k+p - 2)*q ^ k≤p*r ^ k):2+(p-2)/ n ^ k≤p*(r / (n*q))^ k := by sorry
theorem complex_tensor_local_min_trace_test {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (k:ℕ) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):2+(p-2)/ (FC ι:RR)^ k≤p*(𝓔CC U (p-2)/ ((FC ι:RR)*𝓔CC U p))^ k := by sorry
theorem complex_tensor_stable_minimum_is_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hstable:∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_tensor_stable_minimum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):(∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k))↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem twice_smooth_taylor_remainder (g:RR→ RR) (hg:ContDiffAt RR 2 g 0):∃ a b:RR,(fun t:RR => g t - (g 0+a*t+b*t^2))=o[𝓝 0] (fun t:RR => t^2):= by sorry
theorem twice_smooth_central_difference_isBigO (g:RR→ RR) (hg:ContDiffAt RR 2 g 0):(fun t:RR => g t+g (-t)- 2*g 0)=O[𝓝 0] (fun t:RR => t^2):= by sorry
theorem quadratic_isLittleO_subquadratic (p:RR) (hp:0<p) (hp2:p<2):(fun t:RR => t^2)=o[𝓝 0] (fun t:RR => |t| ^ p):= by sorry
theorem zero_curve_norm_power_ratio {E:Type*} [NACG E] [NormedSpace RR E] (f:RR→ E) (v:E) (p:RR) (hf:HasDerivAt f v 0) (hz:f 0=0) (hv:v ≠ 0):Filter.Tendsto (fun t:RR => ‖f t‖ ^ p / |t| ^ p) (𝓝[≠] (0:RR)) (𝓝 (‖v‖ ^ p)):= by sorry
theorem subquadratic_zero_activation_not_local_max {E:Type*} [NACG E] [NormedSpace RR E] (F g:RR→ RR) (f:RR→ E) (v:E) (p:RR) (hp:0<p) (hp2:p<2) (hg:ContDiffAt RR 2 g 0) (hf:HasDerivAt f v 0) (hz:f 0=0) (hv:v ≠ 0) (hbound:∀ t:RR,g t+g (-t)- 2*g 0+‖f t‖ ^ p≤F t+F (-t)- 2*F 0):¬ IsLocalMax F 0 := by sorry
theorem finite_curve_zero_excludes_local_max {α E:Type*} [FT α] [NACG E] [IPS RR E] (f:α→ RR→ E) (a₀:α) (v:E) (p:RR) (hp:0<p) (hp2:p<2) (hC:∀ a,ContDiffAt RR 2 (f a) 0) (hf:HasDerivAt (f a₀) v 0) (hz:f a₀ 0=0) (hv:v ≠ 0):¬ IsLocalMax (fun t:RR => ∑ a,‖f a t‖ ^ p) 0 := by sorry
theorem complex_rectangular_exp_entry_contDiffAt {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (i:δ) (j:ι):ContDiffAt RR 2 (fun t:RR => (P*Exp (t • V)) i j) 0 := by sorry
theorem complex_rectangular_exp_local_max {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hV:Vᴴ=-V) (hmax:IsLocalMaxOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=P*Pᴴ} P):IsLocalMax (fun t:RR => 𝓔CC (P*Exp (t • V)) p) 0 := by sorry
theorem complex_subquadratic_local_max_no_zero {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hmax:IsLocalMaxOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=U*Uᴴ} U):∀ i j,U i j ≠ 0 := by sorry
theorem real_rectangular_exp_entry_contDiffAt {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (i:δ) (j:ι):ContDiffAt RR 2 (fun t:RR => (P*Exp (t • V)) i j) 0 := by sorry
theorem real_rectangular_exp_local_max {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hV:Vᵀ=-V) (hmax:IsLocalMaxOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=P*Pᵀ} P):IsLocalMax (fun t:RR => 𝓔 (P*Exp (t • V)) p) 0 := by sorry
theorem real_subquadratic_local_max_no_zero {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hmax:IsLocalMaxOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=U*Uᵀ} U):∀ i j,U i j ≠ 0 := by sorry
theorem real_rectangular_subquadratic_moment_comparison {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hentry:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):(FC ι:RR)*𝓔 U p<𝓔 U (p-2):= by sorry
theorem complex_rectangular_subquadratic_moment_comparison {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι CC) (p:RR) (hp:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hentry:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):(FC ι:RR)*𝓔CC U p<𝓔CC U (p-2):= by sorry
theorem real_flat_frame_moment_identity {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:p ≠ 0) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)):𝓔 U (p-2)=(FC ι:RR)*𝓔 U p := by sorry
theorem complex_flat_frame_moment_identity {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι CC) (p:RR) (hp:p ≠ 0) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):𝓔CC U (p-2)=(FC ι:RR)*𝓔CC U p := by sorry
theorem real_moment_ratio_superquadratic {δ ι:Type*}
  [FT δ] [NE δ] [FT ι] [NE ι]
  (U:Mat δ ι RR) (p:RR) (hp:2<p)
  (hrow:∀ i,(∑ j,U i j ^ 2)=1):
  let ρ := 𝓔 U (p-2)/ ((FC ι:RR)*𝓔 U p)
  0<ρ∧ρ≤1 ∧
   (ρ=1↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):= by sorry
theorem real_moment_ratio_subquadratic {δ ι:Type*}
  [FT δ] [NE δ] [FT ι] [NE ι]
  (U:Mat δ ι RR) (p:RR) (hp:0<p) (hp2:p<2)
  (hrow:∀ i,(∑ j,U i j ^ 2)=1)
  (hentry:∀ i j,U i j ≠ 0):
  let ρ := 𝓔 U (p-2)/ ((FC ι:RR)*𝓔 U p)
  0<ρ∧1≤ρ ∧
   (ρ=1↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):= by sorry
theorem complex_moment_ratio_superquadratic {δ ι:Type*}
  [FT δ] [NE δ] [FT ι] [NE ι]
  (U:Mat δ ι CC) (p:RR) (hp:2<p)
  (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):
  let ρ := 𝓔CC U (p-2)/ ((FC ι:RR)*𝓔CC U p)
  0<ρ∧ρ≤1 ∧
   (ρ=1↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):= by sorry
theorem complex_moment_ratio_subquadratic {δ ι:Type*}
  [FT δ] [NE δ] [FT ι] [NE ι]
  (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2)
  (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1)
  (hentry:∀ i j,U i j ≠ 0):
  let ρ := 𝓔CC U (p-2)/ ((FC ι:RR)*𝓔CC U p)
  0<ρ∧1≤ρ ∧
   (ρ=1↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):= by sorry
theorem local_max_second_derivative_nonpos (f:RR→ RR) (z:RR) (hmax:IsLocalMax f 0) (hdiff:∀ᶠ t in 𝓝 (0:RR),DifferentiableAt RR f t) (hsecond:HasDerivAt (deriv f) z 0):z≤0 := by sorry
theorem complex_local_max_rotation_curvature_nonpos {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι CC) (V:Mat ι ι CC) (p:RR) (hV:Vᴴ=-V) (hz:∀ i j,P i j ≠ 0) (hmax:IsLocalMaxOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=P*Pᴴ} P):deriv (deriv (fun t:RR => 𝓔CC (P*Exp (t • V)) p)) 0≤0 := by sorry
theorem complex_subquadratic_local_max_trace_test {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hmax:IsLocalMaxOn (fun Q:Mat δ ι CC => 𝓔CC Q p) {Q | Q*Qᴴ=U*Uᴴ} U):p*𝓔CC U (p-2)≤(2*(FC ι:RR)+p-2)*𝓔CC U p := by sorry
theorem row_subquadratic_energy_upper_bound {ι:Type*} [FT ι] [NE ι] (u:ι→ RR) (p:RR) (hp:0≤p) (hp2:p≤2) (hrow:(∑ j,u j ^ 2)=1):(∑ j,|u j| ^ p)≤(FC ι:RR)*(1 / (FC ι:RR))^ (p/2):= by sorry
theorem real_flat_frame_global_maximum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U Q:Mat δ ι RR) (p:RR) (hp:0≤p) (hp2:p≤2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (hgram:Q*Qᵀ=U*Uᵀ):𝓔 Q p≤𝓔 U p := by sorry
theorem complex_flat_frame_global_maximum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U Q:Mat δ ι CC) (p:RR) (hp:0≤p) (hp2:p≤2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)) (hgram:Q*Qᴴ=U*Uᴴ):𝓔CC Q p≤𝓔CC U p := by sorry
theorem real_flat_frame_tensor_stable_maximum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:0≤p) (hp2:p≤2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:∀ i j,U i j ^ 2=1 / (FC ι:RR)) (k:ℕ):IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k):= by sorry
theorem complex_flat_frame_tensor_stable_maximum {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι CC) (p:RR) (hp:0≤p) (hp2:p≤2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)) (k:ℕ):IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k):= by sorry
theorem complex_subquadratic_tensor_trace_polynomial {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (k:ℕ) (hmax:IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):p*(𝓔CC U (p-2))^ k≤(2*(FC ι:RR)^ k+p - 2)*(𝓔CC U p)^ k := by sorry
theorem complex_normalized_upper_trace_inequality (n q r p:RR) (k:ℕ) (hn:0<n) (hq:0<q) (h:p*r ^ k≤(2*n ^ k+p - 2)*q ^ k):p*(r / (n*q))^ k≤2+(p-2)/ n ^ k := by sorry
theorem complex_subquadratic_tensor_trace_test {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (k:ℕ) (hmax:IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):p*(𝓔CC U (p-2)/ ((FC ι:RR)*𝓔CC U p))^ k≤2+(p-2)/ (FC ι:RR)^ k := by sorry
theorem complex_tensor_stable_maximum_is_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hstable:∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)):∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_tensor_stable_maximum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):(∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k))↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem real_curve_power_first_derivative_nonzero (f:RR→ RR) (v p t:RR) (hf:HasDerivAt f v t) (hz:f t ≠ 0):HasDerivAt (fun s:RR => |f s| ^ p) (p*|f t| ^ (p-2)*f t*v) t := by sorry
theorem real_curve_power_second_derivative_nonzero (f f':RR→ RR) (f'' p:RR) (hz:f 0 ≠ 0) (hf:∀ t,HasDerivAt f (f' t) t) (hf':HasDerivAt f' f'' 0):HasDerivAt (deriv (fun t => |f t| ^ p)) (p*(p-1)*|f 0| ^ (p-2)*(f' 0)^ 2+p*|f 0| ^ (p-2)*f 0*f'') 0 := by sorry
theorem real_rectangular_curve_second_derivative_nonzero {δ ι:Type*} [FT δ] [FT ι] (C C':RR→ Mat δ ι RR) (C'':Mat δ ι RR) (p:RR) (hz:∀ i j,C 0 i j ≠ 0) (hC:∀ i j t,HasDerivAt (fun s => C s i j) (C' t i j) t) (hC':∀ i j,HasDerivAt (fun s => C' s i j) (C'' i j) 0):HasDerivAt (deriv (fun t => 𝓔 (C t) p)) (p*(p-1)*(∑ i,∑ j,|C 0 i j| ^ (p-2)*(C' 0 i j)^ 2)+p*(∑ i,∑ j,|C 0 i j| ^ (p-2)*C 0 i j*C'' i j)) 0 := by sorry
theorem real_rectangular_exponential_curvature_nonzero {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hz:∀ i j,P i j ≠ 0) (hV:Vᵀ=-V):HasDerivAt (deriv (fun t:RR => 𝓔 (P*Exp (t • V)) p)) (p*((p-1)*(∑ i,∑ j,|P i j| ^ (p-2)*(P*V) i j ^ 2)- TCon (Pᵀ*Matrix.of (fun i j => |P i j| ^ (p-2)*P i j)) V)) 0 := by sorry
theorem real_rectangular_ordered_rotation_curvature_nonzero {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:p ≠ 0) (hz:∀ i j,U i j ≠ 0) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∑ a,∑ b,deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0)=2*p*((p-1)*𝓔 U (p-2)- ((FC ι:RR)+p - 2)*𝓔 U p):= by sorry
theorem real_local_max_rotation_curvature_nonpos {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι RR) (V:Mat ι ι RR) (p:RR) (hV:Vᵀ=-V) (hz:∀ i j,P i j ≠ 0) (hmax:IsLocalMaxOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=P*Pᵀ} P):deriv (deriv (fun t:RR => 𝓔 (P*Exp (t • V)) p)) 0≤0 := by sorry
theorem real_subquadratic_local_max_trace_test {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hmax:IsLocalMaxOn (fun Q:Mat δ ι RR => 𝓔 Q p) {Q | Q*Qᵀ=U*Uᵀ} U):(p-1)*𝓔 U (p-2)≤((FC ι:RR)+p-2)*𝓔 U p := by sorry
theorem frameTensorPower_row_norm {δ ι:Type*} [FT ι] (P:Mat δ ι RR) (hrow:∀ i,(∑ j,P i j ^ 2)=1) (k:ℕ) (a:Fin k→ δ):(∑ b:Fin k→ ι,𝓣 P k a b ^ 2)=1 := by sorry
theorem real_subquadratic_tensor_trace_polynomial {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hmax:IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):(p-1)*(𝓔 U (p-2))^ k≤((FC ι:RR)^ k+p - 2)*(𝓔 U p)^ k := by sorry
theorem real_normalized_upper_trace_inequality (n q r p:RR) (k:ℕ) (hn:0<n) (hq:0<q) (h:(p-1)*r ^ k≤(n ^ k+p - 2)*q ^ k):(p-1)*(r / (n*q))^ k≤1+(p-2)/ n ^ k := by sorry
theorem real_subquadratic_tensor_trace_test {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hmax:IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):(p-1)*(𝓔 U (p-2)/ ((FC ι:RR)*𝓔 U p))^ k≤1+(p-2)/ (FC ι:RR)^ k := by sorry
theorem real_tensor_stable_maximum_is_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hstable:∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem real_tensor_stable_maximum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k))↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem real_trace_positive_rotation_nonzero {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:0<p) (hz:∀ i j,U i j ≠ 0) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hgap:((FC ι:RR)+p-2)*𝓔 U p<(p-1)*𝓔 U (p-2)):∃ a b:ι,a ≠ b∧0<deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0 := by sorry
theorem real_subquadratic_finite_positive_rotation {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hz:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):∃ k:ℕ,0<k∧∃ a b:Fin k→ ι,a ≠ b∧0<deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • (Matrix.single a b (1:RR)- Matrix.single b a 1))) p)) 0 := by sorry
theorem real_subquadratic_finite_positive_direction {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hp2:p<2) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hz:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):∃ k:ℕ,0<k∧∃ X:Mat (Fin k→ ι) (Fin k→ ι) RR,X ≠ 0∧Xᵀ=-X∧0<deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • X)) p)) 0 := by sorry
theorem complexSkewBasisMatrix_conjTranspose {ι β:Type*} [FT ι] [FT β] (B:ONB β RR (CSS ι)) (s:β):(CSB B s).conjTranspose=-(CSB B s):= by sorry
theorem complex_trace_negative_direction {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hgap:p*𝓔CC U (p-2)<(2*(FC ι:RR)+p-2)*𝓔CC U p):∃ X:Mat ι ι CC,X ≠ 0∧Xᴴ=-X∧deriv (deriv (fun t:RR => 𝓔CC (U*Exp (t • X)) p)) 0<0 := by sorry
theorem complex_trace_positive_direction_nonzero {δ ι:Type*} [FT δ] [FT ι] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p ≠ 2) (hz:∀ i j,U i j ≠ 0) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hgap:(2*(FC ι:RR)+p-2)*𝓔CC U p<p*𝓔CC U (p-2)):∃ X:Mat ι ι CC,X ≠ 0∧Xᴴ=-X∧0<deriv (deriv (fun t:RR => 𝓔CC (U*Exp (t • X)) p)) 0 := by sorry
theorem complex_superquadratic_finite_negative_direction {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hflat:¬ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):∃ k:ℕ,0<k∧∃ X:Mat (Fin k→ ι) (Fin k→ ι) CC,X ≠ 0∧Xᴴ=-X∧deriv (deriv (fun t:RR => 𝓔CC (𝓣CC U k*Exp (t • X)) p)) 0<0 := by sorry
theorem complex_subquadratic_finite_positive_direction {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p<2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1) (hz:∀ i j,U i j ≠ 0) (hflat:¬ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):∃ k:ℕ,0<k∧∃ X:Mat (Fin k→ ι) (Fin k→ ι) CC,X ≠ 0∧Xᴴ=-X∧0<deriv (deriv (fun t:RR => 𝓔CC (𝓣CC U k*Exp (t • X)) p)) 0 := by sorry
theorem real_superquadratic_finite_negative_direction {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):∃ k:ℕ,0<k∧∃ X:Mat (Fin k→ ι) (Fin k→ ι) RR,X ≠ 0∧Xᵀ=-X∧deriv (deriv (fun t:RR => 𝓔 (𝓣 U k*Exp (t • X)) p)) 0<0 := by sorry
theorem real_tensor_stable_extremum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hp2:p ≠ 2) (hrow:∀ i,(∑ j,U i j ^ 2)=1):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)))↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_tensor_stable_extremum_iff_flat {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι CC) (p:RR) (hp:0<p) (hp2:p ≠ 2) (hrow:∀ i,(∑ j,‖U i j‖ ^ 2)=1):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=𝓣CC U k*(𝓣CC U k).conjTranspose} (𝓣CC U k)))↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem complexFrameTensorPower_row_gram {δ ι:Type*} [FT ι] (P:Mat δ ι CC) (k:ℕ) (a c:Fin k→ δ):(∑ b:Fin k→ ι,𝓣CC P k a b*star (𝓣CC P k c b))=∏ r,(∑ j,P (a r) j*star (P (c r) j)):= by sorry
theorem complexFrameTensorPower_row_orthonormal {δ ι:Type*} [FT ι] [DEq δ] (P:Mat δ ι CC) (hP:∀ a c,(∑ j,P a j*star (P c j))=if a=c then 1 else 0) (k:ℕ) (a c:Fin k→ δ):(∑ b:Fin k→ ι,𝓣CC P k a b*star (𝓣CC P k c b))=if a=c then 1 else 0 := by sorry
theorem complexFrameTensorPower_gram {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι CC) (hP:P*Pᴴ=1) (k:ℕ):𝓣CC P k*(𝓣CC P k).conjTranspose=1 := by sorry
theorem frameTensorPower_gram {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (P:Mat δ ι RR) (hP:P*Pᵀ=1) (k:ℕ):𝓣 P k*(𝓣 P k).transpose=1 := by sorry
theorem real_orthonormal_tensor_stable_extremum_iff_flat {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι RR) (hU:U*Uᵀ=1) (p:RR) (hp:1<p) (hp2:p ≠ 2):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=1} (𝓣 U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) RR => 𝓔 Q p) {Q | Q*Qᵀ=1} (𝓣 U k)))↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_orthonormal_tensor_stable_extremum_iff_flat {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι CC) (hU:U*Uᴴ=1) (p:RR) (hp:0<p) (hp2:p ≠ 2):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=1} (𝓣CC U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) CC => 𝓔CC Q p) {Q | Q*Qᴴ=1} (𝓣CC U k)))↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem matrix_mem_unitary_iff_row_gram {𝕜 ι:Type*} [RCLike 𝕜] [FT ι] [DEq ι] (U:Mat ι ι 𝕜):U ∈ unitary (Mat ι ι 𝕜)↔ U*Uᴴ=1 := by sorry
theorem complexFrameTensorPower_mem_unitary {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι CC) (hU:U ∈ unitary (Mat ι ι CC)) (k:ℕ):𝓣CC U k ∈ unitary (Mat (Fin k→ ι) (Fin k→ ι) CC):= by sorry
theorem frameTensorPower_mem_unitary {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (hU:U ∈ unitary (Mat ι ι RR)) (k:ℕ):𝓣 U k ∈ unitary (Mat (Fin k→ ι) (Fin k→ ι) RR):= by sorry
theorem real_unitary_tensor_stable_extremum_iff_flat {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι RR) (hU:U ∈ unitary (Mat ι ι RR)) (p:RR) (hp:1<p) (hp2:p ≠ 2):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) RR => 𝓔 Q p) (unitary (Mat (Fin k→ ι) (Fin k→ ι) RR)) (𝓣 U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) RR => 𝓔 Q p) (unitary (Mat (Fin k→ ι) (Fin k→ ι) RR)) (𝓣 U k)))↔ ∀ i j,U i j ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_unitary_tensor_stable_extremum_iff_flat {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι CC) (hU:U ∈ unitary (Mat ι ι CC)) (p:RR) (hp:0<p) (hp2:p ≠ 2):(if p<2 then (∀ k:ℕ,0<k→ IsLocalMaxOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) CC => 𝓔CC Q p) (unitary (Mat (Fin k→ ι) (Fin k→ ι) CC)) (𝓣CC U k)) else (∀ k:ℕ,0<k→ IsLocalMinOn (fun Q:Mat (Fin k→ ι) (Fin k→ ι) CC => 𝓔CC Q p) (unitary (Mat (Fin k→ ι) (Fin k→ ι) CC)) (𝓣CC U k)))↔ ∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR):= by sorry
theorem complex_flat_orthonormal_scaled_hadamard {ι:Type*} [FT ι] [NE ι] [DEq ι] (U:Mat ι ι CC) (hU:U*Uᴴ=1) (hflat:∀ i j,‖U i j‖ ^ 2=1 / (FC ι:RR)):Matrix.IsHadamard ((RSqrt (FC ι:RR):CC)• U):= by sorry
noncomputable def normalizedQuarticEnergy {δ ι:Type*} [FT δ] [FT ι] (U:Matrix δ ι RR):RR := (FC ι:RR)* framePowerSum U 4 / (FC δ:RR)
local notation "NQE" => normalizedQuarticEnergy

noncomputable def squaredEntryVariance {δ ι:Type*} [FT δ] [FT ι] (U:Matrix δ ι RR):RR := ∑ i,∑ j,(U i j ^ 2 - 1 / (FC ι:RR))^ 2
theorem framePowerSum_four_eq_sum {δ ι:Type*} [FT δ] [FT ι] (U:Mat δ ι RR):𝓔 U 4=∑ i,∑ j,U i j ^ 4 := by sorry
theorem normalized_quartic_variance_identity {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):squaredEntryVariance U=(FC δ:RR)/ (FC ι:RR)*(NQE U - 1):= by sorry
theorem normalizedQuarticEnergy_ge_one {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):1≤NQE U := by sorry
theorem framePowerSum_two_eq_rows {δ ι:Type*} [FT δ] [FT ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):𝓔 U 2=(FC δ:RR):= by sorry
theorem quartic_local_min_power_bound {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q 4) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):(1+2 / (FC ι:RR)^ k)*NQE U ^ k≤3 := by sorry
noncomputable def roundedSign (x:RR):RR := if x < 0 then -1 else 1
theorem roundedSign_is_sign (x:RR):roundedSign x=-1 ∨ roundedSign x=1 := by sorry
theorem roundedSign_distance (x a:RR):(x - a*roundedSign x)^ 2=(|x| - a)^ 2 := by sorry
theorem roundedSign_nearest (x a h:RR) (ha:0≤a) (hh:h=-1 ∨ h=1):(x - a*roundedSign x)^ 2≤(x - a*h)^ 2 := by sorry
theorem quartic_model_envelope_bound (k:ℕ) (hk:0<k):(3:RR)^ (1 / (k:RR))- 1≤2 / (k:RR):= by sorry
noncomputable def roundedFrameDistance {δ ι:Type*} [FT δ] [FT ι] (U:Matrix δ ι RR):RR := ∑ i,∑ j,(U i j - (1 / Real.sqrt (FC ι:RR))* roundedSign (U i j))^ 2
theorem roundedFrameDistance_le_variance {δ ι:Type*} [FT δ] [FT ι] [NE ι] (U:Mat δ ι RR):roundedFrameDistance U≤(FC ι:RR)*squaredEntryVariance U := by sorry
theorem normalized_roundedFrameDistance_bound {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1):roundedFrameDistance U / (FC δ:RR)≤NQE U - 1 := by sorry
theorem quartic_energy_root_bound {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hk:0<k) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q 4) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):NQE U≤(3 / (1+2 / (FC ι:RR)^ k))^ (1 / (k:RR)):= by sorry
noncomputable def signFrameDistance {δ ι:Type*} [FT δ] [FT ι] (U H:Matrix δ ι RR):RR := ∑ i,∑ j,(U i j - (1 / Real.sqrt (FC ι:RR))* H i j)^ 2
theorem roundedFrameDistance_isLeast {δ ι:Type*} [FT δ] [FT ι] (U:Mat δ ι RR):IsLeast {r:RR | ∃ H:Mat δ ι RR,(∀ i j,H i j=-1 ∨ H i j=1)∧r=signFrameDistance U H} (roundedFrameDistance U):= by sorry
theorem quartic_root_strict_envelope (n:RR) (hn:0<n) (k:ℕ) (hk:0<k):(3 / (1+2 / n ^ k):RR)^ (1 / (k:RR))<3 ^ (1 / (k:RR)):= by sorry
theorem quartic_local_min_distance_rate {δ ι:Type*} [FT δ] [NE δ] [FT ι] [NE ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (k:ℕ) (hk:0<k) (hmin:IsLocalMinOn (fun Q:Mat (Fin k→ δ) (Fin k→ ι) RR => 𝓔 Q 4) {Q | Q*Qᵀ=𝓣 U k*(𝓣 U k).transpose} (𝓣 U k)):1≤NQE U∧NQE U≤(3 / (1+2 / (FC ι:RR)^ k))^ (1 / (k:RR))∧NQE U<(3:RR)^ (1 / (k:RR))∧roundedFrameDistance U / (FC δ:RR)≤NQE U - 1∧roundedFrameDistance U / (FC δ:RR)<2 / (k:RR):= by sorry
open scoped Kronecker
theorem elementary_factored_ceiling_direction {ι:Type*}
  [FT ι] [NE ι] [DEq ι]
  (U:Mat ι ι RR) (p:RR) (hp:2<p)
  (hn:2≤FC ι) (hrow:∀ i,(∑ j,U i j ^ 2)=1)
  (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):
  let B := (EPow U (p-2)+EPow U p)/
   (((FC ι:RR)+1)*EPow U p)
  let k := 1+Nat.ceil (RLog (p-1)/ RLog (1/B))
  ∃ a b c d:ι,
   let Y:Mat ι ι RR := Matrix.single a b 1 - Matrix.single b a 1
   let Z:Mat ι ι RR := Matrix.single c d 1+Matrix.single d c 1
   (Y ⊗ₖ 𝓣 Z k)≠ 0 ∧
   (Y ⊗ₖ 𝓣 Z k).transpose=-(Y ⊗ₖ 𝓣 Z k)∧
   deriv (deriv (fun t:RR => EPow
    (REC (U ⊗ₖ 𝓣 U k) (Y ⊗ₖ 𝓣 Z k) t) p)) 0<0 := by sorry
theorem factored_ratio_range {ι:Type*} [FT ι] [NE ι] (U:Mat ι ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):0<(EPow U (p-2)+EPow U p)/ (((FC ι:RR)+1)*EPow U p)∧(EPow U (p-2)+EPow U p)/ (((FC ι:RR)+1)*EPow U p)<1 := by sorry
theorem factored_tensor_orthogonal {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (hU:U*Uᵀ=1) (k:ℕ):(U ⊗ₖ 𝓣 U k)*(U ⊗ₖ 𝓣 U k).transpose=1 := by sorry
theorem stationary_implies_symmetric_moment {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (p:RR) (hp:1<p) (hc:∀ V:Mat ι ι RR,Vᵀ=-V→ deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p) 0=0):(PMat U p).transpose=PMat U p := by sorry
theorem factored_tensor_stationary {ι:Type*} [FT ι] [DEq ι] (U:Mat ι ι RR) (p:RR) (hp:1<p) (hc:∀ V:Mat ι ι RR,Vᵀ=-V→ deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p) 0=0) (k:ℕ) (V:Mat (ι × (Fin k→ ι)) (ι × (Fin k→ ι)) RR) (hV:Vᵀ=-V):deriv (fun t:RR => 𝓔 ((U ⊗ₖ 𝓣 U k)*Exp (t • V)) p) 0=0 := by sorry
noncomputable def optimalOrthogonalEnergy (ι:Type*) [FT ι] [DEq ι] (p:RR):RR := sInf {r:RR | ∃ U:Matrix ι ι RR,U * Uᵀ = 1 ∧ r = framePowerSum U p}
theorem isCompact_orthogonal_frames (ι:Type*) [FT ι] [DEq ι]:IsCompact {U:Mat ι ι RR | U*Uᵀ=1} := by sorry
theorem exists_orthogonal_energy_minimizer (ι:Type*) [FT ι] [DEq ι] (p:RR) (hp:0≤p):∃ U:Mat ι ι RR,U*Uᵀ=1∧IsMinOn (fun Q:Mat ι ι RR => 𝓔 Q p) {Q | Q*Qᵀ=1} U := by sorry
theorem optimal_energy_strict_if_no_hadamard {ι:Type*} [FT ι] [NE ι] [DEq ι] (p:RR) (hp:2<p) (hH:¬ ∃ H:Mat ι ι RR,Matrix.IsHadamard H):∃ k:ℕ,0<k∧optimalOrthogonalEnergy (Fin k→ ι) p<optimalOrthogonalEnergy ι p ^ k := by sorry
theorem optimal_energy_all_powers_equality_iff_hadamard {ι:Type*} [FT ι] [NE ι] [DEq ι] (p:RR) (hp:2<p):(∀ k:ℕ,0<k→ optimalOrthogonalEnergy (Fin k→ ι) p=optimalOrthogonalEnergy ι p ^ k)↔ ∃ H:Mat ι ι RR,Matrix.IsHadamard H := by sorry
noncomputable def rectangularTangentEnergy {δ ι:Type*} [FT δ] [FT ι] (U:Matrix δ ι RR) (p:RR) (V:Matrix ι ι RR):RR := ∑ i,∑ j,|U i j| ^ (p-2)* (U * V) i j ^ 2
noncomputable def rectangularPowerMomentMatrix {δ ι:Type*} [FT δ] (U:Matrix δ ι RR) (p:RR):Matrix ι ι RR := Uᵀ * Matrix.of (fun i j => |U i j| ^ (p-2)* U i j)
theorem rectangular_ceiling_direction_nonzero_tangent {δ ι:Type*}
  [FT δ] [FT ι] [NE δ] [NE ι] [DEq δ] [DEq ι]
  (U:Mat δ ι RR) (p:RR) (hp:2<p)
  (hn:2≤FC ι) (hrow:∀ i,(∑ j,U i j ^ 2)=1)
  (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):
  let B := (𝓔 U (p-2)+𝓔 U p)/
   (((FC ι:RR)+1)*𝓔 U p)
  let k := 1+Nat.ceil (RLog (p-1)/ RLog (1/B))
  ∃ a b c d:ι,
   let Y:Mat ι ι RR := Matrix.single a b 1 - Matrix.single b a 1
   let Z:Mat ι ι RR := Matrix.single c d 1+Matrix.single d c 1
   (Y ⊗ₖ 𝓣 Z k)≠ 0 ∧
   (Y ⊗ₖ 𝓣 Z k).transpose=-(Y ⊗ₖ 𝓣 Z k)∧
   (U ⊗ₖ 𝓣 U k)*(Y ⊗ₖ 𝓣 Z k)≠ 0 ∧
   deriv (deriv (fun t:RR => 𝓔
    ((U ⊗ₖ 𝓣 U k)*Exp (t • (Y ⊗ₖ 𝓣 Z k))) p)) 0<0 := by sorry
theorem rectangular_factored_ratio_range {δ ι:Type*} [FT δ] [FT ι] [NE δ] [NE ι] (U:Mat δ ι RR) (p:RR) (hp:2<p) (hrow:∀ i,(∑ j,U i j ^ 2)=1) (hflat:¬ ∀ i j,U i j ^ 2=1 / (FC ι:RR)):0<(𝓔 U (p-2)+𝓔 U p)/ (((FC ι:RR)+1)*𝓔 U p)∧(𝓔 U (p-2)+𝓔 U p)/ (((FC ι:RR)+1)*𝓔 U p)<1 := by sorry
theorem rectangular_factored_tensor_orthogonal {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (hU:U*Uᵀ=1) (k:ℕ):(U ⊗ₖ 𝓣 U k)*(U ⊗ₖ 𝓣 U k).transpose=1 := by sorry
theorem rectangular_factored_tensor_stationary {δ ι:Type*} [FT δ] [FT ι] [DEq δ] [DEq ι] (U:Mat δ ι RR) (p:RR) (hp:1<p) (hc:∀ V:Mat ι ι RR,Vᵀ=-V→ deriv (fun t:RR => 𝓔 (U*Exp (t • V)) p) 0=0) (k:ℕ) (V:Mat (ι × (Fin k→ ι)) (ι × (Fin k→ ι)) RR) (hV:Vᵀ=-V):deriv (fun t:RR => 𝓔 ((U ⊗ₖ 𝓣 U k)*Exp (t • V)) p) 0=0 := by sorry
theorem flat_frame_scales_to_partial_hadamard {δ ι:Type*} [FT δ] [FT ι] [NE ι] [DEq δ] (U:Mat δ ι RR) (hU:U*Uᵀ=1) (hf:∀ i j,U i j ^ 2=1 / (FC ι:RR)):(∀ i j,(RSqrt (FC ι:RR)• U) i j=1 ∨ (RSqrt (FC ι:RR)• U) i j=-1)∧(RSqrt (FC ι:RR)• U)*(RSqrt (FC ι:RR)• U).transpose=(FC ι:RR)• (1:Mat δ δ RR):= by sorry
theorem reflection_tensor_strict_local_minimum {ι:Type*} [FT ι] [NE ι] [DEq ι] (B:Mat ι ι RR) (hB:B*Bᵀ=1) (hf:∀ i j,B i j ^ 2=1 / (FC ι:RR)):∀ᶠ Q:Mat (Fin 5 × ι) (Fin 5 × ι) RR in 𝓝 (reflection5 ⊗ₖ B),Q*Qᵀ=1→ Q ≠ reflection5 ⊗ₖ B→ 𝓔 (reflection5 ⊗ₖ B) 4<𝓔 Q 4 := by sorry
theorem reflection_tensor_quartic_energy {ι:Type*} [FT ι] [NE ι] (B:Mat ι ι RR) (hf:∀ i j,B i j ^ 2=1 / (FC ι:RR)):𝓔 (reflection5 ⊗ₖ B) 4=29/25 := by sorry
theorem reflection_tensor_quartic_hessian_bound {ι:Type*} [FT ι] [NE ι] [DEq ι] (B:Mat ι ι RR) (hB:B*Bᵀ=1) (hf:∀ i j,B i j ^ 2=1 / (FC ι:RR)) (X:Mat (Fin 5 × ι) (Fin 5 × ι) RR) (hX:Xᵀ=-X):4 / (5*(FC ι:RR))*(∑ i,∑ j,X i j ^ 2)≤deriv (deriv (fun t:RR => 𝓔 ((reflection5 ⊗ₖ B)*Exp (t • X)) 4)) 0 := by sorry
theorem normalized_hadamard_is_flat_orthogonal {ι:Type*}
  [FT ι] [NE ι] [DEq ι]
  (H:Mat ι ι RR) (hH:Matrix.IsHadamard H):
  let B := (1 / RSqrt (FC ι:RR))• H
  B*Bᵀ=1∧∀ i j,B i j ^ 2=1 / (FC ι:RR):= by sorry
theorem exists_nonglobal_reflection_trap (a:ℕ):∃ B:Mat (Fin (4*2^a)) (Fin (4*2^a)) RR,B*Bᵀ=1∧(∀ i j,B i j ^ 2=1 / (FC (Fin (4*2^a)):RR))∧𝓔 (reflection5 ⊗ₖ B) 4=29/25∧(∀ᶠ Q:Mat (Fin 5 × Fin (4*2^a)) (Fin 5 × Fin (4*2^a)) RR in 𝓝 (reflection5 ⊗ₖ B),Q*Qᵀ=1→ Q ≠ reflection5 ⊗ₖ B→ 𝓔 (reflection5 ⊗ₖ B) 4<𝓔 Q 4)∧∃ Q:Mat (Fin 5 × Fin (4*2^a)) (Fin 5 × Fin (4*2^a)) RR,Q*Qᵀ=1∧𝓔 Q 4=1∧𝓔 Q 4<𝓔 (reflection5 ⊗ₖ B) 4 := by sorry
noncomputable def reflection7:Matrix (Fin 7) (Fin 7) RR := fun i j => 2/7 - if i=j then 1 else 0
noncomputable def triangle7:Matrix (Fin 7) (Fin 7) RR := fun i j => (if (i=0 ∧ j=1)∨ (i=1 ∧ j=2)∨ (i=2 ∧ j=0) then 1 else 0)- (if (j=0 ∧ i=1)∨ (j=1 ∧ i=2)∨ (j=2 ∧ i=0) then 1 else 0)
theorem exists_order28_coordinate_saddle :
  ∃ B:Mat (Fin 4) (Fin 4) RR,
   B*Bᵀ=1∧(∀ i j,B i j ^ 2=1/4)∧
   let U := reflection7 ⊗ₖ B
   let X := triangle7 ⊗ₖ (1:Mat (Fin 4) (Fin 4) RR)
   U*Uᵀ=1 ∧
   (∀ V:Mat (Fin 7 × Fin 4) (Fin 7 × Fin 4) RR,Vᵀ=-V →
    deriv (fun t:RR => 𝓔 (U*Exp (t • V)) 4) 0=0)∧
   (∀ a b:Fin 7 × Fin 4,a ≠ b →
    let c := deriv (deriv (fun t:RR => 𝓔
     (U*Exp (t • (Matrix.single a b 1 - Matrix.single b a 1))) 4)) 0
    0<c∧c=if a.1=b.1 then 412/343 else 34/343)∧
   X ≠ 0∧Xᵀ=-X∧U*X ≠ 0 ∧
   deriv (deriv (fun t:RR => 𝓔 (U*Exp (t • X)) 4)) 0=-24/7 := by sorry
noncomputable def reflectionCoefficient (p:RR):RR := (3/5:RR)^ (p-1)+ (2/5:RR)^ (p-1)
noncomputable def reflectionRankCoefficient (p:RR):RR := (2 * (3/5:RR)^ (p-1)- 3 * (2/5:RR)^ (p-1))/ 5
noncomputable def reflectionRatio (p:RR):RR := (3/5:RR)*(3/2:RR)^(p-2)+2/5
noncomputable def reflectionHessianCoefficient (p:RR) (k:ℕ):RR := p*((p-1)*(2/5:RR)^((k:RR)*(p-2))-reflectionCoefficient p^k)
noncomputable def reflectionPowerCurvature (p:RR) (k:ℕ) (X:Mat (Fin k → Fin 5) (Fin k → Fin 5) RR):RR := deriv (deriv (fun t:RR => 𝓔 (𝓣 reflection5 k * Exp (t • X)) p)) 0
local notation "RPC" => reflectionPowerCurvature

theorem reflection5_exact_threshold (p:RR) (hp:2<p) (k:ℕ) (hk:0<k):IsLeast {r:RR | ∃ X:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧r=RPC p k X/(∑ i,∑ j,X i j^2)} (reflectionHessianCoefficient p k)∧(reflectionRatio p^k<p-1→ ∀ᶠ Q:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR in 𝓝 (𝓣 reflection5 k),Q*Qᵀ=1→ Q ≠ 𝓣 reflection5 k→ 𝓔 (𝓣 reflection5 k) p<𝓔 Q p)∧(reflectionRatio p^k=p-1→ (∀ X:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR,Xᵀ=-X→ 0≤RPC p k X)∧∃ X:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧RPC p k X=0)∧((∃ X:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧RPC p k X<0)↔ p-1<reflectionRatio p^k)∧((∃ X:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧RPC p k X<0)↔ Nat.floor (RLog (p-1)/RLog (reflectionRatio p))+1≤k):= by sorry
theorem reflection_activation_examples:(∀ k:ℕ,0<k→ k≤2→ ∀ᶠ Q:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR in 𝓝 (𝓣 reflection5 k),Q*Qᵀ=1→ Q ≠ 𝓣 reflection5 k→ 𝓔 (𝓣 reflection5 k) 3<𝓔 Q 3)∧(∃ X:Mat (Fin 3→ Fin 5) (Fin 3→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧RPC 3 3 X<0)∧(∀ k:ℕ,0<k→ k≤4→ ∀ᶠ Q:Mat (Fin k→ Fin 5) (Fin k→ Fin 5) RR in 𝓝 (𝓣 reflection5 k),Q*Qᵀ=1→ Q ≠ 𝓣 reflection5 k→ 𝓔 (𝓣 reflection5 k) (201/100)<𝓔 Q (201/100))∧(∃ X:Mat (Fin 5→ Fin 5) (Fin 5→ Fin 5) RR,X ≠ 0∧Xᵀ=-X∧RPC (201/100) 5 X<0):= by sorry
theorem tracefree_activation {ι:Type*}
  [FT ι] [NE ι] [DEq ι]
  (U:Mat ι ι RR) (p:RR) (hp:2<p)
  (hn:2≤FC ι) (hrow:∀ i,(∑ j,U i j^2)=1)
  (hflat:¬ ∀ i j,U i j^2=1/(FC ι:RR)):
  let n:RR := FC ι
  let q := EPow U p
  let r := EPow U (p-2)
  let b0 := (n*r+(n-2)*q)/((n+2)*(n-1)*q)
  ∃ Y Z:Mat ι ι RR,
   Yᵀ=-Y∧Zᵀ=Z∧Z.trace=0 ∧
   0<TCon (PMat U p) Y ∧
   0<TCon (PMat U p) Z ∧
   TEn U p Y / TCon (PMat U p) Y ≤
    (r-q)/((n-1)*q)∧(r-q)/((n-1)*q)<1 ∧
   TEn U p Z / TCon (PMat U p) Z≤b0 ∧
   0<b0∧b0<(r+q)/((n+1)*q)∧(r+q)/((n+1)*q)<1 ∧
   (∀ k:ℕ,(p-1)*
    (TEn U p Y / TCon (PMat U p) Y)*
    (TEn U p Z / TCon (PMat U p) Z)^k<1 →
    (Y ⊗ₖ 𝓣 Z k)≠ 0 ∧
    (Y ⊗ₖ 𝓣 Z k).transpose=-(Y ⊗ₖ 𝓣 Z k)∧
    deriv (deriv (fun t:RR => EPow
     (REC (U ⊗ₖ 𝓣 U k) (Y ⊗ₖ 𝓣 Z k) t) p)) 0<0)∧
   (let k := 1+Nat.ceil (RLog (p-1)/RLog (1/b0))
   (Y ⊗ₖ 𝓣 Z k)≠ 0 ∧
   deriv (deriv (fun t:RR => EPow
    (REC (U ⊗ₖ 𝓣 U k) (Y ⊗ₖ 𝓣 Z k) t) p)) 0<0):= by sorry
noncomputable def partialTraceSecond {ι κ:Type*} [FT κ]
  (X:Matrix (ι × κ) (ι × κ) RR):Matrix ι ι RR :=
 fun i j => ∑ a,X (i,a) (j,a)
noncomputable def partialTraceFirst {ι κ:Type*} [FT ι]
  (X:Matrix (ι × κ) (ι × κ) RR):Matrix κ κ RR :=
 fun a b => ∑ i,X (i,a) (i,b)
noncomputable def familyTensor {ι σ:Type*} [FT σ]
  (M:σ → Matrix ι ι RR):Matrix (σ → ι) (σ → ι) RR :=
 fun i j => ∏ a,M a (i a) (j a)
noncomputable def factorInsertion {ι σ:Type*}
  [FT σ] [DEq σ] [DEq ι]
  (a:σ) (A:Matrix ι ι RR):Matrix (σ → ι) (σ → ι) RR :=
 familyTensor (fun b => if b = a then A else 1)
theorem interaction_only_descent {ι:Type*} [FT ι] [DEq ι]
  (U Y Z:Mat ι ι RR) (hU:U*Uᵀ=1)
  (hY:Yᵀ=-Y) (hZ:Z.trace=0) (k:ℕ) (hk:0<k):
  partialTraceSecond (Y ⊗ₖ 𝓣 Z k)=0 ∧
  partialTraceFirst (Y ⊗ₖ 𝓣 Z k)=0 ∧
  (∀ (κ τ:Type) [FT τ] (e:(Fin k→ ι)≃ (κ × τ)),
   partialTraceSecond (Matrix.reindex e e
    (partialTraceFirst (Y ⊗ₖ 𝓣 Z k)))=0)∧
  (∀ (A:Mat ι ι RR) (B:Fin k→ Mat ι ι RR),
   let L := (A ⊗ₖ 1)+(1 ⊗ₖ ∑ a,factorInsertion a (B a))
   ((Y ⊗ₖ 𝓣 Z k).transpose*L).trace=0 ∧
   (((U ⊗ₖ 𝓣 U k)*(Y ⊗ₖ 𝓣 Z k)).transpose *
    ((U ⊗ₖ 𝓣 U k)*L)).trace=0 ∧
   ∀ i j:ι × (Fin k→ ι),
    HasDerivAt (fun t:RR =>
     (REC U A t ⊗ₖ
      familyTensor (fun a => REC U (B a) t):
      Mat (ι × (Fin k→ ι)) (ι × (Fin k→ ι)) RR) i j)
     (((U ⊗ₖ 𝓣 U k)*L :
      Mat (ι × (Fin k→ ι)) (ι × (Fin k→ ι)) RR) i j) 0):= by sorry
theorem subpolynomial_gap_envelope (D ε :RR) (hD :0 < D) (hε :0 < ε):
  ∀ᶠ n :ℕ in Filter.atTop,
   RExp (D*(RLog (n :RR)/RLog (RLog (n :RR))))< (n :RR)^ε := by sorry
noncomputable def euclideanOperatorCondition {E:Type*}
  [NACG E] [NormedSpace RR E] (T:E →L[RR] E):ENNReal := by
 classical
 exact if h:∃ L:E ≃L[RR] E,L.toContinuousLinearMap = T then
  ENNReal.ofReal (‖T‖*‖(Classical.choose h).symm.toContinuousLinearMap‖)
 else ⊤
noncomputable def realSpectralCondition {ι:Type*} [FT ι] [DEq ι]
  (A:Matrix ι ι RR):ENNReal :=
 euclideanOperatorCondition (Matrix.toEuclideanLin A).toContinuousLinearMap
theorem euclideanOperatorCondition_of_equiv {E :Type*}
  [NACG E] [NormedSpace RR E] (L :E ≃L[RR] E):
  euclideanOperatorCondition L.toContinuousLinearMap =
   ENNReal.ofReal (‖L.toContinuousLinearMap‖*‖L.symm.toContinuousLinearMap‖):= by sorry
theorem real_sign_condition_threshold (n :ℕ) (hn :2 < n) (heven :Even n)
  (A :Matrix (Fin n) (Fin n) RR) (ha :∀ i j,A i j = 1 ∨ A i j = -1)
  (hnot :¬ A.IsHadamard):
  ENNReal.ofReal (RSqrt (((n :RR)+2)/((n :RR)-2)))≤ realSpectralCondition A := by sorry
theorem realSpectralCondition_of_det_zero {ι :Type*} [FT ι] [DEq ι]
  (A :Matrix ι ι RR) (hA :A.det = 0):realSpectralCondition A = ⊤ := by sorry
noncomputable def quantitativeGapEnvelope (D:RR) (n:ℕ):RR :=
 Real.exp (D*(Real.log (n:RR)/Real.log (Real.log (n:RR))))
local notation "QGE" => quantitativeGapEnvelope

theorem quantitative_flat_orthogonal_bound :
  ∃ D :RR,0 < D∧∃ N :ℕ,∀ n :ℕ,N ≤ n →
   0 < RSqrt n-QGE D n ∧
   ∃ Q :Mat (Fin n) (Fin n) RR,Q*Qᵀ = 1 ∧
    (∀ i j,|Q i j| ≤ 1/(RSqrt n-QGE D n))∧
    (∀ i j,|Q i j| ≤ (1/RSqrt n)*
     (1+2*QGE D n/RSqrt n)):= by sorry
theorem quantitative_flat_relative_error_isBigO (D :RR):
  Asymptotics.IsBigOWith 2 Filter.atTop
   (fun n :ℕ => 2*QGE D n/RSqrt n)
   (fun n :ℕ => QGE D n/RSqrt n):= by sorry
theorem eventually_logarithm_factor_absorbed (K ε :RR) (hK :0 < K) (hε :0 < ε):
  ∀ᶠ n :ℕ in Filter.atTop,K*(RLog (n :RR)+1)≤
   RExp (ε*(RLog (n :RR)/RLog (RLog (n :RR)))):= by sorry
theorem quantitative_conditioning_endpoint :
  ∃ E :RR,0 < E∧∃ N :ℕ,∀ n :ℕ,N ≤ n →
   ∃ A :Matrix (Fin n) (Fin n) RR,(∀ i j,A i j = 1 ∨ A i j = -1)∧
    matrixConditionNumber A ≤ ENNReal.ofReal
     (1+(n :RR)^(-1/4 :RR)*QGE E n):= by sorry
theorem quantitative_optimal_conditioning_endpoint :
  ∃ E :RR,0 < E∧∃ N :ℕ,∀ n :ℕ,N ≤ n →
   optimalConditionNumber n ≤ ENNReal.ofReal
    (1+(n :RR)^(-1/4 :RR)*QGE E n):= by sorry
theorem conditioning_endpoint_scale_eq_rpow (E :RR) (n :ℕ) (hn :0 < n):
  (n :RR)^(-1/4 :RR)*QGE E n =
   (n :RR)^(-1/4+E/RLog (RLog (n :RR)):RR):= by sorry
theorem conditioning_endpoint_exponent_isBigO (E :RR):
  Asymptotics.IsBigOWith |E| Filter.atTop
   (fun n :ℕ => E/RLog (RLog (n :RR)))
   (fun n :ℕ => 1/RLog (RLog (n :RR))):= by sorry
noncomputable def normalizedMaximalDeterminant (n:ℕ):RR :=
 sSup (Set.range (fun A:HadamardMultibase.SignMatrix n =>
  |A.val.det|/(n:RR)^((n:RR)/2)))
local notation "NMD" => normalizedMaximalDeterminant

theorem normalizedMaximalDeterminant_attained (n:ℕ):
  ∃ A:HadamardMultibase.SignMatrix n,NMD n =
   |A.val.det|/(n:RR)^((n:RR)/2):= by sorry
theorem quantitative_determinant_deficit :
  ∃ E:RR,0 < E ∧ ∃ N:ℕ,∀ n:ℕ,N ≤ n →
   RExp (-QGE E n)≤ NMD n ∧
   NMD n ≤ 1 := by sorry
theorem quantitative_log_determinant_deficit :
  ∃ E:RR,0 < E ∧ ∃ N:ℕ,∀ n:ℕ,N ≤ n →
   0 < NMD n ∧
   0 ≤ -RLog (NMD n)∧
   -RLog (NMD n)≤ QGE E n := by sorry
theorem subpolynomial_log_determinant_deficit (ε:RR) (hε:0 < ε):
  ∀ᶠ n:ℕ in Filter.atTop,
   0 ≤ -RLog (NMD n)∧
   -RLog (NMD n)≤ (n:RR)^ε := by sorry
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable def orthogonalPolarFactor {ι:Type*} [FT ι] [DEq ι]
  (A:Matrix ι ι RR):Matrix ι ι RR := A * (CFC.sqrt (Aᵀ * A))⁻¹
theorem orthogonalPolarFactor_of_posDef {ι:Type*} [FT ι] [DEq ι]
  (A:Matrix ι ι RR) (hA:A.PosDef):orthogonalPolarFactor A = 1 := by sorry
theorem tensor_oneFactor_polar_stationary {ι:Type*}
  [FT ι] [DEq ι] [NE ι]
  (Y Z:Matrix ι ι RR) (hY:Yᵀ = -Y) (hZ:Z.IsHermitian)
  (e:ι ≃ ι) (he:∀ i,hZ.eigenvalues (e i)= -hZ.eigenvalues i)
  (r:ℕ):
  ∀ᶠ t in nhds (0:RR),
   let E := NormedSpace.exp (t • (Y ⊗ₖ frameTensorPower Z (r+1)))
   let c:RR := ((FC ι:RR)^(r+1))⁻¹
   (c • partialTraceSecond E).PosDef ∧
   orthogonalPolarFactor (c • partialTraceSecond E)= 1 ∧
   (∀ U:Matrix ι ι RR,U * orthogonalPolarFactor (c • partialTraceSecond E)= U)∧
   ∀ f:(Fin (r+1)→ ι)≃ ι × (Fin r → ι),
    let A := c • partialTraceSecond (Matrix.reindex f f (partialTraceFirst E))
    A.PosDef ∧ orthogonalPolarFactor A = 1 ∧
    ∀ U:Matrix ι ι RR,U * orthogonalPolarFactor A = U := by sorry
theorem orthogonalPolarFactor_decomposition {ι:Type*} [FT ι] [DEq ι]
  (A:Matrix ι ι RR) (hA:IsUnit A.det):
  let S := CFC.sqrt (A.transpose * A)
  S.PosDef ∧ orthogonalPolarFactor A * S = A ∧
   (orthogonalPolarFactor A).transpose * orthogonalPolarFactor A = 1 := by sorry
theorem cycle5_partialTrace_polar_stationary :
  ∀ᶠ t in nhds (0 : RR),
   let E := Exp (t • (triangle5 ⊗ₖ cycle5))
   let A := (1/5 : RR)• partialTraceSecond E
   let B := (1/5 : RR)• partialTraceFirst E
   A.PosDef ∧ B.PosDef ∧ orthogonalPolarFactor A = 1 ∧
    orthogonalPolarFactor B = 1 ∧
    reflection5 * orthogonalPolarFactor A = reflection5 ∧
    reflection5 * orthogonalPolarFactor B = reflection5 := by sorry
theorem reflection5_cycle_curvature :
  deriv (deriv (fun t : RR => 𝓔 ((reflection5 ⊗ₖ reflection5)*
   Exp (t • (triangle5 ⊗ₖ cycle5))) 4)) 0 = -192/625 := by sorry
theorem reflection5_cycle_strict_decrease :
  ∀ᶠ t in nhds (0 : RR),t ≠ 0 →
   𝓔 ((reflection5 ⊗ₖ reflection5)*
    Exp (t • (triangle5 ⊗ₖ cycle5))) 4 <
   𝓔 (reflection5 ⊗ₖ reflection5) 4 := by sorry
theorem reflection5_seed_strict_local_minimum :
  ∀ᶠ Q : Mat (Fin 5) (Fin 5) RR in nhds reflection5,
   Q*Q.transpose=1 → Q ≠ reflection5 → 𝓔 reflection5 4 < 𝓔 Q 4 := by sorry
noncomputable def independentTensor {σ ι : Type*} [Fintype σ]
  (V : σ → Matrix ι ι RR): Matrix (σ → ι) (σ → ι) RR :=
 fun a b => ∏ r,V r (a r) (b r)

theorem independentTensor_energy {σ ι : Type*} [FT σ] [DEq σ] [FT ι]
  (V : σ → Mat ι ι RR) (p : RR):
  𝓔 (independentTensor V) p = ∏ r,𝓔 (V r) p := by sorry
theorem independentTensor_parameter_local_minimum {σ ι : Type*}
  [FT σ] [DEq σ] [FT ι] [DEq ι]
  (U : Mat ι ι RR) (p : RR) (hU : U*U.transpose=1)
  (hmin : IsLocalMinOn (fun Q : Mat ι ι RR => 𝓔 Q p)
   {Q | Q*Q.transpose=1} U):
  IsLocalMinOn (fun V : σ → Mat ι ι RR => 𝓔 (independentTensor V) p)
   {V | ∀ r,(V r)*(V r).transpose=1} (fun _ => U):= by sorry
theorem stationary_product_second_derivative {σ : Type*} [FT σ] [DEq σ]
  (g g' : σ → RR → RR) (g'' : σ → RR) (q : RR)
  (hg : ∀ r t,HasDerivAt (g r) (g' r t) t)
  (hgg : ∀ r,HasDerivAt (g' r) (g'' r) 0)
  (hzero : ∀ r,g' r 0 = 0) (hval : ∀ r,g r 0 = q):
  deriv (deriv (fun t : RR => ∏ r,g r t)) 0 =
   q^(FC σ-1)* ∑ r,g'' r := by sorry
theorem real_exponential_energy_derivative_all {ι : Type*} [FT ι] [DEq ι]
  (U A : Mat ι ι RR) (p : RR) (hp : 1 < p) (t : RR):
  HasDerivAt (fun s : RR => 𝓔 (REC U A s) p)
   (p * ∑ i,∑ j,|REC U A t i j|^(p-2)*
    REC U A t i j * (REC U A t * A) i j) t := by sorry
theorem independent_tensor_energy_second_derivative {σ ι : Type*}
  [FT σ] [DEq σ] [FT ι] [DEq ι]
  (U : Mat ι ι RR) (A : σ → Mat ι ι RR) (p : RR) (hp : 2 < p)
  (hA : ∀ r,(A r).transpose = -A r)
  (hM : (PMat U p).transpose = PMat U p):
  deriv (deriv (fun t : RR => 𝓔
   (independentTensor (fun r => REC U (A r) t)) p)) 0 =
   𝓔 U p^(FC σ-1)*
    ∑ r,p*((p-1)*TEn U p (A r)-TCon (PMat U p) (A r)):= by sorry
section NearestChart
variable {E H:Type*} [NACG E] [IPS RR E]
 [CompleteSpace E] [NACG H] [IPS RR H] [CompleteSpace H]
theorem exists_smooth_local_nearest_chart_map [FiniteDimensional RR E]
  (f:E → H) (x:E) (hf:ContDiffAt RR 3 f x)
  (hinj:Function.Injective (fderiv RR f x)):
  ∃ ψ:H → E,ψ (f x)= x ∧ ContDiffAt RR 2 ψ (f x)∧
   HasFDerivAt ψ
    (((fderiv RR f x).adjoint ∘L fderiv RR f x).inverse ∘L (fderiv RR f x).adjoint)
    (f x)∧ ∃ ε:RR,0 < ε ∧ ∀ᶠ W in nhds (f x),
     ψ W ∈ Metric.ball x ε ∧ ∀ a ∈ Metric.ball x ε,a ≠ ψ W →
      ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by sorry
end NearestChart
section VectorTaylor
variable {E:Type*} [NACG E] [NormedSpace RR E]
theorem stationary_twice_smooth_curve_quadratic_bound (g:RR → E)
  (hg:ContDiffAt RR 2 g 0) (hd:deriv g 0 = 0):
  (fun t:RR => g t-g 0)=O[nhds 0] (fun t:RR => t^2):= by sorry
end VectorTaylor
open scoped Matrix.Norms.Operator
noncomputable def orthogonalCayley {ι:Type*} [FT ι] [DEq ι]
  (A:Mat ι ι RR):Mat ι ι RR := (1+A)*(1-A)⁻¹
noncomputable section CoherentMatrixCalculus
variable {ι:Type*} [FT ι] [DEq ι]
local instance (priority := 3000) cayleyOpAddCommGroup:AddCommGroup (Mat ι ι RR):=
 Matrix.linftyOpNormedRing.toAddCommGroup
local instance (priority := 3000) cayleyOpModule:Module RR (Mat ι ι RR):=
 (NormedAlgebra.toNormedSpace (Mat ι ι RR)).toModule
local instance (priority := 3000) cayleyOpTopology:TopologicalSpace (Mat ι ι RR):=
 Matrix.linftyOpNormedRing.toUniformSpace.toTopologicalSpace
theorem orthogonalCayley_hasFDerivAt_zero {ι:Type*} [FT ι] [DEq ι]:
  HasFDerivAt (orthogonalCayley:Mat ι ι RR → Mat ι ι RR)
   (ContinuousLinearMap.id RR (Mat ι ι RR)+ ContinuousLinearMap.id RR (Mat ι ι RR)) 0 := by sorry
end CoherentMatrixCalculus

section ProjectionSupport
variable {E H:Type*} [NACG E] [IPS RR E]
 [CompleteSpace E] [FiniteDimensional RR E]
 [NACG H] [IPS RR H] [CompleteSpace H]
theorem exists_nearest_projection_energy_quartic_bound (f : E → H) (x : E)
  (hf : ContDiffAt RR 3 f x) (hinj : Function.Injective (fderiv RR f x))
  (q : E → RR) (hq : ContDiffAt RR 2 q x) (hqmin : IsLocalMin q x)
  (w : RR → H) (v : H) (hw : ContDiffAt RR 2 w 0)
  (hwzero : w 0=f x) (hwd : HasDerivAt w v 0)
  (hv : (fderiv RR f x).adjoint v=0):
  ∃ ψ : H → E,ψ (f x)=x ∧ ContDiffAt RR 2 ψ (f x)∧
   (fun t : RR => ψ (w t)-x)=O[nhds 0] (fun t : RR => t^2)∧
   (fun t : RR => q (ψ (w t))-q x)=O[nhds 0] (fun t : RR => t^4)∧
   (∀ᶠ t in nhds (0 : RR),q x ≤ q (ψ (w t)))∧
   ∃ ε : RR,0 < ε ∧ ∀ᶠ W in nhds (f x),
    ψ W ∈ Metric.ball x ε ∧ ∀ a ∈ Metric.ball x ε,a ≠ ψ W →
     ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by sorry
theorem abs_rpow_contDiff_two (p : RR) (hp : 2 < p):
  ContDiff RR 2 (fun x : RR => |x|^p):= by sorry
end ProjectionSupport
theorem sum_factorInsertion_skew_injective {ι σ : Type*}
  [FT ι] [DEq ι] [NE ι] [FT σ] [DEq σ]
  (A : σ → Mat ι ι RR) (hA : ∀ r,(A r).transpose = -A r)
  (hzero : (∑ r,factorInsertion r (A r))=0): ∀ r,A r=0 := by sorry

local instance (priority := 3000) productTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

abbrev ProductSkewParameters (ι σ : Type*) [FT ι]:=
 PiLp 2 (fun _ : σ => frobeniusParitySpace ι (-1))
noncomputable def skewSpaceMatrixCLM {ι : Type*} [FT ι] [DEq ι] :
    frobeniusParitySpace ι (-1) →L[RR] Matrix ι ι RR :=
  ({ toFun := fun v i j => v.val (i,j)
     map_add' := by intro v w; ext i j; rfl
     map_smul' := by intro r v; ext i j; rfl } :
    frobeniusParitySpace ι (-1) →ₗ[RR] Matrix ι ι RR).toContinuousLinearMap

noncomputable def factorSkewCLM {ι σ : Type*} [FT ι] [DEq ι] [FT σ]
  (r : σ): ProductSkewParameters ι σ →L[RR] Matrix ι ι RR :=
 skewSpaceMatrixCLM ∘L PiLp.proj 2 (fun _ : σ => frobeniusParitySpace ι (-1)) r
noncomputable def matrixAsFrobeniusCLM {ι : Type*} [FT ι] [DEq ι] :
    Matrix ι ι RR →L[RR] EuclideanSpace RR (ι × ι) :=
  ({ toFun := fun A => WithLp.toLp 2 (fun p => A p.1 p.2)
     map_add' := by intro A B; ext p; rfl
     map_smul' := by intro r A; ext p; rfl } :
    Matrix ι ι RR →ₗ[RR] EuclideanSpace RR (ι × ι)).toContinuousLinearMap

noncomputable def productCayleyMatrix {ι σ : Type*}
  [FT ι] [DEq ι] [FT σ]
  (U : Matrix ι ι RR) (v : ProductSkewParameters ι σ): Matrix (σ → ι) (σ → ι) RR :=
 familyTensor (fun r => U*orthogonalCayley (factorSkewCLM r v))
noncomputable def productCayleyEmbedding {ι σ : Type*}
  [FT ι] [DEq ι] [FT σ] [DEq σ]
  (U : Matrix ι ι RR) (v : ProductSkewParameters ι σ): EuclideanSpace RR ((σ → ι)× (σ → ι)):=
 matrixAsFrobeniusCLM (productCayleyMatrix U v)
attribute [-instance] productTwoAtLeastTwo
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
theorem full_product_projection_loses_quadratic_gain {ι : Type*}
    [FT ι] [DEq ι] [NE ι]
    (U Y Z : Mat ι ι RR) (p : RR) (hp : 2<p) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Mat ι ι RR => 𝓔 Q p)
      {Q | Q*Q.transpose=1} U)
    (hY : Y.transpose= -Y) (hZ : Z.transpose=Z) (htr : Z.trace=0) (k : ℕ) (hk : 0<k)
    (hneg : deriv (deriv (fun t : RR => 𝓔
      (REC (U ⊗ₖ frameTensorPower U k) (Y ⊗ₖ frameTensorPower Z k) t) p)) 0<0) :
    let e := Equiv.piOptionEquivProd (β := fun _ : Option (Fin k) => ι)
    let X := Matrix.reindex e.symm e.symm (Y ⊗ₖ frameTensorPower Z k)
    let B := familyTensor (fun _ : Option (Fin k) => U)
    let z := matrixAsFrobeniusCLM B
    let w := fun t : RR => matrixAsFrobeniusCLM (REC B X t)
    let M := Set.range (fun V : Option (Fin k) → unitary (Mat ι ι RR) =>
      matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val)))
    let g := fun W : EuclideanSpace RR ((Option (Fin k) → ι) × (Option (Fin k) → ι)) => ∑ ij,|W ij|^p
    ∃ (P : EuclideanSpace RR ((Option (Fin k) → ι) × (Option (Fin k) → ι)) →
        EuclideanSpace RR ((Option (Fin k) → ι) × (Option (Fin k) → ι))) (c : RR),
      0<c ∧ P z=z ∧ ContDiffAt RR 2 P z ∧ IsLocalMinOn g M z ∧
      (∀ᶠ W in nhds z,P W ∈ M ∧
        ∀ A ∈ M,A ≠ P W → ‖P W-W‖^2 < ‖A-W‖^2) ∧
      (fun t : RR => g (w t)-((𝓔 U p)^(k+1)-c*t^2))=o[nhds 0] (fun t : RR => t^2) ∧
      (fun t : RR => g (P (w t))-(𝓔 U p)^(k+1))=O[nhds 0] (fun t : RR => t^4) ∧
      (∀ᶠ t in nhds (0 : RR),(𝓔 U p)^(k+1) ≤ g (P (w t))) := by sorry

theorem independent_tensor_full_image_local_minimum {ι σ : Type*}
    [FT ι] [DEq ι] [NE ι] [FT σ] [DEq σ]
    (U : Mat ι ι RR) (p : RR) (hU : U*U.transpose=1)
    (hmin : IsLocalMinOn (fun Q : Mat ι ι RR => 𝓔 Q p)
      {Q | Q*Q.transpose=1} U) :
    IsLocalMinOn (fun W : EuclideanSpace RR ((σ → ι) × (σ → ι)) => ∑ ij,|W ij|^p)
      (Set.range (fun V : σ → unitary (Mat ι ι RR) =>
        matrixAsFrobeniusCLM (familyTensor (fun r => (V r).val))))
      (matrixAsFrobeniusCLM (familyTensor (fun _ : σ => U))) := by sorry


end
end TensorStability
