/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import TensorStability.NearestPoint
public import Mathlib.Topology.Maps.Basic
@[expose] public section
namespace TensorStability
open Filter Set
open scoped Topology
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_embedded_local_nearest_chart (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ (ψ : H → E) (s : Set E), IsOpen s ∧ x ∈ s ∧
      Topology.IsEmbedding (fun a : s => f a.val) ∧
      ψ (f x)=x ∧ ContDiffAt ℝ 2 ψ (f x) ∧ (∀ a ∈ s,ψ (f a)=a) ∧
      ∀ᶠ W in nhds (f x), ψ W ∈ s ∧ ∀ a ∈ s,a ≠ ψ W →
        ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by
  obtain ⟨ψ,hbase,hψc,hψd,ε,hε,hmin⟩ := exists_smooth_local_nearest_chart_map f x hf hinj
  have hleft : ∀ᶠ a in nhds x,ψ (f a)=a := by
    filter_upwards [hf.continuousAt.tendsto.eventually hmin,Metric.ball_mem_nhds x hε] with a ha hab
    by_contra hn
    have hlt := ha.2 a hab (Ne.symm hn)
    have hbad : ‖f (ψ (f a))-f a‖^2<0 := by simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2≠0)] using hlt
    exact (not_lt_of_ge (sq_nonneg _)) hbad
  have hψnear : ∀ᶠ W in nhds (f x),ContinuousAt ψ W :=
    (hψc.eventually (by norm_num)).mono (fun W h => h.continuousAt)
  obtain ⟨r,hr,hA⟩ := Metric.mem_nhds_iff.mp hψnear
  let A := Metric.ball (f x) r
  have hfnear : ∀ᶠ a in nhds x,ContinuousAt f a :=
    (hf.eventually (by norm_num)).mono (fun a h => h.continuousAt)
  have hfa : ∀ᶠ a in nhds x,f a ∈ A := hf.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp
    (hleft.and (hfa.and (hfnear.and (Metric.ball_mem_nhds x hε))))
  let B := Metric.ball x δ
  have hfB : ContinuousOn f B := fun a ha => ((hB ha).2.2.1).continuousWithinAt
  have hψA : ContinuousOn ψ A := fun W hW => (hA hW).continuousWithinAt
  let F : B → A := fun a => ⟨f a.val,(hB a.property).2.1⟩
  have hF : Continuous F := hfB.domRestrict.codRestrict _
  have hG : Continuous (fun W : A => ψ W.val) := hψA.domRestrict
  have hGF : (fun a : B => ψ (F a).val) = fun a : B => a.val := by
    funext a
    exact (hB a.property).1
  have hEmb : Topology.IsEmbedding F := Topology.IsEmbedding.of_comp hF hG
    (by simpa only [Function.comp_def,hGF] using (Topology.IsEmbedding.subtypeVal (p := fun a => a ∈ B)))
  have hEmb' : Topology.IsEmbedding (fun a : B => f a.val) :=
    Topology.IsEmbedding.subtypeVal.comp hEmb
  refine ⟨ψ,B,Metric.isOpen_ball,by simpa [B] using hδ,hEmb',hbase,hψc,?_,?_⟩
  · intro a ha; exact (hB ha).1
  · have hψB : ∀ᶠ W in nhds (f x),ψ W ∈ B := by
      have ht : Tendsto ψ (nhds (f x)) (nhds x) := by
        simpa only [hbase] using hψc.continuousAt.tendsto
      exact ht.eventually (Metric.ball_mem_nhds x hδ)
    filter_upwards [hψB,hmin] with W hWB hW
    refine ⟨hWB,?_⟩
    intro a ha hne
    exact hW.2 a (hB ha).2.2.2 hne

theorem embedded_local_chart_of_nearest_coordinates (f : E → H) (x : E)
    (hf : ContDiffAt ℝ 3 f x) (ψ : H → E)
    (hbase : ψ (f x)=x) (hψc : ContDiffAt ℝ 2 ψ (f x))
    (ε : ℝ) (hε : 0<ε)
    (hmin : ∀ᶠ W in nhds (f x),ψ W ∈ Metric.ball x ε ∧
      ∀ a ∈ Metric.ball x ε,a ≠ ψ W → ‖f (ψ W)-W‖^2 < ‖f a-W‖^2) :
    ∃ s : Set E, IsOpen s ∧ x ∈ s ∧
      Topology.IsEmbedding (fun a : s => f a.val) ∧ (∀ a ∈ s,ψ (f a)=a) ∧
      ∀ᶠ W in nhds (f x),ψ W ∈ s ∧ ∀ a ∈ s,a ≠ ψ W →
        ‖f (ψ W)-W‖^2 < ‖f a-W‖^2 := by
  have hleft : ∀ᶠ a in nhds x,ψ (f a)=a := by
    filter_upwards [hf.continuousAt.tendsto.eventually hmin,Metric.ball_mem_nhds x hε] with a ha hab
    by_contra hn
    have hlt := ha.2 a hab (Ne.symm hn)
    have hbad : ‖f (ψ (f a))-f a‖^2<0 := by simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2≠0)] using hlt
    exact (not_lt_of_ge (sq_nonneg _)) hbad
  have hψnear : ∀ᶠ W in nhds (f x),ContinuousAt ψ W :=
    (hψc.eventually (by norm_num)).mono (fun W h => h.continuousAt)
  obtain ⟨r,hr,hA⟩ := Metric.mem_nhds_iff.mp hψnear
  let A := Metric.ball (f x) r
  have hfnear : ∀ᶠ a in nhds x,ContinuousAt f a :=
    (hf.eventually (by norm_num)).mono (fun a h => h.continuousAt)
  have hfa : ∀ᶠ a in nhds x,f a ∈ A := hf.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp
    (hleft.and (hfa.and (hfnear.and (Metric.ball_mem_nhds x hε))))
  let B := Metric.ball x δ
  have hfB : ContinuousOn f B := fun a ha => ((hB ha).2.2.1).continuousWithinAt
  have hψA : ContinuousOn ψ A := fun W hW => (hA hW).continuousWithinAt
  let F : B → A := fun a => ⟨f a.val,(hB a.property).2.1⟩
  have hF : Continuous F := hfB.domRestrict.codRestrict _
  have hG : Continuous (fun W : A => ψ W.val) := hψA.domRestrict
  have hGF : (fun a : B => ψ (F a).val) = fun a : B => a.val := by
    funext a
    exact (hB a.property).1
  have hEmb : Topology.IsEmbedding F := Topology.IsEmbedding.of_comp hF hG
    (by simpa only [Function.comp_def,hGF] using (Topology.IsEmbedding.subtypeVal (p := fun a => a ∈ B)))
  have hEmb' : Topology.IsEmbedding (fun a : B => f a.val) :=
    Topology.IsEmbedding.subtypeVal.comp hEmb
  refine ⟨B,Metric.isOpen_ball,by simpa [B] using hδ,hEmb',?_,?_⟩
  · intro a ha; exact (hB ha).1
  · have hψB : ∀ᶠ W in nhds (f x),ψ W ∈ B := by
      have ht : Tendsto ψ (nhds (f x)) (nhds x) := by
        simpa only [hbase] using hψc.continuousAt.tendsto
      exact ht.eventually (Metric.ball_mem_nhds x hδ)
    filter_upwards [hψB,hmin] with W hWB hW
    refine ⟨hWB,?_⟩
    intro a ha hne
    exact hW.2 a (hB ha).2.2.2 hne

theorem local_min_on_chart_image_of_left_inverse (f : E → H) (ψ : H → E)
    (x : E) (s : Set E) (g : H → ℝ) (hbase : ψ (f x)=x)
    (hψ : ContinuousAt ψ (f x)) (hleft : ∀ a ∈ s,ψ (f a)=a)
    (hm : IsLocalMin (fun a => g (f a)) x) :
    IsLocalMinOn g (f '' s) (f x) := by
  have ht : Tendsto ψ (nhds (f x)) (nhds x) := by simpa only [hbase] using hψ.tendsto
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := f '' s))
  filter_upwards [ht'.eventually hm,self_mem_nhdsWithin] with W hW hmem
  obtain ⟨a,ha,rfl⟩ := hmem
  simpa only [hleft a ha] using hW

end TensorStability
