module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Insertion.FibreCorrect

@[expose] public section

/-! Projection and negligible displacement of simultaneous perturbations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : W.slots.V × W.P} {ι : Type*} {l : Filter ι} {f : W.Inputs → E} {L : Floor l}
  {x y : ι → W.Inputs} {g : ι → W.Inputs → E}
namespace Approaches
variable (h : W.Approaches L x f g) (hx : Tendsto x l (W.ranges c)) (hf : Core (W.ranges c) f)
include h hx hf

theorem project (p : E →L[ℝ] F) : W.Approaches L x (p ∘ f) (fun i => p ∘ g i) := by
  have hd := (W.reaches hx L.zero).eventually hf.analytic
  refine ⟨h.diff.mono fun _ e => p.differentiableAt.comp _ e,?_,h.residual.linear p⟩
  refine (h.slope.linear (ContinuousLinearMap.compL ℝ _ _ _ p)).congr ?_
  filter_upwards [h.diff,hd] with z hu hv
  rw [fderiv_comp _ p.differentiableAt hu,fderiv_comp _ p.differentiableAt hv.differentiableAt,p.fderiv,p.fderiv]
  exact map_sub (ContinuousLinearMap.compL ℝ _ _ _ p) _ _

theorem remain (hy : L.Negligible (fun i => y i - x i))
    (ho : ∀ᶠ i in l,W.original (y i) = W.original (x i)) : L.Negligible (fun i => g i (y i)) := by
  obtain ⟨M,_,hM⟩ := hf.slope.bound
  have hu := over_iff.mp (h.diff.and (((W.reaches hx L.zero).eventually hM).and (h.slope 0)))
  have he : L.Negligible (fun i => g i (y i) - g i (x i)) := by
    apply hy.of_bigO (Asymptotics.IsBigO.of_bound (M+1) ?_)
    filter_upwards [hu,ho,hy 1,L.pos] with i hi ho hy hp
    have hx' : x i ∈ W.tube L x i := ⟨Metric.mem_closedBall_self hp.le,rfl⟩
    have hy' : y i ∈ W.tube L x i := ⟨by rw [Metric.mem_closedBall,dist_eq_norm]; exact hy.trans_eq (pow_one _),ho⟩
    refine (W.convex _ _).norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hi z hz).1) ?_ hx' hy'
    intro z hz
    obtain ⟨_,hs,hn⟩ := hi z hz
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hs (hn.trans_eq (pow_zero _)))
  exact (he.add h.residual).congr (.of_forall fun _ => sub_add_cancel ..)

end Approaches
end Hilbert16.Insertion.Workspace
