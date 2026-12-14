module

public import Hilbert16.Insertion.WorkspaceFibre

@[expose] public section

/-! Perturb the working inputs while preserving the original
free coordinates. The ordinary coordinates can move as well. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Workspace
open Metric
variable {K : GraphRules} {B : Vertex K}
  {α : Type} {D : System α} (W : Workspace B D) {c : W.slots.V × W.P}
  {ι : Type*} {l : Filter ι} {x y : ι → W.Inputs}

def region (x : W.Inputs) (r : ℝ) := closedBall x r ∩ {y | W.project y.1 = W.project x.1}

theorem convex_region (x : W.Inputs) (r : ℝ) : Convex ℝ (W.region x r) :=
  (convex_closedBall _ _).inter ((convex_singleton _).linear_preimage
    (W.project.comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap)

theorem region_limit (hx : Tendsto x l (W.ranges c)) (hd : Tendsto (fun i => y i - x i) l (𝓝 0))
    (he : ∀ᶠ i in l, W.project (y i).1 = W.project (x i).1) : Tendsto y l (W.ranges c) := by
  have hu := D.box.drift_add.comp (((tendsto_fst.comp hx).mono_right inf_le_left).prodMk hd.fst_nhds)
  have hv := (tendsto_snd.comp hx).add hd.snd_nhds
  rw [Prod.snd_zero,add_zero] at hv
  have ht : Tendsto (Prod.fst ∘ y) l (comap W.project B.box.free) :=
    tendsto_comap_iff.mpr (((tendsto_fst.comp (W.goes c)).comp hx).congr' (he.mono fun _ h => h.symm))
  exact (tendsto_inf.mpr ⟨hu.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).1 (y i).1),ht⟩).prodMk
    (hv.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).2 (y i).2))

theorem region_reaches (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (over l (fun i => W.region (x i) (r i))) (W.ranges c) := by
  let s := fun i => W.region (x i) (r i)
  have hb : ∀ᶠ q in over l s, q.2 ∈ s q.1 := over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  apply W.region_limit (hx.comp (Reexpansion.base l s)) _ (hb.mono fun _ hi => hi.2)
  refine squeeze_zero_norm' ?_ (hr.comp (Reexpansion.base l s))
  exact hb.mono fun _ h => by rw [← dist_eq_norm]; exact h.1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W.Inputs → E}

theorem region_slope (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hf : BoundedSlope (W.ranges c) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ y ∈ W.region (x i) (r i), ‖f y - f (x i)‖ ≤ M * ‖y - x i‖ := by
  obtain ⟨M,hM,hb⟩ := hf.bound
  refine ⟨M,hM,?_⟩
  filter_upwards [over_iff.mp ((W.region_reaches hx hr).eventually (hf.diff.and hb))] with i hi y hy
  have hz : x i ∈ W.region (x i) (r i) := ⟨mem_closedBall_self (dist_nonneg.trans hy.1),rfl⟩
  exact (W.convex_region _ _).norm_image_sub_le_of_norm_fderiv_le (fun _ hz => (hi _ hz).1)
    (fun _ hz => (hi _ hz).2) hz hy

end Workspace
end Hilbert16.Insertion
