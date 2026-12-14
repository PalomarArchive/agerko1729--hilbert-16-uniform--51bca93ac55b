module

public import Hilbert16.Insertion.First.Rates

@[expose] public section

/-! Conditioning of the independent inputs and the pivot.
The inverse in absolute time has bounded slope. Recovering
the width from the pivot therefore costs at most a fixed power. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

abbrev turn := P.lower.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
def restore := realize P.contacts ∘ P.turn.symm

theorem pivot_core (d : K.Differential) (w : K.WidthRules) : Core P.box.ranges (pivot P.contacts) := by
  rw [P.pivot_eq]
  exact (C.pivot_core d w).pre P.map (((C.upper W).goes c).comp P.goes)

namespace Return
variable {P} (S : P.Return)

variable (d : K.Differential) (w : K.WidthRules)
include d w

theorem restore_eq : P.restore ∘ S.input =ᶠ[S.Y.box.nearby] S.project := by
  rw [S.forward_eq]
  filter_upwards [S.nearby.eventually (change_recover P.contacts (P.pivot_core d w))] with z hz
  change realize P.contacts (P.turn.symm (P.turn (changePivot P.contacts (S.project z)))) = _
  rw [P.turn.symm_apply_apply]
  exact hz.2

theorem restore_slope : BoundedSlope (Filter.map S.input S.Y.box.ranges) P.restore := by
  have he : P.turn.symm ∘ S.input = changePivot P.contacts ∘ S.project := by
    rw [S.forward_eq]
    exact funext fun _ => P.turn.symm_apply_apply _
  have ht : Tendsto P.turn.symm (Filter.map S.input S.Y.box.ranges)
      (P.axis.rest.ranges ×ˢ 𝓝 0) := by
    rw [tendsto_map'_iff,he]
    exact (change_goes P.contacts).comp S.goes
  exact (realize_slope P.contacts (P.pivot_core d w).slope).comp
    (BoundedSlope.linear P.turn.symm.toContinuousLinearMap) ht

theorem input_controls {L : HitFloor} (hv : L.Visible (S.width ∘ S.Y.box.atHit)) :
    Controls L (fderiv ℝ S.input ∘ S.Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) := by
  have ht : Tendsto (S.input ∘ S.Y.box.atHit) atTop (Filter.map S.input S.Y.box.ranges) :=
    tendsto_map.comp S.Y.box.hits
  have ha := S.restore_slope d w
  refine (((Controls.refl _).post (ha.moderate ht)).congr .rfl ?_).trans (S.controls hv)
  filter_upwards [ht.eventually ha.diff,S.Y.box.hits.eventually S.input_affine.analytic,
    S.Y.box.hits.eventually (eventually_bind.mp (S.restore_eq d w).symm)] with i hi hu he
  exact ((hi.hasFDerivAt.comp (S.Y.box.atHit i) hu.differentiableAt.hasFDerivAt).congr_of_eventuallyEq he).fderiv.symm

omit d w in
theorem width_visible {L : HitFloor} (hv : L.Visible (S.height ∘ S.Y.box.atHit)) :
    L.Visible (S.width ∘ S.Y.box.atHit) := by
  obtain ⟨b,hb⟩ := S.ratio_core.value
  refine hv.factor (Floor.moderate_of_bounded (S.Y.box.hits.eventually hb)) ?_
  exact (S.Y.box.hits.eventually (S.equation.filter_mono S.Y.box.ranges_le_nearby)).mono
    fun _ hi => hi.trans (mul_comm _ _)

theorem height_controls {L : HitFloor} (hv : L.Visible (S.height ∘ S.Y.box.atHit)) :
    Controls L (fderiv ℝ S.input ∘ S.Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ S.Y.points) :=
  S.input_controls d w (S.width_visible hv)
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre
