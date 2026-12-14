module

public import Hilbert16.Insertion.OrderedProgram
public import Hilbert16.Insertion.WalkWidths

@[expose] public section

/-! A lower visible image has both a well-conditioned simultaneous
system and an ordered route through its regular scalar rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace Vertex.Centre
variable {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} {C : X.Centre F A m}
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include d w a

theorem Image.ordered_square (I : C.Image) (h : L.Visible C.site.mass)
    (hb : Core X.box.ranges X.graph.state) :
    ∃ v : View C.lower {C.C.H} I.result.Y (L.pull I.result.R.inc.tendsto_atTop) ∅, ∃ s : v.Surface,
      v.address =ᶠ[I.result.Y.box.nearby] I.lift.forward ∧ s.Square (D := A.rest) v.W.original ∧ v.Widths ∧ s.Ordered := by
  have hG := C.graph_core d w hb
  have hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f := by rintro _ rfl; exact C.mass_core d w
  have hm : C.lower.available {C.C.H} := by rintro _ rfl; exact C.mass
  have p := I.result.program L h
  obtain ⟨v,s,hv,_,ho,_⟩ := p.ordered hG hH d w a (View.Certified.start hm) (View.Surface.ordered_start C.lower _ L)
  have he : v.address =ᶠ[I.result.Y.box.nearby] I.result.R.map := by
    simpa only [View.start_address,id_comp] using hv.projects.2
  rw [I.forward]
  refine ⟨v,s,he,s.square hG hH (D := A.rest) _ (I.result.valid.2 L h).1 (L.pull I.result.R.inc.tendsto_atTop).visible_r 0 ?_,
    hv.starts_widths w,ho⟩
  exact he.mono fun _ h => (add_zero _).trans h

end Vertex.Centre

end Hilbert16.Insertion
