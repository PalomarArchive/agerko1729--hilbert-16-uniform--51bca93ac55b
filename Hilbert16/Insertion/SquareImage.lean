module

public import Hilbert16.Insertion.SurfaceCorrect
public import Hilbert16.Insertion.ProgramCentre
public import Hilbert16.Insertion.ContactOrder

@[expose] public section

/-! Simultaneous cleared equations and a controlled inverse
for the completed visible answer to a derivative-centre call. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace Vertex.Centre
variable {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} (C : X.Centre F A m)
    (d : K.Differential) (w : K.WidthRules)
include d w

theorem mass_core : Core A.rest.ranges C.C.H :=
  d.core w (.intro C.H C.good C.mass) (bounded_of_limit C.C.mass_limit)

theorem pivot_core : Core X.box.ranges (pivot C.C) :=
  d.core w (GraphRules.Signed.pivot C.C (.intro X.graph X.good C.field)) (bounded_of_limit (A.root_contact C.C).base)

theorem premass_core : Core X.box.ranges (GraphRules.preMass (B := X.chart) C.C) :=
  (GraphRules.preMass_leaf C.C (GraphRules.Signed.intro X.graph X.good C.field)).core d w

theorem graph_core (hb : Core X.box.ranges X.graph.state) : Core A.rest.ranges C.H.state := by
  let j := ContinuousLinearMap.inl ℝ (X.box.X × A.E) ℝ
  have ht : Tendsto j A.rest.ranges (A.rest.ranges ×ˢ 𝓝 0) := tendsto_id.prodMk tendsto_const_nhds
  have hs : Core A.rest.ranges (X.graph.state ∘ StateGraph.embed C.C) :=
    (Core.realize C.C (C.pivot_core d w) hb).pre j ht
  have he : C.H.state =ᶠ[A.rest.nearby] X.graph.state ∘ StateGraph.embed C.C := C.agree.fun_comp Prod.snd
  refine ⟨C.H.analytic,fun k => ?_⟩
  obtain ⟨b,hb⟩ := hs.bound k
  refine ⟨b,?_⟩
  filter_upwards [eventually_bind.mp he,hb] with z he hb
  rw [(EventuallyEq.iteratedFDeriv (𝕜 := ℝ) he k).eq_of_nhds]
  exact hb

theorem Image.square {C : X.Centre F A m} (I : C.Image) (h : L.Visible C.site.mass)
    (hb : Core X.box.ranges X.graph.state) :
    ∃ v : View C.lower {C.C.H} I.result.Y (L.pull I.result.R.inc.tendsto_atTop) ∅, ∃ s : v.Surface,
      v.address =ᶠ[I.result.Y.box.nearby] I.lift.forward ∧ s.Square (D := A.rest) v.W.original ∧
        ∃ (hG : Core A.rest.ranges C.H.state) (hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f),
          View.Walk C.lower _ hG hH (View.start C.lower _ L) v I.lift.σ I.lift.forward := by
  have hG := C.graph_core d w hb
  have hH : ∀ f ∈ ({C.C.H} : C.lower.fields), Core A.rest.ranges f := by rintro _ rfl; exact C.mass_core d w
  obtain ⟨v,s,hw,he,hi⟩ := (I.result.program L h).square (I.result.valid.2 L h).1 hG hH
  rw [I.index,I.forward]
  exact ⟨v,s,he,hi,hG,hH,hw⟩

end Vertex.Centre
end Hilbert16.Insertion
