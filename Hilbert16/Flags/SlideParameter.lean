module

public import Hilbert16.Flags.ReadAxis

@[expose] public section

/-! Adjoining an ordinary parameter preserves presentations
and the scale displacement test. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Parameter
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α : Type} {D : System α} {B : Box} (P : Parameter)
  {G H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

lemma presented {f : B.Scalar} (hf : f ∈ (G.presented bg).ring) :
    f ∘ P.old B ∈ ((P.graph G).presented (P.background G bg)).ring := by
  obtain ⟨U,J,hj,hU,he⟩ := hf
  let R := P.cover G
  have hu : D.M.LocalSigned bg (R.ord (incline (P.box B).Y (P.box B).b)) U := by
    rw [R.base]
    exact ⟨J,hj,hU⟩
  obtain ⟨K,hk,hV⟩ := hu.mapOrd R.analytic
  refine ⟨U.mapOrd R.ord,K,hk,hV,?_⟩
  rw [Tree.mapOrd_root]
  filter_upwards [R.real,R.ambient.eventually he] with w ha he
  refine Eq.trans ?_ he
  exact congrArg U.root (Prod.ext rfl ha)

lemma approximates (h : G.Approximates H bg) :
    (P.graph G).Approximates (P.graph H) (P.background H bg) :=
  ⟨P.linked H h.linked,fun i => P.presented (h.offset i),fun i => (h.small i).comp (P.cover H).ambient⟩

def slide {C : Chart} {g : B.X × B.Y → C.box.X × C.box.Y} (R : C.Slide G bg g) :
    C.Slide (P.graph G) (P.background G bg) (g ∘ P.old B) where
  ambient := R.ambient.comp (P.cover G).ambient
  goes := R.goes.comp (P.goes B)
  index := R.index
  inc := R.inc
  dep i hi := (P.cover G).dep _ (R.dep i hi)
  offset i := P.presented (R.offset i)
  small i := (R.small i).comp (P.cover G).ambient
  ordinary p := P.presented (R.ordinary p)

end Hilbert16.Insertion.Parameter

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α β : Type} {D : System α} {T : System β} {B E : Box} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest} {I : StateGraph T E}
  {bg : Fin (T.n+1) → ComplexSpace E.Y → ℂ} {g : E.X × E.Y → A.rest.X × A.rest.Y}

def Projects.slide (h : G.Projects H) (hi : I.Linked bg) (R : H.chart.Slide I bg g) :
    G.chart.Slide ((axisParameter A).graph I) ((axisParameter A).background I bg) (liftAxis A g) := by
  let P := axisParameter A
  let U := P.slide R
  have ht := (R.ambient.prodMap tendsto_id).comp (P.split_nearby E)
  have he (i) : H.W.Z i ∘ (g ∘ P.old E) =ᶠ[(P.box E).nearby] G.W.Z i ∘ liftAxis A g :=
    (ht.eventually h).mono fun _ hw => (hw i).symm
  refine ⟨A.put_nearby.comp ht,A.put_limit.comp ((R.goes.comp (P.goes E)).prodMk (P.values E)),
    U.index,U.inc,fun i hi => U.dep i ((H.positive_iff _).mpr ((G.positive_iff _).mp hi)),
    fun i => ((P.graph I).presented _).germ (U.offset i) ((he i.rev).sub .rfl),
    fun i => (U.small i).congr' ((he i.rev).sub .rfl),fun p => ?_⟩
  have hv := P.linked I hi
  exact Operates.pair hv.probe.operates U.ordinary (mem (hv.probe.presented_ordinary analyticAt_snd))
    U.ord_limit (Box.tendsto_nearby (P.values E) (.of_forall fun _ => continuousAt_snd.comp continuousAt_snd))
    (s := p ∘ A.read) ((p.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))

end Hilbert16.Insertion.StateGraph


