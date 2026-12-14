module

public import Hilbert16.Flags.CoverRing
public import Hilbert16.Insertion.Parameter

@[expose] public section

/-! Width insertion always preserves the differential subring
defined by all refinements. An additional ordinary parameter
does so as well. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Complexify Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)

namespace Parameter
variable (P : Parameter)

def cover : G.chart.Cover (P.graph G).chart (P.old B) where
  ambient := Box.nearby_map (P.goes B) (Eventually.of_forall fun _ => (P.old B).continuous.continuousAt)
  goes := P.goes B
  index := id
  dep _ h := h
  scale _ := .rfl
  ord := extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ)
  analytic := ContinuousLinearMap.analyticAt _ _
  base := extendArrow_eq _ _
  real := .of_forall fun _ => extendArrow_eq _ _

theorem universal {f : B.Scalar} (hf : f ∈ G.chart.universal.full) :
    f ∘ P.old B ∈ (P.graph G).chart.universal.full := (P.cover G).linear hf

def background (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) (i) := bg i ∘ (P.cover G).ord

theorem linked {bg} (h : G.Linked bg) : (P.graph G).Linked (P.background G bg) := by
  refine ⟨fun i hi => (h.analytic i hi).comp_of_eq (P.cover G).analytic (P.cover G).base,?_⟩
  filter_upwards [(P.cover G).real,(P.cover G).ambient.eventually h.agrees] with w he ha i hi
  exact (congrArg (bg i) he).trans (ha i hi)

end Parameter

namespace GraphLift
variable {G} {w : ℕ → ℝ} (P : GraphLift G w)

lemma old_index (i : Fin (D.n+1)) : G.W.Z i.rev ∘ P.old = P.graph.W.Z (P.T.index i).rev := by
  simpa only [Fin.rev_rev] using P.old_scale i.rev

def cover : G.chart.Cover P.graph.chart P.old where
  ambient := P.regular_pull.ambient
  goes := P.goes
  index := P.T.index
  dep i hi := by
    change 0 < P.graph.W.Z (P.T.index i).rev 0
    rw [← P.old_index,comp_apply,map_zero]
    exact hi
  scale i := EventuallyEq.of_eq (P.old_index i)
  ord := extendArrow (ContinuousLinearMap.fst ℝ B.Y P.T.add.Extra)
  analytic := ContinuousLinearMap.analyticAt _ _
  base := extendArrow_eq _ _
  real := .of_forall fun _ => extendArrow_eq _ _

theorem universal {f : B.Scalar} (hf : f ∈ G.chart.universal.full) :
    f ∘ P.old ∈ P.graph.chart.universal.full := P.cover.linear hf

end GraphLift
end Hilbert16.Insertion


