module

public import Hilbert16.Insertion.ProgramCentre
public import Hilbert16.Insertion.ProgramRatio

@[expose] public section

/-! A rescaling must record how to compute the divided equation,
also at a floor seeing only the coefficient mass. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m)

structure Scale where
  Y : Vertex K
  R : Axis.Calibrated S.C Y.box
  range : R.Range
  E : Y.box.Axis
  reference : R.ReferenceComparison E
  bounded : Y.box.BoundedValues R.field
  normal : R.field ∈ K.algebra Y.chart
  compatible : X.chart.Compatible Y.chart range.change
  record : ∀ L : HitFloor, L.Visible S.site.mass ∨ L.Visible (X.chart.values F) →
    K.conditioned.records.holds X.chart Y.chart range.change L ∧
      Program K X L {F} Y {R.field} R.σ R.project
  mono : Y.chart.Monomial R.width
  small : Tendsto (Y.chart.values R.width) atTop (𝓝 0)
  mass : ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => S.site.mass (R.σ i) / R.width (Y.box.atHit i)^(2*m.factorial))
    atTop (𝓝 c)

namespace Scale
variable {S} (T : S.Scale)

abbrev data : K.conditioned.Rescaling S.site where
  D := T.Y.chart
  R := T.R
  range := T.range
  E := T.E
  reference := T.reference
  bounded := T.bounded
  expanded := (GraphRules.Signed.intro T.Y.graph T.Y.good T.normal).differentiated
  normal := GraphRules.Signed.intro T.Y.graph T.Y.good T.normal
  compatible := T.compatible
  record L h := (T.record L (.inl h)).1
  monomial := T.mono
  small := T.small
  mass := T.mass
  recordField L h := (T.record L (.inr h)).1

def extend (U : T.Y.Result T.R.field) : X.Result F :=
  Result.extend T.range.change ⟨T.compatible,T.data.recordField⟩ (T.mono.pow m) T.data.moderate
    (Axis.Calibrated.factor T.mono) (fun L h => (T.record L (.inr h)).2) U

end Scale
end Hilbert16.Insertion.Vertex.Centre
