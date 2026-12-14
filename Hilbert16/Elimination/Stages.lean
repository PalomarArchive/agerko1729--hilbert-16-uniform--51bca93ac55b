module

public import Hilbert16.Elimination.LargeRatio

@[expose] public section

/-!
# The elementary stages of the floor induction

Bounds on the divided field and comparison along one transverse
line are the numerical hypotheses. The drop of the
ordinary order and the visibility of the new width are proved
from them.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box

namespace Box.Axis.Calibrated
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    (R : Calibrated C D) (E : D.Axis)

/-- A line comparison for every limiting profile. It can be
supplied by a moving reference or by convergence of the jets. -/
structure ReferenceComparison : Prop where
  exists_comparison : ∀ {g : D.Y → ℝ}, D.Converges R.field g → Nonempty (Comparison C E R.field g)

variable {R E}

def ReferenceComparison.comparison (h : R.ReferenceComparison E) {g : D.Y → ℝ} (hg : D.Converges R.field g) :
    Comparison C E R.field g := (h.exists_comparison hg).some

theorem Reference.compare (h : R.Reference E) : R.ReferenceComparison E :=
  ⟨fun hg => ⟨h.comparison hg⟩⟩

instance : Coe (R.Reference E) (R.ReferenceComparison E) := ⟨Reference.compare⟩

end Box.Axis.Calibrated

structure Language where
  records : Records
  eligible : (B : Chart) → B.Scalar → Prop
  normal : (B : Chart) → B.Scalar → Prop
  site : ∀ {B F A m}, Site B F A m → Prop

namespace Language
variable (P : Language) {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)

/-- A completed lower-dimensional visible answer, with the
regular first coefficient of the transformed mass. -/
structure Image where
  D : Chart
  R : A.rest.Change D.box
  valid : P.records.Valid S.lower D R S.C.H
  chart : Axis.CentreImage S.C D.box
  index : chart.σ = R.σ
  forward : chart.forward = R.map
  width : ∃ a, chart.width = D.W.monomial a

structure Rescaling where
  D : Chart
  R : Axis.Calibrated S.C D.box
  range : R.Range
  E : D.box.Axis
  reference : R.ReferenceComparison E
  bounded : D.box.BoundedValues R.field
  expanded : D.W.Differentiated R.field
  normal : P.normal D R.field
  compatible : B.Compatible D range.change
  record : ∀ L : HitFloor, L.Visible S.mass → P.records.holds B D range.change L
  monomial : D.Monomial R.width
  small : Tendsto (D.values R.width) atTop (𝓝 0)
  mass : ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => S.mass (R.σ i) / R.width (D.box.atHit i)^(2*m.factorial))
    atTop (𝓝 c)
  recordField : ∀ L : HitFloor, L.Visible (B.values F) → P.records.holds B D range.change L

/-- Returned by either kind of dominant promotion. -/
structure Promotion where
  D : Chart
  R : Axis.Calibrated S.C D.box
  range : R.Range
  record : P.records.Valid B D range.change F
  monomial : D.Monomial R.width
  v : ℝ
  nonzero : v ≠ 0
  transverse : Tendsto (fun q => (R.inputs q).2 / R.width (D.box.slice q)) D.box.slices (𝓝 v)
  mass : Tendsto (fun q => S.C.H (R.inputs q).1 / R.width (D.box.slice q)^(2*m.factorial))
    D.box.slices (𝓝 0)

variable {P S}

theorem Promotion.returns (T : P.Promotion S) : P.records.Returns B F :=
  ⟨T.D,T.range.change,T.record,
    Axis.Calibrated.promoted T.range T.monomial T.nonzero T.transverse T.mass⟩

namespace Rescaling
variable (T : P.Rescaling S) {L : HitFloor}

abbrev width := T.D.values T.R.width
abbrev next (L : HitFloor) := L.pull T.R.inc.tendsto_atTop

theorem smaller : ∃ (g : T.D.box.Y → ℝ) (k : ℕ), k < m ∧
    T.D.box.Limits T.R.field g ∧ T.E.Order g k := by
  obtain ⟨g,ht,hl⟩ := T.expanded.bounded T.bounded
  obtain ⟨k,hk,ho⟩ := (T.reference.comparison ht).drop
  exact ⟨g,k,hk,hl,ho⟩

theorem moderate (L : HitFloor) : L.Moderate (fun i => T.width i^m) :=
  Floor.moderate_of_limit (T.small.pow m)

theorem visibleWidth (h : L.Visible S.mass) : (T.next L).Visible T.width := by
  obtain ⟨c,hc,ht⟩ := T.mass
  have hv : (T.next L).Visible (fun i => T.width i^(2*m.factorial)) := by
    refine (h.pull T.R.inc.tendsto_atTop).factor (Floor.moderate_of_limit ht) ?_
    filter_upwards [T.R.unit] with i hi
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hi.self_of_nhds)).symm
  exact hv.of_pow (by positivity) T.small

theorem visible (h : L.Visible (B.values F)) : (T.next L).Visible (T.D.values T.R.field) :=
  (h.pull T.R.inc.tendsto_atTop).factor (T.moderate _) T.R.atHits

theorem negligible (h : L.Negligible (B.values F)) (hc : L.Visible S.mass) :
    (T.next L).Negligible (T.D.values T.R.field) :=
  (h.pull T.R.inc.tendsto_atTop).factor ((T.visibleWidth hc).pow m) T.R.atHits

theorem returns (he : P.records.Returns T.D T.R.field) : P.records.Returns B F := by
  have h : P.records.Valid B T.D T.range.change F := ⟨T.compatible,T.recordField⟩
  exact h.extend (T.monomial.pow _) T.moderate (Axis.Calibrated.factor T.monomial) he

end Rescaling
end Language
end Hilbert16.Elimination
