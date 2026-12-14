module

public import Hilbert16.Insertion.Plan.Terminal
public import Hilbert16.Insertion.First.Coefficient

@[expose] public section

/-! The suppressed mass controls all lower coefficients simultaneously. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T}
variable (C) (d : K.Differential) (w : K.WidthRules)

abbrev valueCoeff (j : ℕ) : C.lower.box.Scalar := fun z => C.C.coeff z j

theorem coeff_bounded {j : ℕ} (hj : j ≤ m) : C.lower.box.BoundedValues (C.valueCoeff j) := by
  rcases hj.eq_or_lt with rfl|hj
  · exact bounded_of_limit (C.C.top.comp (tendsto_id.prodMk C.C.base_limit))
  exact bounded_of_limit ((C.C.low j hj).comp (tendsto_id.prodMk C.C.base_limit))

include d w in
theorem coeff_core {j : ℕ} (hj : j ≤ m) : Core C.lower.box.ranges (C.valueCoeff j) :=
  d.core w (C.signed_coeff j) (C.coeff_bounded hj)

variable {C} (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}
include hv hm

theorem coeff_suppressed (hj : j < m) : Suppressed B.chart L (C.valueCoeff j ∘ v.address) := by
  rcases lt_or_eq_of_le (show j ≤ m-1 by omega) with h|rfl
  · exact hm.root (power_pos hj) (.of_forall fun _ =>
      (member_le_mass (c:=C.C.coeff _) h).trans (le_abs_self _))
  left
  apply signed_slice_zero (hv _ (C.signed_coeff _).mem)
  have ht := ((v.W.goes v.c).comp v.goes).mono_left (onSlices_le _)
  filter_upwards [(ht.prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
  exact C.C.chart.apply_restore hz

include d w in
theorem coeff_jets (hj : j < m) (l : ℕ) :
    Vanishes L B.box.atHit l (C.valueCoeff j ∘ v.address) :=
  (coeff_suppressed hv hm hj).jets d w (.intro B.graph B.good (hv _ (C.signed_coeff _).mem)) l

end Hilbert16.Insertion.Vertex.Centre
