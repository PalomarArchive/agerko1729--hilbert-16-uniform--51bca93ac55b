module

public import Hilbert16.Insertion.Signs

@[expose] public section

/-!
# Exact dominant reference maps (§8.89, step 6)

The reference gives the required signed monomialization
on independent ordinary slices. Validity of its records
and compatibility of the composite with the *calling*
chart are additional conditions.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis Reexpansion.External
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {L : HitFloor} {hw : L.Visible S.w} {D : Chart} {P : Language}

structure Reference (S : Site B F A m) (hw : L.Visible S.w) where
  D : Chart
  R : Insert A.rest (S.floor hw) D
  V : Signed R S.w
  mass : Estimate R S.C.H (2*m.factorial)

theorem reference (h : ∃ D : Chart, ∃ T : Insert A.rest (S.floor hw) D, Estimate T S.C.H (2*m.factorial)) :
    Nonempty (Reference S hw) := by
  obtain ⟨D,T,h⟩ := h
  obtain ⟨σ,hs,⟨V⟩⟩ := T.sign (v := S.w) (Eventually.of_forall fun _ => rfl)
  exact ⟨⟨_,_,V,h.sub σ hs⟩⟩

theorem negligible_reference (ht : Terminals P Placeable) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    Nonempty (Reference S hw) := reference (from_centre ht h)

namespace Reference
variable (T : Reference S hw)

def lift : Calibrated S.C T.D.box :=
  ⟨T.R.σ,T.R.inc,T.V.point,T.R.width,T.V.hits,T.V.cont,T.R.unit,T.V.unique⟩

theorem range : T.lift.Range :=
  ⟨T.R.dim.trans_eq A.dim,T.R.fixed,T.R.ordinary,T.V.height⟩

theorem stable : T.D.box.Stable T.lift.field :=
  Calibrated.stable_dominant T.range T.V.nz T.V.transverse T.mass

theorem monomial : T.D.Monomial (F ∘ T.range.change.map) :=
  Calibrated.promoted T.range T.R.mono T.V.nz T.V.transverse T.mass

set_option maxHeartbeats 800000 in
theorem field_cost {K : HitFloor} (hv : K.Visible (B.values F)) :
    (K.pull T.R.inc.tendsto_atTop).Visible (T.D.values T.R.width) := by
  obtain ⟨b,_,h⟩ := T.stable
  have hm : (K.pull T.R.inc.tendsto_atTop).Moderate (T.D.values T.lift.field) :=
    Floor.moderate_of_limit (h.comp (tendsto_id.prodMk T.D.box.hy))
  have hp : (K.pull T.R.inc.tendsto_atTop).Visible (fun i => T.D.values T.R.width i^m) :=
    (hv.pull T.R.inc.tendsto_atTop).factor hm (T.lift.atHits.mono fun _ he => he.trans (mul_comm _ _))
  have ht := T.R.small.comp (tendsto_id.prodMk T.D.box.hy)
  exact hp.of_pow (by have := S.C.order; omega) ht

def promote (he : B.Compatible T.D T.range.change)
    (hr : ∀ K : HitFloor, (K.pull T.R.inc.tendsto_atTop).Visible (T.D.values T.R.width) →
      P.records.holds B T.D T.range.change K) : P.Promotion S :=
  ⟨T.D,T.lift,T.range,⟨he,fun K hv => hr K (T.field_cost hv)⟩,T.R.mono,T.V.ε,T.V.nz,T.V.transverse,T.mass⟩

end Reference
end Hilbert16.Insertion
