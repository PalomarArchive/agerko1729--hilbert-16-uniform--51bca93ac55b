module

public import Hilbert16.Insertion.ClearedCentre

@[expose] public section

/-! Starting the differential presentation on the whole chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B : Chart} {f : B.Scalar} (h : K.Signed B f)

def leaves : Subring B.Scalar where
  carrier := {u | K.Leaf B u}
  one_mem' := Leaf.const h 1
  zero_mem' := Leaf.const h 0
  mul_mem' := Leaf.mul
  add_mem' := Leaf.add
  neg_mem' := Leaf.neg

theorem leaves_model (T : K.Differential) (W : K.WidthRules) (L : HitFloor) :
    Cleared.Model (leaves h) B L id where
  constants c := Leaf.const h c
  analytic u hu := by
    have ht : K.Leaf B u := hu
    exact eventually_bind.mpr (ht.signed.differentiated.analytic.mono fun _ h => h.eventually_analyticAt)
  fields v u hu := Cleared.from_base (R := leaves h) (p := id) (Leaf.diff T W hu v)

variable {L : HitFloor}

theorem cleared_weight {a : Exponent B.n} (ha : 0 ≤ a) :
    Cleared (D := B) (leaves h) L id (B.W.monomial a) :=
  Cleared.from_base (R := leaves h) (p := id) (Leaf.weight h ha)

theorem cleared_fraction (u : K.Fraction B) (hu : u.Visible L B.box.atHit) :
    Cleared (D := B) (leaves h) L id u.read :=
  ⟨u.num,u.leaf,u.den,u.denom,Divisor.weight u.order hu,.rfl⟩

end Hilbert16.Insertion.GraphRules

namespace Hilbert16.Insertion.Cleared
open Elimination Box Flags
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar} {a : Exponent D.n}

theorem normalize (hf : Cleared R L p f) (hm : Cleared R L p (D.W.monomial a))
    (hv : L.Visible (D.values (D.W.monomial a))) : Cleared R L p (D.W.normalize a f) := by
  rw [Scales.normalize,div_eq_mul_inv]
  exact hf.mul (hm.inv (Divisor.weight a hv))

theorem transfer {U : HitFloor} (hf : Cleared R L p f) (hv : U.Visible L.r) :
    Cleared R U p f := by
  obtain ⟨a,ha,b,hb,hc,he⟩ := hf
  exact ⟨a,ha,b,hb,⟨hc.joint,hc.visible.transfer hv,hc.nonzero⟩,he⟩

theorem Model.transfer {U : HitFloor} (h : Model R D L p) (hv : U.Visible L.r) :
    Model R D U p := ⟨h.constants,h.analytic,fun v u hu => (h.fields v u hu).transfer hv⟩

end Hilbert16.Insertion.Cleared
