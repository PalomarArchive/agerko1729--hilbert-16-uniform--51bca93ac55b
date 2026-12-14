module

public import Hilbert16.Insertion.First.Complete

@[expose] public section

/-! Comparison scales: the returned width supplies its own
clock. The normalized mass is evaluated at the original hits. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)

include C in
theorem field_core (d : K.Differential) (w : K.WidthRules) : Core X.box.ranges F := by
  have ht := A.jets_limit (C.C.low 0 (by have := C.C.order; omega))
  apply d.core w (.intro X.graph X.good C.field) (Box.bounded_of_limit (c := 0) ?_)
  exact ht.congr' (Eventually.of_forall fun p => by simp [Scales.jet])

namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {E : Y.box.Axis} {c : ℝ}

abbrev size (i : ℕ) := T.width (Y.box.atHit i)
abbrev mass (i : ℕ) := C.site.mass (T.σ i) / T.size i^(2*m.factorial)

def scale : HitFloor := ⟨T.size,Eventually.of_forall fun _ => T.pos _,T.small.comp Y.box.hits⟩

abbrev ratio : Y.box.Scalar := (pivot C.C ∘ T.map) / T.width
abbrev absCoeff (j : ℕ) (z : Y.points) := C.C.coeff (A.unpack (T.map z)).1 j / T.width z^(m-j)

theorem mass_eq : JetTest.mass (D := Y.chart) (T.calibrated d w) =ᶠ[atTop] T.mass := by
  filter_upwards [T.forward_hits] with i hi
  change C.C.H (T.forward _).1 / _ = _
  rw [hi]
  rfl

include a in
theorem quantitative (h : JetTest.Rates atTop (clock T.scale) Y.box.atHit 0 T.ratio) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) := by
  have hu := Reexpansion.time T.scale
  have hw := T.roots.rates Y.box.hits hu (Floor.sharp_clock T.scale)
  have hf := T.forward_affine d w a
  exact ⟨hu,Y.box.hits.eventually hf.analytic,Y.box.hits.eventually T.roots.core.analytic,
    (hf.motion Y.box.hits hu).speed,hw.1,hw.2,h⟩

include a in
theorem transversal (h : JetTest.Transverse E T.ratio) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) :=
  T.quantitative d w a (JetTest.transverse_rate h (Reexpansion.time T.scale))

include a in
theorem constant (h : JetTest.Germ Y.box T.ratio (fun _ => c)) :
    JetTest.Regular (T.calibrated d w) (clock T.scale) :=
  T.quantitative d w a (JetTest.constant_rate h (Reexpansion.time T.scale))

end Finish
end Vertex.Centre
end Hilbert16.Insertion

