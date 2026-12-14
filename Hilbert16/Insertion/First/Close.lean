module

public import Hilbert16.Insertion.First.Profile

@[expose] public section

/-! Closing a replay. In the bounded case the new transverse
coordinate gives a lower order. In the dominant case the
divided field is a unit on the retained ordinary chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {E : Y.box.Axis} {c : ℝ}

def bounded (hv : ∀ L : HitFloor, L.Visible C.site.mass ∨ L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Transverse E T.ratio) (hi : ∀ j ≤ m, JetTest.Fixed {E} (T.absCoeff j))
    (hc : 0 < c) (hm : Tendsto T.mass atTop (𝓝 c)) : C.Scale := by
  let R := T.calibrated d w
  have hk := C.pivot_core d w
  have hf := C.field_core d w
  have h := T.transversal d w a hu
  have s := T.signed d w a
  have ht := hm.congr' (T.mass_eq d w).symm
  have hb := (ht.eventually (eventually_ge_nhds (half_lt_self hc))).and
    (ht.eventually (eventually_le_nhds (lt_add_one c)))
  have ref : R.ReferenceComparison E := ⟨fun hg => h.reference s hk hf hi hu (half_pos hc) hb hg⟩
  have hp := h.comparison hk hf (fun j hj => (hi j hj).toControlled) hu.ordinary.controlled
  exact ⟨Y,R,T.range d w,E,ref,hp.bounded s,s.mem,T.compatible d w,fun L hl =>
    ⟨T.holds d w a (hv L hl),T.program_rescale d w (hv L hl)⟩,
    T.joint.monomial,T.small.comp Y.box.hits,c,hc,hm⟩

include a in
theorem stable (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.absCoeff j)) (hm : Tendsto T.mass atTop (𝓝 0)) :
    Y.box.Stable (T.calibrated d w).field := by
  have hh : JetTest.Ordinary Y.box T.ratio (fun _ => c) :=
    (JetTest.Ordinary.lift (D := Y.box) analyticAt_const).congr hu
  have ht : Tendsto (Y.chart.values T.ratio) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (hu.mono fun _ hi => hi.eq_of_nhds.symm)
  exact (T.constant d w a hu).stable (C.pivot_core d w) (C.field_core d w) (T.signed d w a) hi hh.controlled hc ht
    (hm.congr' (T.mass_eq d w).symm)

def dominant (hv : ∀ L : HitFloor, L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.absCoeff j)) (hm : Tendsto T.mass atTop (𝓝 0)) :
    X.Result F where
  Y := Y
  R := (T.range d w).change
  valid := ⟨T.compatible d w,fun L hl => T.holds d w a (hv L hl)⟩
  mono := ((T.joint.monomial.pow m).mul
    (Chart.monomial_of_stable (B := Y.chart) (T.stable d w a hu hc hi hm))).congr
    (Axis.Calibrated.factor (S := Y.chart) (R' := T.calibrated d w) T.joint.monomial)
  program L hl := (T.program_rescale d w (hv L hl)).restrict (empty_subset _)

end Finish
end Vertex.Centre
end Hilbert16.Insertion

