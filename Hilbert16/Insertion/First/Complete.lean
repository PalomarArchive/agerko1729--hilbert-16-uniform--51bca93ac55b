module

public import Hilbert16.Insertion.First.Calibrate

@[expose] public section

/-! The conditioned change and calculation of the divided
field use the same map at every admissible floor. -/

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

theorem compatible : X.chart.Compatible Y.chart (T.range d w).change :=
  fun b => ((T.program.germ (T.same d w).symm).reads.joint b).monomial

include a in
theorem conditioned (h : T.Record L) : Conditioned (T.range d w).change L := by
  have he : ∀ᶠ z in Y.box.ranges,(T.calibrated d w).project =ᶠ[𝓝 z] T.map := eventually_bind.mp (T.same d w)
  have hp := h.program.germ (T.same d w).symm
  refine ⟨T.rank_eq,hp.reads.goes,⟨T.first,T.free⟩,hp.path.choose.smooth,(T.affine d w a).slope.germ he,?_⟩
  exact h.controls.congr ((Y.box.hits.eventually he).mono fun _ hz => hz.fderiv_eq.symm) .rfl

include a in
theorem holds (h : T.Record L) : K.conditioned.records.holds X.chart Y.chart (T.range d w).change L :=
  ⟨T.conditioned d w a h,fun {f} hf =>
    .intro Y.graph Y.good ((h.program.germ (T.same d w).symm).pull w a f hf.mem)⟩

theorem program_rescale (h : T.Record L) :
    Program K X L {F} Y {(T.calibrated d w).field} T.σ (T.calibrated d w).project := by
  let R := L.pull T.inc.tendsto_atTop
  let U : Y.fields := {F ∘ T.map,T.width}
  have hv : Divisor Y.chart R T.width := ⟨T.joint,h.visible,Eventually.of_forall fun z => (T.pos z).ne'⟩
  have hw : Calculated Y.chart R U T.width := .input (Or.inr rfl)
  have hf : Calculated Y.chart R U (F ∘ T.map) := .input (Or.inl rfl)
  have he := (hf.germ ((T.same d w).symm.fun_comp F)).mul ((hw.inv hv).pow m)
  have hk : Calculated Y.chart R U (T.calibrated d w).field := he.germ (Eventually.of_forall fun z => by
    change F ((T.calibrated d w).project z) * (T.width z)⁻¹^m = F ((T.calibrated d w).project z) / T.width z^m
    rw [inv_pow,div_eq_mul_inv])
  exact (h.program.after T.inc (V := {(T.calibrated d w).field}) (by rintro _ rfl; exact hk)).germ (T.same d w).symm

include a in
theorem signed : K.Signed Y.chart (T.calibrated d w).field := by
  have hp := T.program_rescale d w (T.record T.floor.visible_r)
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  exact .intro Y.graph Y.good (hp.available d w a hs _ rfl)

end Finish
end Vertex.Centre
end Hilbert16.Insertion

