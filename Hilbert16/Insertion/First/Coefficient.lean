module

public import Hilbert16.Insertion.First.Solve
public import Hilbert16.Insertion.ProgramCentre

@[expose] public section

/-! Normalized absolute-time Taylor coefficients on an
unperturbed lower answer. Their mass supplies boundedness,
so every ordinary derivative has an analytic limiting germ. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m)

theorem signed_coeff (j : ℕ) : K.Signed C.lower.chart (fun p => C.C.coeff p j) := by
  have ht : Scales.jet F j A.dir ∘ StateGraph.embed C.C = fun p => C.C.coeff p j := by
    funext p; exact A.axial_vertical (fun y => F (p.1,y)) p.2 (C.C.base p) j
  rw [← ht]
  exact .intro C.H C.good (C.pull _ (K.jet X.graph X.good C.field _ _))

namespace Image
variable {C} (I : C.Image) (hv : ∃ L : HitFloor, L.Visible C.site.mass)
abbrev Y := I.result.Y
abbrev coeff (j : ℕ) := I.lift.quotient j

include hv in
theorem signed (j : ℕ) : K.Signed I.Y.chart (I.coeff j) := by
  obtain ⟨L,hl⟩ := hv
  have hp := (I.result.valid.2 L hl).2 (C.signed_coeff j)
  obtain ⟨a,ha⟩ := I.width
  have he : I.coeff j = I.Y.chart.W.normalize ((m-j) • a)
      ((fun p => C.C.coeff p j) ∘ I.result.R.map) := by
    unfold coeff Axis.CentreImage.quotient quotients Scales.normalize
    rw [ha,I.forward,Scales.monomial_nat]; rfl
  rw [he]
  exact hp.normalize _

include hv in
theorem goes : Tendsto I.lift.forward I.Y.box.ranges A.rest.ranges := by
  rw [I.forward]
  exact (I.result.valid.2 _ hv.choose_spec).1.goes

include hv in
theorem bounded {j : ℕ} (hj : j ≤ m) : I.Y.box.BoundedValues (I.coeff j) := by
  rcases lt_trichotomy j (m-1) with h|h|h
  · exact I.lift.quotient_bound h
  · subst j
    apply bounded_of_limit (c := 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((I.goes hv).prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
    have he : C.C.coeff (I.lift.forward z) (m-1) = 0 := C.C.chart.apply_restore hz
    rw [coeff,Axis.CentreImage.quotient,quotients,he,zero_div]
  have he : j=m := by omega
  subst j
  apply bounded_of_limit (c := C.C.g)
  have hp := I.goes hv
  refine (C.C.top.comp (hp.prodMk (C.C.base_limit.comp hp))).congr' (.of_forall fun z => ?_)
  rw [coeff,Axis.CentreImage.quotient,quotients,tsub_self,pow_zero,div_one]; rfl

include hv in
theorem coefficient_limits (j : ℕ) (hj : j ≤ m) : ∃ g, I.Y.box.Limits (I.coeff j) g := by
  obtain ⟨g,_,hg⟩ := (I.signed hv j).differentiated.bounded (I.bounded hv hj)
  exact ⟨g,hg⟩

include hv in
theorem coefficient_core (d : K.Differential) (w : K.WidthRules) (j : ℕ) (hj : j ≤ m) :
    Core I.Y.box.ranges (I.coeff j) :=
  d.core w (I.signed hv j) (I.bounded hv hj)

end Image
end Vertex.Centre
end Hilbert16.Insertion
