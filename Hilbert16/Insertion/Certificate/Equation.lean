module

public import Hilbert16.Insertion.Certificate.View

@[expose] public section

/-! # Signed diagonal of a cleared implicit equation -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Equation
variable {v} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar} (e : v.Equation F)
    (hd : e.den ∘ v.p ∈ K.algebra X.chart) (hf : F∈K.algebra X.chart)
    (d : K.Differential) (w : K.WidthRules)

theorem row_certificate (u : v.W.Ord) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (fun z => e.row z u) :=
  Insertion.Certified.from_base (R:=v.W.ring S) (p:=v.p) (D:=X.chart) (L:=L) (RawTerm.diff e.nh (0,u))

include hd in
theorem certifies : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F := by
  refine ⟨_,e.nh,_,e.dh,e.vis,hd,?_⟩
  filter_upwards [e.eq,e.vis.nonzero] with z hz hn
  exact (eq_div_iff hn).mpr hz.symm

include hd hf d in
theorem diagonal_signed (A : X.box.Axis) : e.diagonal A ∈ K.algebra X.chart :=
  (K.algebra X.chart).mul_mem hd (d.partials (.intro X.graph X.good hf) (0,A.dir)).mem

include hd hf d w in
theorem certified_inverse (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (h : v.Certified) (ht : A.RootGraph F t) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (e.diagonal A)⁻¹ :=
  ((Insertion.Certified.from_base e.dh).mul ((v.certified_model hb hs h).diff (e.certifies hd) _)).inv
    (e.diagonal_divisor hb hs ht) (e.diagonal_signed hd hf d A) w

end Equation
end View
end Hilbert16.Insertion

