module

public import Hilbert16.Insertion.Certificate.Trace
public import Hilbert16.Insertion.Certificate.Calculation
public import Hilbert16.Insertion.ProgramSigned
public import Hilbert16.Insertion.SurfaceEquation

@[expose] public section

/-! # Signed denominators for equations and velocities of a recorded calculation -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)

structure Certified : Prop where
  available : X.available U
  terms : ∀ f ∈ U,Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f
  trace : Insertion.Certified.Trace K (v.W.ring S) X.chart L v.p

theorem certified_ordinary (a : X.box.Y →L[ℝ] ℝ) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (a ∘ Prod.snd) := by
  have h : (a.comp v.recover) ∘ Prod.snd ∈ v.W.ring S :=
    RawTerm.input (.inl (.inl (.inr ⟨_,rfl⟩)))
  have ht := (Insertion.Certified.from_base (D:=X.chart) (K:=K) (L:=L) (p:=v.p) h).add
    (Insertion.Certified.from_base (RawTerm.const (S:=v.W.inputs S) (a v.offset)))
  exact ht.congr (Eventually.of_forall fun z => (map_add a _ _).symm.trans (congrArg a (v.restored z)))

theorem certified_weight (a : Exponent X.chart.n) (ha : 0 ≤ a) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p (X.graph.W.monomial a) := by
  have h : X.system.W.monomial a ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inr ⟨a,ha,rfl⟩)
  rw [X.graph.mono]
  exact (Insertion.Certified.from_base h).congr (v.agree.fun_comp _)

theorem certified_equation {F : X.box.Scalar} (h : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F) :
    ∃ e : v.Equation F,e.den ∘ v.p ∈ K.algebra X.chart := by
  obtain ⟨a,ha,b,hb,hd,hb',he⟩ := h
  refine ⟨⟨a,b,ha,hb,hd,?_⟩,hb'⟩
  filter_upwards [hd.nonzero,he] with z hz he
  rw [Pi.mul_apply,he]
  exact (div_mul_cancel₀ _ hz).symm

variable (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules) (h : v.Certified)

include h hb hs in
theorem certified_model : Insertion.Certified.Model K (v.W.ring S) X.chart L v.p :=
  h.trace.raw v.goes (v.W.core hb hs v.c)

include d w h in
theorem certified_signed {f} (hf : Calculated X.chart L U f) : K.Signed X.chart f :=
  hf.signed d w (.intro X.graph X.good (K.algebra X.chart).zero_mem)
    (fun _ hu => .intro X.graph X.good (h.available _ hu))

include hb hs d w h
theorem certificate {f} (hf : Calculated X.chart L U f) :
    Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p f :=
  hf.certificate d w (.intro X.graph X.good (K.algebra X.chart).zero_mem)
    (fun _ hu => .intro X.graph X.good (h.available _ hu)) (v.certified_model hb hs h)
    h.terms v.certified_ordinary v.certified_weight

theorem equation {f} (hf : Calculated X.chart L U f) :
    ∃ e : v.Equation f,e.den ∘ v.p ∈ K.algebra X.chart :=
  v.certified_equation (v.certificate hb hs d w h hf)

end View
end Hilbert16.Insertion

