module

public import Hilbert16.Insertion.First.Shadow
public import Hilbert16.Insertion.First.Smooth
public import Hilbert16.Insertion.First.Weight

@[expose] public section

/-! Mixed jets from the unperturbed lower image. A moving
weight is evaluated on its own chart before comparison. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)

variable {α : Type} {D : System α}

abbrev oldCoefficient (W : Workspace C.lower D) (e : Exponent (D.n+1)) (j : ℕ) (z : W.Inputs) :=
  C.C.coeff (W.original z) j / W.factor e z^(m-j)

namespace Image
variable {C Y} (I : C.Image) {L N : HitFloor} {U : I.Y.fields}
    (v : View C.lower {C.C.H} I.Y L U)
    {e : Exponent (I.Y.system.n+1)} (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward)
    (hw : I.lift.width = I.Y.chart.W.monomial e)
include hv hw

theorem coefficient_eq (j : ℕ) :
    C.oldCoefficient v.W e j ∘ v.p =ᶠ[I.Y.box.nearby] I.coeff j := by
  have hg : v.W.factor e ∘ v.p =ᶠ[I.Y.box.nearby] I.lift.width := by
    rw [hw,I.Y.graph.mono]
    exact v.agree.fun_comp _
  filter_upwards [hv,hg] with z hz he
  exact congrArg₂ (fun p μ => C.C.coeff p j / μ^(m-j)) hz he

variable {M : v.W.Setup Y} (Q : M.Cursor I.Y.box.Y) {ξ : ℕ → Y.points} {x : ℕ → I.Y.points}
    (he : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ I.Y.native ∘ x) (hx : Tendsto x atTop I.Y.box.ranges)
    (hs : ∃ H : HitFloor, H.Visible C.site.mass) (T : C.Finish Q.Z)
    {μ : Q.Z.box.Scalar} {j : ℕ} (hj : j ≤ m)
include he hx hs hj

theorem reference_jets (hu : JetTest.Smooth Q.Z.box (T.normalized μ j))
    (hb : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (I.Y.native ∘ x) ξ) k (T.normalized μ j)
      (C.oldCoefficient v.W e j ∘ M.project ∘ Q.ref v.states)) :
    ∃ G : I.Y.box.Y → ℝ, JetTest.Ordinary Q.Z.box (T.normalized μ j) (JetTest.transferred Q.originalAxis G) := by
  obtain ⟨g,hg⟩ := I.coefficient_limits hs j hj
  exact ⟨g,Q.transfer he hx (I.coefficient_eq v hv hw j) hg hu hb⟩

theorem fixed_jets {E : Q.Z.box.Axis} (hz : Q.originalAxis E.dir = 0)
    (hb : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (I.Y.native ∘ x) ξ) k (T.absCoeff j)
      (C.oldCoefficient v.W e j ∘ M.project ∘ Q.ref v.states)) :
    JetTest.Fixed {E} (T.absCoeff j) := by
  obtain ⟨g,hg⟩ := I.reference_jets v hv hw Q he hx hs T hj (T.smooth_absolute j) hb
  exact hg.fixed _ (by simpa)

end Image
end Vertex.Centre
end Hilbert16.Insertion

