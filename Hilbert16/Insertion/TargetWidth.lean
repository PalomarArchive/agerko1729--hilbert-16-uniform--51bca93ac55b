module

public import Hilbert16.Insertion.AxisSlope
public import Hilbert16.Insertion.LiftSlope

@[expose] public section

/-!
# A variable-width target in a regular ordinary equation

Insert the width on the calling layout, retaining the
transverse variable as a temporary unknown. Vanishing
of the width derivative gives the same limiting Jacobian.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphLift
open Elimination Box Box.Axis Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L)) (A : B.Axis)

def variableTarget (F : B.Scalar) (ε : ℝ) : P.box.Scalar := fun z => F (P.old z) - ε * P.liftWidth z

theorem smooth_target {F} (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (ε) :
    ∀ᶠ z in P.box.ranges, AnalyticAt ℝ (P.variableTarget F ε) z := by
  filter_upwards [P.goes.eventually ha,P.smooth_width] with z ha hb
  exact (ha.comp (P.old.analyticAt z)).sub (analyticAt_const.mul hb)

theorem target_first {F} (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) (ε) :
    ∀ᶠ z in (P.axis A).rest.ranges ×ˢ 𝓝 (P.axis A).t,
      vertical ((P.axis A).field (P.variableTarget F ε)) 1 z =
        vertical (A.field F) 1 (P.lower A z.1,z.2) - ε * vertical ((P.axis A).field P.liftWidth) 1 z := by
  let H := P.axis A
  filter_upwards [H.put_limit.eventually (P.goes.eventually ha),H.put_limit.eventually P.smooth_width] with z ha hb
  have ht := (ha.comp (P.old.analyticAt _)).differentiableAt
  have hu := hb.differentiableAt
  have he : vertical (A.field F) 1 (P.lower A z.1,z.2) = vertical (H.field (F ∘ P.old)) 1 z := rfl
  have hj := ht.hasFDerivAt.sub (hu.hasFDerivAt.const_smul ε)
  have hv : DifferentiableAt ℝ (P.variableTarget F ε) (H.put z) := hj.differentiableAt
  have hh : fderiv ℝ (P.variableTarget F ε) (H.put z) = _ := hj.fderiv
  rw [he,H.first_jet hv,H.first_jet ht,H.first_jet hu,hh]
  rfl

theorem regular_target {F : B.Scalar} (hg : G.Tame) (ε : ℝ) {c : ℝ} (hc : c ≠ 0)
    (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    (hz : Tendsto (A.field F) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0)) :
    Nonempty ((P.axis A).Simple (P.variableTarget F ε)) := by
  let H := P.axis A
  have ht : Tendsto (fun z : ((P.box.X × H.E) × ℝ) => (P.lower A z.1,z.2))
      (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
  have hw := (P.width_small (Reexpansion.time L)).comp H.put_limit
  have hu := H.first_small (P.smooth_width.mono fun _ h => h.differentiableAt) (P.slope hg (Reexpansion.time L))
  have h₁ : Tendsto (vertical (H.field (P.variableTarget F ε)) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 c) := by
    have hh := (hd.comp ht).sub (hu.const_mul ε)
    rw [mul_zero,sub_zero] at hh
    exact hh.congr' ((P.target_first A ha ε).mono fun _ he => he.symm)
  have h₀ : Tendsto (vertical (H.field (P.variableTarget F ε)) 0) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
    rw [vertical_zero]
    have hh := (hz.comp ht).sub (hw.const_mul ε)
    rw [mul_zero,sub_zero] at hh
    exact hh
  have hA : ∀ᶠ z in H.rest.ranges ×ˢ 𝓝 H.t, AnalyticAt ℝ (H.field (P.variableTarget F ε)) z :=
    (H.put_limit.eventually (P.smooth_target ha ε)).mono fun z h => h.comp (H.analytic z)
  simpa only [vertical_zero,Nat.sub_self] using contact one_pos hc hA h₁ h₀

end Hilbert16.Insertion.GraphLift
