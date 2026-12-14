module

public import Hilbert16.Insertion.CentreJacobian
public import Hilbert16.Insertion.GraphDimension

@[expose] public section

/-! Conditioning of a visible regular promotion at every visible floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (clock L)} {A : B.Axis} {F : B.Scalar}
  (V : GraphSolution P A F)

theorem goes : Tendsto V.project (P.axis A).rest.ranges B.ranges := P.goes.comp (ZeroGraph.goes V.C)

theorem analytic : ∀ᶠ z in (P.axis A).rest.ranges, AnalyticAt ℝ V.project z :=
  (ZeroGraph.analytic V.C).mono fun _ h => (P.old.analyticAt _).comp h

theorem jacobian (hf : BoundedSlope B.ranges F) :
    ∀ᶠ z in (P.axis A).rest.ranges,
      (P.jacobian (V.embed z)).comp (fderiv ℝ V.embed z) =
        (fderiv ℝ V.project z).prod ((V.ε⁻¹ • fderiv ℝ F (V.project z)).comp (fderiv ℝ V.project z)) := by
  filter_upwards [ZeroGraph.analytic V.C,V.same,(ZeroGraph.goes V.C).eventually P.smooth_width,
    V.goes.eventually hf.diff] with z he hs hw hf
  have ha := P.old.hasFDerivAt.comp z he.differentiableAt.hasFDerivAt
  have hk : (P.liftWidth ∘ V.embed) =ᶠ[𝓝 z] (V.ε⁻¹ • F) ∘ V.project := by
    filter_upwards [hs] with y hy
    change _ = V.ε⁻¹ * (F ∘ V.project) y
    rw [hy,height,← mul_assoc,inv_mul_cancel₀ V.sign,one_mul]
    rfl
  have h₁ := (hf.hasFDerivAt.const_smul V.ε⁻¹).comp z ha.differentiableAt.hasFDerivAt
  have h₂ := hw.differentiableAt.hasFDerivAt.comp z he.differentiableAt.hasFDerivAt
  have h := h₂.unique (h₁.congr_of_eventuallyEq hk)
  exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun ha.fderiv.symm v) (DFunLike.congr_fun h v)

variable {ι : Type*} {l : Filter ι} {U : Floor l} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}

set_option maxHeartbeats 600000 in
theorem controls (hg : G.Tame) (hf : BoundedSlope B.ranges F) (hp : Tendsto p l (P.axis A).rest.ranges)
    (hv : U.Visible (F ∘ V.project ∘ p)) :
    Controls U (fderiv ℝ V.project ∘ p) (fun _ => ContinuousLinearMap.id ℝ _) := by
  let x := V.embed ∘ p
  have hx : Tendsto x l P.box.ranges := (ZeroGraph.goes V.C).comp hp
  have hw : U.Visible (P.liftWidth ∘ x) :=
    hv.factor (Floor.moderate_const V.ε) ((hp.eventually V.same).mono fun _ h => h.self_of_nhds)
  have ha := P.controls hg hx hw
  let J := fderiv ℝ V.project ∘ p
  have hu : U.Moderate (fun i => V.ε⁻¹ • fderiv ℝ F (V.project (p i))) :=
    (Floor.moderate_const V.ε⁻¹).product (hf.moderate (V.goes.comp hp))
      (Eventually.of_forall fun _ => (norm_smul _ _).le)
  have hb : Controls U J (fderiv ℝ V.embed ∘ p) := by
    apply ha.recover
    exact ((Controls.refl J).pair ((Controls.refl J).post hu)).congr .rfl
      ((hp.eventually (V.jacobian hf)).mono fun _ h => h.symm)
  exact hb.trans (ZeroGraph.controls V.C hp)

theorem inverse_bound (hg : G.Tame) (hf : BoundedSlope B.ranges F) (U : HitFloor)
    (hv : U.Visible (G.chart.values F)) :
    Controls (U.pull P.inc.tendsto_atTop) (fderiv ℝ V.change.map ∘ (P.axis A).rest.atHit)
      (fun _ => ContinuousLinearMap.id ℝ _) :=
  V.controls hg hf (P.axis A).rest.hits
    ((hv.pull P.inc.tendsto_atTop).congr (V.hit.mono fun _ h => congrArg F h.symm))

end Hilbert16.Insertion.GraphSolution
