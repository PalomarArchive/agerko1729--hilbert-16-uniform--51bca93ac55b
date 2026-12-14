module

public import Hilbert16.Insertion.Lower
public import Hilbert16.Insertion.Bounded

@[expose] public section

/-! The unperturbed bounded lift has a triangular derivative. -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Insertion.Product
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {K : GraphRules} (I : K.conditioned.Image S) (V : I.chart.BoundedLift)


abbrev param : Parameter := ⟨V.φ,V.inc,I.chart.ratio ∘ V.φ,V.u,V.lim⟩
abbrev hor : V.box.X × V.box.Y →L[ℝ] I.D.box.X × I.D.box.Y := (param I V).old I.D.box
abbrev vert : V.box.X × V.box.Y →L[ℝ] ℝ := (param I V).value I.D.box

theorem horizontal : Tendsto (hor I V) V.box.ranges I.D.box.ranges := (param I V).goes I.D.box

theorem vertical : Tendsto (vert I V) V.box.ranges (𝓝 V.u) := (param I V).values I.D.box

variable (h : ∃ L : HitFloor, L.Visible S.mass) (hs : K.Placed S)
include h

theorem order : rank V.box = rank B.box := by
  have he := (Lower.conditioned I h).rank_eq
  have hu : rank V.axis.rest = rank I.D.box := rfl
  exact (rank_axis V.axis).symm.trans ((congrArg (· + 1) (hu.trans he)).trans (rank_axis A))

theorem large : Tendsto V.forward V.box.ranges (A.rest.ranges ×ˢ 𝓝 0) := by
  have he : Tendsto I.chart.forward I.D.box.ranges A.rest.ranges := I.forward ▸ (Lower.conditioned I h).goes
  have ht := (I.chart.small.comp (horizontal I V)).mul (vertical I V)
  rw [zero_mul] at ht
  exact (he.comp (horizontal I V)).prodMk ht

include hs
theorem analytic : ∀ᶠ z in V.box.ranges, AnalyticAt ℝ V.forward z := by
  have he : ∀ᶠ z in I.D.box.ranges, AnalyticAt ℝ I.chart.forward z := by
    rw [I.forward]; exact (Lower.conditioned I h).analytic
  have hu := (Lower.signed I h hs).differentiated.analytic
  filter_upwards [(horizontal I V).eventually (he.and hu)] with z hz
  have hv := (hor I V).analyticAt z
  exact (hz.1.comp hv).prod ((hz.2.comp hv).mul ((vert I V).analyticAt _))

theorem derivative : ∀ᶠ z in V.box.ranges, fderiv ℝ V.forward z =
    ((fderiv ℝ I.chart.forward (V.param z)).comp (hor I V)).prod
      (V.width z • vert I V + (z.2.2 • fderiv ℝ I.chart.width (V.param z)).comp (hor I V)) := by
  have he : ∀ᶠ z in I.D.box.ranges, DifferentiableAt ℝ I.chart.forward z := by
    rw [I.forward]; exact (Lower.conditioned I h).forward.diff
  have hu := (Lower.signed I h hs).differentiated.analytic
  filter_upwards [(horizontal I V).eventually (he.and hu)] with z hz
  have hv := (hor I V).hasFDerivAt (x := z)
  have hd := ((hz.1.hasFDerivAt.comp z hv).prodMk
    ((hz.2.differentiableAt.hasFDerivAt.comp z hv).mul (vert I V).hasFDerivAt)).fderiv
  exact hd

theorem inverse_bound (W : K.WidthRules) {U : HitFloor} (hv : U.Visible (V.width ∘ V.box.atHit)) :
    Controls U (fderiv ℝ V.forward ∘ V.box.atHit) (fun _ => ContinuousLinearMap.id ℝ _) := by
  let x := I.D.box.atHit ∘ V.φ
  let L := fderiv ℝ I.chart.forward ∘ x
  let D := fun i => I.chart.ratio (V.φ i) • fderiv ℝ I.chart.width (x i)
  let join := (ContinuousLinearEquiv.prodAssoc ℝ I.D.box.X I.D.box.Y ℝ).toContinuousLinearMap
  have ha : Controls U L (fun _ => ContinuousLinearMap.id ℝ _) := Lower.inverse_bound I h V.inc.tendsto_atTop hv
  have hb := W.slope (Lower.signed I h hs) (Box.bounded_of_limit I.chart.small)
  have hd : U.Moderate D := (Floor.moderate_of_limit V.lim).scalar (hb.moderate (I.D.box.hits.comp V.inc.tendsto_atTop))
  have ht := Controls.stretch (hor I V) (vert I V) join L D _ (fun _ => rfl) ha hd hv
  exact ht.congr ((V.box.hits.eventually (derivative I V h hs)).mono fun _ h => h.symm) .rfl

end Hilbert16.Insertion.Product
