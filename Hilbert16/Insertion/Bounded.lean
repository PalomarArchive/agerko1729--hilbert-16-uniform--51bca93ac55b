module

public import Hilbert16.Insertion.Escape

@[expose] public section

/-!
# The product reference over a visible centre (§8.89, step 5)

The rescaling residual is independent. Its reference width
is exactly the lower monomial, with zero change to its
ordinary arguments.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {P : Language} (I : P.Image S)

def SmoothScales (D : Chart) : Prop :=
  ∀ a, ∀ᶠ i in atTop, ContinuousAt (D.W.monomial a) (D.box.atHit i)

theorem localChart (h : SmoothScales I.D) : I.chart.LocalChart := by
  obtain ⟨a,ha⟩ := I.width
  constructor
  · rw [I.forward,ha]
    exact I.R.cont.and (h a)
  · rw [I.forward]
    exact I.R.unique

namespace Product
variable (V : I.chart.BoundedLift)

abbrev residual : Residual ℝ := ⟨I.chart.ratio ∘ V.φ,V.u,V.lim⟩
abbrev chart := (residual I V).chart (I.D.sub V.φ V.inc)

theorem box : (chart I V).box = V.box := rfl

theorem monomial : (chart I V).Monomial V.width := by
  obtain ⟨a,ha⟩ := I.width
  have h : (I.D.sub V.φ V.inc).Monomial I.chart.width := by
    rw [ha]
    exact ⟨a,(I.D.sub V.φ V.inc).basic a⟩
  exact (residual I V).mono h

theorem small : Tendsto (V.width ∘ V.box.atHit) atTop (𝓝 0) :=
  (I.chart.small.comp I.D.box.hits).comp V.inc.tendsto_atTop

theorem mass : Tendsto (fun i => S.mass (I.chart.σ (V.φ i)) / V.width (V.box.atHit i)^(2*m.factorial))
    atTop (𝓝 I.chart.limit) := I.chart.unit_ratio.comp V.inc.tendsto_atTop

theorem lower_limit :
    Tendsto (fun t : ℕ × V.box.Y => (V.φ t.1,t.2.1)) V.box.slices I.D.box.slices :=
  (V.inc.tendsto_atTop.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

variable (h : I.chart.LocalChart)

theorem range : (V.product h).Range where
  dim := V.dim I.R.dim
  fixed := by
    filter_upwards [(lower_limit I V).eventually I.R.fixed] with t ht
    change (I.chart.forward (I.D.box.slice (V.φ t.1,t.2.1))).1 = B.box.x (I.chart.σ (V.φ t.1))
    rw [I.forward,I.index]
    exact ht
  param := by
    have ht := tendsto_snd.comp (I.chart.large.comp (lower_limit I V))
    exact ht
  height := by
    have ht : Tendsto (fun t : ℕ × V.box.Y => t.2.2) V.box.slices (𝓝 V.u) :=
      (continuous_snd.tendsto _).comp tendsto_snd
    have hs := ((I.chart.small.comp (I.D.box.slice_limit _)).comp (lower_limit I V)).mul ht
    rw [zero_mul] at hs
    exact hs

theorem mass_cost {L : HitFloor} (hm : L.Visible S.mass) :
    (L.pull (V.product h).inc.tendsto_atTop).Visible (V.width ∘ V.box.atHit) :=
  (I.chart.width_visible hm).pull V.inc.tendsto_atTop

theorem field_cost {L : HitFloor} (hm : L.Visible (B.values F)) :
    (L.pull (V.product h).inc.tendsto_atTop).Visible (V.width ∘ V.box.atHit) := by
  obtain ⟨c,hc⟩ := V.reference.bounded
  have hb : ∀ᶠ i in atTop, ‖(V.product h).field (V.box.atHit i)‖ ≤ c := by
    filter_upwards [(tendsto_id.prodMk V.box.hy).eventually hc] with i hi
    simp only [SectionWidth.numerator,SectionWidth.size,horizontal,height,CentreImage.BoundedLift.coords] at hi
    exact hi
  have hu : (L.pull (V.product h).inc.tendsto_atTop).Visible (fun i => V.width (V.box.atHit i)^m) :=
    (hm.pull (V.product h).inc.tendsto_atTop).factor (Floor.moderate_of_bounded hb)
      ((V.product h).atHits.mono fun _ he => he.trans (mul_comm _ _))
  exact hu.of_pow (by have := S.C.order; omega) (small I V)

end Product
end Hilbert16.Insertion
