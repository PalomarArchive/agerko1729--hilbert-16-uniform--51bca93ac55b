module

public import Hilbert16.Flags.SpanGrowth

@[expose] public section

/-! The full derivative of a bounded signed expression has
a finite norm limit on the chart. Iterating the same argument
bounds every mixed jet. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Complexify Box.GermRing
private theorem sum_rate {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Finset I} {f : I → X → Y}
    {p : Filter X} {U : X → ℝ} {k : ℕ} (hu : Tendsto U p atTop)
    (h : ∀ i ∈ s, JetRate p U id 0 k 0 (f i)) : JetRate p U id 0 k 0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact JetRate.const hu _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hu

namespace StateGraph
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f)
include h hf hb

theorem Linked.partial_limit (v : B.X × B.Y) : ∃ c, Tendsto (Scales.diff f v) B.ranges (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.horizontal_limit v.1 hf hb
  obtain ⟨g,_,hg⟩ := (h.probe.presented_differentiated hf).bounded hb
  have hu : Tendsto (Scales.diff f (0,v.2)) B.ranges (𝓝 (axial g 1 v.2 B.b)) :=
    (hg.jets 1 v.2).congr' (hg.analytic.mono fun w hw => Scales.jet_one_eq_diff hw.differentiableAt _)
  refine ⟨_,(hc.add hu).congr' (.of_forall fun w => ?_)⟩
  unfold Scales.diff
  rw [← map_add]
  simp

theorem Linked.derivative_limit : ∃ T, Tendsto (fderiv ℝ f) B.ranges (𝓝 T) := by
  let X := B.X × B.Y
  let b := Module.finBasis ℝ X
  let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
  have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  choose c hc using fun i => h.partial_limit hf hb (b i)
  exact ⟨∑ i, a i (c i),tendsto_finsetSum _ (fun i _ => ((a i).continuous.tendsto _).comp (hc i))⟩

theorem Linked.slope : BoundedSlope B.ranges f := by
  obtain ⟨T,hT⟩ := h.derivative_limit hf hb
  exact ⟨((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby).mono fun _ hx => hx.differentiableAt,
    ‖T‖+1,by positivity,hT.norm.eventually_le_const (lt_add_one _)⟩

theorem Linked.core : Core B.ranges f := by
  apply Core.of_rates (h.probe.presented_differentiated hf).analytic
  intro p hp U hu k
  induction k generalizing f with
  | zero =>
    obtain ⟨g,_,hg⟩ := (h.probe.presented_differentiated hf).bounded hb
    exact Implicit.Rate.bounded hu ((hg.values.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  | succ k ih =>
    refine ⟨(ih hf hb).value,((h.probe.presented_differentiated hf).analytic.filter_mono hp).mono
      fun _ haz => haz.eventually_analyticAt.mono fun _ h' => h'.differentiableAt,?_⟩
    rw [sub_zero]
    let X := B.X × B.Y
    let b := Module.finBasis ℝ X
    let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
    have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
      simp only [← map_smul,← map_sum,b.sum_repr]
    rw [he]
    exact sum_rate hu fun i _ => (ih (partials hf _) (partial_bounded (h.slope hf hb) _)).linear hu (a i)

end StateGraph

theorem stationary_slope {B : Chart} {F} (h : stationaryRules.Signed B F) (hb : B.box.BoundedValues F) :
    BoundedSlope B.box.ranges F := by
  cases h with
  | intro G hg hf => exact hg.choose_spec.slope (hg.choose_spec.universal_le hf) hb

end Hilbert16.Insertion

