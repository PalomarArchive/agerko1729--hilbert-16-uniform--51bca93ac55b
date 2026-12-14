module

public import Hilbert16.Flags.Intrinsic.Horizontal

@[expose] public section

/-! The seam criterion implies slope bounds for every bounded
element of the differential algebra. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {R : B.GermRing} (h : G.Reports R)
  (ho : ∀ g : B.Y → ℝ,AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.full)
  (hs : ∀ p : D.box.Y →L[ℝ] ℝ,p ∘ G.state ∈ R.full)
  {f : B.Scalar} (hf : f ∈ R.full) (hb : B.BoundedValues f)

include h ho hf in
lemma Reports.differentiated : G.W.Differentiated f :=
  ⟨(Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby,fun _ ha k v =>
    h.asymptotic (R.full.sub_mem (jet hf k v) (ho _ (axial_analytic ha k v)))⟩

include h hs hf hb in
lemma Reports.limit_free (v : B.X) : ∃ c,Tendsto (Scales.diff f (v,0)) B.ranges (𝓝 c) := by
  rcases h (partials hf (v,0)) with he|⟨⟨S⟩⟩
  · exact ⟨0,tendsto_const_nhds.congr' (he.filter_mono B.ranges_le_nearby).symm⟩
  rcases (h.directional_order v (h.state_trace hs).some hf hb S).eq_or_lt with h₀|hp
  · have ht := S.first.limit.self_of_nhds
    change 0 = S.first.order at h₀
    rw [← h₀,Scales.normalize_zero] at ht
    exact ⟨_,ht⟩
  exact ⟨0,(S.first.small hp).self_of_nhds⟩

include h ho hs hf hb
theorem Reports.partial_limit (v : B.X × B.Y) : ∃ c, Tendsto (Scales.diff f v) B.ranges (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.limit_free hs hf hb v.1
  obtain ⟨g,_,hg⟩ := (h.differentiated ho hf).bounded hb
  have hu : Tendsto (Scales.diff f (0,v.2)) B.ranges (𝓝 (axial g 1 v.2 B.b)) :=
    (hg.jets 1 v.2).congr' (hg.analytic.mono fun w hw => Scales.jet_one_eq_diff hw.differentiableAt _)
  refine ⟨_,(hc.add hu).congr' (.of_forall fun w => ?_)⟩
  unfold Scales.diff
  rw [← map_add]
  simp

theorem Reports.derivative_limit : ∃ T, Tendsto (fderiv ℝ f) B.ranges (𝓝 T) := by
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
  choose c hc using fun i => h.partial_limit ho hs hf hb (b i)
  exact ⟨∑ i, a i (c i),tendsto_finsetSum _ (fun i _ => ((a i).continuous.tendsto _).comp (hc i))⟩

theorem Reports.slope : BoundedSlope B.ranges f := by
  obtain ⟨T,hT⟩ := h.derivative_limit ho hs hf hb
  exact ⟨((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby).mono fun _ hx => hx.differentiableAt,
    ‖T‖+1,by positivity,hT.norm.eventually_le_const (lt_add_one _)⟩

end Hilbert16.Insertion.StateGraph
