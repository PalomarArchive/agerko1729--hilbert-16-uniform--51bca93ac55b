module

public import Hilbert16.Insertion.ProgramPlan

@[expose] public section

/-! The elementary lift requirements for explicitly recorded
answers. No claim about a coordinate change of unknown origin
is needed in these requirements. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)

structure Feedback : Prop where
  bounded : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image),
    (∃ L : HitFloor, L.Visible S.site.mass) → Nonempty I.lift.BoundedLift → Nonempty S.Scale
  escape : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Visible S.site.mass → I.lift.Escapes → Nonempty (X.Result F)
  realize : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Negligible S.site.mass → Plan K S.lower S.C.H (S.site.floor hw) → Nonempty (X.Result F)

variable {K} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  {S : X.Centre F A m} {L : HitFloor}

theorem Centre.Scale.ends (T : S.Scale) (hm : L.Visible S.site.mass)
    (ht : T.Y.Ends T.R.field (T.data.next L)) : X.Ends F L :=
  ⟨fun hv => ⟨T.extend (ht.1 (T.data.visible hv)).some⟩,
    fun hn => .rescale S T hm (ht.2 (T.data.negligible hn hm))⟩

theorem Feedback.positioned (H : Feedback K) (hp : S.site.Position L)
    (lower : ∀ δ, S.lower.Ends S.C.H δ)
    (smaller : ∀ T : S.Scale, T.Y.Ends T.R.field (T.data.next L)) : X.Ends F L := by
  cases hp with
  | coarse hw hm =>
    exact ⟨fun hv => (hv.not_negligible (S.site.coarse_negligible hw hm)).elim,
      fun _ => .coarse S hw hm ((lower L).2 hm)⟩
  | narrow hw hm =>
    exact ⟨fun _ => H.realize S L hw hm ((lower (S.site.floor hw)).2 hm),
      fun hn => ((S.site.narrow_visible hw hm).not_negligible hn).elim⟩
  | wide hm control =>
    obtain ⟨I⟩ := S.image ⟨L,hm⟩ ((lower L).1 hm).some
    rcases I.lift.alternatives with hb | ht
    · obtain ⟨T⟩ := H.bounded S I ⟨L,hm⟩ hb
      exact T.ends hm (smaller T)
    rcases control with hw | ⟨hw,hh⟩
    · exact ((ht.height_visible hm).not_negligible (hw.pull I.lift.inc.tendsto_atTop)).elim
    exact ⟨fun _ => H.escape S I L hw hh ht,fun hn =>
      ((ht.field_visible hm).not_negligible (hn.pull I.lift.inc.tendsto_atTop)).elim⟩

theorem regular (W : K.WidthRules) (hf : F ∈ K.algebra X.chart) {g : X.box.Y → ℝ}
    (hl : X.box.Limits F g) (ho : A.Order g 1) (hz : g X.box.b = 0) : X.Ends F L := by
  have ht : Tendsto F X.box.ranges (𝓝 0) := hz ▸ hl.values
  refine ⟨fun hv => simple W hf hl ho hv.nonzero ht,fun hh => ?_⟩
  obtain ⟨C⟩ := ho.simple hl
  exact .simple hf A C (ZeroGraph.root C ht (ho.data hl).1 (A.vertical_limit hl 1)) hh

theorem ends_first (H : X.chart.W.First F) (ha : 0 ≤ H.order)
    (hn : X.chart.W.normalize H.order F ∈ K.algebra X.chart)
    (he : L.Visible (X.chart.values (X.chart.W.monomial H.order)) ∨
      L.Negligible (X.chart.values (X.chart.W.monomial H.order)))
    (h : X.Ends (X.chart.W.normalize H.order F) L) : X.Ends F L := by
  let a := X.chart.W.monomial H.order
  let G := X.chart.W.normalize H.order F
  have heq : ∀ᶠ i in atTop, X.chart.values F i = X.chart.values a i * X.chart.values G i :=
    Eventually.of_forall fun _ => (mul_div_cancel₀ _ (X.chart.W.pos _ _).ne').symm
  refine ⟨fun hv => ?_,fun hh => ?_⟩
  · exact ⟨Result.normalize H ha (h.1 (hv.factor (Records.monomial_moderate ha L) heq)).some⟩
  rcases he with he | he
  · exact .divide H ha he (h.2 (hh.factor he heq))
  exact .small H hn he

end Hilbert16.Insertion.Vertex
