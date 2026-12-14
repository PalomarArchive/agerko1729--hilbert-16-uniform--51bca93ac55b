module

public import Hilbert16.Flags.Intrinsic.Unique
public import Hilbert16.Flags.Intrinsic.Protocol

@[expose] public section

/-! Real scalar solves extend to the blurred input filter. The
extended pivot and its represented derivative agree there by
uniqueness of analytic continuation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Parameter
open Elimination
variable (P : Parameter) (B : Box)

lemma join_blur : Tendsto (P.join B) (B.blurred ×ˢ 𝓝 P.c) (P.box B).blurred :=
  (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)

def joinLinear : (B.X × B.Y) × ℝ →L[ℝ] (P.box B).X × (P.box B).Y :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).toContinuousLinearMap

lemma vertical_join {k : (P.box B).Scalar} {q : (B.X × B.Y) × ℝ} (h : DifferentiableAt ℝ k (P.join B q)) :
    vertical (k ∘ P.join B) 1 q = Scales.diff k (0,0,1) (P.join B q) := by
  let J := P.joinLinear B
  change vertical (k ∘ P.join B) (0+1) q = _
  have ht := h.hasFDerivAt.comp q J.hasFDerivAt
  rw [vertical_succ (by rw [vertical_zero];exact ht.differentiableAt),vertical_zero,ht.fderiv]
  rfl

end Hilbert16.Insertion.Parameter
namespace Hilbert16.Insertion.StateGraph
open Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {P : Parameter}
  {H : StateGraph D (P.box B)} {R : (P.box B).GermRing} {F : (P.box B).Scalar} {u : B.Scalar}

lemma Reports.diff_blur {R : B.GermRing} (h : G.Reports R) {f k : B.Scalar} (hf : f ∈ R.full)
    {v : B.X × B.Y} {c : ℝ} (ht : Tendsto (Scales.diff f v) B.ranges (𝓝 c))
    (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ k q) (he : k =ᶠ[B.nearby] f) :
    Tendsto (Scales.diff k v) B.blurred (𝓝 c) := by
  obtain ⟨T⟩ := h.trace (partials hf v) ht
  exact (T.at_center ht).congr' (Box.blur_slope ha T.analytic he T.reads).symm

variable (h : G.RealPivot P H F u) (report : H.Reports R) (hf : F ∈ R.full)
include h report hf

theorem RealPivot.coordinate {k : (P.box B).Scalar}
    (ha : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ k x) (he : k =ᶠ[(P.box B).nearby] F) :
    Nonempty (Coordinate B.blurred (k ∘ P.join B) P.c) := by
  obtain ⟨c,hc,hd⟩ := h.simple
  have hv := (report.diff_blur hf hd ha he).comp (P.join_blur B)
  have hu := (report.limit_blur hf h.base ha he).comp (P.join_blur B)
  have ht := (P.join_blur B).eventually ha
  have hx : Tendsto (vertical (k ∘ P.join B) 1) (B.blurred ×ˢ 𝓝 P.c) (𝓝 c) :=
    hv.congr' (ht.mono fun _ ht => (P.vertical_join B ht.differentiableAt).symm)
  have hk : ∀ᶠ x in B.blurred ×ˢ 𝓝 P.c,AnalyticAt ℝ (k ∘ P.join B) x :=
    ht.mono fun x ht => ht.comp_of_eq ((P.joinLinear B).analyticAt x) rfl
  simpa only [Nat.sub_self,vertical_zero] using contact one_pos hc hk hx (by simpa only [Nat.sub_self,vertical_zero] using hu)

omit report hf in
lemma RealPivot.section_near : Tendsto (P.sectionAt u) B.nearby (P.box B).nearby :=
  (P.join_nearby B).comp (tendsto_id.prodMk (Box.tendsto_nearby h.limit (h.analytic.mono fun _ hx => hx.continuousAt)))

structure RootOnBlur (P : Parameter) (F : (P.box B).Scalar) (u : B.Scalar) where
  field : (P.box B).Scalar
  analytic : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ field x
  reads : field =ᶠ[(P.box B).nearby] F
  chart : Coordinate B.blurred (field ∘ P.join B) P.c
  agrees : Prod.snd ∘ chart.centre =ᶠ[B.nearby] u

theorem RealPivot.restored : Nonempty (RootOnBlur P F u) := by
  obtain ⟨T⟩ := report.trace hf h.base
  obtain ⟨C⟩ := h.coordinate report hf T.analytic T.reads
  refine ⟨⟨T.value,T.analytic,T.reads,C,?_⟩⟩
  have hv := Box.tendsto_nearby h.limit (h.analytic.mono fun _ hx => hx.continuousAt)
  filter_upwards [((tendsto_id.mono_right B.nearby_le_blurred).prodMk tendsto_const_nhds).eventually C.large,
    hv.eventually (Metric.closedBall_mem_nhds _ C.pos),h.section_near.eventually T.reads,h.zero] with x hu hx he hz
  exact congrArg Prod.snd (C.recover hu hx (he.trans hz))

end Hilbert16.Insertion.StateGraph
