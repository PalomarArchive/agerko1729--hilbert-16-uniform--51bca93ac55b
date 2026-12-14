module

public import Hilbert16.Insertion.UpperWorkspace

@[expose] public section

/-! The absolute time coordinate of a derivative centre
is preserved on the independent input space. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

abbrev Raised := (C.raisedAxis h).Contacts (F ∘ (C.upper W).original) m

theorem original_goes : Tendsto W.original (C.raisedAxis h).rest.ranges A.rest.ranges := by
  rw [C.rest_ranges h]
  exact W.goes c

theorem original_near : Tendsto W.original (C.raisedAxis h).rest.nearby A.rest.nearby :=
  Box.nearby_map (C.original_goes h) (Eventually.of_forall fun _ => W.original.continuous.continuousAt)

theorem raised_field : (C.raisedAxis h).field (F ∘ (C.upper W).original) =
    A.field F ∘ (W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
  funext q
  change F ((C.upper W).original ((C.raisedAxis h).put q)) = _
  rw [C.raised_put h,C.raise_original]
  rfl

theorem raised_vertical (k : ℕ) : vertical ((C.raisedAxis h).field (F ∘ (C.upper W).original)) k =
    vertical (A.field F) k ∘ (W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
  rw [C.raised_field h]; rfl

theorem raised_contact : Nonempty (C.Raised h) := by
  let u := W.original.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have ht : Tendsto u ((C.raisedAxis h).rest.ranges ×ˢ 𝓝 (C.raisedAxis h).t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((C.original_goes h).comp tendsto_fst).prodMk tendsto_snd
  refine exists_contact C.C.order C.C.nonzero ?_ ?_ ?_
  · rw [C.raised_field h]
    exact (ht.eventually C.C.analytic).mono fun z hz => hz.comp (u.analyticAt _)
  · rw [C.raised_vertical h]
    exact C.C.top.comp ht
  intro j hj
  rw [C.raised_vertical h]
  exact (C.C.low _ hj).comp ht

theorem raised_jet (j) : Scales.jet (F ∘ (C.upper W).original) j (C.raisedAxis h).dir =
    Scales.jet F j A.dir ∘ (C.upper W).original := by
  funext z
  rw [← (C.raisedAxis h).put_unpack z]
  let q := (C.raisedAxis h).unpack z
  have he := congrFun ((C.raisedAxis h).jets (F := F ∘ (C.upper W).original) j) q
  rw [C.raised_vertical h,← A.jets] at he
  refine he.trans ?_
  change _ = Scales.jet F j A.dir ((C.upper W).original ((C.raisedAxis h).put q))
  rw [C.raised_put h,C.raise_original]
  rfl

variable (T : C.Raised h)

theorem raised_pivot : pivot T = pivot C.C ∘ (C.upper W).original := C.raised_jet h _

theorem centre_time : T.base =ᶠ[(C.raisedAxis h).rest.nearby] C.C.base ∘ W.original := by
  have hv := (C.raisedAxis h).root_contact T
  have hu : ∀ᶠ q in A.rest.nearby, (q,0) ∈ C.C.chart.U := by
    apply eventually_bind.mpr
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually C.C.chart.large] with z hz
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (C.C.chart.box.openSet.eventually_mem hz)
  filter_upwards [(C.original_near h).eventually hu,hv.near_limit.eventually (Metric.ball_mem_nhds _ C.C.chart.pos),
    hv.zero] with z hz ht he
  apply Eq.symm
  refine congrArg Prod.snd (C.C.chart.recover hz (Metric.ball_subset_closedBall ht) ?_)
  have hp := congrFun ((C.raisedAxis h).jets (F := F ∘ (C.upper W).original) (m-1)) (z,T.base z)
  rw [C.raised_vertical h] at hp
  exact hp.symm.trans he

end Hilbert16.Insertion.Vertex.Centre
