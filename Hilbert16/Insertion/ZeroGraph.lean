module

public import Hilbert16.Insertion.Restriction

@[expose] public section

/-! Restricting to a regular equation which vanishes at the anchors. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.ZeroGraph
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)

def embed := A.put ∘ C.centre

theorem goes : Tendsto (embed C) A.rest.ranges B.ranges :=
  A.put_limit.comp (tendsto_id.prodMk (C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))

theorem large : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.U := (tendsto_id.prodMk tendsto_const_nhds) C.large

theorem analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (embed C) p := by
  filter_upwards [large C] with p hp
  exact (A.analytic _).comp ((C.analytic _ hp).comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const))

theorem vanishes : ∀ᶠ p in A.rest.ranges, ∀ᶠ q in 𝓝 p, F (embed C q) = 0 := by
  filter_upwards [large C] with p hp
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (C.box.openSet.eventually_mem hp)] with z hz
  exact C.apply_restore hz

theorem injective : Injective (embed C) := by
  intro u v he
  have hh := congrArg Prod.fst (A.injective he)
  exact hh

variable (hz : ∀ᶠ i in atTop, F (B.atHit i) = 0)
include hz in
theorem anchor : ∀ᶠ i in atTop, embed C (A.rest.atHit i) = B.atHit i := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  filter_upwards [A.rest.hits.eventually (large C),A.z_limit.eventually (Metric.closedBall_mem_nhds _ C.pos),hz]
    with i hi hb h
  exact (congrArg A.put (C.recover hi hb ((congrArg F (he i)).trans h))).trans (he i)

def change : B.Change A.rest where
  σ := id
  inc := strictMono_id
  dim := by have := A.dim; omega
  map := embed C
  hit := anchor C hz
  cont := (A.rest.hits.eventually (analytic C)).mono fun _ h => h.continuousAt
  unique := Eventually.of_forall fun _ => Eventually.of_forall fun _ he => injective C he
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd.comp ((goes C).comp (A.rest.slice_limit A.rest.b))

variable {α : Type} {D : System α} (G : StateGraph D B)

theorem lower : ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.free = G.free ∧
    ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C := by
  have ha : ∀ᶠ z in A.rest.ranges, AnalyticAt ℝ (G.state ∘ embed C) z := by
    filter_upwards [analytic C,(goes C).eventually G.analytic] with z h k
    exact k.comp h
  obtain ⟨H,he,hc,hh⟩ := StateGraph.exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (goes C)) ha
  exact ⟨H,hc,he,hh.mono fun _ hx => hx.mono fun z h => Prod.ext (DFunLike.congr_fun he z.1) h⟩

theorem compatible (H : StateGraph D A.rest) (he : ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C) :
    G.chart.Compatible H.chart (change C hz) := by
  intro a
  have ht : H.chart.Monomial (H.W.monomial a) := ⟨a,H.chart.basic a⟩
  refine ht.congr ?_
  filter_upwards [(A.rest.slice_limit A.rest.b).eventually he] with z h
  change H.W.monomial a _ = G.W.monomial a _
  rw [H.mono,G.mono]
  exact congrArg (D.W.monomial a) h.self_of_nhds

end Hilbert16.Insertion.ZeroGraph
