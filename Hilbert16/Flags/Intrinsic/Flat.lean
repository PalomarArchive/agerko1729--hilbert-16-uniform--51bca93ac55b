module

public import Hilbert16.Flags.Intrinsic.Protocol

@[expose] public section

/-! An ordinary analytic state has a joint analytic representative
on the enlarged free chart. Its nominal complex background remains
the correct one throughout that enlargement. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)

structure FlatState where
  fn : B.Y → D.box.Y
  regular : AnalyticAt ℝ fn B.b
  reads : fn ∘ Prod.snd =ᶠ[B.nearby] G.state

variable {G}
lemma AffineState.flat (h : G.AffineState) : Nonempty G.FlatState := by
  obtain ⟨a,c,he⟩ := h
  exact ⟨⟨fun y => a y+c,(a.analyticAt B.b).add analyticAt_const,he.symm⟩⟩

namespace FlatState
variable (V : G.FlatState) {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

include V

lemma center : V.fn B.b = G.c := by
  have : B.ranges.NeBot := B.hits.neBot
  exact tendsto_nhds_unique ((V.regular.continuousAt.tendsto.comp tendsto_snd).congr'
    (V.reads.filter_mono B.ranges_le_nearby)) G.target

lemma linked : ∃ bg,G.Linked bg := by
  choose bg ha he using fun i => extend_local ((D.bg_analytic i _).comp V.regular)
  have ht : Tendsto Prod.snd B.nearby (𝓝 B.b) := tendsto_snd.mono_left B.nearby_le_blurred
  refine ⟨bg,fun i _ => ha i,?_⟩
  filter_upwards [ht.eventually (eventually_all.mpr he),V.reads] with w hw hv i _
  exact (hw i).trans (congrArg (Complex.ofReal ∘ D.bg i) hv)

lemma agrees (h : G.Linked bg) :
    ∀ᶠ y in 𝓝 B.b,∀ i,D.M.dep i → bg i (incline B.Y y) = D.bg i (V.fn y) := by
  filter_upwards [Box.ordinary_near ((h.agrees.and V.reads).filter_mono B.ranges_le_nearby)] with y hy
  obtain ⟨x,hx,he⟩ := ((B.hx.prodMk (tendsto_const_nhds (x:=y))).eventually hy).exists
  exact fun i hi => (hx i hi).trans (congrArg (Complex.ofReal ∘ D.bg i) he.symm)

def phase (w : B.X × B.Y) : Space D.f := (G.free w.1,V.fn w.2)

def view (w : B.X × B.Y) := D.sensed id (V.phase w,incline B.Y w.2)

lemma phase_eq : V.phase =ᶠ[B.nearby] G.push := V.reads.mono fun _ h => Prod.ext rfl h

lemma view_eq : V.view =ᶠ[B.nearby] G.pointAt (incline B.Y) Prod.snd :=
  V.phase_eq.mono fun x hx => congrArg (fun v => D.sensed id (v,incline B.Y x.2)) hx

lemma phase_target : Tendsto V.phase B.blurred (D.box.drift ×ˢ 𝓝 G.c) := by
  rw [← V.center]
  exact (G.free_blur.comp tendsto_fst).prodMk (V.regular.continuousAt.tendsto.comp tendsto_snd)

lemma terminal (w) : D.W.Z (Fin.last D.n) (V.phase w) = G.W.Z (Fin.last D.n) w := by
  change D.node (Fin.last D.n).rev _ = _
  rw [Fin.rev_last,D.free_node D.M.zero_free,G.terminal_value]
  rfl

lemma interior (h : G.Linked bg) : Tendsto V.view B.blurred (D.M.interiorFilter bg (incline B.Y B.b)) :=
  System.thick_interior G.total V.phase_target ((incline B.Y).continuous.continuousAt.tendsto.comp tendsto_snd)
    ((show Tendsto Prod.snd B.blurred _ from tendsto_snd).eventually (V.agrees h))

lemma phase_regular : ∀ᶠ x in B.blurred,AnalyticAt ℝ V.phase x := by
  filter_upwards [tendsto_snd.eventually V.regular.eventually_analyticAt] with w hw
  exact ((G.free.analyticAt _).comp analyticAt_fst).prod (hw.comp analyticAt_snd)

lemma view_regular : ∀ᶠ x in B.blurred,AnalyticAt ℝ V.view x := by
  filter_upwards [V.phase_regular] with x hx
  exact (AnalyticAt.pi fun i : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (((D.spec i.rev.rev).1 _).comp hx)).prod
    (((incline B.Y).analyticAt _).comp analyticAt_snd)

lemma finite (h : G.Linked bg) {f : B.Scalar} {c : ℝ} (hf : f ∈ (G.presented bg).ring)
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ g : B.Scalar,g =ᶠ[B.nearby] f ∧ (∀ᶠ w in B.blurred,AnalyticAt ℝ g w) ∧ Tendsto g B.blurred (𝓝 c) := by
  obtain ⟨U,hu,he⟩ := h.probe.bounded_trim hf (Box.bounded_of_limit ht)
  let g := Complex.re ∘ U.root ∘ V.view
  have he' : g =ᶠ[B.nearby] f := ((V.view_eq.fun_comp U.root).trans he).fun_comp Complex.re
  have hv := V.interior h
  have hu := hu.core.at_base
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (hu.2.2.comp hv)
  have : B.ranges.NeBot := B.hits.neBot
  have hc := tendsto_nhds_unique ((hl.mono_left B.ranges_le_blurred).congr' (he'.filter_mono B.ranges_le_nearby)) ht
  refine ⟨g,he',?_,hc ▸ hl⟩
  filter_upwards [V.view_regular,hv.eventually hu.2.1] with w hw ha
  exact (Complex.reCLM.analyticAt _).comp ((ha.restrictScalars (𝕜:=ℝ)).comp hw)

end FlatState

theorem AffineState.linked (h : G.AffineState) : ∃ bg,G.Linked bg := h.flat.some.linked

end Hilbert16.Insertion.StateGraph
