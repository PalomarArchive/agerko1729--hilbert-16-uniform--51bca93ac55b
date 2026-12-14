module

public import Hilbert16.Flags.Intrinsic.State
public import Hilbert16.Flags.Intrinsic.Slope
public import Hilbert16.Flags.Intrinsic.Replay

@[expose] public section

/-! A good graph records its solved state in the differential
algebra and admits every enlarged replay of its inherited fields. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Protocol
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {F : Protocol} {f K : B.Scalar}

structure Good (F : Protocol) (G : StateGraph D B) : Prop where
  carries : G.Carries
  replay : F.Replays G

variable (h : F.Good G)
namespace Good
include h

lemma sub (σ : ℕ → ℕ) (hs : StrictMono σ) : F.Good (G.sub σ hs) :=
  ⟨h.carries.sub σ hs,Replays.change h.replay (G.enlargeSub σ hs) (fun f hf => ⟨f,hf,rfl⟩)⟩

lemma parameter (P : Parameter) : F.Good (P.graph G) :=
  ⟨P.carries h.carries,Replays.change h.replay (P.enlarge G) (fun _ hf => hf)⟩

lemma width {w} (P : GraphLift G w) : F.Good P.graph :=
  ⟨P.carries h.carries,Replays.change h.replay P.enlarge (fun _ hf => hf)⟩

lemma restrict {A : B.Axis} {H : StateGraph D A.rest} {u : A.rest.Scalar}
    (v : G.Restricts u H) (k : A.RootGraph K u) (hk : K ∈ G.chart.generated.full) : F.Good H :=
  ⟨h.carries.restrict v.push (fun _ hf => v.pull k hk hf),Replays.restrict h.replay v k hk⟩

lemma inverse (hf : f ∈ G.chart.generated.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.generated.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G:=f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨g,_,hg⟩ := (Reports.asymptotic (Replays.report h.replay) hf).bounded hb
  have : B.slices.NeBot := by unfold Box.slices;infer_instance
  have he := tendsto_nhds_unique ht (hg.self_of_nhds.comp (B.slice_limit B.b))
  have ha := (Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby
  exact Box.GermRing.inverse G.chart.generates.operates hf
    (Box.tendsto_nearby hg.self_of_nhds (ha.mono fun _ hx => hx.continuousAt)) (he ▸ hc)

theorem slope (hf : f ∈ G.chart.generated.full) (hb : B.BoundedValues f) : BoundedSlope B.ranges f :=
  Reports.slope (Replays.report h.replay) (fun _ ha => G.chart.generates.read ha) h.carries hf hb

theorem tame : G.Tame := by
  let b := Module.finBasis ℝ D.box.Y
  let a := fun i => (b.coord i).toContinuousLinearMap
  have hu (i) : BoundedSlope B.ranges (a i ∘ G.state) :=
    h.slope (h.carries _) (Box.bounded_of_limit (((a i).continuous.tendsto _).comp G.target))
  have hs (s : Finset (Fin (Module.finrank ℝ D.box.Y))) :
      BoundedSlope B.ranges (fun w => ∑ i ∈ s,a i (G.state w) • b i) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact BoundedSlope.linear (0 : B.X × B.Y →L[ℝ] D.box.Y)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have ht := (hu i).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
      exact (ht.pair ih).map (ContinuousLinearMap.fst ℝ D.box.Y D.box.Y + ContinuousLinearMap.snd ℝ D.box.Y D.box.Y)
  have he : (fun w => ∑ i,a i (G.state w) • b i) = G.state := funext fun w => b.sum_repr _
  change BoundedSlope B.ranges G.state
  rw [← he]
  exact hs Finset.univ

end Good
end Hilbert16.Insertion.StateGraph.Protocol
