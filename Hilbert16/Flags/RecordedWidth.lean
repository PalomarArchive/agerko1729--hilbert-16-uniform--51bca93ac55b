module

public import Hilbert16.Flags.RecordedState
public import Hilbert16.Flags.LinkedSlope

@[expose] public section

/-! Recording of ordinary coordinates through parameter extension,
signed implicit restriction and insertion of a new width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}

lemma StateGraph.recorded_initial (ht : D.Total) : (StateGraph.initial D ht).Recorded :=
  fun p => (StateGraph.initial D ht).ordinary_full (p.analyticAt _)

lemma StateGraph.Recorded.sub (h : G.Recorded) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Recorded := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).universal.full
  rw [Chart.universal_sub]
  exact h p

lemma Parameter.recorded (P : Parameter) (h : G.Recorded) : (P.graph G).Recorded :=
  fun p => P.universal G (h p)

lemma StateGraph.Recorded.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Recorded) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.universal.full, f ∘ e ∈ H.chart.universal.full) : H.Recorded :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))

theorem GraphLift.recorded {w} (P : GraphLift G w) (h : G.Recorded) : P.graph.Recorded := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.universal (h u)
  have hv := P.graph.ordinary_full (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.universal.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp

theorem GraphLift.intrinsic_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Recorded) :
    P.liftWidth ∈ P.graph.chart.universal.full :=
  (P.recorded h).exponential (P.E.W.forms.neg_mem P.T.log_form)

theorem StateGraph.Recorded.tame {bg} (h : G.Recorded) (hl : G.Linked bg) : G.Tame := by
  let b := Module.finBasis ℝ D.box.Y
  let a := fun i => (b.coord i).toContinuousLinearMap
  have hu (i) : BoundedSlope B.ranges (a i ∘ G.state) :=
    hl.slope (hl.universal_le (h _)) (Box.bounded_of_limit (((a i).continuous.tendsto _).comp G.target))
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

end Hilbert16.Insertion


