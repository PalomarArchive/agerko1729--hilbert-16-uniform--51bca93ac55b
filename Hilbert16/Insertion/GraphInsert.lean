module

public import Hilbert16.Insertion.GraphField

@[expose] public section

/-!
# Admissibility after a solved-state restriction

Recover the ordinary variables of the old chart from
the projection, and the extra state from the lifted
graph. Its image meets the width constraint uniquely.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box}

namespace GraphLift
variable {G : StateGraph D B} {L : HitFloor} (P : GraphLift G (clock L))

abbrev liftWidth := P.T.width ∘ P.push

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (P.box.atHit i), P.old z = P.old (P.box.atHit i) →
    P.liftWidth z = P.liftWidth (P.box.atHit i) → z = P.box.atHit i := by
  filter_upwards [P.T.unique (L := L.pull P.R.inc.tendsto_atTop),P.box.hits.eventually P.graph.smooth] with i hi ha
  let a := P.box.atHit i
  rw [← P.at_state i] at hi
  have h : ContinuousAt P.push a := ha.continuousAt
  filter_upwards [h.eventually hi] with z hz he hw
  have hp : P.push z = P.push a := hz ((P.square z).trans ((congrArg G.push he).trans (P.square a).symm)) hw
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd he
  have hu := congrArg (fun q => P.T.add.take q.2) hp
  change P.T.add.take (P.T.add.fill (_,_)) = P.T.add.take (P.T.add.fill (_,_)) at hu
  rw [P.T.add.take_fill,P.T.add.take_fill] at hu
  exact Prod.ext hx (Prod.ext hy hu)

def insert : Insert B L P.graph.chart where
  σ := P.σ
  inc := P.inc
  dim := P.dim
  old := P.old
  width := P.liftWidth
  hit := by
    filter_upwards [P.T.at_width (L := L.pull P.R.inc.tendsto_atTop)] with i hi
    exact ⟨P.hit i,(congrArg P.T.width (P.at_state i)).trans hi⟩
  cont := by
    filter_upwards [P.box.hits.eventually P.graph.smooth] with i hi
    exact ⟨P.old.continuous.continuousAt,(((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp.comp hi).continuousAt⟩
  unique := P.unique
  fixed := Eventually.of_forall fun q => P.fixed _
  ordinary := tendsto_snd.comp (P.goes.comp (P.box.slice_limit P.box.b))
  mono := P.pull_mono P.T.mono
  pos := Eventually.of_forall fun _ => Real.exp_pos _

end GraphLift

theorem StateGraph.admits (G : StateGraph D B) : Admits G.chart := by
  intro L
  obtain ⟨P⟩ := G.exists_lift (clock L)
  exact ⟨P.graph.chart,P.insert,P.pull_old⟩

end Hilbert16.Insertion
