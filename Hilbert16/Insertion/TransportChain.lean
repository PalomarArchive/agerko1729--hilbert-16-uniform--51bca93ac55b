module

public import Hilbert16.Insertion.SlotGraph
public import Hilbert16.Insertion.OneSlot

@[expose] public section

/-! Carry an entire chain of width insertions across a correction.
The corrected graph can have more ordinary variables than the graph
on which the widths were originally inserted. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.Slots
open Elimination Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} (S : Slots D E) (K : GraphRules)
  (U : Set (Space E.f → ℝ)) (G : StateGraph I.sys B) (p : ℕ → Space E.f)

structure Transport where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : E.Copy
  box : Box
  H : StateGraph J.sys box
  good : K.good H
  proj : S.Graph G H
  hit : ∀ i, H.push (box.atHit i) = p (σ i)
  previous : ∀ i, proj.old (box.atHit i) = B.atHit (σ i)
  pull : ∀ f ∈ K.algebra G.chart, f ∘ proj.old ∈ K.algebra H.chart
  widths : ∀ u ∈ U, u ∘ H.push ∈ K.algebra H.chart

def Portable : Prop :=
  ∀ {I : D.Copy} {B : Box} (G : StateGraph I.sys B), K.good G → ∀ p, E.Vicinity p atTop →
    (∀ i, S.old (p i) = G.push (B.atHit i)) → Nonempty (S.Transport K U G p)

theorem portable_empty : (empty D).Portable K ∅ := by
  intro I B G hg p _ he
  let R := Graph.vacuous G
  refine ⟨id,strictMono_id,I,B,G,hg,R,(fun i => (he i).symm),
    (fun _ => Graph.vacuous_old _),?_,by simp⟩
  intro f hf
  have h : f ∘ R.old = f := funext fun q => congrArg f (Graph.vacuous_old _)
  rwa [h]

def extended (T : Slots E F) (U : Set (Space E.f → ℝ)) (V : Set (Space F.f → ℝ)) :=
  (fun u => u ∘ T.old) '' U ∪ V

variable {S K U} {T : Slots E F} {V : Set (Space F.f → ℝ)}

theorem Portable.append (h : S.Portable K U) (k : T.Portable K V) :
    (S.append T).Portable K (T.extended U V) := by
  intro I B G hg p t he
  obtain ⟨s⟩ := T.vicinity t
  obtain ⟨P⟩ := h G hg (T.old ∘ p) s he
  obtain ⟨Q⟩ := k P.H P.good (p ∘ P.σ) (t.comp P.inc.tendsto_atTop) (fun i => (P.hit i).symm)
  refine ⟨P.σ ∘ Q.σ,P.inc.comp Q.inc,Q.J,Q.box,Q.H,Q.good,P.proj.append Q.proj,Q.hit,?_,?_,?_⟩
  · intro i
    rw [Graph.append_old,Q.previous,P.previous]
    rfl
  · intro f hf
    have ht : f ∘ (P.proj.append Q.proj).old = (f ∘ P.proj.old) ∘ Q.proj.old :=
      funext fun q => congrArg f (P.proj.append_old Q.proj q)
    rw [ht]
    exact Q.pull _ (P.pull f hf)
  rintro _ (⟨u,hu,rfl⟩|hu)
  · have ht : (u ∘ T.old) ∘ Q.H.push = (u ∘ P.H.push) ∘ Q.proj.old :=
      funext fun q => congrArg u (Q.proj.square q)
    change (u ∘ T.old) ∘ Q.H.push ∈ _
    rw [ht]
    exact Q.pull _ (P.widths u hu)
  exact Q.widths _ hu

end Hilbert16.Insertion.Slots
