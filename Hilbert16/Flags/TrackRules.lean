module

public import Hilbert16.Flags.TrackCenter

@[expose] public section

/-! Elementary closure properties of the graphs tracked by an
ordinary analytic background. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

namespace StateGraph

lemma tracked_initial (ht : D.Total) : (initial D ht).Tracked :=
  ⟨motion_initial ht,_,_,(linked_initial ht).tracks⟩

theorem Tracks.sub (h : G.Tracks H bg) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    (G.sub σ hs).Tracks (H.sub σ hs) bg := by
  refine ⟨h.linked.sub σ hs,h.inputs,h.small,?_⟩
  intro i hi
  have R : H.chart.Cover (H.sub σ hs).chart id :=
    ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  intro β T J I bd hh p S
  exact h.stored i hi hh (S.comp hh R)

theorem Tracked.sub (h : G.Tracked) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Tracked := by
  obtain ⟨hm,H,bg,h⟩ := h
  exact ⟨hm.sub σ hs,_,_,h.sub σ hs⟩

namespace Tracked
variable (h : G.Tracked) {f : B.Scalar} (hf : f ∈ G.chart.mobile.full)
include h hf

theorem order : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.approximates.order (mem hf)

theorem core (hb : B.BoundedValues f) : Core B.ranges f := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.approximates.core hf hb

theorem inverse (hs : B.Stable f) : f⁻¹ ∈ G.chart.mobile.full := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.approximates.inverse hf hs

theorem absent (ha : ∀ i,¬D.M.dep i) {A : B.Axis} {I : StateGraph D A.rest} {u : A.rest.Scalar}
    (hu : A.RootGraph f u) (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : G.Recovers I u := by
  obtain ⟨hm,L,bg,h⟩ := h
  rcases h.recovery_alternative hm hf hu he (L.sectionCosts A) with hk|⟨_,_,_,_,_,_,P,hh,s,hs,hl⟩
  · exact hk
  rcases hs with rfl|⟨i,hi,_⟩
  · exact (not_le_of_gt hh hl).elim
  exact (ha i hi).elim

end Tracked
end StateGraph

lemma Parameter.tracks (P : Parameter) (h : G.Tracks H bg) :
    (P.graph G).Tracks (P.graph H) (P.background H bg) :=
  ⟨P.linked H h.linked,h.inputs.comp_tendsto (P.cover H).ambient,
    fun i => (h.small i).comp (P.cover H).ambient,fun i hi => (P.cover H).mobile (h.stored i hi)⟩

theorem Parameter.tracked (P : Parameter) (h : G.Tracked) : (P.graph G).Tracked := by
  obtain ⟨hm,H,bg,h⟩ := h
  exact ⟨P.motion hm,_,_,P.tracks h⟩

end Hilbert16.Insertion
