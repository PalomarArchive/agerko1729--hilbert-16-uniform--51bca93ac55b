module

public import Hilbert16.Flags.ExchangeSlide

@[expose] public section

/-! A linked system with the same free coordinates and
vanishing scale changes transports the entire mobile ring. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α β : Type} {D : System α} {V : System β} {B J : Box}
  {G H : StateGraph D B} {I : StateGraph V J}
  {bh : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  {p : J.X × J.Y → B.X × B.Y}

structure Tracks (G H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : Prop where
  linked : H.Linked bg
  inputs : Prod.fst ∘ G.push =ᶠ[B.nearby] Prod.fst ∘ H.push
  small : ∀ i,Tendsto (G.W.Z i - H.W.Z i) B.nearby (𝓝 0)
  stored : ∀ i,D.M.dep i → D.bg i ∘ G.state ∈ H.chart.mobile.ring

theorem Linked.tracks (h : G.Linked bg) : G.Tracks G bg := by
  refine ⟨h,.rfl,h.approximates.small,?_⟩
  intro i hi β V J I bh hh p P
  exact hh.background_read P hi

namespace Tracks
variable (h : G.Tracks H bg)
include h

def forward (hi : I.Linked bh) (P : H.chart.Slide I bh p) : G.chart.Slide I bh p :=
  hi.exchange P P.ambient (h.inputs.comp_tendsto P.ambient) (fun i => (h.small i).comp P.ambient)
    (fun i hd => h.stored i hd hi P) P.goes P.ordinary

def backward (hi : I.Linked bh) (P : G.chart.Slide I bh p) : H.chart.Slide I bh p := by
  refine hi.exchange P P.ambient (h.inputs.symm.comp_tendsto P.ambient) ?_
    (fun _ hd => h.linked.ordinary_background hi P.ambient P.ordinary hd) P.goes P.ordinary
  intro i
  have ht := ((h.small i).comp P.ambient).neg
  rw [neg_zero] at ht
  exact ht.congr' (.of_forall fun _ => neg_sub _ _)

theorem approximates : G.Approximates H bg := by
  let Q := h.forward h.linked h.linked.approximates.slide
  refine ⟨h.linked,fun i => ?_,h.small⟩
  have hm : G.W.Z i.rev.rev - H.W.Z i.rev.rev ∈ (H.presented bg).ring := Q.offset i.rev
  rwa [Fin.rev_rev] at hm

theorem mobile : G.chart.mobile = H.chart.mobile := by
  have he : G.chart.mobile.ring = H.chart.mobile.ring := by
    apply le_antisymm
    · intro f hf β V J I bh hi p P
      exact hf hi (h.forward hi P)
    intro f hf β V J I bh hi p P
    exact hf hi (h.backward hi P)
  suffices ∀ R S : B.GermRing,R.ring = S.ring → R = S from this _ _ he
  rintro ⟨r,_,_⟩ ⟨s,_,_⟩ e
  cases e
  rfl

end Tracks
end Hilbert16.Insertion.StateGraph
