module

public import Hilbert16.Interior.SectorRun

@[expose] public section

/-! # Coefficients matched on the corresponding signed upper band -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

def signed (e : Bool) := G.air ⊓ 𝓟 {w | Tree.sign w=e}

lemma signed_le (e : Bool) : G.signed e ≤ G.air := inf_le_left
lemma sign (e : Bool) : ∀ᶠ w in G.signed e,Tree.sign w=e :=
  (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
lemma point_sign (e : Bool) : ∀ᶠ w in G.signed e,D.tag e w=e :=
  (G.sign e).mono fun _ h => by simp [Pivots.tag,h]

lemma signed_iff {e : Bool} {p : Point n Y → Prop} :
    (∀ᶠ w in G.signed e,p w) ↔ ∀ᶠ w in G.air,Tree.sign w=e → p w :=
  eventually_inf_principal

lemma signed_ord (e : Bool) : ∀ᶠ w in G.signed e,w.2∈J :=
  (G.flight.plane.filter_mono (G.signed_le e)).mono fun _ hw => hw.ord

lemma signed_over {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Set X) (e : Bool) :
    thicken (G.signed e) S ≤ (G.over S).signed e := by
  intro p hp
  have ht := ((G.over S).signed_iff.mp hp).filter_mono (G.air_over S)
  refine thicken_iff.mpr ?_
  filter_upwards [(thicken_iff.mp ht).filter_mono (G.signed_le e),G.sign e] with w hw hs t ht
  exact hw t ht hs

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {H : Bool → ℕ → Point n Y → ℂ} {g : Bool → Y → ℂ}

theorem signed_terms (h : ∀ e,P.Track (G.signed e) (H e 0) r.isLt.le (g e))
    (hs : ∀ e j,j ≠ 0 → P.Shift (G.signed e) (H e j) r.isLt.le)
    (he : EqOn (g false) (g true) J) : G.Terms (fun j w => H (Tree.sign w) j w) P (g true) := by
  have hh (e) (j) : ∃ W,P.Shift G.air W r.isLt.le ∧ (j=0 → P.Track G.air W r.isLt.le (g e)) ∧ W =ᶠ[G.signed e] H e j := by
    by_cases hj : j=0
    · subst j
      obtain ⟨U,hU,hv⟩ := h e
      exact ⟨U,hU.track.shift,fun _ => hU.track,hv⟩
    obtain ⟨U,hU,hv⟩ := hs e j hj
    exact ⟨U,⟨U,hU,.rfl⟩,fun hh => (hj hh).elim,hv⟩
  choose W hW h₀ hm using hh
  refine G.pair_terms (fun e => h₀ e 0 rfl) (fun e j _ => hW e j) he fun j => ?_
  filter_upwards [eventually_all.mpr (fun e => G.signed_iff.mp (hm e j))] with w hw
  exact hw _ rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
