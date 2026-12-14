module

public import Hilbert16.Flags.Spans.Line
public import Hilbert16.Flags.Spans.Base
public import Hilbert16.Flags.Spans.Pilot
public import Hilbert16.Flags.IntermediateTrace

@[expose] public section

/-! Follow the zero branch with one patched representative on each wider zone. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

variable {T W} {P : β × ℂ → ℂ} {c : ℂ}
lemma decay_same {g : Filter (β × ℂ)} {v : β × ℂ → ℝ} (h : Decays g v G)
    (he : G =ᶠ[g] F) : Decays g v F := by
  obtain ⟨d,hd,C,hC⟩ := h
  exact ⟨d,hd,C,(hC.and he).mono fun _ hx => hx.2 ▸ hx.1⟩

lemma Shadows.at_flank (hh : T.Shadows k i G F) : G =ᶠ[T.flank i k] F := by
  obtain ⟨δ,hδ,h⟩ := (tiny.and hh).exists
  exact h.filter_mono (T.flank_active _ _ hδ)

lemma ZeroLine.decay (hu : T.ZeroLine W R P i w d) (hs : T.Shadows k i G (raw R w)) :
    Decays (T.flank i k) (T.re i) (G-child R w 0) := by
  have hh : Decays (T.flank i 0) (T.re i) (raw R w-child R w 0) := by cases hu <;> assumption
  exact decay_same (decay_flank_later hh (Nat.zero_le _)) (hs.at_flank.symm.sub .rfl)

variable [m.NeBot] (hw : T.Weights W) (he : T.Selections W R)
include hw he

lemma Passable.follow_zero (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Cut W R i w 0 I) :
    ∀ᶠ ε in 𝓝[>] 0,T.Passable R (prev i) (k+3*I.card+1) (w ++ [0]) (T.patch i ε G (child R w 0)) := by
  have hp := hb.follow_weight hi ha he hw
  have hz : weight (W i) 0 = 1 := by ext x;simp [weight]
  rwa [hz,one_mul] at hp

lemma Passable.base_collar (hb : T.Passable R 0 k w G) (ha : T.Cut W R 0 w 0 I)
    (hp : child R w 0 =ᶠ[T.points 0 (T.zone 0)] P) :
    ∀ᶠ ε in 𝓝[>] 0,Decays (T.points (k+3*I.card) (T.collar 0 ε)) (T.V 0) (G-P) := by
  have hh := (hb.later (Nat.le_add_right k _)).weight_pass (hb.isolate_weight ha he hw)
  have hz : weight (W 0) 0 = 1 := by ext x;simp [weight]
  rw [hz,one_mul] at hh
  filter_upwards [hh,tiny] with ε hh hv
  exact decay_same hh (EventuallyEq.rfl.sub
    (hp.filter_mono ((T.collar_zone 0 _ hv).trans (T.later (Nat.zero_le _)))))

end Hilbert16.Flags.Layout.Moving
