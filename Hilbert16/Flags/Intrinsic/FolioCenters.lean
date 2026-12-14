module

public import Hilbert16.Flags.TraversalCenter

@[expose] public section

/-! The same branch controls incoming flank values and
active sector values, after one delay common to the
entire central chain. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q+1 ≤ n+1}
  {J : Set Y} {c : ℂ} {U : Tree n Y (q+1)}

lemma CenterLimits.flank_child [m.NeBot] (h : T.CenterLimits X k c U b)
    (hc : U.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J)
    (hz : Tendsto (fun x => U.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    Tendsto ((U.next 0).root ∘ X q) (T.flank (top b) k) (𝓝 c) := by
  cases q with
  | zero =>
    have hu : (U.next 0).Cleared J 0 := hc.next
    obtain ⟨d,hD,hd⟩ := hu.first_cost
    have hx := (T.flank_le 0 k).trans (T.later (Nat.zero_le _))
    refine (hz.mono_left hx).congr' ?_
    exact (ht.filter_mono hx).mono fun x he => (hd.terminal.1 (X 0 x) he).symm
  | succ q =>
    obtain ⟨δ,hδ,ht⟩ := (tiny.and h.2.1).exists
    exact ht.mono_left (T.flank_child_active (top b) k hδ)

end Hilbert16.Flags.Layout.Moving
