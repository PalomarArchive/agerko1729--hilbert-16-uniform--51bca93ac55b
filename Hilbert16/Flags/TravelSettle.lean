module

public import Hilbert16.Flags.Settle

@[expose] public section

/-! Choose a clean tree for a bounded real input without
altering its values even at the last moving interface. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable {T W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {b : q ≤ n+1}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Travel.settle (h : T.Travel W X D.trim b) (hc : D.Cleared J 0)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J) :
    T.Travel W X D.settle b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun t => ?_,fun d => ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · rw [Tree.settle_center]
        have hh := h.2.1 0
        rw [Tree.trim_center] at hh
        exact ih hh hc.next
      rw [Tree.settle_off D ht];exact h.2.1 t
    have he : q = 0 → ∀ᶠ x in T.narrow (top b) 0,(X q x).2 ∈ J := by
      intro he;subst q
      exact ha.filter_mono (T.narrow_zone _ _)
    change Expansion.Estimate _ _ (Tree.crossingError (X (q+1)) (X q) (W (top b)) D.settle d) _
    exact ((Tree.crossing_iff _ _ _).mp h.2.2 d).mono
      ((Tree.crossingError_settle hc he d).mono fun _ hh => (congrArg norm hh).le)

theorem Traversal.settle_travel {D : Tree n Y (n+1)}
    (h : T.Traversal W X J D) (hp : T.SidePhase W) (hc : D.Cleared J 0) :
    (T.delay D.trimCost).Travel W X D.settle le_rfl := by
  obtain ⟨K,hK,he⟩ := h.ends
  exact (h.trim_travel hp hc).settle hc ((he.delay D.trimCost).mem.mono fun _ hu => hK hu)


end Hilbert16.Flags.Layout.Moving
