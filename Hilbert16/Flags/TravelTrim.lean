module

public import Hilbert16.Flags.TravelExclude

@[expose] public section

/-! Signed expansions with their negative leaves cleared can
be used as regular inputs after a delay independent of precision. -/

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


variable {T W X} {b : q ≤ n+1}

lemma Travel.zero (h : q ≤ n+1) : T.Travel W X (0 : Tree n Y q) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [Tree.zero_step]
    refine ⟨NearRow.zero,fun _ => ih _,fun d => ⟨0,?_⟩⟩
    change ∀ᶠ x in T.narrow _ 0,‖(Collars.errorAt _ _ _ ((0:Support).cut d)) x‖ ≤ _
    rw [Support.zero_cut]
    exact .of_forall fun _ => by simp [Collars.errorAt,Tree.root,Real.exp_nonneg]

variable [m.NeBot]

theorem Travel.trim (h : T.Travel W X D b) (he : T.Excluded W X 0 D b) :
    T.Travel W X D.trim b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun t => ?_,Tree.Crossing.trim h.2.2 (fun t ht hu r => ?_)⟩
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Tree.trim_next_neg _ ht];exact Travel.zero _
      · rw [Tree.trim_center];exact ih (h.2.1 _) he.2
      rw [Tree.trim_next_pos _ ht];exact h.2.1 _
    obtain ⟨C,hC⟩ := he.1 t ht hu r
    exact ⟨C,hC.filter_mono (T.narrow_flank _ _)⟩

omit [m.NeBot] in
theorem Excluded.trim_error {D : Tree n Y (q+1)} (he : T.Excluded W X k D hq) (r : ℝ)
    (h : Expansion.Estimate (T.flank (top hq) k) (fun x => (W (top hq) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top hq)) D r) r) :
    Expansion.Estimate (T.flank (top hq) k) (fun x => (W (top hq) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top hq)) D.trim r) r := by
  rw [Tree.crossingError_trim]
  exact h.add (Expansion.Estimate.sum fun t ht =>
    he.1 t (Support.mem_cut.mp (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2 r)

theorem Traversal.trim_travel [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Tree n Y (n+1)}
    (h : T.Traversal W X J D) (hp : T.SidePhase W) (hc : D.Cleared J 0) :
    (T.delay D.trimCost).Travel W X D.trim le_rfl :=
  (h.travel.delay _).trim (h.exclude hp hc).delay

end Hilbert16.Flags.Layout.Moving
