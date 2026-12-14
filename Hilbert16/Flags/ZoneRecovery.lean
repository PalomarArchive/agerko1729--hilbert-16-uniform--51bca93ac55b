module

public import Hilbert16.Flags.SideError

@[expose] public section

/-! A zero-order outer transition plus the finite prefix clearance
controls the whole band for a normalized signed equation. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {d : ℕ}

lemma eraseAt_zero (D : Tree n Y (n+1)) :
    (D.eraseAt le_rfl 0).root = D.root - D.centerValue ∘ Prod.snd := by
  rw [Tree.eraseAt,Tree.plus_root,Tree.atom_root,Tree.center_array]
  funext x
  simp [Tree.atomFn,sub_eq_add_neg]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem FitsAll.zone_zero [m.NeBot] (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D 0 0 d) (hs : T.SideLimit ord D le_rfl) :
    Tendsto (T.eval ord D.root) (T.points (d+3*(Tree.budget D.support 0).card+3) (T.zone (Fin.last n))) (𝓝 0) := by
  let R := T.bands ord J D
  have hm := T.match_bands D J ord
  have hr : T.Passable R (Fin.last n) 0 [] (T.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,(hf T hi).regular,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hu := hm.whole hl (hf T hi) hi.subset hi.band hr (hf.expands hl hi) he hs .rfl
  rw [zero_add] at hu
  exact hu

theorem Certified.zone_recovery (h : L.Certified bg J D le_rfl) (hv : D.Cleared J 0) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.SideLimit ord D le_rfl →
      Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points d (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt 0
  refine ⟨d+3*(Tree.budget (D.eraseAt le_rfl 0).support 0).card+3,?_⟩
  filter_upwards [hc.fits] with A hf β m _ B U p T ord K hi hs
  have ha : T.SideLimit ord (D.eraseAt le_rfl 0) le_rfl := by
    rw [Moving.SideLimit,T.sideError_clear le_rfl h.legal]
    exact hs
  have ht := hf.zone_zero hc.legal hi hd ha
  rw [eraseAt_zero] at ht
  exact ht

end Hilbert16.Flags.Layout

