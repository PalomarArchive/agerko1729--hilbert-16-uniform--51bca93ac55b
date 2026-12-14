module

public import Hilbert16.Flags.SlowestGap

@[expose] public section

/-! A bounded signed representative admits a continuation
of its difference from the ordinary profile. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : β × ℂ → Y}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {v : ℝ} {k d : ℕ}

theorem NearAll.extend_gap [m.NeBot] (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D (Exponent.slowest n v) 0 d) :
    ∃ F,(T.delay k).CenterExtension (Fin.last n) d v 0 (T.eval ord D.root) F := by
  let V := T.delay k
  have hv := hi.delay k
  let R := V.bands ord J D
  have hr : V.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(V.match_bands D J ord).root]
    exact Moving.NearRow.whole (hf T hi).1
  have hh : ∀ σ, V.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hd := hr.regular.costs.thin_defect
  rw [V.annulus_last] at hd
  have ht := ((hf T hi).leaf hl hv.subset hv.band hh he).extend_center
    (fun j hj => by rw [Exponent.slowest_axis,ite_eq_right hj]) (hf.expands hl hv) hr hd
  rw [zero_add,(V.match_bands D J ord).root,Exponent.slowest_axis,ite_eq_left rfl] at ht
  exact ht

theorem NearTree.extend_center (h : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) :
    ∃ v > 0,∃ k d,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∃ F,(T.delay k).CenterExtension (Fin.last n) d v 0 (T.eval ord D.root - D.centerValue ∘ ord) F := by
  have he := h.eraseAt 0
  have hh : EqOn (D.eraseAt le_rfl 0).centerValue 0 J := by
    rw [Tree.center_array,Tree.eraseAt_coeff]
    exact fun _ _ => rfl
  obtain ⟨v,hv,d,hd⟩ := he.legal.slowest_gap (hc.erase le_rfl) hh
  obtain ⟨k,hk⟩ := he.fits
  refine ⟨v,hv,k,d,?_⟩
  filter_upwards [hk] with A hf β m _ B U p T ord K hi
  have ht := hf.extend_gap he.legal hi hd
  have ha : (powerFn (0 : Exponent (n+1)) : Point n Y → ℂ) = 1 := by simp [powerFn]
  have hh : (D.eraseAt le_rfl 0).root = D.root - D.centerValue ∘ Prod.snd := by
    funext x
    have ht := residual_eq D 0 x
    simp only [residualValue,ha,Pi.one_apply,div_one,inv_one,one_mul,← Tree.center_array] at ht
    exact ht.symm
  rw [hh] at ht
  exact ht

end Hilbert16.Flags.Layout


