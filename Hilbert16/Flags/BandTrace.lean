module

public import Hilbert16.Flags.LeafTrace

@[expose] public section

/-! Clearing all negative prefixes provides every Taylor
order throughout a whole moving zone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ}

lemma Moving.fastTail_bands (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J)
    (hi : T.Inputs bg J K ord)
    (hg : Decays (T.flank (Fin.last n) k) (T.re (Fin.last n)) (T.eval ord D.root-T.eval ord (D.next 0).root)) :
    T.FastTail (T.bands ord J D) (Fin.last n) k [] (T.eval ord D.root) := by
  unfold FastTail
  split
  · rename_i h
    have hh : n = 0 := congrArg Fin.val h
    subst n
    have hn : (D.next 0).Null J := hv.next.zero_terminal hz
    have he : T.eval ord (D.next 0).root =ᶠ[T.flank (Fin.last 0) k] 0 := by
      filter_upwards [hi.band.mem.filter_mono ((T.flank_le 0 k).trans (T.later (Nat.zero_le k)))] with x hx
      cases hu : D.next 0 with
      | pair G =>
        rw [hu] at hn
        exact hn [] _ (hi.subset hx) _
    obtain ⟨c,hc,C,hg⟩ := hg
    refine ⟨c,hc,C,?_⟩
    filter_upwards [hg,he] with x hx he
    simpa only [Pi.sub_apply,he,Pi.zero_apply,sub_zero] using hx
  rw [show child (T.bands ord J D) [] 0 = T.eval ord (D.next 0).root by
    cases D with | step F S H => exact (T.match_bands (.step F S H) J ord).child 0]
  exact hg

variable [NormedSpace ℝ Y]
theorem Development.band_trace (h : L.Development bg J D) (hv : D.Cleared J 0)
    (hz : EqOn D.centerValue 0 J) (hc : IsCompact J) :
    ∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.zone (Fin.last n)),Moving.Traced (T.eval ord D.root) N ε x := by
  obtain ⟨v,hv',d,hd⟩ := h.legal.slowest_gap hv hz
  obtain ⟨a,ha⟩ := h.tree.fits
  obtain ⟨b,hb⟩ := h.flank_gap hv hc
  let k := max a b
  refine ⟨k+(d+1),?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi N ε he
  let W := T.delay k
  let R := W.bands ord J D
  have hW := hi.delay k
  have hf := ha.later (le_max_left a b) T hi
  have hg : W.Passable R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ _ _ _ => rfl
  have hs : W.FastTail R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine Moving.fastTail_bands hv hz hW ?_
    rw [T.delay_flank,add_zero]
    exact Moving.decay_flank_later (hb T hi) (le_max_right a b)
  have hh : ∀ σ, W.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hD := hg.regular.costs.thin_defect
  rw [W.annulus_last] at hD
  have ht := (hf.leaf h.legal hW.subset hW.band hh hd).whole_trace
    (fun j hj => by rw [Exponent.slowest_axis,ite_eq_right hj]) (by rw [Exponent.slowest_axis,ite_eq_left rfl];exact hv')
    (ha.expands h.legal hW) hg hD hs N he
  rw [zero_add,T.delay_points] at ht
  exact ht

end Hilbert16.Flags.Layout



