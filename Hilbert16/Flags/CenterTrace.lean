module

public import Hilbert16.Flags.CenterTails

@[expose] public section

/-! The side realizations of the uncharged prefixes
share the Taylor jet of the full field. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ}

def centerRow (D : Tree n Y (n+1)) (i : Fin (n+1)) := D.rows (List.replicate (n-i.val) 0)

lemma rows_cons (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.rows (t::w) = (D.next t).rows w := by cases D;rfl

lemma erase_zero_rows (D : Tree n Y q) (h : q ≤ n+1) (d : ℕ) (hd : d ≤ q) :
    (D.eraseAt h 0).rows (List.replicate d 0) = D.rows (List.replicate d 0) - D.centerValue ∘ Prod.snd := by
  induction d generalizing q with
  | zero => simpa only [List.replicate_zero,rows] using D.erase_zero_root h
  | succ d ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [List.replicate_succ,rows_cons,rows_cons,erase_zero_next,ih _ _ (by omega)]
    cases D;rfl

lemma erase_centerRow (D : Tree n Y (n+1)) (i : Fin (n+1)) :
    (D.eraseAt le_rfl 0).centerRow i = D.centerRow i-D.centerValue ∘ Prod.snd :=
  D.erase_zero_rows le_rfl _ (by omega)

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ}

variable [NormedSpace ℝ Y]
theorem Development.center_trace (h : L.Development bg J D) (hv : D.Cleared J 0)
    (hz : EqOn D.centerValue 0 J) (hc : IsCompact J) :
    ∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,T.TraceTo s i (T.eval ord D.root) (T.eval ord (D.centerRow i)) := by
  obtain ⟨v,hv',d,hd⟩ := h.legal.slowest_gap hv hz
  obtain ⟨a,ha⟩ := h.tree.fits
  obtain ⟨b,hb⟩ := (h.trim hv).side.center_fits h.legal hv hz hc
  let k := max a b
  refine ⟨k+(d+1),?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi i
  let W := T.delay k
  let R := W.bands ord J D
  have hW := hi.delay k
  have hf := ha.later (le_max_left a b) T hi
  have hg : W.Passable R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ _ _ _ => rfl
  have hs : W.CenterTails R 0 [] (Fin.last n) := by
    intro j hj
    unfold Moving.FastTail
    rw [T.delay_flank,add_zero]
    exact Moving.decay_flank_later (hb T hi (T.match_bands D J ord) j hj) (le_max_right _ _)
  have he : W.Shadows 0 (Fin.last n) (W.eval ord D.root) (Moving.raw R []) := by
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ => .rfl
  have hh : ∀ σ, W.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hD := hg.regular.costs.thin_defect
  rw [W.annulus_last] at hD
  have ht := (hf.leaf h.legal hW.subset hW.band hh hd).trace_branch
    (fun j hj => by rw [Exponent.slowest_axis,ite_eq_right hj]) (by rw [Exponent.slowest_axis,ite_eq_left rfl];exact hv')
    (ha.expands h.legal hW) hg hD hs he (Fin.le_last i)
  rw [Moving.TraceTo,zero_add,(W.match_bands D J ord).rows] at ht
  filter_upwards [ht] with δ ht N ε he
  specialize ht N ε he
  rw [T.delay_points] at ht
  exact ht

end Hilbert16.Flags.Layout




