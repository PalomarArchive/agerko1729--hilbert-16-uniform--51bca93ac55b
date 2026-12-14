module

public import Hilbert16.Flags.Discarded

@[expose] public section

/-! A signed tree with formally vanishing negative leaves
admits the trimmed presentation on the same tests after a
common finite delay. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}

namespace Moving
lemma eval_sidePiece (T : L.Moving m A B U p drift) (D : Tree n Y (q+1)) (i : Fin (n+1)) (r : ℝ) :
    T.eval ord (sidePiece i D r) = T.piece ord i D r := rfl

lemma sideError_trim (T : L.Moving m A B U p drift) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1) (r : ℝ) :
    T.sideError ord D.trim hq r = T.sideError ord D hq r +
      ∑ t ∈ (D.support.cut r).filter (fun t => t < 0), T.piece ord (top hq) D t := by
  rw [← T.sideTail_eq,sideTail_trim]
  change T.eval ord (sideTail (top hq) D r) + T.eval ord
    (∑ t ∈ (D.support.cut r).filter (fun t => t < 0),sidePiece (top hq) D t) = _
  rw [T.sideTail_eq,T.eval_sum]
  rfl

theorem NearFits.trim [m.NeBot] (hf : (T.delay k).NearFits ord D h) (hd : T.Discarded ord k D h) :
    (T.delay k).NearFits ord D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hf.1,fun t => ?_,fun r => ?_⟩
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Tree.trim_next_neg _ ht]; exact ((T.delay k).fits_zero _ _).near
      · rw [Tree.trim_center]; exact ih (hf.2.1 _) hd.2
      rw [Tree.trim_next_pos _ ht]; exact hf.2.1 _
    rw [sideError_trim]
    refine (hf.2.2 r).add (Expansion.Estimate.sum fun t ht => ?_)
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
    rw [T.narrow_delay,add_zero]
    exact (hd.1 t (Support.mem_cut.mp ht).1 hs r).2

end Moving

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}

def DiscardAll (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Discarded ord k D h

lemma NearAll.discards {D : Tree n Y (n+1)} (hf : L.NearAll k A bg J D le_rfl)
    (hl : D.Legal J) (hc : D.Cleared J 0) : L.DiscardAll (k+D.trimCost) A bg J D le_rfl := by
  intro β m _ B U p T ord K hi
  let U := T.delay k
  let R := U.bands ord J D
  have hm := U.match_bands D J ord
  have hg : U.Passable R (Fin.last n) 0 [] (U.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,(hf T hi).1.whole,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hh := hm.discarded hl (hf T hi) hc hi.subset (hi.delay k).band hg (hf.expands hl (hi.delay k))
  rw [zero_add] at hh
  exact hh.shift

theorem NearTree.trim {D : Tree n Y (n+1)} (hf : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) :
    L.NearTree bg J D.trim le_rfl := by
  obtain ⟨k,hk⟩ := hf.fits
  refine ⟨hf.legal.trim,k+D.trimCost,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact (ha.later (Nat.le_add_right k _) T hi).trim (ha.discards hf.legal hc T hi)

lemma SideTree.trim_of_discarded (hf : L.SideTree bg J D h) (hd : ∀ᶠ A in atTop, L.DiscardAll k A bg J D h) :
    L.SideTree bg J D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hK => SideFit.make fun r => ?_,fun t => ?_⟩
    · rw [sideTail_trim]
      refine ((hf.1 _ hk hK).transition r).add (Expansion.Estimate.sum fun t ht => ?_)
      obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
      refine ⟨0,k,?_⟩
      filter_upwards [hd] with A ha β m _ B U p T ord W hi
      have hu := ((ha T (hi.mono hk)).1 t (Support.mem_cut.mp ht).1 hs (r+1)).1
      have hv := hu.absorb ((T.re_large _ _).mono_left (T.flank_le _ _)) (lt_add_one r)
      filter_upwards [hv] with x hx
      change ‖T.piece ord (top h) D t x‖ ≤ Real.exp (0-r*T.re (top h) x)
      rwa [zero_sub,← neg_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Tree.trim_next_neg _ ht]; exact zero _ _ _ _
    · rw [Tree.trim_center]
      refine ih (hf.2 0) ?_
      filter_upwards [hd] with A ha β m _ B U p T ord K hi
      exact (ha T hi).2
    rw [Tree.trim_next_pos _ ht]; exact hf.2 _

theorem SideTree.trim {D : Tree n Y (n+1)} (hs : L.SideTree bg J D le_rfl)
    (hf : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) : L.SideTree bg J D.trim le_rfl := by
  obtain ⟨k,hk⟩ := hf.fits
  exact hs.trim_of_discarded (hk.mono fun _ h => h.discards hf.legal hc)

end Hilbert16.Flags.Layout
