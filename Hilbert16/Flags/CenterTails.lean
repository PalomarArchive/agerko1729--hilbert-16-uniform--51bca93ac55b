module

public import Hilbert16.Flags.TraceBranch

@[expose] public section

/-! Positive flank gaps for all uncharged successors
of a cleared presentation. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (q+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {h : q+1 ≤ n+1}

lemma Moving.Match.fastTail (hr : T.Match ord R w D) (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J)
    (hi : T.Inputs bg J K ord)
    (hg : Decays (T.flank (top h) k) (T.re (top h)) (T.eval ord D.root-T.eval ord (D.next 0).root)) :
    T.FastTail R (top h) k w (Moving.raw R w) := by
  rw [hr.root,FastTail]
  split
  · rename_i he
    have hh : q = 0 := congrArg Fin.val he
    subst q
    have hn : (D.next 0).Null J := hv.next.zero_terminal hz
    have he : T.eval ord (D.next 0).root =ᶠ[T.flank (top h) k] 0 := by
      filter_upwards [hi.band.mem.filter_mono ((T.flank_le 0 k).trans (T.later (Nat.zero_le k)))] with x hx
      cases hu : D.next 0 with
      | pair G =>
        rw [hu] at hn
        exact hn [] _ (hi.subset hx) _
    obtain ⟨c,hc,C,hg⟩ := hg
    refine ⟨c,hc,C,?_⟩
    filter_upwards [hg,he] with x hx he
    simpa only [Pi.sub_apply,he,Pi.zero_apply,sub_zero] using hx
  cases D with
  | step F S H => rw [hr.child];exact hg

def CenterFits (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (q+1))
    (h : q+1 ≤ n+1) (k : ℕ) (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},
    T.Inputs bg J K ord → ∀ {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ},T.Match ord R w D → T.CenterTails R k w (top h)

lemma SideTree.center_fits (hd : L.SideTree bg J D.trim h) (hl : D.Legal J)
    (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J) (hJ : IsCompact J) :
    ∃ k,∀ᶠ A in atTop,L.CenterFits bg J D h k A := by
  induction q with
  | zero =>
    obtain ⟨c,hc,C,hC⟩ := (hd.1 J Subset.rfl hJ).surplus 0
    rw [sideTail_center hl] at hC
    obtain ⟨k,hk⟩ := hC
    refine ⟨k,?_⟩
    filter_upwards [hk] with A ha β m _ B U p T ord K hi R w hr j hj
    have hj' : j = top h := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using hr.fastTail (h := h) hv hz hi ⟨c,hc,C,ha T hi⟩
  | succ q ih =>
    obtain ⟨c,hc,C,hC⟩ := (hd.1 J Subset.rfl hJ).surplus 0
    rw [sideTail_center hl] at hC
    obtain ⟨k,hk⟩ := hC
    have hD := hd.2 0
    rw [Tree.trim_center] at hD
    have he : (D.next 0).centerValue = D.centerValue := by cases D;rfl
    obtain ⟨s,hs⟩ := ih hD (hl.unroll.2 0) hv.next (he.symm ▸ hz)
    refine ⟨max k s,?_⟩
    filter_upwards [hk,hs] with A ha hs β m _ B U p T ord K hi R w hr j hj
    rcases hj.eq_or_lt with rfl|hj
    · have hf := hr.fastTail (h := h) hv hz hi ⟨c,hc,C,ha T hi⟩
      simp only [Nat.sub_self,List.replicate_zero,List.append_nil]
      exact Moving.decay_flank_later hf (le_max_left _ _)
    have hi' : top h ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hj)
    have hj' : j ≤ prev (top h) := by change j.val ≤ (top h).val-1;omega
    have hm : T.Match ord R (w++[0]) (D.next 0) := by cases D;exact hr.next 0
    rw [Moving.center_cons hi' hj']
    exact Moving.decay_flank_later (hs T hi hm j hj') (le_max_right _ _)

end Hilbert16.Flags.Layout

