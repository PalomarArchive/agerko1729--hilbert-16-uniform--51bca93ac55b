module

public import Hilbert16.Flags.ArcHolomorphic

@[expose] public section

/-! At the outer side a positive exponential gap between
a field and its center row beats every power of the height. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {i : Fin (n+1)} {J : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma sideTail_center {D : Tree n Y (q+1)} (hl : D.Legal J) (i : Fin (n+1)) :
    sideTail i D.trim 0 = D.root-(D.next 0).root := by
  unfold sideTail
  rw [Tree.trim_root,Finset.sum_eq_single 0]
  · simp only [sidePiece,Tree.trim_center,Tree.trim_root,neg_zero]
    have ht : weight (coord i : Point n Y → ℂ) 0 = 1 := by simp [weight,funext_iff]
    rw [ht,one_mul]
  · intro t ht hn
    have hs := Support.mem_cut.mp ht
    exact (hn (le_antisymm hs.2 hs.1.2)).elim
  intro h
  have hh : 0 ∉ D.trim.support.set := fun ht => h (Support.mem_cut.mpr ⟨ht,le_rfl⟩)
  rw [sidePiece,hl.trim.unroll.1 0 hh,Tree.zero_root,mul_zero]

theorem Development.flank_gap [NormedSpace ℝ Y] {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ}
    (h : L.Development bg J D) (hv : D.Cleared J 0) (hc : IsCompact J) :
    ∃ k,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      Decays (T.flank (Fin.last n) k) (T.re (Fin.last n)) (T.eval ord D.root-T.eval ord (D.next 0).root) := by
  obtain ⟨c,hc,C,hC⟩ := ((h.trim hv).side.1 J Subset.rfl hc).surplus 0
  rw [sideTail_center h.legal] at hC
  obtain ⟨k,hk⟩ := hC
  refine ⟨k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ⟨c,hc,C,ha T hi⟩

namespace Moving
variable {drift : Option ℝ} {T : L.Moving m A B U p drift} {G : β × ℂ → ℂ} {k d : ℕ} {ε : ℝ}

lemma decay_flank_later (h : Decays (T.flank i k) (T.re i) G) (hk : k ≤ d) :
    Decays (T.flank i d) (T.re i) G := by
  obtain ⟨c,hc,C,h⟩ := h
  exact ⟨c,hc,C,h.filter_mono (T.flank_later _ hk)⟩

theorem decay_flank_height (h : Decays (T.flank i k) (T.re i) G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.flank i k,‖G x‖ ≤ ε*|x.2.im|^N := by
  obtain ⟨c,hc,C,h⟩ := h
  have hl := T.flank_le i k
  have ht := ((T.re_large i k).mono_left hl).eventually_ge_atTop ((C-Real.log ε)/(c/2))
  filter_upwards [ht,h,T.flank_out i k ⟨one_pos,le_rfl⟩,(T.here _ _).filter_mono hl,
    (T.height_bound i k N (half_pos hc)).filter_mono hl] with x ht h hf hx hb
  have hu := (T.back _ _).le.trans hx.2
  have hw : 1/4 ≤ (T.D x.1).breadth i x.2 := le_of_not_gt fun hv => hf ((T.D x.1).small_core hu hv)
  have hh := hb ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans hw)
  rw [div_le_iff₀ (half_pos hc)] at ht
  refine h.trans ((Real.exp_le_exp.mpr (show C-c*T.re i x ≤ Real.log ε - (c/2)*T.re i x by linarith)).trans ?_)
  rw [Real.exp_sub,Real.exp_log he,div_le_iff₀ (Real.exp_pos _),mul_assoc]
  exact le_mul_of_one_le_right he.le hh

end Moving
end Hilbert16.Flags.Layout
