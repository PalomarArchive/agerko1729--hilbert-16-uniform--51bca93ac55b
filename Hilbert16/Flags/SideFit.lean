module

public import Hilbert16.Flags.Delay

@[expose] public section

/-! Extraction at the moving side. Each finite order determines
a permissible lower bound for the buffer threshold. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support
lemma right_gap (S : Support) (r : ℝ) : ∃ c > r, S.cut c = S.cut r := by
  have ht : ∀ᶠ c in 𝓝[>] r, ∀ t ∈ S.cut (r+1), r < t → c < t := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    by_cases h : r < t
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ ht => (h ht).elim
  have hh : ∀ᶠ c in 𝓝[>] r, r < c ∧ c < r+1 :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds (lt_add_one r)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨c,ht,hc,hr⟩ := (ht.and hh).exists
  refine ⟨c,hc,?_⟩
  ext t
  simp only [mem_cut]
  refine ⟨fun h => ⟨h.1,le_of_not_gt fun he => ?_⟩,fun h => ⟨h.1,h.2.trans hc.le⟩⟩
  exact (ht _ (mem_cut.mpr ⟨h.1,h.2.trans hr.le⟩) he).not_ge h.2
end Hilbert16.Transfer.Support

namespace Hilbert16.Flags.Layout
open Expansion Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {D : Tree n Y (q+1)} {i : Fin (n+1)}

def sidePiece (i : Fin (n+1)) (D : Tree n Y (q+1)) (t : ℝ) :=
  weight (coord i) (-t) * (D.next t).root

def sideTail (i : Fin (n+1)) (D : Tree n Y (q+1)) (r : ℝ) :=
  D.root - ∑ t ∈ D.support.cut r, sidePiece i D t

lemma Moving.sideTail_eq {drift : Option ℝ} {β : Type*} {m : Filter β} {A B U p : ℝ} (T : L.Moving m A B U p drift)
    (ord : β × ℂ → Y) (hq : q+1 ≤ n+1) (r : ℝ) :
    T.eval ord (sideTail (top hq) D r) = T.sideError ord D hq r := by
  funext x
  simp only [sideTail,sidePiece,eval,sideError,partialSum,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  rfl

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)

structure SideFit (D : Tree n Y (q+1)) (i : Fin (n+1)) : Prop where
  transition : Support.Transitions (L.sideFilter bg J i) (height i) D.root D.support (sidePiece i D)
  order : Support.Orders (L.sideFilter bg J i) (height i) D.support (sidePiece i D)

variable {L bg J}
lemma SideFit.surplus (h : L.SideFit bg J D i) (r : ℝ) :
    ∃ c > r, Expansion.Estimate (L.sideFilter bg J i) (height i) (sideTail i D r) c := by
  obtain ⟨c,hc,he⟩ := D.support.right_gap r
  refine ⟨c,hc,?_⟩
  unfold sideTail
  rw [← he]
  exact h.transition c

theorem SideFit.limits {hq : q+1 ≤ n+1} (h : L.SideFit bg J D (top hq)) :
    ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).SideLimit ord D hq := by
  obtain ⟨c,hc,C,k,hC⟩ := h.surplus 0
  refine ⟨k,?_⟩
  filter_upwards [hC] with A ha β m _ B U p T ord K hi
  have he : Decays (T.flank (top hq) k) (T.re (top hq)) (T.eval ord (sideTail (top hq) D 0)) :=
    ⟨c,hc,C,ha T hi⟩
  unfold Moving.SideLimit
  rw [← Moving.sideTail_eq,T.delay_flank,add_zero]
  exact he.tendsto ((T.re_large _ _).mono_left (T.flank_le _ _))

theorem Certified.side_recovery {D : Tree n Y (n+1)} (h : L.Certified bg J D le_rfl)
    (hv : D.Cleared J 0) (hs : L.SideFit bg J D (Fin.last n)) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points d (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.zone_recovery hv
  obtain ⟨k,hk⟩ := SideFit.limits (hq := le_rfl) hs
  refine ⟨k+d,?_⟩
  filter_upwards [hd,hk] with A ha hs β m _ B U p T ord K hi
  have he := ha (T.delay k) (hi.delay k) (hs T hi)
  rw [T.delay_points] at he
  exact he

end Hilbert16.Flags.Layout
