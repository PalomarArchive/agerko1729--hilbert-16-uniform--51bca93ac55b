module

public import Hilbert16.Flags.Flank
public import Hilbert16.Transfer.Tree.Annulus
public import Hilbert16.Flags.Wide

@[expose] public section

/-! The moving side belongs to the annuli of this band and
its immediate child. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type*} {β X : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)

lemma flank_rim_all [m.NeBot] (i k) : T.flank i k ≤ T.points k (T.rim i) := by
  have hl := (T.flank_le i k).trans (T.zone_le (show prev i ≤ i from Nat.sub_le _ _) k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k ⟨one_pos,le_rfl⟩] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩

lemma flank_annulus [m.NeBot] (i k) : T.flank i k ≤ T.points k (T.annulus i) := by
  have hl := T.flank_le i k
  have ht := (T.flank_rim_all i k).trans (T.rim_annulus i k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,(T.here _ _).filter_mono ht] with x hx ht
  exact ⟨⟨hx.1,fun j hj => ht.1.2 j ((show prev i ≤ i from Nat.sub_le _ _).trans_lt hj)⟩,hx.2⟩

lemma wide_flank (S : Set X) {i k} {Q : (β × X) × ℂ → Prop}
    (h : ∀ᶠ x in (T.wide S).flank i k, Q x) : ∀ᶠ x in T.flank i k, ∀ t ∈ S, Q (pack x t) := by
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.every_wide S (O := T.zone i)).mp h] with x hx hs t ht
  exact hx t ht hs

end Hilbert16.Flags.Layout.Moving


