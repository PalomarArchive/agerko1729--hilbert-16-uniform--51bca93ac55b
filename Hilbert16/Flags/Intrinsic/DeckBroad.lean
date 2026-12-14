module

public import Hilbert16.Flags.DeckReading

@[expose] public section

/-! Moving tests with a larger side exponent cover the independent
sights and incoming junctions, even after a fixed delay. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}

omit [Fintype ι] in
lemma active_longer (hC : C ≤ B) : D.active bg C i A p δ ≤ D.active bg B i A p δ := by
  have ht : late m C ≤ late m B := tendsto_id'.mp (late.arrives late.far
    (late.low.mono fun _ h => (neg_le_neg hC).trans h) late.height)
  refine le_inf (inf_le_left.trans ht) (le_principal_iff.mpr ?_)
  filter_upwards [le_principal_iff.mp (show D.active bg C i A p δ ≤ _ from inf_le_right)] with x h
  have hx := h.1.1.1
  exact ⟨⟨⟨(neg_le_neg hC).trans hx,h.1.1.2⟩,h.1.2⟩,
    fun j hj he => h.2 j hj ⟨⟨hx,he.1.2⟩,he.2⟩⟩

variable [l.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ))
  (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hr hq hd hs

lemma Bounds.guarded (he : 0 ≤ δ) (he' : δ < η) (hη : η ∈ Ioc (0:ℝ) 1) :
    D.active bg C i A r δ ≤ T.points t (T.active i η) := by
  let s := D.active bg C i A r δ
  have hb : s ≤ D.active bg B i A r δ := active_longer hC
  have hm : Tendsto id s (late m B) := tendsto_id.mono_left (hb.trans inf_le_left)
  have ha : Tendsto Prod.fst s m := late.far.mono_left (hb.trans inf_le_left)
  have hh := G.stages 0 _ hm (.of_forall fun _ => .inl rfl)
  obtain ⟨S⟩ := H.draft.sampling.attains H.analytic H.symmetry
  have ht := hh.2.active (S.reindex hm) (H.fixed.pos.le.trans H.ample) hr hq hd he he'
    (le_principal_iff.mp (hb.trans inf_le_right))
  refine le_inf (tendsto_iff_comap.mp ha) (le_principal_iff.mpr ?_)
  filter_upwards [ht,ha.eventually h,ha.eventually hs,late.low.filter_mono (show s ≤ late m C from inf_le_left)]
    with x ht hh hs hl
  change x.2 ∈ L.targetActive (D.a x.1) (background bg (D.shift bg ε 0) x.1) A B q i η at ht
  rw [← hh.1,← hh.2] at ht
  have hu := (T.back _ _).le.trans (hs.trans hl)
  refine ⟨⟨(T.D x.1).zone_of ⟨hu,ht.1.1.2⟩ ht.1.2,fun j hj hz => ?_⟩,hs.trans hl⟩
  have hz := ((T.D x.1).core_iff hη).mp hz
  exact ht.2 j hj ⟨⟨ht.1.1.1,hz.1.2⟩,hz.2⟩

theorem Bounds.flank_of_overlap {s : Filter (β × ℂ)} (hi : i ≠ 0)
    (ht : ∀ δ>0,s ≤ D.overlap bg C i A r δ) : s ≤ T.flank i t := by
  rintro Z ⟨e,he,hZ⟩
  let η := min 1 e
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have hp (j) : D.active bg C j A r (η/2) ≤ T.points t (T.active j η) :=
    G.guarded h H hC hr hq hd hs (half_pos hη.1).le (half_lt_self hη.1) hη
  have h₁ := ((ht _ (half_pos hη.1)).trans inf_le_left).trans ((hp i).trans (T.active_zone _ _ _))
  have h₂ := ((ht _ (half_pos hη.1)).trans inf_le_right).trans (hp (prev i))
  filter_upwards [hZ.filter_mono h₁,(T.here _ _).filter_mono h₁,(T.here _ _).filter_mono h₂] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 e)
  exact h₂.1.2 i (prev_lt hi) (((T.D x.1).core_iff hη).mpr ⟨(T.D x.1).zone_sector _ h₁.1,hm⟩)

end Hilbert16.Flags.Layout.Deck
