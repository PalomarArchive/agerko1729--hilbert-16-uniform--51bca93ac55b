module

public import Hilbert16.Flags.WideCore

@[expose] public section

/-! The part of a widened zone where the inverse-rate margin tends to zero. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k j : ℕ} {F G : β × ℂ → ℂ} {δ : ℝ}

def flank (i : Fin (n+1)) (k : ℕ) : Filter (β × ℂ) where
  sets := {s | ∃ ε > (0:ℝ), ∀ᶠ x in T.points k (T.zone i), (T.D x.1).margin i x.2 < ε → x ∈ s}
  univ_sets := ⟨1,one_pos,Eventually.of_forall fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨ε,he,h⟩ hs
    exact ⟨ε,he,h.mono fun _ h hv => hs (h hv)⟩
  inter_sets := by
    rintro _ _ ⟨ε,he,h⟩ ⟨δ,hd,g⟩
    refine ⟨_,lt_min he hd,?_⟩
    filter_upwards [h,g] with x h g hx
    exact ⟨h (hx.trans_le (min_le_left _ _)),g (hx.trans_le (min_le_right _ _))⟩

lemma flank_le (i k) : T.flank i k ≤ T.points k (T.zone i) :=
  fun _ h => ⟨1,one_pos,Eventually.mono h fun _ h _ => h⟩

lemma flank_later (i) (hj : j ≤ k) : T.flank i k ≤ T.flank i j := by
  rintro _ ⟨ε,he,h⟩
  exact ⟨ε,he,h.filter_mono (T.later hj)⟩

lemma flank_out (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.flank i k, x.2 ∉ T.core i δ x.1 :=
  ⟨δ,hd.1,Eventually.of_forall fun x hx hs => hx.not_ge (((T.D x.1).core_iff hd).mp hs).2⟩

lemma flank_patch (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : T.patch i δ G F =ᶠ[T.flank i k] F :=
  (T.flank_out i k hd).mono fun x hx => T.patch_outer ((T.D x.1).blend_zero hd hx).eq_of_nhds

lemma flank_rim [m.NeBot] (hi : i ≠ 0) (k) : T.flank i k ≤ T.points k (T.rim i) := by
  have hl := (T.flank_le i k).trans ((T.sectors k i).trans (T.nested_sector (prev_lt hi) k))
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k ⟨one_pos,le_rfl⟩] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩

lemma flank_join {P : β × ℂ → Prop} (hf : ∀ᶠ x in T.flank i k, P x)
    (hc : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ x in T.points k (T.core i δ), P x) : ∀ᶠ x in T.points k (T.zone i), P x := by
  obtain ⟨ε,he,hf⟩ := hf
  have hd : min ε 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min he one_pos,min_le_right _ _⟩
  filter_upwards [hf,T.points_on (hc _ hd) _,T.here _ _] with x hf hc hx
  rcases lt_or_ge ((T.D x.1).margin i x.2) ε with h|h
  · exact hf h
  exact hc (((T.D x.1).core_iff hd).mpr ⟨(T.D x.1).zone_sector _ hx.1,(min_le_left _ _).trans h⟩)

lemma flank_ratio (i k) (hd : 0 < δ) : ∀ᶠ x in T.flank i k,T.re i x ≤ δ * T.V i x := by
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [T.here _ _] with x hx hm
  let D := T.D x.1
  have hs := D.zone_sector _ hx.1
  have hu := (D.strip _ _ hs).amplitude.2
  have hr := D.rate_pos i hs.1
  have he := (Real.exp_pos (L.realPath (T.a x.1) (T.b x.1) i x.2.re)).le
  change L.reScale _ _ _ _ ≤ _ * (Real.exp _ / _)
  rw [← mul_div_assoc,le_div_iff₀ hr]
  unfold TestPath.margin at hm
  linarith only [mul_le_mul_of_nonneg_right hu hr.le,mul_le_mul_of_nonneg_left hm.le he]

lemma flank_decay [m.NeBot] (h : Decays (T.flank i k) (T.V i) G) (t : ℝ) : Expansion.Estimate (T.flank i k) (T.re i) G t := by
  obtain ⟨r,hr,C,h⟩ := h
  have he : 0 < |t|+1 := by positivity
  refine ⟨C,?_⟩
  filter_upwards [h,T.flank_ratio i k (div_pos hr he),((T.re_large i k).eventually_ge_atTop 0).filter_mono (T.flank_le i k)]
    with x hx hv ht
  apply hx.trans
  rw [Real.exp_le_exp,sub_le_sub_iff_left]
  rw [div_mul_eq_mul_div,le_div_iff₀ he] at hv
  linarith [mul_le_mul_of_nonneg_right (le_abs_self t) ht]

end Hilbert16.Flags.Layout.Moving
