module

public import Hilbert16.Transfer.Comparable.Clock

@[expose] public section

/-! Clock normalization and slope convergence across the buffered band. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}

namespace Clock
variable {P} (D E : P.Clock) {ρ δ : ℝ}
  {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  (h : T.Inputs bg J K ord)
include h

lemma bounded : ∃ C : ℝ, ∀ᶠ x in T.points 0 (T.zone s), ‖D.a (ord x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (D.analytic.continuousOn.mono h.subset).norm).bddAbove
  exact ⟨C,(h.band.higher (Fin.zero_le _)).mem.mono fun _ hx => hC (mem_image_of_mem _ hx)⟩

lemma low_hol : ∀ᶠ x in T.points 0 (T.zone s), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord (D.low s))) x.2 := by
  have ha := h.band.higher (Fin.zero_le s)
  have hl := (T.layer_hol D.c (Finset.Iio s) (fun _ h _ => (Finset.mem_Iio.mp h).le) 0).filter_mono
    (T.sectors 0 s)
  filter_upwards [ha.mem,ha.hol,hl] with x hx ho hl
  exact hl.add ((D.analytic _ (h.subset hx)).comp_of_eq ho rfl)

lemma high_hol : ∀ᶠ x in T.points 0 (T.zone s), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord (D.high s ρ))) x.2 := by
  filter_upwards [D.low_hol h,(T.Z_hol (i := s) le_rfl 0).filter_mono (T.sectors 0 s)] with x hx hz
  exact (analyticAt_const.mul hz).add hx

lemma low_tends : Tendsto (fun x => T.eval ord (D.low s) x / T.Z s x) (T.points 0 (T.zone s)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := D.bounded (s := s) h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hf := T.sectors 0 s
  filter_upwards [hC,(T.layer_order D.c s 0 (half_pos he)).filter_mono hf,
    (((T.modulus_sector s 0).const_mul_atTop (half_pos he)).eventually_gt_atTop C).filter_mono hf] with x hx hy hz
  rw [dist_zero_right,norm_div,← T.modulus_eq,div_lt_iff₀ (show 0 < T.modulus s x from Real.exp_pos _)]
  have ht := norm_add_le (T.layer D.c (Finset.Iio s) x) (D.a (ord x))
  change ‖T.eval ord (D.low s) x‖ ≤ _ at ht
  linarith

lemma high_tends : Tendsto (fun x => T.eval ord (D.high s ρ) x / T.Z s x) (T.points 0 (T.zone s)) (𝓝 (ρ:ℂ)) := by
  have ht := (D.low_tends (s := s) h).const_add (ρ:ℂ)
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  change _ = ((ρ:ℂ)*T.Z s x + T.eval ord (D.low s) x) / T.Z s x
  rw [add_div,mul_div_cancel_right₀ _ (show T.Z s x ≠ 0 from Complex.exp_ne_zero _)]

lemma slope_tends (hρ : ρ ≠ 0) :
    Tendsto (fun x => T.eval ord (E.low r) x / T.eval ord (D.high r ρ) x) (T.points 0 (T.zone r)) (𝓝 0) := by
  have ht := (E.low_tends (s := r) h).div (D.high_tends (ρ := ρ) h) (by simp [hρ])
  rw [zero_div] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  exact div_div_div_cancel_right₀ (show T.Z r x ≠ 0 from Complex.exp_ne_zero _) _ _

lemma eventually_ne : ∀ᶠ x in T.points 0 (T.zone r), D.low r = (fun x => D.a x.2) ∨ T.eval ord (D.low r) x ≠ 0 := by
  rcases D.split with h₀|⟨s,hs,hv,he⟩
  · exact .of_forall fun _ => Or.inl h₀
  have ht := (D.high_tends (ρ := D.c s) (s := s) h).eventually_ne (b₂ := (0:ℂ)) (by simp [hv])
  filter_upwards [ht.filter_mono (T.zone_le hs.le 0)] with x hx
  refine Or.inr fun hh => hx ?_
  rw [← he,hh,zero_div]

omit h in
def mass := ∑ j ∈ Finset.Iio r, |D.c j|

lemma low_real (hA : 0 < A) (hd : D.mass/A < δ) :
    ∀ᶠ x in T.points 0 (T.zone r), |(T.eval ord (D.low r) x).re| < δ*T.re r x := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  filter_upwards [hC,T.layer_buffer D.c hA r 0,
    ((T.re_large r 0).const_mul_atTop (sub_pos.mpr hd)).eventually_gt_atTop C] with x hx hy hz
  change |(T.layer D.c (Finset.Iio r) x).re| ≤ D.mass/A*T.re r x at hy
  exact (abs_add_le (T.layer D.c (Finset.Iio r) x).re (D.a (ord x)).re).trans_lt
    (by linarith [Complex.abs_re_le_norm (D.a (ord x))])

lemma high_lower (hA : 0 < A) (hd : D.mass/A < ρ/2) :
    ∀ᶠ x in T.points 0 (T.zone r), ρ/2*T.re r x ≤ (T.eval ord (D.high r ρ) x).re := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  exact T.action_lower D.c hA (by unfold mass at hd; linarith) hC

lemma high_domain (hA : 0 < A) (hd : D.mass/A < ρ) :
    One.Domain (T.points 0 (T.zone r)) (T.eval ord (D.high r ρ)) := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  exact T.action_domain D.c hA hd hC

end Clock
end View
end Hilbert16.Flags.Layout

