module

public import Hilbert16.Transfer.Freeze.Clock
public import Hilbert16.Transfer.Slopes.Direction

@[expose] public section

/-! The leading scale and directional comparisons are stable
under perturbation of the original clock inputs. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.View.Clock
open Transfer Moving
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} (D : V.Clock)
variable (h : T.Inputs bg J K ord) (hi : t ≤ i) (e : ℝ) {ρ : ℝ}
include h hi

lemma halo_high_tends : Tendsto (fun v => D.high t ρ v.2 / T.Z t v.1) (T.halo ord i e) (𝓝 (ρ:ℂ)) := by
  have hp := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hr := (T.re_large t 0).comp hp
  have hz : Tendsto (fun v => ‖T.Z t v.1‖) (T.halo ord i e) atTop :=
    tendsto_atTop_mono' _ (.of_forall fun _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hr
  have hg : Tendsto (fun v => (D.high t ρ v.2 - T.eval ord (D.high t ρ) v.1) / T.Z t v.1)
      (T.halo ord i e) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    exact (D.high_gap h hi ρ e).norm.div_atTop hz
  have hu := hg.add ((D.high_tends (s := t) (ρ := ρ) h).comp hp)
  simpa only [zero_add,comp_apply,sub_div,sub_add_cancel] using hu

lemma halo_shape (hs : t ≤ r) (hA : 0 < A) (hρ : 0 < ρ) (hm : D.mass/A < ρ/2) :
    ∀ᶠ v in T.halo ord i e,Shape ρ (T.modulus t v.1) (T.cosine t v.1) (D.high t ρ v.2) := by
  have hp := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have ht := (D.halo_high_tends h hi e (ρ := ρ)).norm
  rw [Complex.norm_real,Real.norm_of_nonneg hρ.le] at ht
  obtain ⟨R,hR⟩ := D.bounded (s := t) h
  have hd : (∑ j ∈ Finset.Iio t, |D.c j|)/A < ρ/2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hs)
      (fun _ _ _ => abs_nonneg _)) hA.le).trans_lt hm
  have hv := (T.re_large t 0).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [ht.eventually (Icc_mem_nhds (half_lt_self hρ) (show ρ < 2*ρ by linarith)),
    hp.eventually (T.layer_buffer D.c hA t 0),hp.eventually hR,hp.eventually (hv.eventually_ge_atTop (R+1)),
    hp.eventually ((T.re_large t 0).eventually_gt_atTop 0),D.high_halo h hi ρ e]
    with v ha hb hr hv ht hq
  have hu : 0 < T.modulus t v.1 := Real.exp_pos _
  have hh := T.radial t v.1
  have hp : 0 < T.cosine t v.1 := pos_of_mul_pos_right (hh ▸ ht) hu.le
  rw [norm_div,← T.modulus_eq,le_div_iff₀ hu,div_le_iff₀ hu] at ha
  have he : (T.eval ord (D.high t ρ) v.1).re = ρ*T.re t v.1 + (T.layer D.c (Finset.Iio t) v.1).re + (D.a (ord v.1)).re :=
    T.action_re D.c t ρ (D.a ∘ ord) v.1
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans hr)
  have h₁ := abs_le.mp hb
  have h₂ := abs_le.mp ((Complex.abs_re_le_norm _).trans hq.2)
  rw [Complex.sub_re,he] at h₂
  refine ⟨hρ,hu,hp,ha.1,ha.2,?_,?_⟩ <;> rw [← hh] <;>
    linarith [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,mul_pos hρ ht]

end Hilbert16.Flags.Layout.View.Clock
