module

public import Hilbert16.Transfer.Slopes.Turn

@[expose] public section

/-! Directional cosine comparison for an affine clock. -/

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

structure Shape (ρ M C : ℝ) (w : ℂ) : Prop where
  pos : 0 < ρ
  size : 0 < M
  phase : 0 < C
  lo : ρ/2*M ≤ ‖w‖
  hi : ‖w‖ ≤ 2*ρ*M
  lower : ρ/2*(M*C) ≤ w.re
  upper : w.re ≤ 2*ρ*(M*C)

variable {ρ σ M C N d : ℝ} {z w : ℂ}
lemma Shape.first (h : Shape ρ M C z) : 0 < z.re :=
  (mul_pos (half_pos h.pos) (mul_pos h.size h.phase)).trans_le h.lower
lemma Shape.norm_pos (h : Shape ρ M C z) : 0 < ‖z‖ := (mul_pos (half_pos h.pos) h.size).trans_le h.lo
lemma Shape.ne (h : Shape ρ M C z) : z ≠ 0 := norm_pos_iff.mp h.norm_pos

lemma Shape.direction (h : Shape ρ M C z) : C/4 ≤ z.re/‖z‖ ∧ z.re/‖z‖ ≤ 4*C := by
  rw [le_div_iff₀ h.norm_pos,div_le_iff₀ h.norm_pos]
  constructor
  · linarith only [h.lower,mul_le_mul_of_nonneg_right h.hi h.phase.le]
  linarith only [h.upper,mul_le_mul_of_nonneg_right h.lo h.phase.le]

lemma Shape.angle {H : ℝ} (hz : Shape ρ M C z) (hw : Shape σ N d w) (hH : 0 ≤ H)
    (he : 16*H*C ≤ d) : H*z.re*‖w/z‖ ≤ w.re := by
  have ht : H*(z.re/‖z‖) ≤ w.re/‖w‖ := by
    linarith only [mul_le_mul_of_nonneg_left hz.direction.2 hH,he,hw.direction.1]
  rw [le_div_iff₀ hw.norm_pos] at ht
  rw [norm_div]
  convert ht using 1
  ring

variable {P} (D : P.Clock) {β : Type} {m : Filter β} [m.NeBot]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

lemma shape (h : T.Inputs bg J K ord) (hs : s ≤ r) (hA : 0 < A) (hρ : 0 < ρ)
    (hm : D.mass/A < ρ/2) :
    ∀ᶠ x in T.points 0 (T.zone s), Shape ρ (T.modulus s x) (T.cosine s x) (T.eval ord (D.high s ρ) x) := by
  obtain ⟨R,hR⟩ := D.bounded (s := s) h
  have hd : (∑ j ∈ Finset.Iio s, |D.c j|)/A < ρ/2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hs)
      (fun _ _ _ => abs_nonneg _)) hA.le).trans_lt hm
  have ha := T.action_shape D.c hρ (T.sectors 0 s) hR
  have hb := T.layer_buffer D.c hA s 0
  have hv := (T.re_large s 0).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [ha,hb,hR,hv.eventually_ge_atTop R,(T.re_large s 0).eventually_gt_atTop 0] with x ha hb hr hv ht
  have hu : 0 < T.modulus s x := Real.exp_pos _
  have hh := T.radial s x
  have hp : 0 < T.cosine s x := pos_of_mul_pos_right (hh ▸ ht) hu.le
  have he : (T.eval ord (D.high s ρ) x).re = ρ*T.re s x + (T.layer D.c (Finset.Iio s) x).re + (D.a (ord x)).re :=
    T.action_re D.c s ρ (D.a ∘ ord) x
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans hr)
  have h₁ := abs_le.mp hb
  refine ⟨hρ,hu,hp,ha.1,ha.2,?_,?_⟩ <;> rw [← hh,he] <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2,mul_pos hρ ht]

end Clock
end View
end Hilbert16.Flags.Layout

