module

public import Hilbert16.Flags.Variations.Own
public import Hilbert16.Flags.ResponseOverlap

@[expose] public section

/-! A subexponential reciprocal angular height gives a negligible
growth cost. Exponential losses at earlier levels then disappear. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit Layout Transfer Asymptotics
variable {α κ Y : Type} {m : Filter α} {l : Filter κ} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {i j : Fin (n+1)} {x z : κ → Point n Y} {t : κ → ℂ}
  {H : Site L i x t l} {U V W : κ → ℝ}

lemma CostsLess.of_little (hu : Tendsto U l atTop) (h : V =o[l] U) : CostsLess l V U := by
  intro c hc
  filter_upwards [hu.eventually_ge_atTop 0,h.bound hc] with a ha hh
  rw [Real.norm_of_nonneg ha] at hh
  exact (le_abs_self _).trans hh

theorem CostsAtMost.of_close (hu : Tendsto U l atTop) {b : ℝ}
    (hv : ∀ᶠ a in l,V a ≤ U a+b) : CostsAtMost l V U :=
  ⟨2,by norm_num,(hv.and (hu.eventually_ge_atTop b)).mono fun _ hx => by linarith [hx.1,hx.2]⟩

lemma CostsLess.add (h : CostsLess l V U) (k : CostsLess l W U) : CostsLess l (V+W) U := by
  intro c hc
  filter_upwards [h _ (half_pos hc),k _ (half_pos hc)] with a ha hb
  change V a+W a ≤ _
  linarith

lemma CostsLess.one (hu : Tendsto U l atTop) : CostsLess l (fun _ => 1) U :=
  fun _ hc => (hu.const_mul_atTop hc).eventually_ge_atTop 1

lemma CostsAtMost.add (h : CostsAtMost l V U) (k : CostsAtMost l W U) : CostsAtMost l (V+W) U := by
  obtain ⟨c,hc,ha⟩ := h
  obtain ⟨d,hd,hb⟩ := k
  refine ⟨c+d,add_pos hc hd,?_⟩
  filter_upwards [ha,hb] with a ha hb
  rw [Pi.add_apply,add_mul]; exact add_le_add ha hb

lemma CostsLess.down (h : CostsLess l V U) (k : CostsAtMost l W V) : CostsLess l W U := by
  obtain ⟨b,hb,hk⟩ := k
  intro c hc
  filter_upwards [h (c/b) (div_pos hc hb),hk] with a ha hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm] at ha
  exact hh.trans ha

lemma CostsLess.up (h : CostsLess l V U) (k : CostsAtMost l U W) : CostsLess l V W := by
  obtain ⟨b,hb,hk⟩ := k
  intro c hc
  filter_upwards [h (c/b) (div_pos hc hb),hk] with a ha hh
  exact (ha.trans (mul_le_mul_of_nonneg_left hh (div_pos hc hb).le)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ c hb.ne'])

theorem height_cost (i : Fin (n+1)) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹)) : CostsLess l (costHeight i ∘ t) U := by
  intro c hc
  have h := (Rate.const hu (1:ℝ)).add ht hu
  filter_upwards [h (-c) (neg_neg_of_pos hc),hu.eventually_ge_atTop 0] with a ha hb
  unfold comp costHeight
  split
  · exact mul_nonneg hc.le hb
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [neg_neg] at ha
  exact (le_abs_self _).trans ha

theorem Site.parent_cost (H : Site L i x t l) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsAtMost l (height i ∘ x) U) : CostsAtMost l H.masks.V U :=
  ((CostsLess.one hu).bound.add hx).add (height_cost i hu ht).bound

theorem Site.child_cost (H : Site L i x t l) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsLess l (height i ∘ x) U) : CostsLess l H.masks.V U :=
  ((CostsLess.one hu).add hx).add (height_cost i hu ht)

end Hilbert16.Flags.Response

