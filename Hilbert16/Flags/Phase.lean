module

public import Hilbert16.Flags.Angular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Relative phases and nesting

The common vertical coordinate cancels from the comparison. The
constants are absolute even when two rates are asymptotically equal.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

def signed (v t : ℝ) := if 0 ≤ v then t else -t

theorem signed_sub (v t u : ℝ) : signed v (t-u) = signed v t - signed v u := by
  unfold signed
  split <;> ring

theorem signed_eq_abs {v t : ℝ} (h : 0 ≤ signed v t) : signed v t = |t| := by
  by_cases hv : 0 ≤ v
  · simp only [signed, hv, ↓reduceIte] at h ⊢
    exact (abs_of_nonneg h).symm
  simp only [signed, hv, ↓reduceIte] at h ⊢
  exact (abs_of_nonpos (neg_nonneg.mp h)).symm

theorem Vertical.phase_error (h : Vertical g w F x d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in slab g w, |(sample F p).im - p.2 * d p.1| ≤ ε * (|p.2| * d p.1) := by
  filter_upwards [h.displacement.bound he, slab_fst.eventually h.pos] with p hp hd
  have hh := (Complex.abs_im_le_norm _).trans hp
  simpa [base, offset, abs_of_pos hd, Real.norm_of_nonneg hd.le] using hh

theorem Vertical.phase_size (h : Vertical g w F x d) :
    ∀ᶠ p in slab g w, 0 ≤ signed p.2 (sample F p).im ∧
      |p.2| * d p.1 / 2 ≤ signed p.2 (sample F p).im ∧
      signed p.2 (sample F p).im ≤ 2 * (|p.2| * d p.1) := by
  filter_upwards [h.phase_error (by norm_num : (0:ℝ)<1/2), slab_fst.eventually h.pos]
    with p hp hd
  rw [abs_le] at hp
  have hh := mul_nonneg (abs_nonneg p.2) hd.le
  by_cases hv : 0 ≤ p.2
  · simp only [signed, hv, ↓reduceIte, abs_of_nonneg hv] at hp hh ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  simp only [signed, hv, ↓reduceIte, abs_of_neg (lt_of_not_ge hv)] at hp hh ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cos_right_angle {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2) :
    (Real.pi / 2 - t) / 2 ≤ Real.cos t ∧ Real.cos t ≤ Real.pi / 2 - t := by
  have hu : 0 ≤ Real.pi / 2 - t := sub_nonneg.mpr ht'
  rw [← Real.sin_pi_div_two_sub]
  refine ⟨?_, Real.sin_le hu⟩
  have hh : (1:ℝ)/2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  linarith only [Real.mul_le_sin hu (sub_le_self _ ht), mul_le_mul_of_nonneg_right hh hu]

structure PhaseComparison (θ φ D d : ℝ) : Prop where
  le : |φ| ≤ |θ|
  lower : D*Real.cos θ + (D-d) ≤ 16*D*Real.cos φ
  upper : D*Real.cos φ ≤ 8*(D*Real.cos θ + (D-d))

theorem phaseComparison {θ φ D d v : ℝ} (hd : 0 ≤ d) (hle : d ≤ D)
    (hv : 0 ≤ v) (ht : |θ| ≤ Real.pi/2)
    (hθ : v*D/2 ≤ |θ| ∧ |θ| ≤ 2*(v*D))
    (hgap : v*(D-d)/2 ≤ |θ|-|φ| ∧ |θ|-|φ| ≤ 2*(v*(D-d))) :
    PhaseComparison θ φ D d := by
  have hD := hd.trans hle
  have hp : |φ| ≤ |θ| := sub_nonneg.mp
    ((div_nonneg (mul_nonneg hv (sub_nonneg.mpr hle)) two_pos.le).trans hgap.1)
  have ht' := cos_right_angle (abs_nonneg θ) ht
  have hp' := cos_right_angle (abs_nonneg φ) (hp.trans ht)
  rw [Real.cos_abs] at ht' hp'
  have htc : 0 ≤ Real.cos θ := by linarith
  have hDθ := mul_nonneg hD htc
  refine ⟨hp, ?_, ?_⟩
  · by_cases hsmall : |θ| ≤ Real.pi/4
    · have hh : (1:ℝ)/4 ≤ Real.cos φ := by linarith [Real.two_le_pi]
      linarith only [mul_le_mul_of_nonneg_left hh hD,
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hD, hd, hD]
    have hh : (1:ℝ)/4 ≤ v*D := by linarith [Real.two_le_pi]
    have hc : Real.cos θ + v*(D-d)/2 ≤ 2*Real.cos φ := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hD,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hle), hDθ]
  · have hh : v*D ≤ 4 := by linarith [Real.pi_le_four]
    have hc : Real.cos φ ≤ 2*Real.cos θ + 2*(v*(D-d)) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hD,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hle), hDθ]

theorem PhaseComparison.small {θ φ D d : ℝ} (h : PhaseComparison θ φ D d)
    (he : |θ| ≤ Real.pi/4) : Real.sqrt 2 / 2 ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_four, ← Real.cos_abs φ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (h.le.trans he)

theorem PhaseComparison.nesting {θ φ D d : ℝ} (h : PhaseComparison θ φ D d)
    (ht : |θ| ≤ Real.pi/2) (hd : 0 < d) (hle : d < D) :
    min d (D-d) ≤ 32 * (d * Real.cos φ) := by
  have hh : 0 ≤ Real.cos θ := by
    rw [← Real.cos_abs]
    exact (div_nonneg (sub_nonneg.mpr ht) two_pos.le).trans (cos_right_angle (abs_nonneg _) ht).1
  have hD := hd.trans hle
  have hc : D-d ≤ 16*D*Real.cos φ := by linarith [mul_nonneg hD.le hh, h.lower]
  have hcp : 0 < Real.cos φ := pos_of_mul_pos_right ((sub_pos.mpr hle).trans_le hc) (by positivity)
  by_cases he : d ≤ D/2
  · have h1 : 1 ≤ 32*Real.cos φ := by
      apply le_of_mul_le_mul_left _ hD
      linarith
    exact (min_le_left ..).trans (by linarith [mul_le_mul_of_nonneg_left h1 hd.le])
  exact (min_le_right ..).trans (by nlinarith only [hc, not_le.mp he, hcp])

namespace Layout.Ray

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} (R : L.Ray g)

def angle (i : Fin (n+1)) (p : β × ℝ) := (sample (R.P i) p).im

/-- The portion of a vertical strip within the first right angle. -/
def sector (w : β → ℝ) (i : Fin (n+1)) :=
  slab g w ⊓ 𝓟 {p | |R.angle i p| ≤ Real.pi/2}

omit [l.NeBot] in
theorem in_sector : ∀ᶠ p in R.sector w i, |R.angle i p| ≤ Real.pi/2 :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

variable {R}

namespace Smooth

variable (h : R.Smooth)
include h

/-- Lemma 4.22, in a form requiring no division by the rate gap. -/
theorem relative_phase (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, PhaseComparison (R.angle i p) (R.angle j p) (R.D i p.1) (R.D j p.1) := by
  have hi := h.angular i hw hb
  have hj' := h.angular j (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
  have he := hi.gaps j hj
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hi.value.phase_size, hj'.value.phase_size, he.phase_size,
    slab_fst.eventually hj'.value.pos, slab_fst.eventually he.pos] with p hi hj he hd hg ht
  have hs : signed p.2 (R.angle i p) = |R.angle i p| := signed_eq_abs hi.1
  rw [signed_eq_abs hi.1] at hi
  simp only [sample, Pi.sub_apply, Complex.sub_im, signed_sub] at he
  change _ ∧ _ ≤ signed p.2 (R.angle i p) - signed p.2 (R.angle j p) ∧
    signed p.2 (R.angle i p) - signed p.2 (R.angle j p) ≤ _ at he
  rw [hs, show signed p.2 (R.angle j p) = _ from signed_eq_abs hj.1] at he
  exact phaseComparison hd.le (sub_pos.mp hg).le (abs_nonneg p.2) ht hi.2 he.2

theorem sector_le (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.sector w i ≤ R.sector w j := by
  refine le_inf inf_le_left (le_principal_iff.mpr ?_)
  filter_upwards [R.in_sector, h.relative_phase hj hw hb] with p hp hc
  exact hc.le.trans hp

/-- Proposition 4.23(iv) on the whole first sector. -/
theorem nesting (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    Tendsto (fun p => R.D j p.1 * Real.cos (R.angle j p)) (R.sector w i) atTop := by
  have hf : Tendsto Prod.fst (R.sector w i) g := slab_fst.mono_left inf_le_left
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [R.in_sector, h.relative_phase hj hw hb,
    hf.eventually ((h.D_grows j).eventually_gt_atTop (max 0 (32*M))),
    hf.eventually ((h.D_gap_grows hj).eventually_gt_atTop (max 0 (32*M)))] with p hp hc hd he
  obtain ⟨hd,hd'⟩ := max_lt_iff.mp hd
  obtain ⟨he,he'⟩ := max_lt_iff.mp he
  have hh := (le_min hd'.le he'.le).trans (hc.nesting hp hd (sub_pos.mp he))
  linarith

end Smooth
end Layout.Ray
end Hilbert16.Flags
