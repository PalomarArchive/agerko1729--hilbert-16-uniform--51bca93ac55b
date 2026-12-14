module

public import Hilbert16.Maximum.Weighted
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Flatness on the real ray

The real-ray estimate may start arbitrarily late, depending on the
order. The maximum principle removes that dependence at the target.
In the holomorphic, defect-free case it gives exact vanishing.
-/

noncomputable section
open Complex Set Filter
open scoped Topology

namespace Hilbert16.Maximum

/-- Real decay to every exponential order in the scale Z. -/
def FlatRay (G : ℂ → ℂ) (Z : ℝ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ C : ℝ, ∀ᶠ u : ℝ in atTop, ‖G u‖ ≤ Real.exp (C - N * Z u)

namespace Setting

variable (S : Setting) {C H c : ℝ}

theorem rayBound_of_flat {Z : ℝ → ℝ} (hflat : FlatRay S.G Z)
    (hZ : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ Z u + 1)
    (hC : 0 ≤ C) (hH : 0 < H) : S.RayBound C H := by
  obtain ⟨A,hA⟩ := hflat H hH
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hZ.and hA)
  let K := closure (S.Ω ∩ re ⁻¹' Iio R)
  have hK : IsCompact K := (S.geom.bounded R).isCompact_closure
  have hcont : ContinuousOn (fun z => ‖S.weighted C H 0 z‖) (closure S.Ω) :=
    ((S.hol_weight C H 0).continuousOn.mul S.cont).norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hcont.mono (closure_mono inter_subset_left))
  refine ⟨max B (Real.exp (A+H+C)),fun z hz hy => ?_⟩
  rcases lt_or_ge z.re R with h | h
  · exact (hB ⟨z,subset_closure ⟨hz,h⟩,rfl⟩).trans (le_max_left _ _)
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hy]
  obtain ⟨h₁,h₂⟩ := hR z.re h
  rw [he] at h₁ h₂
  apply le_trans _ (le_max_right _ _)
  rw [S.norm_weighted]
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hl := mul_le_mul_of_nonneg_left h₁ hH.le
  have hu := mul_le_mul_of_nonneg_left (S.lowerZ _ (subset_closure hz)) hC
  linarith

theorem prefactor_pos (hc : 0 ≤ c) (C : ℝ) : 0 < S.prefactor c C := by
  have h₁ := S.mass_nonneg C
  have h₂ := S.w_nonneg
  unfold prefactor
  positivity

/-- The target estimate in Proposition 6.15. At large x the cost
absorbs Hx, while at small x the loss cannot exceed Hxₐ / 4. -/
theorem target_estimate (hc : Correction c) (hc' : 0 ≤ c) (hC : S.Cg ≤ C)
    (hH : 0 < H) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) (hx : 0 ≤ (S.L z).re)
    (hleft : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ (S.L z).re / 4)
    (hcost : ∀ i w, w ∈ S.Ω → w ∈ S.support i → (S.L z).re / 4 ≤ (S.L w).re →
      H * (S.L w).re ≤ S.cost i w)
    (habs : C * (S.Z z).re ≤ H * (S.L z).re / 4) :
    ‖S.G z‖ ≤ S.prefactor c C * Real.exp (-(H * (S.L z).re / 2)) := by
  have hpos : 0 ≤ H * (S.L z).re / 4 := by positivity
  have hm : H * (S.L z).re / 4 ∈ upperBounds (S.charges H) := by
    rintro _ ((h | ⟨w,hw,rfl⟩) | h)
    · subst_vars; exact hpos
    · exact (mul_le_mul_of_nonneg_left (hleft w hw) hH.le).trans_eq (by ring)
    · obtain ⟨i,w,⟨hw,hi⟩,rfl⟩ := mem_iUnion.mp h
      rcases le_total ((S.L z).re / 4) (S.L w).re with h | h
      · exact (sub_nonpos.mpr (hcost _ _ hw hi h)).trans hpos
      · exact ((sub_le_self _ (S.cost_nonneg _ _ hw hi)).trans
          (mul_le_mul_of_nonneg_left h hH.le)).trans_eq (by ring)
  refine (S.estimate hc hc' hC hH.le hm hr hz).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (S.prefactor_pos hc' C).le)
  linarith

/-- For a holomorphic root the weight itself is holomorphic. No
Cauchy–Green estimate is needed, and the final bound is independent
of H. -/
theorem holomorphic_bound (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0)
    (hC : S.Cg ≤ C) (hH : 0 < H) (hr : S.RayBound C H)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ Real.exp (S.Bfront + C + C * (S.Z z).re - H * ((S.L z).re - a)) := by
  have hm : H*a ∈ upperBounds (S.charges H) := by
    rintro _ ((h | ⟨w,hw,rfl⟩) | h)
    · subst_vars; exact mul_nonneg hH.le ha
    · exact mul_le_mul_of_nonneg_left (hb w hw) hH.le
    · obtain ⟨i,_⟩ := mem_iUnion.mp h
      exact Fin.elim0 (hq ▸ i)
  obtain ⟨B,hB⟩ := hr
  have hr' : ∀ w ∈ S.Ω, w.im = 0 → ‖S.weighted C H (H*a) w‖ ≤ B := by
    intro w hw hi
    refine le_trans ?_ (hB w hw hi)
    rw [S.norm_weighted, S.norm_weighted]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_left (mul_nonneg hH.le ha) _)) (norm_nonneg _)
  have hd : DiffContOnCl ℂ (S.weighted C H (H*a)) S.Ω :=
    ⟨(S.hol_weight C H _).differentiableOn.mul hg, (S.hol_weight C H _).continuousOn.mul S.cont⟩
  have he := S.geom.two_bounds hd
    (fun _ hw => S.weighted_growth (S.Cg_nonneg.trans hC) hH.le hm hw)
    hr' (Real.exp_pos _).le (fun _ hw => S.weighted_boundary hC hm hw) z hz
  rw [S.norm_weighted, mul_comm] at he
  rw [show S.Bfront + C + C * (S.Z z).re - H * ((S.L z).re - a) =
    S.Bfront + C - (H * (S.L z).re - C * (S.Z z).re - H*a) by ring, Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr he

/-- Step 4 of the proof of Theorem 6.2. A defect-free root that is
flat on the real ray vanishes on the entire connected domain as
soon as its harmonic coordinate beats the boundary somewhere. -/
theorem root_zero (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0)
    (hp : IsPreconnected S.Ω) {Z : ℝ → ℝ} (hf : FlatRay S.G Z)
    (hZ : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ Z u + 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : EqOn S.G (fun _ => 0) S.Ω := by
  have hzero (z : ℂ) (hz : z ∈ S.Ω) (hx : a < (S.L z).re) : S.G z = 0 := by
    by_contra hn
    let b := S.Bfront + S.Cg + S.Cg * (S.Z z).re - Real.log ‖S.G z‖
    let H := (|b| + 1) / ((S.L z).re - a)
    have hH : 0 < H := div_pos (by positivity) (sub_pos.mpr hx)
    have hr := S.rayBound_of_flat hf hZ S.Cg_nonneg hH
    have he := S.holomorphic_bound hg hq le_rfl hH hr ha hb hz
    rw [← Real.exp_log (norm_pos_iff.mpr hn), Real.exp_le_exp] at he
    have h' : H * ((S.L z).re - a) = |b| + 1 := div_mul_cancel₀ _ (sub_pos.mpr hx).ne'
    rw [h'] at he
    have he' : |b| + 1 ≤ b := by unfold b at *; linarith
    linarith [le_abs_self b]
  obtain ⟨z,hz,ha'⟩ := ht
  have hc : ContinuousAt (fun w => (S.L w).re) z :=
    continuous_re.continuousAt.comp
      ((S.hL.differentiableOn z hz).differentiableAt (S.isOpen.mem_nhds hz)).continuousAt
  have he : S.G =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [S.isOpen.eventually_mem hz, continuousAt_const.eventually_lt hc ha'] with w hw hw'
    exact hzero w hw hw'
  exact (hg.analyticOnNhd S.isOpen).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hp hz he

end Setting
end Hilbert16.Maximum
