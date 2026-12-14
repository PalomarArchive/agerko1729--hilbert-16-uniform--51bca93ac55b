module

public import Hilbert16.CauchyGreen.Proxy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Stability of a simple zero of the real part of a side function (§5.25, Step 6). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

private lemma decrease {a b m : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ deriv f x ≤ -m)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ f x - f y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hh : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨u, hu, h⟩ := exists_deriv_eq_slope f hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz => (hd z (hh hz)).1.differentiableWithinAt)
  have he := (div_le_iff₀ (sub_pos.mpr hxy)).mp (h ▸ (hd u (hh hu)).2)
  linarith

/-- The root moves by at most sup(error) divided by the lower bound on the old slope.
Only the sign of the new slope is needed. -/
lemma side_root {v r m δ : ℝ} {f g : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m) (hδ : δ < m * r)
    (hf : ContinuousOn f (Icc (v - r) (v + r))) (hg : ContinuousOn g (Icc (v - r) (v + r)))
    (hv : f v = 0) (he : ∀ x ∈ Icc (v - r) (v + r), |g x - f x| ≤ δ)
    (hd : ∀ x ∈ Ioo (v - r) (v + r), DifferentiableAt ℝ f x ∧ deriv f x ≤ -m)
    (hd' : ∀ x ∈ Ioo (v - r) (v + r), deriv g x < 0) :
    ∃ w ∈ Ioo (v - r) (v + r), |w - v| ≤ δ / m ∧ g w = 0 ∧
      ∀ x ∈ Icc (v - r) (v + r), (0 < g x ↔ x < w) ∧ (g x < 0 ↔ w < x) := by
  have h₀ : v ∈ Icc (v - r) (v + r) := ⟨by linarith, by linarith⟩
  have hab := h₀.1.trans h₀.2
  have hl := left_mem_Icc.mpr hab
  have hu := right_mem_Icc.mpr hab
  have hpos : 0 < g (v - r) := by
    have := decrease hf hd hl h₀ h₀.1
    linarith [(abs_le.mp (he _ hl)).1]
  have hneg : g (v + r) < 0 := by
    have := decrease hf hd h₀ hu h₀.2
    linarith [(abs_le.mp (he _ hu)).2]
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' hab hg ⟨hneg.le, hpos.le⟩
  have hanti : StrictAntiOn g (Icc (v - r) (v + r)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg (by rwa [interior_Icc])
  have hsign (x) (hx : x ∈ Icc (v - r) (v + r)) :
      (0 < g x ↔ x < w) ∧ (g x < 0 ↔ w < x) := by
    rw [← hw']
    exact ⟨hanti.lt_iff_gt hw hx, hanti.lt_iff_gt hx hw⟩
  refine ⟨w, ⟨(hsign _ hl).1.mp hpos, (hsign _ hu).2.mp hneg⟩, ?_, hw', hsign⟩
  apply (le_div_iff₀ hm).mpr
  obtain ⟨h₁, h₂⟩ := abs_le.mp (he w hw)
  rcases le_total w v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [decrease hf hd hw h₀ h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [decrease hf hd h₀ hw h]

def vertical (F : ℂ → ℂ) (u v : ℝ) : ℝ := (F ⟨u, v⟩).re

lemma vertical_derivative {F : ℂ → ℂ} {u v : ℝ} (h : DifferentiableAt ℝ F ⟨u, v⟩) :
    HasDerivAt (vertical F u) (fderiv ℝ F ⟨u, v⟩ I).re v := by
  have hv : HasDerivAt (fun t : ℝ => (⟨u, t⟩ : ℂ)) I v := by
    simp_rw [mk_eq_add_mul_I, ← real_smul]
    simpa using ((hasDerivAt_id' v).smul_const I).const_add (u : ℂ)
  exact (reCLM.hasFDerivAt.comp _ h.hasFDerivAt).comp_hasDerivAt v hv

/-- A vertical derivative error smaller than the original slope preserves strict decrease. -/
lemma corrected_slope {F e : ℂ → ℂ} {u v m : ℝ}
    (hf : DifferentiableAt ℝ F ⟨u, v⟩) (he : DifferentiableAt ℝ e ⟨u, v⟩)
    (hs : (fderiv ℝ F ⟨u, v⟩ I).re ≤ -m) (hb : ‖fderiv ℝ e ⟨u, v⟩ I‖ < m) :
    deriv (vertical (F + e) u) v < 0 := by
  rw [(vertical_derivative (hf.add he)).deriv, fderiv_add hf he, add_apply, add_re]
  linarith [re_le_norm (fderiv ℝ e ⟨u, v⟩ I)]

end Hilbert16.CauchyGreen
