module

public import Hilbert16.CauchyGreen.Tube

@[expose] public section

/-! A corrected domain from sign margins and vertical slope bounds (§5.25(iv)). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

/-- The inputs to Step 6 of the proof of Proposition 5.25. Here v is the old upper
side, r the radius of the interval about it and m a lower bound on the old slope
in absolute value. -/
structure SideData (Ω D : Set ℂ) (b : ℝ) (F e : ℂ → ℂ) (v r m : ℝ → ℝ) (δ : ℝ) : Prop where
  ho : IsOpen Ω
  hs : D ⊆ Ω
  hf : DifferentiableOn ℝ F Ω
  he : DifferentiableOn ℝ e Ω
  symmetric : ∀ z ∈ Ω, conjCLE z ∈ Ω ∧ ((F + e) (conjCLE z)).re = ((F + e) z).re
  buffer : closedTube b (v + r) ⊆ D
  radius : ∀ u, b ≤ u → 0 < r u ∧ r u ≤ v u
  margin : ∀ u, b ≤ u → 0 < m u ∧ δ < m u * r u
  zero : ∀ u, b ≤ u → vertical F u (v u) = 0
  slope : ∀ u, b ≤ u → ∀ t ∈ Ioo (v u - r u) (v u + r u),
    (fderiv ℝ F ⟨u, t⟩ I).re ≤ -m u ∧ ‖fderiv ℝ e ⟨u, t⟩ I‖ < m u
  error : ∀ z ∈ Ω, |(e z).re| ≤ δ
  below : ∀ u, b ≤ u → ∀ t, 0 ≤ t → t < v u - r u → δ < vertical F u t
  above : ∀ u, b ≤ u → ∀ t, v u + r u < t → (⟨u, t⟩ : ℂ) ∈ Ω → vertical F u t < -δ

namespace SideData
variable {Ω D : Set ℂ} {b : ℝ} {F e : ℂ → ℂ} {v r m : ℝ → ℝ} {δ : ℝ}
  (H : SideData Ω D b F e v r m δ)
include H

lemma vertical_mem {u : ℝ} (hu : b ≤ u) {t : ℝ} (ht : t ∈ Icc (v u - r u) (v u + r u)) :
    (⟨u, t⟩ : ℂ) ∈ Ω := by
  apply H.hs
  apply H.buffer
  have hn := (sub_nonneg.mpr (H.radius u hu).2).trans ht.1
  exact ⟨hu, by simpa [abs_of_nonneg hn] using ht.2⟩

lemma exists_upper {u : ℝ} (hu : b ≤ u) :
    ∃ w ∈ Ioo (v u - r u) (v u + r u), |w - v u| ≤ δ / m u ∧
      ∀ t, 0 ≤ t → (⟨u, t⟩ : ℂ) ∈ Ω →
        (0 < vertical (F + e) u t ↔ t < w) ∧ (vertical (F + e) u t < 0 ↔ w < t) := by
  let S := Icc (v u - r u) (v u + r u)
  have hf (t : ℝ) (ht : t ∈ S) := H.hf.differentiableAt (H.ho.mem_nhds (H.vertical_mem hu ht))
  have he (t : ℝ) (ht : t ∈ S) := H.he.differentiableAt (H.ho.mem_nhds (H.vertical_mem hu ht))
  have h₁ : ContinuousOn (vertical F u) S :=
    fun t ht => (vertical_derivative (hf t ht)).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (vertical (F + e) u) S :=
    fun t ht => (vertical_derivative ((hf t ht).add (he t ht))).continuousAt.continuousWithinAt
  have hsum (t : ℝ) : vertical (F + e) u t = vertical F u t + (e ⟨u, t⟩).re := rfl
  obtain ⟨w, hw, hmove, _, hsign⟩ := side_root (H.radius u hu).1 (H.margin u hu).1
    (H.margin u hu).2 h₁ h₂ (H.zero u hu) (by
      intro t ht
      rw [hsum, add_sub_cancel_left]
      exact H.error _ (H.vertical_mem hu ht)) (by
      intro t ht
      have hd := vertical_derivative (hf t (Ioo_subset_Icc_self ht))
      exact ⟨hd.differentiableAt, hd.deriv.trans_le (H.slope u hu t ht).1⟩) (by
      intro t ht
      exact corrected_slope (hf t (Ioo_subset_Icc_self ht)) (he t (Ioo_subset_Icc_self ht))
        (H.slope u hu t ht).1 (H.slope u hu t ht).2)
  refine ⟨w, hw, hmove, fun t ht hz => ?_⟩
  by_cases h : t < v u - r u
  · have hp := H.below u hu t ht h
    have hh : 0 < vertical (F + e) u t := by rw [hsum]; linarith [(abs_le.mp (H.error _ hz)).1]
    exact ⟨iff_of_true hh (h.trans hw.1), iff_of_false hh.not_gt (h.trans hw.1).not_gt⟩
  by_cases h' : v u + r u < t
  · have hp := H.above u hu t h' hz
    have hh : vertical (F + e) u t < 0 := by rw [hsum]; linarith [(abs_le.mp (H.error _ hz)).2]
    exact ⟨iff_of_false hh.not_gt (hw.2.trans h').not_gt, iff_of_true hh (hw.2.trans h')⟩
  exact hsign t ⟨le_of_not_gt h, le_of_not_gt h'⟩

/-- The new side is continuous and the positive region is a single connected domain.
Even its closure stays inside the cutoff domain. -/
theorem exists_tube : ∃ w : ℝ → ℝ, Continuous w ∧
    (∀ u, b ≤ u → 0 < w u ∧ |w u - v u| ≤ δ / m u) ∧
    tube b w = {z ∈ Ω | b < z.re ∧ 0 < ((F + e) z).re} ∧
    IsOpen (tube b w) ∧ IsConnected (tube b w) ∧ closure (tube b w) ⊆ D ∧
    ∀ z ∈ frontier (tube b w), ((F + e) z).re = 0 ∨ z.re = b := by
  choose! w hw hd hs using fun (u : ℝ) (hu : b ≤ u) => H.exists_upper hu
  have hp (u : ℝ) (hu : b ≤ u) : 0 < w u :=
    (sub_nonneg.mpr (H.radius u hu).2).trans_lt (hw u hu).1
  have hm (u : ℝ) (hu : b ≤ u) : (⟨u, w u⟩ : ℂ) ∈ Ω :=
    H.vertical_mem hu (Ioo_subset_Icc_self (hw u hu))
  let k := fun u => w (max b u)
  have hk (u : ℝ) (hu : b ≤ u) : k u = w u := congrArg w (max_eq_right hu)
  have hkc : Continuous k :=
    (continuous_side H.ho (H.hf.add H.he).continuousOn hp hm hs).comp_continuous
      (continuous_const.max continuous_id) (fun x => le_max_left b x)
  have hkp (u : ℝ) (hu : b ≤ u) : 0 < k u := by rw [hk u hu]; exact hp u hu
  have hsub : closedTube b k ⊆ D := by
    rintro z ⟨hu, ht⟩
    rw [hk z.re hu] at ht
    exact H.buffer ⟨hu, ht.trans (hw z.re hu).2.le⟩
  have hsign (z : ℂ) (hz : z ∈ Ω) (hu : b ≤ z.re) :
      (0 < ((F + e) z).re ↔ |z.im| < k z.re) ∧ (((F + e) z).re < 0 ↔ k z.re < |z.im|) := by
    rw [hk z.re hu]
    rcases le_total 0 z.im with ht | ht
    · rw [abs_of_nonneg ht]
      exact hs z.re hu z.im ht hz
    · rw [abs_of_nonpos ht, ← (H.symmetric z hz).2]
      exact hs z.re hu (-z.im) (neg_nonneg.mpr ht) (H.symmetric z hz).1
  refine ⟨k, hkc, fun u hu => ⟨hkp u hu, by rw [hk u hu]; exact hd u hu⟩, ?_,
    tube_isOpen hkc, tube_isConnected hkc hkp, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hu, ht⟩
      have hz := H.hs (hsub ⟨hu.le, ht.le⟩)
      exact ⟨hz, hu, (hsign z hz hu.le).1.mpr ht⟩
    · rintro ⟨hz, hu, ht⟩
      exact ⟨hu, (hsign z hz hu.le).1.mp ht⟩
  · rwa [closure_tube hkc hkp]
  · rw [frontier_tube hkc hkp]
    rintro z ⟨hz, h | h⟩
    · exact Or.inr h
    left
    obtain ⟨h₁, h₂⟩ := hsign z (H.hs (hsub hz)) hz.1
    rw [h] at h₁ h₂
    exact le_antisymm (le_of_not_gt (mt h₁.mp (lt_irrefl _))) (le_of_not_gt (mt h₂.mp (lt_irrefl _)))

end SideData
end Hilbert16.CauchyGreen
