module

public import Hilbert16.Maximum.Barrier

@[expose] public section

/-!
# Removing the real-ray bound (Lemma 6.6(ii)–(iii), Theorem 6.8)

A faster exponential barrier applies on either half of the domain.
After this gives boundedness, a slower barrier applies on the whole
domain. The final constant is independent of the real-ray bound.
-/

open Set Complex

namespace Hilbert16.Maximum

variable {Ω : Set ℂ} {F ψ : ℂ → ℂ} {C : ℝ}

def half (Ω : Set ℂ) (s : ℝ) : Set ℂ := Ω ∩ (fun z : ℂ => s * z.im) ⁻¹' Ioi 0

structure Geometry (Ω : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  bounded : LeftBounded Ω
  holomorphic : DiffContOnCl ℂ ψ Ω
  escapes : Escapes Ω ψ
  width : ∀ z ∈ closure Ω, |(ψ z).im| ≤ 5 * Real.pi / 8
  upper : ∀ z ∈ closure Ω, 0 ≤ z.im → -(Real.pi / 8) ≤ (ψ z).im
  lower : ∀ z ∈ closure Ω, z.im ≤ 0 → (ψ z).im ≤ Real.pi / 8

theorem Geometry.half_angle (D : Geometry Ω ψ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (z : ℂ) (hz : z ∈ closure (half Ω s)) :
    |5/4 * ((ψ z).im - s * Real.pi/4)| ≤ 15 * Real.pi / 32 := by
  have hz' : z ∈ closure Ω := closure_mono inter_subset_left hz
  have hv : 0 ≤ s * z.im := by
    have h : IsClosed {w : ℂ | 0 ≤ s * w.im} :=
      isClosed_le continuous_const (continuous_const.mul continuous_im)
    exact closure_minimal (fun _ hw => (show 0 < s * _ from hw.2).le) h hz
  have hw := abs_le.mp (D.width z hz')
  rw [abs_le]
  rcases hs with rfl | rfl
  · have hu := D.upper z hz' (by simpa using hv)
    constructor <;> linarith
  · have hl := D.lower z hz' (by simpa using hv)
    constructor <;> linarith

/-- Lemma 6.6(ii). The constant may depend on the bound on the real ray. -/
theorem Geometry.half_bound (D : Geometry Ω ψ) {s A B : ℝ} (hs : s = 1 ∨ s = -1)
    (hF : DiffContOnCl ℂ F (half Ω s))
    (hg : ∀ z ∈ half Ω s, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier (half Ω s), ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ half Ω s) : ‖F z‖ ≤ C := by
  apply exponential (D.bounded.mono inter_subset_left) hF (D.holomorphic.mono inter_subset_left)
    (D.escapes.mono inter_subset_left) (b := 1) (A := A) (B := B) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (D.half_angle hs) _ hC hb z hz
  simpa only [one_mul, half] using hg

/-- Lemma 6.6(iii). On the whole domain the input is bounded. -/
theorem Geometry.whole_bound (D : Geometry Ω ψ) (hF : DiffContOnCl ℂ F Ω)
    {L : ℝ} (hg : ∀ z ∈ Ω, ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  refine exponential D.bounded hF D.holomorphic D.escapes (a := 1/2) (b := 0) (θ := 0)
    (φ := 5 * Real.pi / 16) (A := 0) (B := L) le_rfl (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_ hC hb z hz
  · intro w hw
    have := abs_le.mp (D.width w hw)
    rw [abs_le]
    constructor <;> linarith
  · intro w hw
    rw [zero_mul, zero_add]
    exact (hg w hw).trans (by linarith [Real.add_one_le_exp L])

/-- A boundary estimate, a possibly much larger real-ray estimate
and double exponential growth imply the boundary estimate everywhere. -/
theorem Geometry.two_bounds (D : Geometry Ω ψ) (hF : DiffContOnCl ℂ F Ω) {A B L : ℝ}
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hr : ∀ z ∈ Ω, z.im = 0 → ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ w ∈ half Ω s, ‖F w‖ ≤ max C L := by
    apply D.half_bound hs (hF.mono inter_subset_left) (fun w hw => hg w hw.1)
      (hC.trans (le_max_left _ _))
    intro w hw
    rcases frontier_cut _ _ hw with h | ⟨h,he⟩
    · exact (hb _ h).trans (le_max_left _ _)
    have hc : Continuous (fun v : ℂ => s * v.im) := continuous_const.mul continuous_im
    have he' := hc.frontier_preimage_subset (Ioi 0) he
    rw [frontier_Ioi] at he'
    have sne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact (hr _ h ((mul_eq_zero.mp he').resolve_left sne)).trans (le_max_right _ _)
  refine D.whole_bound hF (L := max C L) ?_ hC hb z hz
  intro w hw
  rcases lt_trichotomy w.im 0 with hn | h0 | hp
  · exact h (-1) (Or.inr rfl) w ⟨hw, by simpa using hn⟩
  · exact (hr w hw h0).trans (le_max_right _ _)
  · exact h 1 (Or.inl rfl) w ⟨hw, by simpa using hp⟩

end Hilbert16.Maximum
