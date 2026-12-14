module

public import Hilbert16.Passage.Operating

@[expose] public section

/-! The harmonic weight and its bound in terms of the local scale. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Set Filter Topology Maximum Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}

def coordinate (ψ : ℂ → ℂ) (z w : ℂ) := (H.κ:ℂ) * (ψ w - (L.realPath a b i z.re : ℂ) + 2)
def amplitude (z : ℂ) := H.smallRate * L.junctionWeight a b i z.re

lemma re_coord : (H.coordinate ψ z w).re = H.κ * ((ψ w).re - L.realPath a b i z.re + 2) := by
  simp [coordinate,Complex.mul_re]

lemma angle_coord : |(H.coordinate ψ z w).im| = H.κ * |(ψ w).im| := by
  simp [coordinate,Complex.mul_im,abs_mul,abs_of_pos H.κ_pos]

namespace Operating

variable {H} (D : H.Operating ψ d)
include D

lemma hol_coord (z : ℂ) : DiffContOnCl ℂ (H.coordinate ψ z) (H.window d) := by
  have hd (w) (hw : w ∈ closure (H.window d)) : DifferentiableAt ℂ (H.coordinate ψ z) w := by
    have h := D.hol _ (H.window_closure D.forward hw)
    exact ((h.sub_const _).add_const _).const_mul _
  exact ⟨fun w hw => (hd w (subset_closure hw)).differentiableWithinAt,
    fun w hw => (hd w hw).continuousAt.continuousWithinAt⟩

lemma coord_bounds (hw : w ∈ H.closedWindow d) :
    H.κ * (L.realPath a b i w.re - L.realPath a b i z.re + 1) ≤ (H.coordinate ψ z w).re ∧
      (H.coordinate ψ z w).re ≤ H.κ * (L.realPath a b i w.re - L.realPath a b i z.re + 3) := by
  have h := abs_le.mp (D.real_error w hw)
  rw [H.re_coord]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le,
    mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le⟩

lemma escape_coord (z : ℂ) : Escapes (H.window d) (H.coordinate ψ z) := by
  intro t
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((H.along.grows i).eventually_ge_atTop
    (t / H.κ + L.realPath a b i z.re))
  refine ⟨R,fun w hw hr => le_trans ?_ (D.coord_bounds (H.window_closure D.forward (subset_closure hw))).1⟩
  rw [mul_comm,← div_le_iff₀ H.κ_pos]
  linarith [hR _ hr]

lemma angle_bounds (hw : w ∈ H.closedWindow d) :
    H.κ * (H.height w - 1) ≤ |(H.coordinate ψ z w).im| ∧
      |(H.coordinate ψ z w).im| ≤ H.κ * (H.height w + 1) := by
  have hp : 0 < L.rate a b i w.re := (H.along.track.log i).speed_pos (D.in_ray hw)
  have h₁ := abs_sub_abs_le_abs_sub (ψ w).im (w.im * L.rate a b i w.re)
  have h₂ := abs_sub_abs_le_abs_sub (w.im * L.rate a b i w.re) (ψ w).im
  rw [abs_sub_comm] at h₂
  rw [abs_mul,abs_of_pos hp] at h₁ h₂
  have he := D.imag_error w hw
  unfold height
  rw [H.angle_coord]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le,
    mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le⟩

lemma weight_bound (hz : z ∈ H.closedWindow d) (hw : w ∈ H.closedWindow d)
    (hp : 0 ≤ (H.coordinate ψ z w).re) :
    (sinhWeight (H.amplitude z) (H.coordinate ψ z) w).re ≤
      H.smallRate * Real.exp 6 * L.junctionWeight a b i w.re := by
  have hc := (D.coord_bounds (z := z) hw).2
  have hf := nonneg_of_mul_nonneg_right (hp.trans hc) H.κ_pos
  let F := H.along.track.log i
  have hd := F.log_drift H.along.track.convex (D.in_ray hz) (D.in_ray hw) (D.large _ hz.1)
    (D.large _ hw.1) H.κ_pos.le (by linarith [H.κ_small]) (show F.val z.re-3 ≤ F.val w.re by
      change L.realPath a b i z.re-3 ≤ L.realPath a b i w.re
      linarith)
  have ht : (H.coordinate ψ z w).re ≤ H.κ * (F.val w.re - F.val z.re) + 1 := by
    change _ ≤ H.κ * (L.realPath a b i w.re - L.realPath a b i z.re) + 1
    linarith [H.κ_small]
  rw [sinhWeight_re]
  change H.smallRate * F.weight z.re * _ ≤ H.smallRate * Real.exp 6 * F.weight w.re
  rw [F.weight_eq (D.in_ray hz),F.weight_eq (D.in_ray hw), show (6:ℝ)=5+1 by norm_num]
  exact sinh_cost H.small_pos.le hd hp ht

lemma far_bound (hz : z ∈ H.closedWindow d) (hw : w ∈ H.closedWindow d)
    (ht : (H.coordinate ψ z w).re = 2 * L.realPath a b i z.re) :
    H.amplitude z * Real.exp (2 * L.realPath a b i z.re) ≤
      Real.exp (fixedExponent H.M * L.realPath a b i w.re) := by
  have ha : H.amplitude z ≤ Real.exp (L.realPath a b i z.re) :=
    (mul_le_of_le_one_left (D.junction_pos hz).le H.small_bounds.1).trans
      (div_le_self (Real.exp_pos _).le ((H.along.track.log i).fast (D.in_ray hz)))
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hb := (D.coord_bounds (z := z) hw).2
  have hc := D.large _ hz.1
  have he : fixedExponent H.M = 2 * H.κ := by unfold κ; ring
  rw [he]
  nlinarith only [ht,hb,hc,H.κ_pos]

end Operating
end Hilbert16.Flags.Layout.Passage

