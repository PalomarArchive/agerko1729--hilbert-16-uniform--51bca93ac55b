module

public import Hilbert16.Transfer.Tree.Annulus

@[expose] public section

/-! Small discs stay inside the central sector, and the exponential
height along their horizontal diameters varies by a bounded factor. -/

noncomputable section

namespace Hilbert16.Defects.Rate
open Set
variable {a u v : ℝ} (g : Rate (Ici a))

def radius (g : Rate (Ici a)) (u : ℝ) := 1/(64*g.val u^2)

lemma radius_pos (h : a ≤ u) : 0 < g.radius u := by unfold radius; have := g.pos h; positivity

lemma radius_one (h : a ≤ u) : g.radius u ≤ 1 := by
  unfold radius
  have := g.pos h
  rw [div_le_one (by positivity)]
  nlinarith [g.large _ h]

lemma radius_local (hu : a ≤ u) (hv : a ≤ v) (h : v-u ≤ g.radius u) : g.val v ≤ g.val u+1 := by
  rcases le_total v u with h'|h'
  · linarith [g.mono (convex_Ici _) hv hu h']
  have hm := abs_difference_le (C := 1) h' (fun x hx => (g.first _ (hu.trans hx.1)).inv (g.pos (hu.trans hx.1)).ne')
    (fun x hx => by
      have hp := g.pos (hu.trans hx.1)
      rw [abs_div,abs_neg,abs_of_pos (g.speed_pos (hu.trans hx.1)),abs_of_pos (sq_pos_of_pos hp),div_le_one (sq_pos_of_pos hp)]
      exact g.upper_sq (hu.trans hx.1))
  have hp := g.pos hu
  have hq := g.pos hv
  have he : 1/(g.val u+1) ≤ 1/g.val u-g.radius u := by
    unfold radius
    field_simp
    nlinarith [g.large _ hu]
  apply (one_div_le_one_div (by linarith) hq).mp
  simp only [Pi.inv_apply,← one_div,one_mul] at hm
  linarith [(abs_le.mp hm).1]

lemma local_speed (hu : a ≤ u) (hv : a ≤ v) (h : v-u ≤ g.radius u) : g.radius u*g.speed v ≤ 1/16 := by
  have hv' := g.radius_local hu hv h
  have he : g.val v ^ 2 ≤ (2*g.val u)^2 := pow_le_pow_left₀ (g.pos hv).le (by linarith [g.large _ hu]) _
  refine (mul_le_mul_of_nonneg_left ((g.upper_sq hv).trans he) (g.radius_pos hu).le).trans_eq ?_
  unfold radius
  have := g.pos hu
  field_simp; ring

end Hilbert16.Defects.Rate

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Metric

lemma small_core (hu : -B ≤ z.re) (hz : D.breadth i z < 1/4) : z ∈ D.core i 1 := by
  let W := L.innerLevel a b i B 1 z.re
  have hl := D.levels i ⟨one_pos,le_rfl⟩
  have hw : 0 < W := hl.pos _ hu
  let w := point z.re W
  have he : w.re = z.re := by simp [w]
  have hi : |w.im| = W := by simp [w,abs_of_pos hw]
  have hc : |w.im| = L.innerLevel a b i B 1 w.re := by rwa [he]
  have hc' := hl.edge w ⟨he.symm ▸ hu,hc.le⟩ hc
  have hh := hz.trans_le (D.collar_breadth (by rwa [he]) le_rfl hc')
  rw [breadth,breadth,he,hi] at hh
  exact ⟨hu,(lt_of_mul_lt_mul_right hh (D.rate_pos i hu).le).le⟩

lemma near_center (hu : -B ≤ z.re) (hv : D.breadth i z ≤ 1/8) :
    z ∈ D.zone i ∧ D.scale i z.re / 4 ≤ (D.Z i z).re ∧ (D.Z i z).re ≤ 2*D.scale i z.re := by
  have hh := (D.core_iff ⟨one_pos,le_rfl⟩).mp (D.small_core (i := i) hu (by linarith))
  have hs := D.strip i z hh.1
  have ht : (1:ℝ)/2 ≤ Real.cos (L.path a b i z).im := by
    have hg := (cos_right_angle (abs_nonneg _) hh.1.2.2).1
    rw [Real.cos_abs] at hg
    unfold breadth at hv
    linarith [hs.phase,Real.pi_gt_three]
  have hm := hs.amplitude
  have ho : 0 < D.scale i z.re := Real.exp_pos _
  change D.scale i z.re/2*Real.cos _ ≤ (D.Z i z).re ∧ (D.Z i z).re ≤ 2*D.scale i z.re*Real.cos _ at hm
  have hq : D.scale i z.re/4 ≤ (D.Z i z).re := by linarith [mul_le_mul_of_nonneg_left ht ho.le,hm.1]
  exact ⟨D.zone_of hh.1 (le_trans (by change 0 ≤ (D.Z i z).re/2; linarith)
    (hs.lower p D.exponent hh.2)),hq,hm.2.trans (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))⟩

theorem disc_inside {u c : ℝ} (hc : -B ≤ c) (hu : c+1 ≤ u)
    (hz : z ∈ closedBall (u:ℂ) ((D.logRate i).radius u)) :
    c ≤ z.re ∧ z ∈ D.zone i ∧ (D.Z i z).re ≤ 2*Real.exp 1*D.scale i u := by
  let g := D.logRate i
  have hp : -B ≤ u := by linarith
  have hv : ‖z-(u:ℂ)‖ ≤ g.radius u := by simpa [dist_eq_norm] using hz
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hr
  have hh : c ≤ z.re := by linarith [g.radius_one hp,hr.1]
  have hx := hc.trans hh
  have ht : |z.im| ≤ g.radius u := by simpa using (Complex.abs_im_le_norm _).trans hv
  have he := (mul_le_mul_of_nonneg_right ht (g.speed_pos hx).le).trans (g.local_speed hp hx hr.2)
  have hf := D.near_center (i := i) hx (he.trans (by norm_num))
  refine ⟨hh,hf.1,hf.2.2.trans ?_⟩
  have hk := Real.exp_le_exp.mpr (g.radius_local hp hx hr.2)
  rw [Real.exp_add] at hk
  change D.scale i z.re ≤ D.scale i u * Real.exp 1 at hk
  linarith

end Hilbert16.Flags.Layout.TestPath
