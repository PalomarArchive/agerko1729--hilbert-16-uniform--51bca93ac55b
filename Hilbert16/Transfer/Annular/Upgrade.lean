module

public import Hilbert16.Transfer.Annular.Disc
public import Hilbert16.Transfer.Annular.Radius

@[expose] public section

/-! Upgrading a singular growth estimate to an ordinary
one after the inner and outer functions have been patched. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Metric
variable {G : ℂ → ℂ} {c H K : ℝ}

def upgradeC (H : ℝ) := 8*Real.exp 1*H+1
def upgradeK (N : ℕ) (K : ℝ) := K+Real.log (2^N*(1+Maximum.discLoss))

lemma upgradeC_le (h : 0 ≤ H) : H+1 ≤ upgradeC H := by
  unfold upgradeC
  linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) h]

lemma upgradeK_le (N : ℕ) (K : ℝ) : K ≤ upgradeK N K := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [Maximum.discLoss_pos])

theorem upgrade (hc : -B ≤ c) (hH : 0 ≤ H) (hK : 0 ≤ K) (N : ℕ)
    (hs : ∀ w ∈ D.zone i, c ≤ w.re → ContDiffAt ℝ 1 G w ∧ ‖CauchyGreen.dbar G w‖ ≤ 1)
    (hg : ∀ w ∈ D.zone i, c ≤ w.re → |w.im|^N * ‖G w‖ ≤ Real.exp (H*(D.Z i w).re+K))
    (hz : z ∈ D.zone i) (hu : c+1 ≤ z.re)
    (hR : 1 ≤ ((D.logRate i).radius z.re ^ 2)^N * Real.exp (D.Z i z).re) :
    ‖G z‖ ≤ Real.exp (upgradeC H * (D.Z i z).re + upgradeK N K) := by
  let R := (D.logRate i).radius z.re
  let X := (D.Z i z).re
  have hx : 0 ≤ X := D.nonneg (D.zone_sector i hz)
  have hh : -B ≤ z.re := by linarith
  have hp : 0 < R := (D.logRate i).radius_pos hh
  have hr : R ≤ 1 := (D.logRate i).radius_one hh
  have hi : ‖G z‖ ≤ Real.exp X * ((R^2)^N * ‖G z‖) := by
    change 1 ≤ (R^2)^N * Real.exp X at hR
    linarith only [mul_le_mul_of_nonneg_right hR (norm_nonneg (G z))]
  by_cases he : |z.im| ≤ R
  swap
  · have hb : (R^2)^N ≤ |z.im|^N := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
    have hv := (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (hg z hz (by linarith))
    refine (hi.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change X+(H*X+K) ≤ upgradeC H*X+upgradeK N K
    linarith [mul_le_mul_of_nonneg_right (upgradeC_le hH) hx,upgradeK_le N K]
  have hd := (mul_le_mul_of_nonneg_right he ((D.logRate i).speed_pos hh).le).trans
    ((D.logRate i).local_speed hh hh (by rw [sub_self]; exact hp.le))
  have ht : D.scale i z.re ≤ 4*X := by
    have := (D.near_center (i := i) hh (hd.trans (by norm_num))).2.1
    unfold X; linarith
  let Y := 8*Real.exp 1*H*X+K
  have hb : 1 ≤ Real.exp Y := Real.one_le_exp (by unfold Y; positivity)
  have hv (w) (hw : w ∈ closedBall (z.re:ℂ) R) := D.disc_inside (i := i) hc hu hw
  have hm := Maximum.remove_height (C := Real.exp Y) hp hr (fun w hw => hs w (hv w hw).2.1 (hv w hw).1)
    N (by
      intro w hw
      obtain ⟨h₁,h₂,h₃⟩ := hv w (sphere_subset_closedBall hw)
      refine (hg w h₂ h₁).trans (Real.exp_le_exp.mpr ?_)
      unfold Y
      have hg' := h₃.trans (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*Real.exp 1 by positivity))
      linarith only [mul_le_mul_of_nonneg_left hg' hH]) he
  have hD := Maximum.discLoss_pos
  calc
    _ ≤ Real.exp X * (2^N * (Real.exp Y + Maximum.discLoss)) := hi.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ ≤ Real.exp X * (2^N * (Real.exp Y * (1+Maximum.discLoss))) := by
      gcongr
      linarith [mul_le_mul_of_nonneg_right hb hD]
    _ = _ := by
      rw [show upgradeC H*(D.Z i z).re+upgradeK N K = X+Y+Real.log (2^N*(1+Maximum.discLoss)) by
        unfold upgradeC upgradeK X Y; ring,Real.exp_add (X+Y),Real.exp_add X Y,Real.exp_log (by positivity)]
      ring

end Hilbert16.Flags.Layout.TestPath
