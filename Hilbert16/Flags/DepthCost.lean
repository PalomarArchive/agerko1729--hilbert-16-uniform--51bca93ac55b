module

public import Hilbert16.Flags.EchoPrices
public import Hilbert16.Flags.Zone.Width

@[expose] public section

/-! The junction cost and the cosine margin multiply
to the actual real height. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)

def depthTilt := P.speed i x * Real.cos (P.path i x).im
def rayValue := L.realPath (P.anchor x) (P.background x) i (P.place x).re

lemma depth_height (h : P.speed i x ≠ 0) : height i (P.point x) = P.depthCost i x * P.depthTilt i x := by
  rw [depthCost,depthTilt,← mul_assoc,div_mul_cancel₀ _ h]
  change (Complex.exp _).re = ‖Complex.exp _‖ * _
  rw [Complex.exp_re,Complex.norm_exp]
  rfl

variable {P i x}
lemma double_exp_norm {z t : ℂ} (h : ‖t-z‖ ≤ Real.log 2) : ‖Complex.exp t‖ ≤ 2 * ‖Complex.exp z‖ := by
  have hv := (Complex.re_le_norm (t-z)).trans h
  rw [Complex.sub_re] at hv
  simpa only [Complex.norm_exp,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] using
    Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hv)

lemma shifted_depth {Q : L.TargetFamily m B (Y:=Y)} (h : Tendsto (P.speed i) e atTop)
    (he : Q.speed i =ᶠ[e] P.speed i) (hc : Tendsto (fun x => P.speed i x*‖Q.path i x-P.path i x‖) e (𝓝 0))
    {u : ℝ} (hu : 0 < u) : ∀ᶠ x in e,0 < P.depthCost i x ∧ P.depthCost i x/2 ≤ Q.depthCost i x ∧
      Q.depthCost i x ≤ 2*P.depthCost i x ∧ |Q.depthTilt i x-P.depthTilt i x| ≤ u := by
  filter_upwards [he,h.eventually_ge_atTop 1,hc.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
    hc.eventually_le_const hu] with x he hs hh hc
  have hm := (le_mul_of_one_le_left (norm_nonneg _) hs).trans hh
  have h₁ := double_exp_norm hm
  rw [norm_sub_rev] at hm
  have h₂ := double_exp_norm hm
  have h₀ : 0 < P.speed i x := zero_lt_one.trans_le hs
  simp only [depthCost,depthTilt,he,← mul_sub,abs_mul,abs_of_pos h₀]
  have hpos : 0 < ‖(P.point x).1 i‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  refine ⟨div_pos hpos h₀,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,← mul_div_assoc,div_le_div_iff_of_pos_right h₀]
    exact h₂
  · rw [← mul_div_assoc,div_le_div_iff_of_pos_right h₀]
    exact h₁
  exact (mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (Complex.abs_im_le_norm (Q.path i x-P.path i x))) h₀.le).trans hc

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K)
include S

lemma Attains.ray_grows (i : Fin (n+1)) : Tendsto (P.rayValue i) m atTop := by
  obtain ⟨M,hm⟩ := S.control B
  refine tendsto_atTop.mpr fun C => ?_
  have ha := P.front_packets (((P.front.forward_smooth M).rates i).logRate.grows.eventually_ge_atTop C)
  filter_upwards [ha,hm,P.lower,S.matchAt] with x ha hb hu he
  rw [rayValue,← he.1.ray]
  exact ha _ hb hu

lemma Attains.speed_cap (i : Fin (n+1)) : ∀ᶠ x in m,P.speed i x ≤ P.rayValue i x ^ 2 := by
  obtain ⟨M,hm⟩ := S.control B
  have ha := P.front_packets (((P.front.forward_smooth M).rates i).logRate.upper.bound one_pos)
  filter_upwards [ha,hm,P.lower,S.matchAt,S.rates] with x ha hb hu he hr
  have hh := ha _ hb hu
  change ‖L.rate (P.anchor x) (S.test x) i (P.place x).re‖ ≤ 1*‖L.realPath (P.anchor x) (S.test x) i (P.place x).re ^ 2‖ at hh
  rw [he.1.ray,hr,one_mul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  exact (le_abs_self _).trans hh

variable (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include hw

lemma Attains.depth_floor : ∀ᶠ x in m,P.weight i x/2 ≤ ‖(P.point x).1 i‖ := by
  obtain ⟨M,hm⟩ := S.control B
  have hs := P.front.forward_smooth M
  have hf := hs.width 2 i
  have ha := P.front_packets (slab_iff.mp (hs.amplitude hf (P.front.forward_controlled hf)))
  filter_upwards [ha,hm,P.lower,S.rates,S.matchAt,hw,(S.grows i).eventually_gt_atTop 0] with x ha hb hu hd he hw hp
  have hv : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (S.test x) i (P.place x).re := by rwa [hd,le_div_iff₀ hp]
  have hh := (ha _ hb hu _ hv).1
  change Real.exp (L.realPath (P.anchor x) (S.test x) i (P.place x).re)/2 ≤
    ‖Complex.exp (L.path (P.anchor x) (S.test x) i (Flags.point (P.place x).re (P.place x).im))‖ at hh
  rw [point_re_im,he.1.path,he.1.ray] at hh
  exact hh

lemma Attains.depth_pays (C : ℝ) (k : ℕ) : ∀ᶠ x in m,C*(P.rayValue i x)^k ≤ P.depthCost i x := by
  let D := |C|+1
  have hD : 0 < D := by unfold D;positivity
  have hg := S.ray_grows i
  have ha := ((Real.isLittleO_pow_exp_atTop (n:=k+2)).comp_tendsto hg).bound (by positivity : 0 < (1/2)/D)
  filter_upwards [hg.eventually_ge_atTop 0,S.speed_cap i,(S.grows i).eventually_gt_atTop 0,S.depth_floor hw,ha] with x hx hb hp hc he
  rw [depthCost,le_div_iff₀ hp]
  change ‖P.rayValue i x ^ (k+2)‖ ≤ 1/2/D*‖P.weight i x‖ at he
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (show 0 ≤ P.weight i x from (Real.exp_pos _).le),pow_add] at he
  calc
    _ ≤ D*P.rayValue i x^k * P.rayValue i x^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) hb hp.le (by positivity)
    _ = D*(P.rayValue i x^k*P.rayValue i x^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hD.le).trans (by rwa [← mul_assoc,mul_div_cancel₀ _ hD.ne',one_div,inv_mul_eq_div])

end Hilbert16.Flags.Layout.TargetFamily
