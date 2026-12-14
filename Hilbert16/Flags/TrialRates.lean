module

public import Hilbert16.Flags.TrialCore
public import Hilbert16.Flags.UniformRate

@[expose] public section

/-! The Jacobian cost along a chain of dependent scales
is controlled by the rate of its leading logarithm. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B M : ℝ} {i j k : Fin (n+1)}

theorem Ray.Smooth.chain_bound [l.NeBot] {R : L.Ray m} (h : R.Smooth)
    (hi : L.dep i) (hj : L.coeff i j ≠ 0) : R.W j =O[m] R.D i := by
  have hv := (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2
  rcases (L.coeff_le_child hj).eq_or_lt with rfl|hj
  · exact hv
  exact ((h.rates _).W_small (h.rates _) hj).isBigO.trans hv

namespace TargetFamily
variable (P : L.TargetFamily m B (Y := Y))

def speed (i : Fin (n+1)) (x : β) := L.rate (P.anchor x) (P.background x) i (P.place x).re
def weight (i : Fin (n+1)) (x : β) := Real.exp (L.realPath (P.anchor x) (P.background x) i (P.place x).re)
def path (i : Fin (n+1)) (x : β) := L.path (P.anchor x) (P.background x) i (P.place x)

structure ForwardBounds (i : Fin (n+1)) : Prop where
  grows : ∀ j,Tendsto (P.speed j) m atTop
  sorted : ∀ j ≤ i,P.speed j ≤ᶠ[m] P.speed i
  chain : ∀ j k,L.dep j → L.coeff j k ≠ 0 → (P.weight k * P.speed k) =O[m] P.speed j
  size : ∀ j ≤ i,(Complex.exp ∘ P.path j) =O[m] P.weight j

variable {P} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y} (h : P.Attains bg K)
include h

lemma Attains.rates : ∀ᶠ x in m,∀ j,L.rate (P.anchor x) (h.test x) j (P.place x).re = P.speed j x := by
  obtain ⟨M,hm⟩ := h.control B
  filter_upwards [hm,h.matchAt,P.lower,P.front_strip M 0 (Fin.last n)] with x hx he hu hs j
  refine he.1.rate j (fun k _ _ => ?_)
  simpa only [point_zero] using (hs _ hx hu 0 (by simp)).2.2 k (Fin.le_last k)

theorem Attains.forward_bounds (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) : P.ForwardBounds i := by
  obtain ⟨M,hm⟩ := h.control B
  let R := P.front.forward M
  have hs := P.front.forward_smooth M
  have hg (j) : Tendsto (P.speed j) m atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    have ha := P.front_packets ((hs.D_grows j).eventually_ge_atTop t)
    filter_upwards [ha,hm,P.lower,h.rates] with x ha hb hu hd
    rw [← hd]
    exact ha _ hb hu
  have ho (j) (hj : j ≤ i) : P.speed j ≤ᶠ[m] P.speed i := by
    have ha := P.front_packets (hs.rate_order hj)
    filter_upwards [ha,hm,P.lower,h.rates] with x ha hb hu hd
    rw [← hd,← hd]
    exact ha _ hb hu
  refine ⟨hg,ho,?_,?_⟩
  · intro j k hj hk
    obtain ⟨C,hc⟩ := (hs.chain_bound hj hk).bound
    have ha := P.front_packets hc
    refine IsBigO.of_bound C ?_
    filter_upwards [ha,hm,P.lower,h.rates,h.matchAt] with x ha hb hu hd he
    simp only [Pi.mul_apply,weight,← hd,← he.1.ray]
    exact ha _ hb hu
  intro j hj
  have hf := hs.width 2 j
  have ha := P.front_packets (slab_iff.mp (hs.amplitude hf (P.front.forward_controlled hf)))
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ha,hm,P.lower,h.rates,h.matchAt,hw,ho j hj,(hg j).eventually_gt_atTop 0] with x ha hb hu hd he hw ho hp
  have hv : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (h.test x) j (P.place x).re := by
    rw [hd,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans hw
  have hh := (ha _ hb hu _ hv).2
  change ‖Complex.exp (L.path (P.anchor x) (h.test x) j (Flags.point (P.place x).re (P.place x).im))‖ ≤
    2*Real.exp (L.realPath (P.anchor x) (h.test x) j (P.place x).re) at hh
  rw [point_re_im,he.1.path,he.1.ray] at hh
  rw [weight,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hh
end TargetFamily
end Hilbert16.Flags.Layout
