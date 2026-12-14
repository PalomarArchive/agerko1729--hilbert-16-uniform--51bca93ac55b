module

public import Hilbert16.Reexpansion.Transverse
public import Hilbert16.Reexpansion.Rate

@[expose] public section

/-!
# Conditioning of the lifted Jacobian (§8.5)

The explicit derivative term is either the derivative of
the rescaling coordinate or the signed logarithmic derivative
of a promoted coordinate.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination Implicit
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {P : E × ℝ → E × ℝ} {R : E × ℝ → F} {L : Slot E F → ℝ}
  {x : E × ℝ} {a : ℝ → ℝ} {c : ℝ}

theorem Rule.lower (H : Rule P R L a x) (ha : HasDerivAt a c x.2)
    (hc : 1 ≤ |c + a x.2 * direct P R L x|) (he : |a x.2 * error P R L x| ≤ 1/2)
    (hf : |(P x).2 * feedback P R L x| ≤ 1/2) :
    width P R L x / 4 ≤ |sigma (fderiv ℝ P x)| := by
  let u := c + a x.2 * direct P R L x
  let v := a x.2 * error P R L x
  have hu : 1/2 ≤ |u + v| := by
    have h := abs_sub (u+v) v
    rw [add_sub_cancel_right] at h
    linarith
  have hh : |1 - (P x).2*feedback P R L x| ≤ 2 := by
    have := abs_sub 1 ((P x).2*feedback P R L x)
    rw [abs_one] at this
    linarith
  have hw : 0 < width P R L x := Real.exp_pos _
  have hp := congrArg abs (H.identity ha)
  rw [abs_mul,abs_mul,abs_of_pos hw,mul_add,← add_assoc] at hp
  have h₁ := mul_le_mul_of_nonneg_right hh (abs_nonneg (sigma (fderiv ℝ P x)))
  have h₂ := mul_le_mul_of_nonneg_left hu hw.le
  dsimp [u,v] at h₂
  linarith

end

variable {ι : Type*} {l : Filter ι} {D : Floor l} {x : ι → E × ℝ}
  {P : ι → E × ℝ → E × ℝ} {R : ι → E × ℝ → F} {L : ι → Slot E F → ℝ}
  {a : ι → ℝ → ℝ} {c : ι → ℝ}

theorem conditioned (h : ∀ᶠ i in l, Rule (P i) (R i) (L i) (a i) (x i) ∧
      HasDerivAt (a i) (c i) (x i).2 ∧ 1 ≤ |c i + a i (x i).2 * direct (P i) (R i) (L i) (x i)|)
    (he : Tendsto (fun i => a i (x i).2 * error (P i) (R i) (L i) (x i)) l (𝓝 0))
    (hf : Tendsto (fun i => (P i (x i)).2 * feedback (P i) (R i) (L i) (x i)) l (𝓝 0))
    (hw : D.Visible (fun i => width (P i) (R i) (L i) (x i)))
    (hp : D.Moderate (fun i => fderiv ℝ (P i) (x i)))
    (ho : D.Moderate (fun i => old (fderiv ℝ (P i) (x i)))) :
    (∀ᶠ i in l, IsUnit (fderiv ℝ (P i) (x i))) ∧
      D.Moderate (fun i => Ring.inverse (fderiv ℝ (P i) (x i))) := by
  refine controlled (h.mono fun _ hi => hi.1.unit) hp ho ?_
  have hd : D.Visible (fun _ => (1/4:ℝ)) := Floor.visible_of_limit tendsto_const_nhds (by norm_num)
  apply (hw.mul hd).of_le
  have hv : |(0:ℝ)| < 1/2 := by norm_num
  filter_upwards [h,he.abs.eventually (eventually_le_nhds hv),hf.abs.eventually (eventually_le_nhds hv)]
    with i hi he hf
  change |width _ _ _ _ * (1/4)| ≤ |sigma _|
  have hw' : 0 < width (P i) (R i) (L i) (x i) * (1/4:ℝ) := mul_pos (Real.exp_pos _) (by norm_num)
  rw [abs_of_pos hw',one_div,← div_eq_mul_inv]
  exact hi.1.lower hi.2.1 hi.2.2 he hf

end Hilbert16.Reexpansion.Schur
