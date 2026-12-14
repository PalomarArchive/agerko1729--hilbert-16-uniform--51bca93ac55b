module

public import Hilbert16.Maximum.Junction

@[expose] public section

/-!
# Growth of the normalized function in a junction (§6.10)

Interior growth is used only on receding truncations. At interior
points far enough from the left end, the additive error in the final
logarithmic bound is uniform in the interior growth constants.
-/

noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Maximum
open CauchyGreen

/-- The inputs immediately after Step 1 of §6.10. -/
structure Inner (F : ℂ → ℂ) where
  Ω : Set ℂ
  b : ℝ
  w : ℝ
  hw : 0 ≤ w
  ho : IsOpen Ω
  strip : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2
  hF : ContDiffOn ℝ 1 F Ω
  cont : ContinuousOn F (closure Ω)
  M : ℝ
  hM : 0 ≤ M
  envelope : ∀ z ∈ Ω, ‖dbar F z‖ ≤ M * Real.exp (-z.re)
  ψ : ℂ → ℂ
  hψ : DiffContOnCl ℂ ψ Ω
  escape : Escapes Ω (fun z => exp (ψ z))
  a : ℝ
  ha : 0 < a
  angle : ∀ z ∈ closure Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2
  A : ℝ
  B : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  growth : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B)
  C : ℝ
  L : ℝ
  X : ℝ
  hC : 0 ≤ C
  hL : 0 ≤ L
  boundary : ∀ z ∈ frontier Ω, ‖F z‖ ≤ Real.exp C ∨
    ((ψ z).re ≤ X ∧ ‖F z‖ ≤ Real.exp (C+L))

namespace Inner
variable {F : ℂ → ℂ} (J : Inner F)

def loss : ℝ := Real.log (1 + correctionConstant * J.M * Real.exp (-J.b) * (1+J.w))

def left (z : ℂ) : ℝ := J.L / Real.cos (Real.pi/4) * Real.exp ((J.X-(J.ψ z).re)/2)

theorem left_nonneg (z : ℂ) : 0 ≤ J.left z :=
  mul_nonneg (div_nonneg J.hL cos_quarter_pos.le) (Real.exp_pos _).le

private theorem move {K t : ℝ} {u v : ℂ} (hk : 0 ≤ K) (ht : 0 ≤ t)
    (he : ‖u-v‖ ≤ K) (hv : ‖v‖ ≤ Real.exp t) :
    ‖u‖ ≤ Real.exp (t + Real.log (1+K)) := by
  rw [Real.exp_add,Real.exp_log (by linarith),mul_add,mul_one]
  linarith [norm_sub_norm_le u v, le_mul_of_one_le_left hk (Real.one_le_exp ht)]

theorem growth_bound {z : ℂ} (hz : z ∈ J.Ω) :
    ‖F z‖ ≤ Real.exp (J.C + 2*J.loss + J.left z) := by
  let K := correctionConstant * J.M * Real.exp (-J.b) * (1+J.w)
  have hk : 0 ≤ K := by
    have := correctionConstant_nonneg
    have := J.hw
    have := J.hM
    positivity
  have hl : 0 ≤ J.loss := Real.log_nonneg (le_add_of_nonneg_right hk)
  obtain ⟨G,hG,herr⟩ := correction.on_strip correctionConstant_nonneg
    J.ho J.hw J.strip J.hF J.cont J.hM J.envelope
  have hh (w : ℂ) : ‖G w - F w‖ ≤ K := by rw [norm_sub_rev]; exact herr w
  have hg (w : ℂ) (hw : w ∈ J.Ω) :
      ‖G w‖ ≤ Real.exp (J.A * (exp (J.ψ w)).re + (J.B + J.loss)) := by
    rw [← add_assoc]
    exact move hk (add_nonneg (mul_nonneg J.hA (right_lower (J.angle _ (subset_closure hw))).1)
      J.hB) (hh w) (J.growth w hw)
  have hb := leftBounded_of_strip (fun w hw => And.intro (J.strip w hw).1.le (J.strip w hw).2.le)
  have hd : ‖G z‖ ≤ Real.exp (J.C + J.loss + J.left z) := by
    refine junction hb hG J.hψ J.escape J.ha J.angle hg J.hL ?_ hz
    intro w hw
    rcases J.boundary w hw with h | ⟨hv,h⟩
    · exact Or.inl (move hk J.hC (hh w) h)
    right
    rw [add_right_comm]
    exact ⟨hv,move hk (add_nonneg J.hC J.hL) (hh w) h⟩
  rw [show J.C+2*J.loss+J.left z = (J.C+J.loss+J.left z)+J.loss by ring]
  exact move hk (add_nonneg (add_nonneg J.hC hl) (J.left_nonneg z)) (herr z) hd

theorem left_le_one {z : ℂ} (hz : J.X + 2 * Real.log (1+J.L/Real.cos (Real.pi/4)) ≤ (J.ψ z).re) :
    J.left z ≤ 1 := by
  let D := J.L / Real.cos (Real.pi/4)
  have hd : 0 ≤ D := div_nonneg J.hL cos_quarter_pos.le
  change J.X + 2 * Real.log (1+D) ≤ (J.ψ z).re at hz
  have he : Real.exp ((J.X-(J.ψ z).re)/2) ≤ (1+D)⁻¹ := by
    rw [← Real.exp_log (show 0 < 1+D by linarith),← Real.exp_neg,Real.exp_le_exp]
    linarith
  exact (mul_le_mul_of_nonneg_left he hd).trans
    (by rw [← div_eq_mul_inv,div_le_one (by linarith)]; linarith)

theorem bounded_tail (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω) :
    ∀ᶠ u : ℝ in atTop, ‖F u‖ ≤ Real.exp (J.C + 2*J.loss + 1) := by
  let T := J.X + 2 * Real.log (1+J.L/Real.cos (Real.pi/4))
  obtain ⟨R,hR⟩ := J.escape (Real.exp T)
  filter_upwards [hr,eventually_ge_atTop R] with u hu hx
  have he : T ≤ (J.ψ u).re := by
    apply Real.exp_le_exp.mp
    apply (hR _ hu hx).trans
    rw [exp_re]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  exact (J.growth_bound hu).trans
    (Real.exp_le_exp.mpr (add_le_add_right (J.left_le_one he) _))

end Inner
end Hilbert16.Maximum
