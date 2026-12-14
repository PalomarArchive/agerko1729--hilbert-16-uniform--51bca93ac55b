module

public import Hilbert16.Maximum.Hyperbolic

@[expose] public section

/-!
# Barriers at the two ends of an inner domain (§6.10, Steps 3 and 4)

A strict *relative* margin for the angular shift suffices. The angle
itself may tend to π/2. The additive constant in the interior growth
bound disappears altogether.
-/

noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Maximum

theorem shift_angle {y h : ℝ} (hm : |h| ≤ (Real.pi/2 - |y|)/2) :
    0 ≤ Real.cos y ∧ Real.cos y / 2 ≤ Real.cos (y+h) := by
  let θ := Real.pi/2 - |y|
  have hθ : 0 ≤ θ := by unfold θ; linarith [abs_nonneg h]
  have hθ' : θ ≤ Real.pi/2 := by unfold θ; linarith [abs_nonneg y]
  have hy : |y| ≤ Real.pi/2 := sub_nonneg.mp hθ
  have hh : |y+h| ≤ Real.pi/2-θ/2 := by unfold θ; linarith [abs_add_le y h]
  have hc := cos_lower hh (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two_sub] at hc
  have he : Real.cos y = Real.sin θ := by rw [show θ = Real.pi/2-|y| from rfl,
    Real.sin_pi_div_two_sub,Real.cos_abs]
  refine ⟨Real.cos_nonneg_of_mem_Icc (abs_le.mp hy),le_trans ?_ hc⟩
  rw [he]
  have h₂ := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at h₂
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ/2 by linarith) (by linarith)
  linarith [mul_le_of_le_one_right hs (Real.cos_le_one (θ/2))]

variable {ψ F : ℂ → ℂ} {Ω : Set ℂ} {a A B C L X : ℝ}

def atRight (ψ : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := exp (ψ z + a * z)

theorem right_lower {z : ℂ} (h : |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2) :
    0 ≤ (exp (ψ z)).re ∧ Real.exp (a*z.re) * (exp (ψ z)).re / 2 ≤ (atRight ψ a z).re := by
  obtain ⟨h₁,h₂⟩ := shift_angle h
  simp only [atRight,exp_re,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,
    sub_zero,add_zero,Real.exp_add]
  refine ⟨mul_nonneg (Real.exp_pos _).le h₁,?_⟩
  have := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (Real.exp_pos (ψ z).re).le (Real.exp_pos (a*z.re)).le)
  linarith

theorem right_dominates (ha : 0 < a) (he : Escapes Ω (fun z => exp (ψ z)))
    (hang : ∀ z ∈ Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B)) :
    Dominates Ω F (atRight ψ a) := by
  intro δ hδ b
  have ht : Tendsto (fun x : ℝ => (δ/2)*Real.exp (a*x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop (half_pos hδ)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (A+1)))
  obtain ⟨T,hT⟩ := he (B-b)
  refine ⟨max R T,fun z hz hx => (hg _ hz).trans (Real.exp_le_exp.mpr ?_)⟩
  obtain ⟨hn,hl⟩ := right_lower (hang _ hz)
  have hm := mul_le_mul_of_nonneg_right (hR _ ((le_max_left _ _).trans hx)) hn
  have hu := mul_le_mul_of_nonneg_left hl hδ.le
  have hv := hT _ hz ((le_max_right _ _).trans hx)
  linarith

/-- Parameter X bounds the real part of ψ on the left segment,
and L is the extra logarithmic loss there. -/
def atLeft (ψ : ℂ → ℂ) (L X : ℝ) (z : ℂ) : ℂ :=
  (L / Real.cos (Real.pi/4) : ℝ) * exp (((X:ℂ) - ψ z) * (1/2 : ℝ))

theorem cos_quarter_pos : 0 < Real.cos (Real.pi/4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem left_bounds {z : ℂ} (hL : 0 ≤ L) (hy : |(ψ z).im| ≤ Real.pi/2) :
    L * Real.exp ((X-(ψ z).re)/2) ≤ (atLeft ψ L X z).re ∧
    (atLeft ψ L X z).re ≤ L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) := by
  have ha : |(ψ z).im/2| ≤ Real.pi/4 := by rw [abs_div,abs_two]; linarith
  have hc := cos_lower ha (by linarith [Real.pi_pos])
  have he : (atLeft ψ L X z).re =
      L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) * Real.cos ((ψ z).im/2) := by
    simp only [atLeft,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re,mul_im,
      sub_im,sub_re,mul_zero,zero_add,zero_sub,neg_mul,Real.cos_neg]
    ring_nf
  rw [he]
  have hp : 0 ≤ L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) :=
    mul_nonneg (div_nonneg hL cos_quarter_pos.le) (Real.exp_pos _).le
  refine ⟨?_,mul_le_of_le_one_right hp (Real.cos_le_one _)⟩
  have hh := mul_le_mul_of_nonneg_left hc hp
  rw [mul_right_comm, div_mul_cancel₀ _ cos_quarter_pos.ne'] at hh
  exact hh

/-- The loss on the left boundary is exponentially damped in
the logarithmic coordinate. No ray bound is required. -/
theorem junction (hb : LeftBounded Ω) (hf : DiffContOnCl ℂ F Ω) (hψ : DiffContOnCl ℂ ψ Ω)
    (he : Escapes Ω (fun z => exp (ψ z))) (ha : 0 < a)
    (hang : ∀ z ∈ closure Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B))
    (hL : 0 ≤ L) (h : ∀ z ∈ frontier Ω, ‖F z‖ ≤ Real.exp C ∨
      ((ψ z).re ≤ X ∧ ‖F z‖ ≤ Real.exp (C+L)))
    {z : ℂ} (hz : z ∈ Ω) :
    ‖F z‖ ≤ Real.exp (C + L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2)) := by
  let W := fun z => -(atLeft ψ L X z)
  have hl : DiffContOnCl ℂ W Ω :=
    ⟨((((hψ.differentiableOn.const_sub _).mul_const _).cexp).const_mul _).neg,
      (continuousOn_const.mul (((continuousOn_const.sub hψ.continuousOn).mul continuousOn_const).cexp)).neg⟩
  have hr : DiffContOnCl ℂ (atRight ψ a) Ω :=
    ⟨(hψ.differentiableOn.add (differentiableOn_id.const_mul _)).cexp,
      (hψ.continuousOn.add (continuousOn_const.mul continuousOn_id)).cexp⟩
  have hy (z) (hz : z ∈ closure Ω) : |(ψ z).im| ≤ Real.pi/2 := by
    linarith [hang _ hz,abs_nonneg (a*z.im)]
  have hu (z) (hz : z ∈ closure Ω) : 0 ≤ (atLeft ψ L X z).re :=
    (mul_nonneg hL (Real.exp_pos _).le).trans (left_bounds hL (hy _ hz)).1
  have hf' : Dominates Ω (multiplyExp W F) (atRight ψ a) := by
    refine right_dominates (A := A) (B := B) ha he (fun z hz => hang z (subset_closure hz)) ?_
    intro y h₁
    rw [norm_multiplyExp]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (hg y h₁)
    exact neg_nonpos.mpr (hu y (subset_closure h₁))
  have hbd (y) (h₁ : y ∈ frontier Ω) : ‖multiplyExp W F y‖ ≤ Real.exp C := by
    rw [norm_multiplyExp_le_iff,← Real.exp_add]
    change ‖F y‖ ≤ Real.exp (C + -(-(atLeft ψ L X y).re))
    rw [neg_neg]
    have hc := frontier_subset_closure h₁
    rcases h y h₁ with hv | ⟨hx,hv⟩
    · exact hv.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hu y hc)))
    have hlarge : L ≤ L * Real.exp ((X-(ψ y).re)/2) :=
      le_mul_of_one_le_right hL (Real.one_le_exp (by linarith))
    exact hv.trans (Real.exp_le_exp.mpr (add_le_add_right
      (hlarge.trans (left_bounds hL (hy y hc)).1) C))
  have hn (y) (hy : y ∈ frontier Ω) : 0 ≤ (atRight ψ a y).re := by
    obtain ⟨h₁,h₂⟩ := right_lower (hang y (frontier_subset_closure hy))
    exact (by positivity : 0 ≤ Real.exp (a*y.re) * (exp (ψ y)).re / 2).trans h₂
  have hh := of_barrier hb (diff_multiplyExp hl hf) hr hn hf' (Real.exp_pos _).le hbd z hz
  rw [norm_multiplyExp_le_iff,← Real.exp_add] at hh
  simp only [W,neg_re,neg_neg] at hh
  exact hh.trans (Real.exp_le_exp.mpr (add_le_add_right (left_bounds hL (hy z (subset_closure hz))).2 C))

end Hilbert16.Maximum
