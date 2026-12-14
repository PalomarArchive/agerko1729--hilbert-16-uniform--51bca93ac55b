module

public import Hilbert16.Interior.LinkGate

@[expose] public section

/-! # Dependent coordinates for logarithmic factors in the additive expansion -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {v : (Fin n → ℝ) → ℝ}
  (L : Bridge.Clock C (v ∘ C.back))

def Logged (C : Flagged z) (v : (Fin n → ℝ) → ℝ) :=
  ∃ b : (Fin n → ℝ) →L[ℝ] ℝ, ∀ᶠ x in samples C, |Real.exp (b x)-v x| ≤ 1

theorem Logged.support (h : Logged C v) : ∀ i,C.layout.coeff L.r i ≠ 0 → C.layout.dep i := by
  obtain ⟨b,hb⟩ := h
  have hL := sample_limit L.grows
  have hp := product_limit (a:=Real.exp ∘ b) (w:=1) hL (hb.mono fun x hx => by simpa using hx)
  have he : Tendsto (fun x => Real.exp (b x)/C.layout.scale L.r x) (samples C) (𝓝 (L.a L.r)) := by
    have hp := hp.mul (sample_ratio L)
    rw [one_mul] at hp
    refine hp.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    change Real.exp (b x)*1/v x*(v x/C.layout.scale L.r x) = _
    rw [mul_one,div_mul_div_cancel₀ hx.ne']
  have hlog : Tendsto (fun x => b x - C.layout.anchorLog L.r x) (samples C) (𝓝 (Real.log (L.a L.r))) := by
    refine (he.log L.pos.ne').congr' ?_
    filter_upwards [(C.layout.grows L.r).eventually_gt_atTop 0] with x hx
    rw [Real.log_div (Real.exp_ne_zero _) hx.ne',Real.log_exp]
    rfl
  obtain ⟨B⟩ := Bridge.affine_linear C b
  have hu : Tendsto (fun x => b x - ∑ i,B.a i*C.layout.scale i x) (samples C) (𝓝 (B.u C.box.b+B.c)) := by
    refine sample_limit ((((B.u.continuous.tendsto _).comp tendsto_snd).add_const B.c).congr' ?_)
    refine .of_forall fun w => ?_
    change _ = (b ∘ C.back) w - ∑ i,B.a i*C.scales i w
    rw [B.equal,add_sub_cancel_left]
    rfl
  obtain ⟨c,hc⟩ := C.layout.background_converges L.r
  have h₁ := ((hlog.add hc).sub hu)
  have h₂ : B.a = C.layout.coeff L.r := by
    apply sub_eq_zero.mp
    refine C.layout.independent_limits _ (h₁.congr' (.of_forall fun x => ?_))
    rw [C.layout.relation (L.support _ L.pos.ne')]
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,sub_mul,Finset.sum_sub_distrib]
    abel
  rw [← h₂]
  exact B.support

end Hilbert16.Interior.Links

