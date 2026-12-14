module

public import Hilbert16.Insertion.Cleared

@[expose] public section

/-! Differentiation introduces no divisors besides powers of those
already on the graph, provided the source derivatives have records. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Scales
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}

theorem derivative (hf : Cleared R L p f) (v : D.box.X × D.box.Y)
    (ha : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, DifferentiableAt ℝ (u ∘ p) z)
    (hd : ∀ u ∈ R, Cleared R L p (diff (u ∘ p) v)) :
    Cleared R L p (diff f v) := by
  obtain ⟨u,hu,w,hw,hb,he⟩ := hf
  let a := u ∘ p
  let b := w ∘ p
  have hv := ((hd u hu).add (((from_base hu).mul (hd w hw)).mul ((from_base hw).inv hb)).neg).mul
    ((from_base hw).inv hb)
  apply hv.congr
  have hm : ∀ᶠ z in D.box.nearby, f =ᶠ[𝓝 z] a/b := by
    apply eventually_bind.mpr
    exact (eventually_bind.mp he).mono fun _ h => eventually_eventually_nhds.mpr h
  filter_upwards [ha u hu,ha w hw,hb.nonzero,hm] with z hu hw hn hh
  have hr : (a/b) * b =ᶠ[𝓝 z] a :=
    (hw.continuousAt.tendsto.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h
  have hx := congrArg (fun q : D.box.X × D.box.Y →L[ℝ] ℝ => q v) (hr.fderiv_eq (𝕜 := ℝ))
  have hd' : DifferentiableAt ℝ (a/b) z := by rw [div_eq_mul_inv]; exact hu.mul (hw.inv hn)
  rw [fderiv_mul hd' hw,add_apply,smul_apply,smul_apply,← hh.fderiv_eq] at hx
  change a z / b z * diff b v z + b z * diff f v z = diff a v z at hx
  change (diff a v z + -(a z * diff b v z * (b z)⁻¹)) * (b z)⁻¹ = diff f v z
  change b z ≠ 0 at hn
  field_simp at hx ⊢
  linear_combination -hx

end Hilbert16.Insertion.Cleared
