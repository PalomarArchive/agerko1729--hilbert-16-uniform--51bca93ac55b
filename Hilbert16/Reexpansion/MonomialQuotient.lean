module

public import Hilbert16.Reexpansion.ReferencePromotion

@[expose] public section

/-! Factors measured with respect to an ordinary-dependent width. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f w : B.Scalar}

theorem Monomial.inv (h : B.Monomial f) : B.Monomial f⁻¹ := by
  obtain ⟨a,c,hc,ht⟩ := h
  refine ⟨-a,c⁻¹,inv_ne_zero hc,(ht.inv₀ hc).congr' (Eventually.of_forall fun t => ?_)⟩
  change (f (B.box.slice t) / B.W.monomial a (B.box.slice t))⁻¹ = _
  have he : B.W.monomial (-a) (B.box.slice t) = (B.W.monomial a (B.box.slice t))⁻¹ := by
    simp only [Scales.monomial,Scales.charge_neg,Pi.neg_apply,Real.exp_neg]
  change _ = (f (B.box.slice t))⁻¹ / B.W.monomial (-a) (B.box.slice t)
  rw [he,inv_div,inv_div_inv]

theorem Monomial.div (h : B.Monomial f) (hw : B.Monomial w) : B.Monomial (f/w) := by
  rw [div_eq_mul_inv]
  exact h.mul hw.inv

/-- Both functions need a monomial expansion on the *same*
chart, but their charges may change by an unbounded factor
on the ordinary slices. -/
theorem Monomial.small_ratio (h : B.Monomial f) (hw : B.Monomial w) (k : ℕ)
    (ht : Tendsto (fun i => f (B.box.atHit i) / w (B.box.atHit i)^k) atTop (𝓝 0)) :
    Tendsto (fun q => f (B.box.slice q) / w (B.box.slice q)^k) B.box.slices (𝓝 0) :=
  Reexpansion.External.slice_small (h.div (hw.pow k)) ht

end Hilbert16.Elimination.Chart
