module

public import Hilbert16.Insertion.LinearControl

@[expose] public section

/-! Cost of the derivative of a quotient with a visible denominator. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type*} {l : Filter ι} {L : Floor l}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E}
  {f g : E → ℝ}

theorem Moderate.scalar {u : ι → ℝ} {v : ι → E} (h : L.Moderate u) (k : L.Moderate v) :
    L.Moderate (fun i => u i • v i) :=
  h.product k (Eventually.of_forall fun _ => (norm_smul _ _).le)

theorem quotient_derivative (hu : L.Moderate (f ∘ p)) (hv : L.Visible (g ∘ p))
    (hf : L.Moderate (fderiv ℝ f ∘ p)) (hg : L.Moderate (fderiv ℝ g ∘ p))
    (ha : ∀ᶠ i in l, DifferentiableAt ℝ f (p i) ∧ DifferentiableAt ℝ g (p i) ∧ g (p i) ≠ 0) :
    L.Moderate (fderiv ℝ (f / g) ∘ p) := by
  have hi := hv.inverse
  have hm := hi.mul hi
  have ht := (hu.scalar (hm.neg.scalar hg)).add (hi.scalar hf)
  refine ht.congr ?_
  filter_upwards [ha] with i h
  have hh := (hasDerivAt_inv h.2.2).comp_hasFDerivAt (p i) h.2.1.hasFDerivAt
  have he := (h.1.hasFDerivAt.mul hh).fderiv
  rw [div_eq_mul_inv,show g⁻¹ = (fun y => y⁻¹) ∘ g from rfl]
  simpa only [comp_apply,← pow_two,inv_pow] using he.symm

end Hilbert16.Elimination.Floor
