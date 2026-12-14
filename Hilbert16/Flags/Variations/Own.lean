module

public import Hilbert16.Flags.Variations.Surplus

@[expose] public section

/-! The ambient growth cost itself can be used as the scale
when only convergence of the ordinary derivatives is required. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response.Masks
variable {κ : Type} {l : Filter κ} (M : Masks l)

def phase (x : κ) : ℂ := M.V x

lemma phase_large : Tendsto (Complex.re ∘ M.phase) l atTop := M.large

lemma surplus : M.Surplus (Complex.re ∘ M.phase) := M.cheap

lemma affordable : CostsAtMost l M.V (Complex.re ∘ M.phase) :=
  ⟨1,one_pos,.of_forall fun _ => by rw [one_mul];exact le_rfl⟩

end Hilbert16.Flags.Response.Masks

