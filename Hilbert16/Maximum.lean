module

public import Hilbert16.CauchyGreen
public import Hilbert16.Maximum.Flat

@[expose] public section

/-! # Weighted maximum principle with an absolute correction constant -/

noncomputable section
open Set

namespace Hilbert16.Maximum

/-- This absolute constant works on all domains and at all orders. -/
def correctionConstant : ℝ := CauchyGreen.exists_correction.choose

theorem correctionConstant_nonneg : 0 ≤ correctionConstant :=
  CauchyGreen.exists_correction.choose_spec.1

theorem correction : Correction correctionConstant :=
  CauchyGreen.exists_correction.choose_spec.2

/-- Theorem 6.8 with the least upper bound of the charges. -/
theorem Setting.weighted_maximum (S : Setting) {C H : ℝ} (hC : S.Cg ≤ C)
    (hH : 0 < H) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ S.prefactor correctionConstant C *
      Real.exp (sSup (S.charges H) + C * (S.Z z).re - H * (S.L z).re) :=
  S.estimate correction correctionConstant_nonneg hC hH.le
    (fun _ hb => le_csSup (S.bddAbove_charges H hH) hb) hr hz

end Hilbert16.Maximum
