module

public import Hilbert16.Transfer.Annulus.Operator

@[expose] public section

/-! Combined differentiation of the regular and logarithmic
parts of a primitive. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Grid
variable (G : Grid) (c : Charge) (F : Kernel) (o : Bool) (j : ℕ)

def log (q w : ℂ) := Complex.log w - Complex.log q
def main (σ : Bool) (q w : ℂ) := (G.send c F false j σ).funOf w * (log q w)^j
def supplement (σ : Bool) (q w : ℂ) :=
  if c.balanced then (G.send c F true j σ).funOf w*(log q w)^(j+1) else 0
def together (σ : Bool) (q w : ℂ) := G.main c F j σ q w+G.supplement c F j σ q w
def leftOver (σ : Bool) (q w : ℂ) := (G.send c F false j σ).funOf w * j * (log q w)^(j-1)/w
def divisor (c : Charge) (w : ℂ) := if c.balanced then w else 1

lemma derivative (h : G.Guard σ c F M) (hw : w∈(G.region σ).region) :
    HasDerivAt (G.together c F j σ q)
      (F.funOf w/divisor c w * (log q w)^j + G.leftOver c F j σ q w -
        G.speed c*G.together c F j σ q w) w := by
  have hl : HasDerivAt (log q) w⁻¹ w :=
    (Complex.hasDerivAt_log ((G.region σ).slit hw)).sub_const _
  by_cases hc : c.balanced
  · have hs := h.int_deriv hw
    have ht := (hs.mul (hl.pow j)).add ((hl.pow (j+1)).const_mul
      ((↑(j+1:ℕ):ℂ)⁻¹*F.res (G.shape c).exp))
    unfold together main supplement leftOver send divisor
    simp only [hc,Bool.false_eq_true,↓reduceIte,Kernel.scale,Kernel.residue,(G.flat c hc).1,Complex.ofReal_zero,
      zero_mul,sub_zero]
    refine ht.congr_deriv ?_
    simp only [Pi.pow_apply,Nat.add_sub_cancel]
    have hj : (↑(j+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [(G.region σ).nz hw]
    ring
  have hd := (h.ode (G.steep c hc).1 hw).mul (hl.pow j)
  unfold together main supplement leftOver send divisor
  simp only [hc,↓reduceIte,add_zero,div_one]
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

end Grid
end Hilbert16.Transfer.Sector.Annulus
