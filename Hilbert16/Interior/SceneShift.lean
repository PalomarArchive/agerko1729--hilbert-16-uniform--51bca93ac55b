module

public import Hilbert16.Interior.SceneField
public import Hilbert16.Interior.BoxCandidate

@[expose] public section

/-!
# Moving-center normalization of a rational field

The translated denominator is one at the new origin.
The numerator of the difference has zero constant term.
A separate constant retains the full center velocity.
-/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {m : ℕ}

theorem RealVector.translate {a : Coeff m} (ha : RealVector a) (c : ℝ) : RealVector (shift a c) := by
  intro i
  unfold RealVector at ha
  simp only [shift,map_sum,map_mul,map_natCast,map_pow,ha,Complex.conj_ofReal]

theorem RealVector.cap {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (c : ℝ) :
    RealVector (Scalar.cap a b c) := by
  intro i
  rw [← capPoly_eval,(ha.capPoly hb i).eval,Complex.conj_ofReal]

namespace Field
variable (A : Field U m) (c : RealAt α)

def head (z : Line α) := poly (A.den z) (c z)
def shiftNum (z : Line α) := (A.head c z ^ 2)⁻¹ • cap (A.num z) (A.den z) (c z)
def shiftDen (z : Line α) := (A.head c z)⁻¹ • shift (A.den z) (c z)
def drift (z : Line α) :=
  poly (A.num z) (c z) / A.head c z - (A.clock.offset z:ℂ)*dx c z/A.gain z

variable {c} (hc : RealExpr U c)

def centered : Field U m where
  clock := A.clock
  state := A.state.transform hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)
  gain := A.gain
  num := A.shiftNum c
  den := A.shiftDen c
  hg := A.hg
  hn i := ((Expr.eval A.hd hc.expr).pow 2).inv.mul (Expr.cap A.hn A.hd hc.expr i)
  hd i := (Expr.eval A.hd hc.expr).inv.mul (Expr.shift A.hd hc.expr i)
  real := by
    filter_upwards [A.real] with z h
    have hd : conj (A.head c z) = A.head c z := by simp [head,h.2.2.eval]
    refine ⟨h.1,fun i => ?_,fun i => ?_⟩
    · simp only [shiftNum,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_pow,hd,h.2.1.cap h.2.2 _ i]
    simp only [shiftDen,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,hd,h.2.2.translate _ i]
  active := A.active

include hc in
theorem expr_drift : Expr U (A.drift c) :=
  ((Expr.eval A.hn hc.expr).div (Expr.eval A.hd hc.expr)).sub
    ((A.clock.expr_offset.expr.mul hc.derivative.expr).div A.hg)

theorem real_drift : ∀ᶠ z in U.line, conj (A.drift c z) = A.drift c z := by
  filter_upwards [A.real] with z h
  simp only [drift,head,map_sub,map_div₀,map_mul,h.2.1.eval,h.2.2.eval,h.1,Complex.conj_ofReal]

def withDrift (b : ScalarAt α) (z : Line α) (y : ℝ) := A.gain z*b z + A.value z y

theorem centering {V : α → Plane → Plane} (hv : A.trueFor V) (he : ∀ᶠ z in U.base, A.head c z ≠ 0) :
    equation V A.clock (A.centered hc).state ((A.centered hc).withDrift (A.drift c)) (A.centered hc).valid := by
  refine equation.transform hv _ hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero) ?_
  filter_upwards [he,A.active,A.clock.valid] with z he ha hn t ht
  have hd : poly (A.shiftDen c z) t = (A.head c z)⁻¹ * poly (A.den z) (↑(c z+t)) := by
    rw [shiftDen,eval_smul,poly_shift,Complex.ofReal_add]
  change poly (A.shiftDen c z) t ≠ 0 at ht
  rw [hd] at ht
  have hp := right_ne_zero_of_mul ht
  simp only [one_mul,div_self hn,div_one,Complex.ofReal_one,dx,deriv_const,zero_mul,add_zero]
  refine ⟨hp,?_⟩
  change A.gain z*A.drift c z + A.gain z*poly (A.shiftNum c z) t / poly (A.shiftDen c z) t =
    A.value z (c z+t) - ↑(A.clock.offset z*dx c z)
  rw [hd,shiftNum,eval_smul,cap_eval,drift,value,← Complex.ofReal_add,Complex.ofReal_mul]
  unfold head at *
  field_simp
  ring

end Field
end Hilbert16.Interior.Scene

