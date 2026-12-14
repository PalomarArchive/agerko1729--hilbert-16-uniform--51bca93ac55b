module

public import Hilbert16.Interior.LinkActionRoot

@[expose] public section

/-! # The annular additive kernel straightened in corrected time -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)

def rateH (y : Plane) (t : ℝ) := stretch y t / clockRate y t

def layers (x : Input (Q × Amplitudes m) n × Plane) :=
  let y := x.1.1.2.2
  let a := values S true (weights S true) x.1.1.1.2 y x.2.1
  let b := values E true β ((four E).val x.1.1.2.1 x.1.2 x.2.1) y x.2.1
  x.1.2 * rateH y x.2.1 * (f ((x.1.1.1.1,a),b,x.2.2)-f ((x.1.1.1.1,a),0,x.2.2))

theorem layers_eq (x : Annulus.Arg Q m n) (h : Strict x.2.2) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (Annulus.kernel S E β).field f (x,lineTime x.2.2 t,z) *
      (length x.2.2 * rateH (params x.2.2) t / width x.2.2) =
    layers S E β f (pack x,t,z) := by
  simp only [Residual.field,Annulus.kernel,layers,pack,h.line_point,h.slow_eq _ _ ht.1,h.quick_eq _ _ _ ht.1,
    zero_mul,sub_zero]
  field_simp [h.width_pos.ne']

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def pathH (x : Annulus.Arg Q m n × ℝ) (t : ℝ) :=
  solution ((Annulus.kernel S E β).field f) x (lineTime x.1.2.2 t)

theorem motionH {x : Annulus.Arg Q m n × ℝ} (h : Strict x.1.2.2)
    (hv : x ∈ valid ((Annulus.kernel S E β).field f)) {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (pathH S E β f x) (layers S E β f (pack x.1,t,pathH S E β f x t)) t :=
  ((((solves hv).2 _ (h.in_line ht)).1.comp t (h.line_rate ht))).congr_deriv (layers_eq S E β f _ h ht _)

theorem limitsH {x : Annulus.Arg Q m n × ℝ} (h : Strict x.1.2.2) (hv : x ∈ valid ((Annulus.kernel S E β).field f)) :
    pathH S E β f x 0 = x.2 ∧ pathH S E β f x 1 = endpoint ((Annulus.kernel S E β).field f) x := by
  simp only [pathH,h.line_zero,h.line_one,endpoint,(solves hv).1,and_self]

end Hilbert16.Interior.Links.Action

