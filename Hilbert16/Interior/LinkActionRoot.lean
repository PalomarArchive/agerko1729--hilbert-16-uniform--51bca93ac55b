module

public import Hilbert16.Interior.LinkActionLocal

@[expose] public section

/-! # Additive root transfer as a constant-damping equation -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ)

abbrev Ordinary (Q : Type) (n : ℕ) := Q × Amplitudes n × Plane
abbrev Input (Q : Type) (n : ℕ) := Ordinary Q n × ℝ

def rateG (up : Bool) (y : Plane) (t : ℝ) := Additive.slope up y.1 / clockRate y (side up t)

def perturb (g : Amplitudes n → Plane → ℝ → Amplitudes n) (x : Ordinary Q n × Plane) :=
  let y := x.1.2.2
  rateG up y x.2.1 * (f (x.1.1,g x.1.2.1 y x.2.1,x.2.2)-f (x.1.1,0,x.2.2))

def root (x : Input Q n × Plane) :=
  -x.1.2*x.2.2 + perturb up f (values E up (weights E up)) (x.1.1,x.2)

def pack (x : Additive.Input Q n) : Input Q n := ((x.1,x.2.1,params x.2.2),length x.2.2)

theorem root_eq (x : Additive.Input Q n) (h : Strict x.2.2) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (Additive.kernel E up).field f (x,logTime x.2.2 up t,z) *
      ((params x.2.2).1/clockRate (params x.2.2) (side up t)/span x.2.2) =
    root E up f (pack x,t,z) := by
  simp only [Residual.field,Additive.kernel,root,perturb,rateG,pack,h.log_point,h.rescaled]
  have hh : atTime x.2.2 (side up t) + delta x.2.2 * lower x.2.2 =
      lower x.2.2 * clockRate (params x.2.2) (side up t) := by unfold atTime clockRate params; ring
  rw [hh]
  have he := (h.region.positive (side_time up ht).1).ne'
  rw [show (params x.2.2).1 = length x.2.2 / lower x.2.2 from rfl]
  cases up <;> simp only [Additive.slope,Bool.false_eq_true,↓reduceIte] <;>
    field_simp [he,h.pos.ne',h.span_pos.ne'] <;> ring

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def pathG (x : Additive.Input Q n × ℝ) (t : ℝ) :=
  solution ((Additive.kernel E up).field f) x (logTime x.1.2.2 up t)

theorem motionG {x : Additive.Input Q n × ℝ} (h : Strict x.1.2.2)
    (hv : x ∈ valid ((Additive.kernel E up).field f)) {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (pathG E up f x) (root E up f (pack x.1,t,pathG E up f x t)) t :=
  ((((solves hv).2 _ (h.in_log up ht)).1.comp t (h.log_rate up ht))).congr_deriv (root_eq E up f _ h ht _)

theorem limitsG {x : Additive.Input Q n × ℝ} (h : Strict x.1.2.2) (hv : x ∈ valid ((Additive.kernel E up).field f)) :
    pathG E up f x 0 = x.2 ∧ pathG E up f x 1 = endpoint ((Additive.kernel E up).field f) x := by
  simp only [pathG,h.log_zero,h.log_one,endpoint,(solves hv).1,and_self]

end Hilbert16.Interior.Links.Action

