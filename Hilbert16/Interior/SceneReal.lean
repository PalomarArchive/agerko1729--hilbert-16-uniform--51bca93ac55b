module

public import Hilbert16.Interior.ClockComplete

@[expose] public section

/-! # Real coefficients, their scalar derivatives and clock ratios -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α : Type} (U : Generic α)

abbrev RealAt (α : Type) := Line α → ℝ
def dx (f : RealAt α) (z : Line α) := deriv (fun x => f (z.1,x)) z.2

def RealExpr (f : RealAt α) := Expr U (fun z => (f z:ℂ))

namespace RealExpr
variable {U} {f g : RealAt α}

theorem expr (h : RealExpr U f) : Expr U (fun z => (f z:ℂ)) := h

theorem const (U : Generic α) (a : ℝ) : RealExpr U (fun _ => a) := Expr.const U a

theorem parameter (U : Generic α) (a : α → ℝ) : RealExpr U (fun z => a z.1) := Expr.parameter (fun p => (a p:ℂ))

theorem point (U : Generic α) : RealExpr U Prod.snd := Expr.variableAt

theorem trace (h : RealExpr U f) : Trace U f := h.expr.real_trace

theorem congr (h : RealExpr U f) (he : f =ᶠ[U.base] g) : RealExpr U g :=
  h.expr.congr (he.mono fun _ h => congrArg Complex.ofReal h)

theorem add (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f+g) :=
  (h.expr.add k.expr).congr (.of_forall fun _ => (Complex.ofReal_add ..).symm)

theorem sub (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f-g) :=
  (h.expr.sub k.expr).congr (.of_forall fun _ => (Complex.ofReal_sub ..).symm)

theorem mul (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f*g) :=
  (h.expr.mul k.expr).congr (.of_forall fun _ => (Complex.ofReal_mul ..).symm)

theorem div (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f/g) :=
  (h.expr.div k.expr).congr (.of_forall fun _ => (Complex.ofReal_div ..).symm)

theorem analytic (h : RealExpr U f) : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2 :=
  h.expr.control.analytic.mono fun _ h => (Complex.reCLM.analyticAt _).comp h

theorem hasDeriv (h : RealExpr U f) :
    ∀ᶠ z in U.base, HasDerivAt (fun x => f (z.1,x)) (dx f z) z.2 :=
  h.analytic.mono fun _ h => h.differentiableAt.hasDerivAt

theorem derivative (h : RealExpr U f) : RealExpr U (dx f) :=
  h.expr.derivative.real.congr (h.expr.hasDeriv.mono fun _ h =>
    congrArg Complex.ofReal (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).deriv.symm)

theorem lift_ne (h : RealExpr U f) (he : ∀ᶠ z in U.line, f z ≠ 0) : ∀ᶠ z in U.base, f z ≠ 0 :=
  (h.expr.control.lift_ne (he.mono fun _ h => Complex.ofReal_ne_zero.mpr h)).mono fun _ h =>
    Complex.ofReal_ne_zero.mp h

theorem absPower (h : RealExpr U f) (q : ℚ) : RealExpr U (fun z => |f z|^(q:ℝ)) := by
  simpa [RealExpr,power] using h.expr.absPower q

end RealExpr

namespace Clock
variable {U} (C : Clock U)

def offset (z : Line α) := z.2-C.center z.1

theorem valid : ∀ᶠ z in U.base, C.offset z ≠ 0 := C.positive.mono fun _ h => side_ne h

theorem expr_offset : RealExpr U C.offset := Expr.offset U C.center

def scale (r : Radius α) (z : Line α) := r.eval z.1 (C.τ z)

theorem scaled (r : Radius α) : RealExpr U (C.scale r) := by
  refine ((RealExpr.parameter U r.scale).mul (C.expr_offset.absPower r.weight)).congr ?_
  filter_upwards [C.abs_eq] with z h
  simp only [scale,Radius.eval,h,offset,Pi.mul_apply]

theorem rate (r : Radius α) :
    ∀ᶠ z in U.base, C.offset z*dx (C.scale r) z = (r.weight:ℝ)*C.scale r z := by
  filter_upwards [C.positive,C.valid] with z h hn
  have hr : dx (C.scale r) z = (r.weight:ℝ)*C.scale r z/C.offset z := (r.rate z.1 C.direction h).deriv
  rw [hr,mul_div_cancel₀ _ hn]

end Clock
end Hilbert16.Interior.Scene

