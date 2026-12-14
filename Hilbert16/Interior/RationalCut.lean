module

public import Hilbert16.Geometry
public import Hilbert16.Connectors.Expansion
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Pulling a planar polynomial field back along a rational boundary arc

The homogeneous restriction of a rectangular degree-d
coordinate has degree at most 2dm on an arc of degree m.
The additional derivative in the tangency determinant
raises the bound by at most 2m.
-/

namespace Hilbert16.Geometry

open Dulac Set
noncomputable section

structure RationalCut (m : ℕ) where
  x : Polynomial ℝ
  y : Polynomial ℝ
  w : Polynomial ℝ
  xdeg : x.natDegree ≤ m
  ydeg : y.natDegree ≤ m
  wdeg : w.natDegree ≤ m

namespace RationalCut

variable {d m : ℕ} (C : RationalCut m)

def curve (t : ℝ) : Plane := (C.x.eval t/C.w.eval t,C.y.eval t/C.w.eval t)

def numerator (u : Polynomial ℝ) := u.derivative*C.w-u*C.w.derivative

def tangent (t : ℝ) : Plane :=
  ((C.numerator C.x).eval t/(C.w.eval t)^2,(C.numerator C.y).eval t/(C.w.eval t)^2)

theorem derivative {t : ℝ} (ht : C.w.eval t ≠ 0) : HasDerivAt C.curve (C.tangent t) t := by
  have deriv (u : Polynomial ℝ) :
      HasDerivAt (fun t => u.eval t/C.w.eval t) ((C.numerator u).eval t/(C.w.eval t)^2) t := by
    refine ((u.hasDerivAt t).div (C.w.hasDerivAt t) ht).congr_deriv ?_
    simp [numerator]
  exact (deriv C.x).prodMk (deriv C.y)

theorem continuous_tangent {t : ℝ} (ht : C.w.eval t ≠ 0) : ContinuousAt C.tangent t := by
  have hc (u : Polynomial ℝ) := (u.hasDerivAt t).continuousAt
  exact ((hc _).div ((hc _).pow 2) (pow_ne_zero _ ht)).prodMk
    ((hc _).div ((hc _).pow 2) (pow_ne_zero _ ht))

theorem numerator_degree {u : Polynomial ℝ} (hu : u.natDegree ≤ m) :
    (C.numerator u).natDegree ≤ m+m := by
  have hd (p : Polynomial ℝ) (hp : p.natDegree ≤ m) : p.derivative.natDegree ≤ m :=
    (p.natDegree_derivative_le.trans (Nat.sub_le _ _)).trans hp
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd _ hu) C.wdeg))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hu (hd _ C.wdeg))))

def homogeneous (u : Polynomial ℝ) (i : Fin (d+1)) := u^i.val * C.w^(d-i.val)

theorem homogeneous_degree {u : Polynomial ℝ} (hu : u.natDegree ≤ m) (i : Fin (d+1)) :
    (C.homogeneous u i).natDegree ≤ d*m := by
  have hd : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (Polynomial.natDegree_pow_le_of_le _ hu)
    (Polynomial.natDegree_pow_le_of_le _ C.wdeg)).trans_eq ?_)
  rw [← Nat.add_mul,Nat.add_sub_of_le hd]

theorem homogeneous_eval {t : ℝ} (ht : C.w.eval t ≠ 0) (u : Polynomial ℝ) (i : Fin (d+1)) :
    (C.homogeneous u i).eval t = (u.eval t/C.w.eval t)^i.val * (C.w.eval t)^d := by
  have hd : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  simp only [homogeneous,Polynomial.eval_mul,Polynomial.eval_pow,div_pow]
  rw [pow_sub₀ _ ht hd]
  ring

def pull (p : Connector.Coeff d) :=
  ∑ i, Polynomial.C (p i) * C.homogeneous C.x i.1 * C.homogeneous C.y i.2

theorem degree (p : Connector.Coeff d) : (C.pull p).natDegree ≤ d*m+d*m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((Polynomial.natDegree_C_mul_le _ _).trans (C.homogeneous_degree C.xdeg _))
    (C.homogeneous_degree C.ydeg _))

theorem eval {t : ℝ} (ht : C.w.eval t ≠ 0) (p : Connector.Coeff d) :
    (C.pull p).eval t = Connector.val p (C.curve t) * (C.w.eval t)^(d+d) := by
  unfold pull Connector.val
  rw [Polynomial.eval_finsetSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul,Polynomial.eval_C,C.homogeneous_eval ht,pow_add,curve]
  ring

def detector (p : Connector.Data d) :=
  C.pull p.1 * C.numerator C.y - C.pull p.2 * C.numerator C.x

def bound (d m : ℕ) := d*m+d*m+(m+m)

theorem detector_degree (p : Connector.Data d) : (C.detector p).natDegree ≤ bound d m :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (C.degree _) (C.numerator_degree C.ydeg)))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (C.degree _) (C.numerator_degree C.xdeg))))

theorem detector_eval (p : Connector.Data d) {t : ℝ} (ht : C.w.eval t ≠ 0) :
    (C.detector p).eval t = det (Connector.system p (C.curve t)) (C.tangent t) * (C.w.eval t)^(d+d+2) := by
  simp only [detector,Polynomial.eval_sub,Polynomial.eval_mul,C.eval ht,Connector.system,det,tangent,pow_add]
  field_simp

end RationalCut
end
end Hilbert16.Geometry
