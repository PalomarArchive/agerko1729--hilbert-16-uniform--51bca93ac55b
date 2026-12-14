module

public import Hilbert16.Interior.FarCorrection

@[expose] public section

/-!
# Fixed weights in the annular formula

All physical corrections and the main term are monomials.
The units in the independent analytic expression are
evaluated on the bounded scalar profiles of the base label.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base

variable {m : ℕ} {ε : ℝ} (F : Choice m) (A : Code m ε)
abbrev Mon (m : ℕ) := BiTerm (Connector.Data m)

def numTerm (j : Fin (m+1)) : Mon m := .ofTerm A.center (A.chart.lead (.num F.ray j)) j.val

def poleTerm (j : Fin (m+1)) : Mon m := .ofTerm A.center (A.chart.lead (.pole F.ray j))

def correction (j : Fin (m+1)) : Mon m :=
  if j = F.dominant then .const 0 else (F.numTerm A j).div (F.numTerm A F.dominant)

def poleRatio (j : Fin (m+1)) : Mon m :=
  if F.large j then BiTerm.vertical.div (F.poleTerm A j) else (F.poleTerm A j).div .vertical

def poleAxis (j : Fin (m+1)) : Mon m :=
  if F.large j then (BiTerm.const (-1)).mul (F.poleTerm A j) else .vertical

def leadingDen : Mon m :=
  ((BiTerm.ofTerm A.center (A.chart.lead (.leading F.degree))).mul
    (.const ((F.ray.sign:ℂ)^F.degree.val))).mul
    (.prod Finset.univ fun j => F.poleAxis A (index F.degree j))

def leadingRatio : Mon m := (F.numTerm A F.dominant).div (F.leadingDen A)

variable (p : Connector.Data m) {x u : ℝ}

theorem eval_num (j : Fin (m+1)) :
    (F.numTerm A j).eval p (A.clock p x) u = rawNum A p F.ray x j*(u:ℂ)^j.val := by
  simp [numTerm,BiTerm.eval_ofTerm,rawNum,Label.bare]

theorem eval_pole (j : Fin (m+1)) :
    (F.poleTerm A j).eval p (A.clock p x) u = rawPole A p F.ray x j := by
  simp [poleTerm,BiTerm.eval_ofTerm,rawPole,Label.bare]

variable (hx : 0 < A.clock p x) (hu : 0 < u)
include hx hu

theorem eval_correction (j : Fin (m+1)) :
    (F.correction A j).eval p (A.clock p x) u = F.relative (rawNum A p F.ray x) u j := by
  unfold correction relative
  split <;> simp [BiTerm.eval_const,BiTerm.eval_div _ hx hu,eval_num,centerTerm]

theorem eval_ratio (j : Fin (m+1)) :
    (F.poleRatio A j).eval p (A.clock p x) u = F.ratio (rawPole A p F.ray x) u j := by
  unfold poleRatio ratio
  split <;> simp [BiTerm.eval_vertical,BiTerm.eval_div _ hx hu,eval_pole]

theorem eval_axis (j : Fin (m+1)) :
    (F.poleAxis A j).eval p (A.clock p x) u = F.axis (rawPole A p F.ray x) u j := by
  unfold poleAxis axis
  split <;> simp [BiTerm.eval_vertical,BiTerm.eval_mul _ hx hu,eval_pole,BiTerm.eval_const]

theorem eval_leading :
    (F.leadingRatio A).eval p (A.clock p x) u =
      F.centerTerm (rawNum A p F.ray x) u / F.baseDen (A.bare p x (.leading F.degree)) (rawPole A p F.ray x) u := by
  simp [leadingRatio,leadingDen,BiTerm.eval_mul _ hx hu,BiTerm.eval_div _ hx hu,BiTerm.eval_prod _ hx hu,
    BiTerm.eval_ofTerm,BiTerm.eval_const,eval_axis _ _ _ hx hu,eval_num,centerTerm,baseDen,Label.bare]

omit hx hu

def physical (x u : ℝ) :=
  F.packet (A.unit p x) (rawNum A p F.ray x) (rawPole A p F.ray x) u

theorem physical_eq (hx : 0 < A.clock p x) (hu : 0 < u) :
    F.physical A p x u =
      (A.unit p x,fun j => (F.correction A j).eval p (A.clock p x) u,
        fun j => (F.poleRatio A j).eval p (A.clock p x) u) := by
  simp [physical,packet,eval_correction _ _ _ hx hu,eval_ratio _ _ _ hx hu]

end Hilbert16.Interior.Poles.Choice

