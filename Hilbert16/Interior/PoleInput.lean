module

public import Hilbert16.Interior.PoleSpeed
public import Hilbert16.Connectors.Expansion

@[expose] public section

/-! # Vertical specialization of planar polynomial systems -/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {α X : Type} {m : ℕ}

def specialize (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) : ℂ :=
  ∑ i : Fin (m+1), ↑(a (i,j)*x^i.val)

def partialX (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) : ℂ :=
  ∑ i : Fin (m+1), ↑(a (i,j)*i.val*x^(i.val-1))

theorem specialized (a : Connector.Coeff m) (x y : ℝ) :
    poly (specialize a x) y = Connector.val a (x,y) := by
  simp only [poly,specialize,Finset.sum_mul,Connector.val,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [Finset.sum_comm]

theorem analytic_specialize (a : Connector.Coeff m) (x : ℝ) : AnalyticAt ℝ (specialize a) x := by
  refine AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_id.pow _))

theorem derivative_specialize (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) :
    HasDerivAt (fun t => specialize a t j) (partialX a x j) x := by
  unfold specialize partialX
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt x (((hasDerivAt_id x).pow i.val).const_mul (a (i,j)))
  simpa [Function.comp_def,mul_assoc] using h

theorem monomial_mem (F : Setting α X) (a : α → ℝ) (i : ℕ) :
    (fun x => (↑(a (F.parameter x)*F.variableAt x^i):ℂ)) ∈ ring F := by
  have h := (ring F).mul_mem (parameter_mem F (fun p => (a p:ℂ))) ((ring F).pow_mem (variable_mem F) i)
  exact congr_mem h (.of_forall fun _ => by simp)

theorem specialize_mem (F : Setting α X) (a : α → Connector.Coeff m) (j : Fin (m+1)) :
    (fun x => specialize (a (F.parameter x)) (F.variableAt x) j) ∈ ring F := by
  have h := (ring F).sum_mem (t := Finset.univ) fun (i : Fin (m+1)) _ =>
    monomial_mem F (fun p => a p (i,j)) i.val
  exact congr_mem h (.of_forall fun _ => by simp [specialize,Finset.sum_apply])

theorem partial_mem (F : Setting α X) (a : α → Connector.Coeff m) (j : Fin (m+1)) :
    (fun x => partialX (a (F.parameter x)) (F.variableAt x) j) ∈ ring F := by
  have h := (ring F).sum_mem (t := Finset.univ) fun (i : Fin (m+1)) _ =>
    monomial_mem F (fun p => a p (i,j)*i.val) (i.val-1)
  exact congr_mem h (.of_forall fun _ => by simp [partialX,Finset.sum_apply])

theorem denominator (a : α → Connector.Coeff m) :
    AlgebraicData (fun p x u => u = specialize (a p) x) :=
  fun {_} F _ h i => congr_mem (specialize_mem F a i) (h.mono fun _ h => (congrFun h i).symm)

def Vertical (a : Connector.Coeff m) := ∀ x y, Connector.val a (x,y) = 0

theorem vertical {a : Connector.Coeff m} {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (h : ∀ x ∈ I, specialize a x = 0) : Vertical a := by
  obtain ⟨x,hx⟩ := hn
  have ha : AnalyticOnNhd ℝ (specialize a) univ := fun x _ => analytic_specialize a x
  have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ x) ((ho.eventually_mem hx).mono fun y hy => h y hy)
  intro x y
  have hh := specialized a x y
  rw [he (mem_univ x)] at hh
  simpa [poly] using hh.symm

theorem nonvertical {P : Dulac.Poly} (h : P ≠ 0) {a : Connector.Coeff m}
    (ha : ∀ z, Connector.val a z = Dulac.eval P z) : ¬ Vertical a := by
  intro hv
  apply h
  refine MvPolynomial.funext fun z => ?_
  have he : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
  rw [he]
  simpa [Dulac.eval] using ((ha (z 0,z 1)).symm.trans (hv _ _))

end Hilbert16.Interior.Poles

