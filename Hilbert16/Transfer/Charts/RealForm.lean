module

public import Hilbert16.Flags.Complexify
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Real parameter spaces embedded as real forms of complex
parameter spaces. Products retain their original coordinates. -/

noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']

structure RealForm (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] where
  toC : X →L[ℝ] Y
  re : Y →L[ℝ] X
  left : ∀ x, re (toC x)=x
  other : ∀ x, re (Complex.I • toC x)=0
  split : ∀ y, ∃ x, y=toC (re y)+Complex.I • toC x

namespace RealForm
variable (D : RealForm X Y)

def scalar : RealForm ℝ ℂ :=
  ⟨Complex.ofRealCLM,Complex.reCLM,fun _ => rfl,by simp,fun z => ⟨z.im,by apply Complex.ext <;> simp⟩⟩

def prod (E : RealForm X' Y') : RealForm (X × X') (Y × Y') where
  toC := D.toC.prodMap E.toC
  re := D.re.prodMap E.re
  left x := Prod.ext (D.left x.1) (E.left x.2)
  other x := Prod.ext (D.other x.1) (E.other x.2)
  split y := by
    obtain ⟨x,hx⟩ := D.split y.1
    obtain ⟨x',hx'⟩ := E.split y.2
    exact ⟨(x,x'),Prod.ext hx hx'⟩

def pi (I : Type) [Fintype I] : RealForm (I → X) (I → Y) where
  toC := ContinuousLinearMap.pi fun i => D.toC.comp (ContinuousLinearMap.proj i)
  re := ContinuousLinearMap.pi fun i => D.re.comp (ContinuousLinearMap.proj i)
  left x := funext fun i => D.left (x i)
  other x := funext fun i => D.other (x i)
  split y := by
    choose x hx using fun i => D.split (y i)
    exact ⟨x,funext hx⟩

def pull (a : X' ≃L[ℝ] X) : RealForm X' Y where
  toC := D.toC.comp a.toContinuousLinearMap
  re := a.symm.toContinuousLinearMap.comp D.re
  left x := by simp [D.left]
  other x := by simp [D.other]
  split y := by
    obtain ⟨x,hx⟩ := D.split y
    exact ⟨a.symm x,by simpa using hx⟩

def extend (g : X →L[ℝ] ℝ) : Y →L[ℂ] ℂ := StrongDual.extendRCLike (g.comp D.re)
lemma extend_eq (g : X →L[ℝ] ℝ) (x : X) : D.extend g (D.toC x)=g x := by
  change (g (D.re (D.toC x)):ℂ) - Complex.I * g (D.re (Complex.I • D.toC x))=_
  simp [D.left,D.other]

variable [FiniteDimensional ℝ X]
def basis (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv

def canonical (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  (scalar.pi _).pull (basis X)

theorem exists_local {F : X → ℝ} {x : X} (hf : AnalyticAt ℝ F x) :
    ∃ G : Y → ℂ, AnalyticAt ℂ G (D.toC x) ∧ ∀ᶠ y in 𝓝 x, G (D.toC y) = F y := by
  let a := basis X
  let A : Y →L[ℂ] (Fin (Module.finrank ℝ X) → ℂ) :=
    ContinuousLinearMap.pi fun i => D.extend ((ContinuousLinearMap.proj i).comp a.toContinuousLinearMap)
  have he (x) : A (D.toC x)=Complexify.lift (a x) := funext fun _ => D.extend_eq _ _
  obtain ⟨G,hG,hh⟩ := Complexify.exists_local (hf.comp_of_eq (a.symm.analyticAt (a x)) (a.symm_apply_apply x))
  refine ⟨G ∘ A,hG.comp_of_eq (A.analyticAt _) (he x),?_⟩
  filter_upwards [a.continuous.continuousAt.eventually hh] with y hy
  simpa [he] using hy

end RealForm
end Hilbert16.Transfer

