module

public import Hilbert16.Continuation.Differential
public import Hilbert16.Elimination.Branch
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Implicit graph equations and independent matrix coordinates

Retain the inverse of the state Jacobian as an independent
coordinate. The differential of the whole augmented graph, and
hence every fixed derivative, is polynomial in the new variables
and in the jets of the defining equation. No estimate on the
determinant at a limit point is needed.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : P × E → E} {s : P → E} {U : Set P} {W : Set (P × E)}

/-- Partial derivatives at independent arguments. -/
def ds (F : P × E → E) (x : P × E) := (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ P E)
def dp (F : P × E → E) (x : P × E) := (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ P E)

/-- A regular analytic determination. -/
structure Sheet (U : Set P) (W : Set (P × E)) (F : P × E → E) (s : P → E) : Prop where
  openSet : IsOpen U
  analytic : AnalyticOnNhd ℝ F W
  graph : ∀ p ∈ U, (p,s p) ∈ W
  branch : AnalyticOnNhd ℝ s U
  solves : ∀ p ∈ U, F (p,s p) = 0
  regular : ∀ p ∈ U, IsUnit (ds F (p,s p))

namespace Sheet

abbrev Space (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (P × E) × (E →L[ℝ] E)

def lift (F : P × E → E) (s : P → E) (p : P) : Space P E :=
  ((p,s p),Ring.inverse (ds F (p,s p)))

def velocity (F : P × E → E) (x : Space P E) : P →L[ℝ] P × E :=
  (ContinuousLinearMap.id ℝ P).prod (-(x.2.comp (dp F x.1)))

variable (L : Sheet U W F s)

theorem poly_ds : JetPoly F (ContinuousLinearMap.id ℝ _) (ds F) :=
  (JetPoly.leaf Jet.base.next).clmComp (.const _)

theorem poly_dp : JetPoly F (ContinuousLinearMap.id ℝ _) (dp F) :=
  (JetPoly.leaf Jet.base.next).clmComp (.const _)

theorem poly_velocity : JetPoly F (ContinuousLinearMap.fst ℝ _ _) (velocity F) :=
  (JetPoly.const _).clmProd
    ((JetPoly.linear (ContinuousLinearMap.snd ℝ (P × E) (E →L[ℝ] E)) .var).clmComp (poly_dp.pull (ContinuousLinearMap.fst ℝ (P × E) (E →L[ℝ] E)))).neg

include L in
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem graph_derivative {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun x => (x,s x)) (velocity F (lift F s p)) p := by
  have h := (hasFDerivAt_id p).prodMk (L.branch p hp).differentiableAt.hasFDerivAt
  have hh := (L.analytic _ (L.graph p hp)).differentiableAt.hasFDerivAt.comp p h
  have hz : (fun _ => (0:E)) =ᶠ[𝓝 p] F ∘ (fun x => (x,s x)) :=
    (L.openSet.eventually_mem hp).mono fun v hv => (L.solves v hv).symm
  have he := (hh.congr_of_eventuallyEq hz).unique (hasFDerivAt_const (0:E) p)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext rfl ?_)
  let A := ds F (p,s p)
  let B := Ring.inverse A
  have hA : Function.LeftInverse B A := fun u =>
    congrArg (fun Q : E →L[ℝ] E => Q u) (Ring.inverse_mul_cancel _ (L.regular p hp))
  have hv := congrArg (fun q : P →L[ℝ] E => q v) he
  change fderiv ℝ F (p,s p) (v,fderiv ℝ s p v) = 0 at hv
  rw [show (v,fderiv ℝ s p v) = (v,0) + (0,fderiv ℝ s p v) by simp,map_add] at hv
  change dp F (p,s p) v + A (fderiv ℝ s p v) = 0 at hv
  change fderiv ℝ s p v = - B (dp F (p,s p) v)
  rw [← map_neg,← eq_neg_of_add_eq_zero_right hv,hA]

private theorem derivative_inverse (A : E →L[ℝ] E) (ha : IsUnit A) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (Ring.inverse A) (Ring.inverse A)) A := by
  obtain ⟨a,rfl⟩ := ha
  rw [Ring.inverse_unit]
  exact hasFDerivAt_ringInverse a

include L in
theorem differential :
    DifferentialLift U (lift F s) (ContinuousLinearMap.fst ℝ _ _) F W := by
  refine ⟨L.openSet,L.graph,L.analytic,?_⟩
  let π := ContinuousLinearMap.fst ℝ (P × E) (E →L[ℝ] E)
  have hB : JetPoly F π (fun z => z.2) :=
    JetPoly.linear (ContinuousLinearMap.snd ℝ (P × E) (E →L[ℝ] E)) JetPoly.var
  obtain ⟨d,hd,hd'⟩ := poly_ds.derivative L.analytic
  have hD : JetPoly F π (velocity F) := poly_velocity
  have hj := (JetPoly.bilin (T := (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))
    (ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)) hB hB).neg
  refine ⟨_,hD.clmProd (hj.clmComp ((hd.pull π).clmComp hD)),fun p hp => ?_⟩
  have he := L.graph_derivative hp
  have hd₁ : HasFDerivAt (ds F) (d (p,s p)) (p,s p) := hd' (p,s p) (L.graph p hp)
  have hd₂ := hd₁.comp p he
  have hi := derivative_inverse (ds F (p,s p)) (L.regular p hp)
  have hd₃ := hi.comp p hd₂
  exact he.prodMk hd₃

end Sheet

theorem Elimination.RootBox.sheet {A : E →L[ℝ] E} {x : E} {r : ℝ}
    (B : Elimination.RootBox U F A x r) :
    Sheet U (U ×ˢ Metric.closedBall x r) F B.root := by
  have hm (p) (hp : p ∈ U) := Metric.ball_subset_closedBall (B.spec hp).1
  refine ⟨B.openSet,fun v hv => B.analytic _ hv.1 _ hv.2,
    fun p hp => ⟨hp,hm p hp⟩,B.analytic_root,fun _ hp => (B.spec hp).2,fun p hp => ?_⟩
  have he : fderiv ℝ (fun y => F (p,y)) (B.root p) = ds F (p,B.root p) :=
    ((B.analytic _ hp _ (hm _ hp)).differentiableAt.hasFDerivAt.comp
      (B.root p) (hasFDerivAt_prodMk_right p _)).fderiv
  obtain ⟨e,he'⟩ := (B.localNewton _ hp).regular (hm _ hp)
  exact ⟨e.toUnit,he'.trans he⟩

end Hilbert16
