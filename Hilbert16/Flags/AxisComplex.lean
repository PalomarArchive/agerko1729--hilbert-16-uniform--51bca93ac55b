module

public import Hilbert16.Flags.PhysicalInitial

@[expose] public section

/-! Complexification of the affine graph chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Complexify
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def extendArrow (p : E →L[ℝ] F) : ComplexSpace E →L[ℂ] ComplexSpace F :=
  ContinuousLinearMap.pi fun i => extendMap E ((ContinuousLinearMap.proj i).comp ((realCoords F).toContinuousLinearMap.comp p))

@[simp] lemma extendArrow_eq (p : E →L[ℝ] F) (x : E) : extendArrow p (incline E x) = incline F (p x) :=
  funext fun i => extendMap_eq E ((ContinuousLinearMap.proj i).comp ((realCoords F).toContinuousLinearMap.comp p)) x

end Hilbert16.Flags.Complexify

namespace Hilbert16.Elimination.Box.Axis
open Flags.Complexify
variable {B : Box} (A : B.Axis)

def tangent := A.e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ A.E ℝ)

def complexRead (w : ComplexSpace A.E × ℂ) : ComplexSpace B.Y :=
  incline B.Y A.origin + extendArrow A.tangent w.1 + w.2 • incline B.Y A.dir

theorem analytic_complexRead (w : ComplexSpace A.E × ℂ) : AnalyticAt ℂ A.complexRead w :=
  (analyticAt_const.add ((extendArrow A.tangent).analyticAt _ |>.comp analyticAt_fst)).add
    (analyticAt_snd.smul analyticAt_const)

lemma complexRead_eq (u : A.E) (t : ℝ) : A.complexRead (incline A.E u,t) = incline B.Y (A.read (u,t)) := by
  have he : A.read (u,t) = A.origin + A.tangent u + t • A.dir := by
    change A.origin + A.e (u,t) = A.origin + A.e (u,0) + t • A.e (0,1)
    rw [add_assoc,← map_smul,← map_add]
    simp
  rw [he,map_add,map_add,map_smul,complexRead,extendArrow_eq]
  rfl

def complexBase (w : ComplexSpace A.E) := A.complexRead (w,A.t)

theorem analytic_complexBase (w : ComplexSpace A.E) : AnalyticAt ℂ A.complexBase w :=
  (A.analytic_complexRead _).comp (analyticAt_id.prod analyticAt_const)

lemma complexBase_at : A.complexBase (incline A.E A.b) = incline B.Y B.b :=
  (A.complexRead_eq _ _).trans (congrArg _ (A.read_coords _))

end Hilbert16.Elimination.Box.Axis

