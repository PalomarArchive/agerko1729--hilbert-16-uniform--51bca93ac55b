module

public import Hilbert16.Interior.LinkDisplaced

@[expose] public section

/-! # Complex extension of vector-valued real linear arguments -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]

def cx (p : X →L[ℝ] Y) : ComplexSpace X →L[ℂ] Y :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (p ((realCoords X).symm (Pi.single i 1)))

theorem cx_eq (p : X →L[ℝ] Y) (u : X) : cx p (incline X u) = p u := by
  unfold cx
  rw [sum_apply]
  let A := p.comp (realCoords X).symm.toContinuousLinearMap
  have h : p u = A (realCoords X u) := by simp [A]
  rw [h]
  nth_rw 1 [← sum_basis (realCoords X u)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  refine (IsScalarTower.algebraMap_smul ℂ (realCoords X u i) (A (Pi.single i 1))).trans ?_
  congr!

variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {f : C.box.Scalar} (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)

def extra (x : Ordinary C X) : ℂ :=
  extendMap C.box.Y H.u x.1 + H.c + extendMap X v x.2

theorem analytic_extra (x : Ordinary C X) : AnalyticAt ℂ (extra H v) x :=
  ((((extendMap C.box.Y H.u).analyticAt _).comp analyticAt_fst).add analyticAt_const).add
    (((extendMap X v).analyticAt _).comp analyticAt_snd)

def action (x : FramePoint C X) : ℂ :=
  H.a H.r*x.1 H.r + ((∑ j ∈ Finset.Iio H.r,(H.a j:ℂ)*x.1 j) + extra H v x.2)

theorem action_eq (w : C.box.X × C.box.Y) (u : X) :
    action H v (eval C w u) = (↑(f w + v u):ℂ) := by
  rw [point,H.equal]
  simp only [action,extra,extendMap_eq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,add_assoc]

theorem analytic_tags (i) (x : Ordinary C X) : AnalyticAt ℂ (tags C X i) x :=
  ((System.start C).analytic_complexBG i _).comp analyticAt_fst

end Hilbert16.Interior.Links
