module

public import Hilbert16.Insertion.SurfaceEquation

@[expose] public section

/-! A regular derivative solve appends one row. Subtract
the old row contribution and divide by the new pivot. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

namespace Surface
variable (s : v.Surface) (e : v.Equation F) (A : X.box.Axis)

def supplement (z : X.points) : s.E × ℝ →L[ℝ] v.W.Ord :=
  let j := (s.J z).comp (ContinuousLinearMap.fst ℝ s.E ℝ)
  j + ((e.diagonal A z)⁻¹ • (ContinuousLinearMap.snd ℝ s.E ℝ - (e.row z).comp j)).smulRight
    (v.ordinaryD z (0,A.dir))

theorem supplement_eq (z : X.points) (u : s.E × ℝ) :
    s.supplement e A z u = s.J z u.1 +
      ((e.diagonal A z)⁻¹ * (u.2 - e.row z (s.J z u.1))) • v.ordinaryD z (0,A.dir) := rfl

variable {A} {r : A.rest.Scalar} (ht : A.RootGraph F r)
include ht hb hs

theorem supplement_cleared (a : v.W.Ord →L[ℝ] ℝ) (u : s.E × ℝ) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (s.supplement e A z u)) := by
  have h := Cleared.contract (D := X.chart) (p := v.p) (R := v.W.ring S) (L := L) (A := e.row) (f := fun z => s.J z u.1) e.row_cleared (fun a => s.cleared a u.1)
  have hi := e.inverse hb hs ht
  have hk := Cleared.from_base (p := v.p) (D := X.chart) (L := L) (R := v.W.ring S) (RawTerm.const u.2)
  have hm := ((hi.mul (hk.add h.neg)).mul (v.ordinary_cleared a (0,A.dir)))
  refine ((s.cleared a u.1).add hm).congr (Eventually.of_forall fun z => ?_)
  dsimp only [comp_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
  rw [supplement_eq,map_add,map_smul,smul_eq_mul,sub_eq_add_neg]

theorem supplement_spec : ∀ᶠ z in X.box.ranges, F z = 0 → ∀ u : s.E × ℝ,
    (A.e.symm (v.recover (s.supplement e A z u))).1 = 0 ∧
      fderiv ℝ s.F (v.p z) (0,s.supplement e A z u) = u.1 ∧ e.row z (s.supplement e A z u) = u.2 := by
  have hn := (e.diagonal_divisor hb hs ht).nonzero.filter_mono X.box.ranges_le_nearby
  filter_upwards [s.tangent,v.tangent,s.flat,e.at_zero hb hs A,hn] with z hj hc hf he hn hz u
  obtain ⟨h₁,h₂⟩ := hj u.1
  let d := v.ordinaryD z (0,A.dir)
  have hu : fderiv ℝ v.p z (0,A.dir) = (0,d) := Prod.ext ((hc _).1.trans (map_zero _)) rfl
  have hd : v.recover d = A.dir := (hc _).2
  have hf' : fderiv ℝ s.F (v.p z) (0,d) = 0 := by rw [← hu]; exact hf _
  let b := (e.diagonal A z)⁻¹ * (u.2 - e.row z (s.J z u.1))
  have hw : s.supplement e A z u = s.J z u.1 + b • d := rfl
  rw [hw]
  refine ⟨?_,?_,?_⟩
  · simp only [map_add,map_smul,h₁,hd,zero_add,Axis.dir,ContinuousLinearEquiv.symm_apply_apply,Prod.smul_fst,smul_zero]
  · have hh : ((0:Insertion.X X.system.f),s.J z u.1 + b • d) = (0,s.J z u.1) + b • (0,d) := by simp
    rw [hh,map_add,map_smul,h₂,hf',smul_zero,add_zero]
  rw [map_add,map_smul,smul_eq_mul,show e.row z d = _ from he hz]
  dsimp only [b]
  field_simp
  ring

end Surface

end View
end Hilbert16.Insertion
