module

public import Hilbert16.Insertion.Surface
public import Hilbert16.Insertion.VectorRecords

@[expose] public section

/-! The derivative of a cleared numerator at a graph zero is
the denominator times the derivative of the original field. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

structure Equation (v : View B S X L U) (F : X.box.Scalar) where
  num : v.W.Inputs → ℝ
  den : v.W.Inputs → ℝ
  nh : num ∈ v.W.ring S
  dh : den ∈ v.W.ring S
  vis : Divisor X.chart L (den ∘ v.p)
  eq : num ∘ v.p =ᶠ[X.box.nearby] F * (den ∘ v.p)

namespace Equation
theorem exists_eq (h : Cleared (D := X.chart) (v.W.ring S) L v.p F) : Nonempty (v.Equation F) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := h
  refine ⟨a,b,ha,hb,hd,?_⟩
  filter_upwards [hd.nonzero,he] with z hz he
  rw [Pi.mul_apply,he]
  exact (div_mul_cancel₀ _ hz).symm

variable (e : v.Equation F)

include e in
theorem clears : Cleared (D := X.chart) (v.W.ring S) L v.p F := by
  refine ⟨_,e.nh,_,e.dh,e.vis,?_⟩
  filter_upwards [e.eq,e.vis.nonzero] with z hz hn
  exact (eq_div_iff hn).mpr hz.symm

def row (z : X.points) : v.W.Ord →L[ℝ] ℝ :=
  (fderiv ℝ e.num (v.p z)).comp (ContinuousLinearMap.inr ℝ _ _)

theorem row_cleared (u : v.W.Ord) : Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => e.row z u) :=
  Cleared.from_base (R := v.W.ring S) (p := v.p) (D := X.chart) (L := L) (RawTerm.diff e.nh (0,u))

def diagonal (A : X.box.Axis) := (e.den ∘ v.p) * Scales.diff F (0,A.dir)

include hb hs

theorem diagonal_divisor (ht : A.RootGraph F t) : Divisor X.chart L (e.diagonal A) := by
  have ha := ((v.model hb hs).smooth e.clears).filter_mono X.box.ranges_le_nearby
  obtain ⟨c,hc,hu⟩ := ht.derivative_limit ha
  have h := hu.mono_left X.box.ranges_le_nearby
  exact e.vis.mul ⟨JointFactor.of_limit hc h, Floor.visible_of_limit (h.comp X.box.hits) hc,hu.eventually_ne hc⟩

theorem inverse (ht : A.RootGraph F t) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (e.diagonal A)⁻¹ :=
  ((Cleared.from_base e.dh).mul ((v.model hb hs).diff e.clears _)).inv (e.diagonal_divisor hb hs ht)

theorem at_zero (A : X.box.Axis) : ∀ᶠ z in X.box.ranges, F z = 0 →
    e.row z (v.ordinaryD z (0,A.dir)) = e.diagonal A z := by
  let m := v.model hb hs
  have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
  filter_upwards [eventually_bind.mp e.eq,v.tangent,v.goes.eventually hn,
    v.trace.analytic.filter_mono X.box.ranges_le_nearby,(m.smooth e.clears).filter_mono X.box.ranges_le_nearby,
    (m.analytic _ e.dh).filter_mono X.box.ranges_le_nearby] with z he h ha hp hf hg hz
  have hw : fderiv ℝ v.p z (0,A.dir) = (0,v.ordinaryD z (0,A.dir)) :=
    Prod.ext ((h _).1.trans (map_zero _)) rfl
  have ht := EventuallyEq.fderiv_eq (𝕜 := ℝ) he
  rw [fderiv_comp z ha.differentiableAt hp.differentiableAt,fderiv_mul hf.differentiableAt hg.differentiableAt,
    hz,zero_smul,zero_add] at ht
  have hr := congrArg (fun d : X.points →L[ℝ] ℝ => d (0,A.dir)) ht
  rw [ContinuousLinearMap.comp_apply,hw] at hr
  exact hr

end Equation

end View
end Hilbert16.Insertion
