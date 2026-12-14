module

public import Hilbert16.Insertion.JetTest.Chain

@[expose] public section

/-! The linear inverse coefficient is the reciprocal of the
top derivative. All higher scaled inverse coefficients have
vanishing ordinary jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

lemma top_limit : Tendsto (absolute R m ∘ D.atHit) atTop (𝓝 C.g) := by
  have he := C.top.comp ((large R).prodMk (C.base_limit.comp (large R)))
  refine he.congr' (.of_forall fun i => ?_)
  simp only [comp_apply,absolute,tsub_self,pow_zero,div_one]; rfl

lemma top_eq (p : B.X × A.E) (h : DifferentiableAt ℝ (pivot C) (StateGraph.embed C p)) :
    jacobian C (StateGraph.embed C p) = C.coeff p m := by
  rw [jacobian,← Scales.jet_one_eq_diff h]
  have he := congrFun (A.jets (F:=pivot C) 1) (p,C.base p)
  change Scales.jet (pivot C) 1 A.dir (StateGraph.embed C p) = _ at he
  rw [he,show A.field (pivot C)=vertical (A.field F) (m-1) from A.jets _]
  change iteratedDeriv 1 (iteratedDeriv (m-1) (fun t => A.field F (p,t))) (C.base p) = _
  rw [iteratedDeriv_one,← iteratedDeriv_succ,show m-1+1=m by have := C.order; omega]; rfl

namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C))
include hk

lemma first (hf : Core B.ranges F) : Germ D (correction R 1) (absolute R m)⁻¹ := by
  filter_upwards [h.within hk hf] with i hi
  filter_upwards [hi] with z hz
  have he := jacobian_inverse C hz.1 hz.2.1.differentiableAt
  have hh := top_eq (C:=C) (R.forward z).1 hz.2.1.differentiableAt
  change jacobian C (realize C (axis R z)) = _ at hh
  rw [hh] at he
  simp only [correction,absolute,Pi.inv_apply,tsub_self,pow_zero,one_mul,div_one]
  rw [show vertical C.chart.box.root 1 (axis R z) =
      fderiv ℝ C.chart.box.root (axis R z) (0,1) by
        simpa using vertical_succ (m:=0) (by rw [vertical_zero]; exact (C.chart.box.analytic_root _ hz.1).differentiableAt)]
  exact eq_inv_of_mul_eq_one_left he

omit h in
lemma root_core : Core (A.rest.ranges ×ˢ 𝓝 0) C.chart.box.root := by
  apply Core.coordinate C.chart
  rw [← A.jets]
  exact hk.put

lemma vertical_rate (j : ℕ) : Rates atTop U D.atHit 0 (vertical C.chart.box.root j ∘ axis R) := by
  let S := reverse C.chart.box.root
  have hp : Germ D (S.derivative j ∘ axis R) (vertical C.chart.box.root j ∘ axis R) := by
    filter_upwards [h.centre,(axis_limit R).eventually (root_core hk).analytic] with i hi ha
    exact (hi.continuousAt.eventually ha.eventually_analyticAt).mono fun _ he => (tower he j).symm
  intro k
  exact (rate_comp h.time h.base.near (h.base.speed k) (Core.tower (S:=S) (root_core hk) (axis_limit R) h.time j)).congr hp

lemma higher {j : ℕ} (hj : 1<j) : D.JetZero (correction R j) := by
  refine jet_decay h.time (show 0 < (↑(j-1):ℝ) by exact_mod_cast (show 0<j-1 by omega)) (fun k => ?_)
  have he := (Reexpansion.power h.time (h.size k) (j-1)).bilin (h.vertical_rate hk j k) h.time
    (ContinuousLinearMap.mul ℝ ℝ)
  rw [mul_one,add_zero] at he
  exact he

lemma smooth_correction (j : ℕ) : Smooth D (correction R j) := by
  filter_upwards [h.smooth,h.centre,(axis_limit R).eventually (root_core hk).analytic] with i hi ha hw
  exact (hi.pow _).mul ((analytic_vertical hw j).comp_of_eq ha rfl)

end Regular
end Hilbert16.Insertion.JetTest

