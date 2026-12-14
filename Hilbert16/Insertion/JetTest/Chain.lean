module

public import Hilbert16.Insertion.JetTest.Error
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

/-! Composition of the absolute-time coefficients with the inverse
derivative coordinate on the actual projected chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
open Implicit Flags TrialSegment
variable {U : ℕ → ℝ}

def absolute (j : ℕ) (z : D.X × D.Y) := C.coeff (R.forward z).1 j / R.width z^(m-j)
def correction (j : ℕ) (z : D.X × D.Y) := R.width z^(j-1) * vertical C.chart.box.root j (axis R z)

lemma powers {j : ℕ} (p : OrderedFinpartition j) (a : ℝ) :
    (∏ i,a^(p.partSize i-1)) * a^p.length = a^j := by
  have hh := p.prod_sigma_eq_prod (fun _ => a)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [← hh,show a^p.length=∏ _i : Fin p.length,a by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_succ,Nat.sub_add_cancel (p.partSize_pos i)]

lemma pay {j : ℕ} (p : OrderedFinpartition j) (hj : j≤m) {a : ℝ} (ha : a≠0) (v : ℝ) (w : Fin p.length → ℝ) :
    (v * ∏ i,w i) / a^(m-j) = (v / a^(m-p.length)) * ∏ i, (a^(p.partSize i-1)*w i) := by
  have hh : a^(m-p.length)=a^(m-j)*(∏ i,a^(p.partSize i-1)) := by
    apply mul_right_cancel₀ (pow_ne_zero p.length ha)
    rw [← pow_add,Nat.sub_add_cancel (p.length_le.trans hj),mul_assoc,powers,← pow_add,Nat.sub_add_cancel hj]
  have hk : (∏ i,a^(p.partSize i-1))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ha
  rw [Finset.prod_mul_distrib,hh]; field_simp

def expression (j : ℕ) (z : D.X × D.Y) :=
  ∑ p : OrderedFinpartition j,absolute R p.length z * ∏ i,correction R (p.partSize i) z

namespace Regular
variable {R} (h : Regular R U)
include h
variable (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
include hk hf

theorem chain {j : ℕ} (hj : j≤m) : Germ D (divided R j) (expression R j) := by
  filter_upwards [h.within hk hf,R.unit] with i hi hu
  filter_upwards [hi,hu] with z hz hw
  let p := (R.forward z).1
  let f := fun t => A.field F (p,t)
  let g := fun t => C.chart.box.root (p,t)
  have ha : AnalyticAt ℝ g 0 := (C.chart.box.analytic_root _ hz.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hb : AnalyticAt ℝ f (g 0) := (hz.2.2.comp_of_eq (A.analytic (p,g 0)) rfl).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
  have hh := iteratedDeriv_comp_eq_sum_orderedFinpartition (i:=j) hb.contDiffAt ha.contDiffAt le_rfl
  have hc : iteratedDeriv j (f ∘ g) 0 = iterate C F j (StateGraph.embed C p) := by
    change vertical (F ∘ realize C) j (axis R z) = _
    rw [tower (hz.2.2.comp (realize_analytic C hz.1)),derivative_tower C j hz.1 hz.2.1 hz.2.2]; rfl
  change iterate C F j (StateGraph.embed C p) / _ = _
  rw [← hc,hh,Finset.sum_div]
  exact Finset.sum_congr rfl (fun c _ => pay c hj hw _ _)

end Regular
end Hilbert16.Insertion.JetTest

