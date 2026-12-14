module

public import Hilbert16.Insertion.Secant
public import Hilbert16.Insertion.Promotion

@[expose] public section

/-! Moving a damped monomial from a derivative centre to an active point. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {G : StateGraph D B} {a : Exponent (D.n+1)}

theorem System.monomial_analytic (D : System α) (a : Exponent (D.n+1)) (q : Space D.f) :
    AnalyticAt ℝ (D.W.monomial a) q := by
  have he : D.W.charge a = fun z => ∑ i, ofLex a i * D.node i.rev z := by
    funext z
    simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have h : AnalyticAt ℝ (D.W.charge a) q := by
    rw [he]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul ((D.spec _).1 q)
  exact h.neg.rexp

theorem System.monomial_slope (ha : 0 < a) (c : Y D.f) :
    Tendsto (fderiv ℝ (D.W.monomial a)) (D.box.free ×ˢ 𝓝 c) (𝓝 0) := by
  have hm : D.W.charge a ∈ D.W.forms := D.W.forms.sum_mem fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i)
  have h := D.damped (p := id) (D.ordered tendsto_id) tendsto_snd hm (D.W.charge_grows ha c) 1
  exact (Vanishes.small (Vanishes.derivative (k := 0) h)).null

theorem StateGraph.monomial_slope (hg : G.Tame) (ha : 0 < a) :
    Tendsto (fderiv ℝ (G.W.monomial a)) B.ranges (𝓝 0) := by
  rw [G.mono]
  exact hg.push.vanish G.goes (Eventually.of_forall fun z => (D.monomial_analytic a z).differentiableAt)
    (System.monomial_slope ha _)

variable (C : A.Contacts F m)

def realize := A.put ∘ C.chart.restore

theorem realize_limit : Tendsto (realize C) (A.rest.ranges ×ˢ 𝓝 0) B.ranges :=
  A.put_limit.comp (tendsto_fst.prodMk C.chart.limit)

theorem realize_slope (h : BoundedSlope B.ranges (pivot C)) : BoundedSlope (A.rest.ranges ×ˢ 𝓝 0) (realize C) := by
  have hh : BoundedSlope (A.rest.ranges ×ˢ 𝓝 A.t) (vertical (A.field F) (m-1)) := by
    rw [← A.jets]
    exact h.comp (BoundedSlope.axis A) A.put_limit
  exact (BoundedSlope.axis A).comp (BoundedSlope.coordinate C.chart hh) (tendsto_fst.prodMk C.chart.limit)

theorem offset (h : BoundedSlope B.ranges (pivot C)) (hg : G.Tame) (ha : 0 < a) :
    Tendsto (fun z => (G.W.monomial a (realize C z) - G.W.monomial a (StateGraph.embed C z.1))/z.2)
      (A.rest.ranges ×ˢ 𝓝 0) (𝓝 0) := by
  have ha' : ∀ᶠ q in B.ranges, DifferentiableAt ℝ (G.W.monomial a) q := by
    rw [G.mono]
    exact G.smooth.mono fun q h => ((D.monomial_analytic _ _).comp h).differentiableAt
  have hs := realize_slope C h
  refine secant (f := G.W.monomial a ∘ realize C) ?_
    (hs.vanish (realize_limit C) ha' (StateGraph.monomial_slope hg ha))
  filter_upwards [hs.diff,(realize_limit C).eventually ha'] with z hz he
  exact he.comp z hz

end Hilbert16.Insertion
