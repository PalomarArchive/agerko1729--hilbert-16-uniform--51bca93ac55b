module

public import Hilbert16.Insertion.OrderedFactor

@[expose] public section

/-! At the simple graph zero the derivative of the normalized
numerator has nonzero limit, even on subsequences moving off the hits. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}

variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (d : K.Differential) (w' : K.WidthRules) (e : v.Equation F)
    (hf : F ∈ K.algebra X.chart) (he : e.den ∘ v.p ∈ K.algebra X.chart)

include hb hs d w' hf he in
theorem Equation.regular (ht : A.RootGraph F t) {z : ℕ → A.rest.X × A.rest.Y}
    (hz : Tendsto z atTop A.rest.ranges) (h : v.Arrives N (A.plan t ∘ z)) :
    ∃ a : Exponent X.chart.n, 0 ≤ a ∧ N.Visible (v.W.factor a ∘ v.p ∘ A.plan t ∘ z) ∧
      (Split.of A).Regular z ((e.num / v.W.factor a) ∘ v.p) t := by
  obtain ⟨a,ha,⟨c,hc,hg⟩,hg',hv⟩ := e.normalizer hb hs d w' he
  let g := X.graph.W.normalize a (e.den ∘ v.p)
  have hv' := h.visible _ (RawTerm.input (.inr ⟨a,ha,rfl⟩)) hv
  have hk : Core X.box.ranges F := d.core w' (.intro X.graph X.good hf) (bounded_of_limit ht.base)
  have hr := solves_at ht hk.analytic hz
  obtain ⟨b,hb,hj⟩ := hr.slope
  have he' : (Split.of A).Regular z (F*g) t := by
    refine ⟨⟨A.t,ht.limit.comp hz⟩,hr.root,?_,(hk.smul hg').refine h.limit,c*b,mul_ne_zero hc hb,?_⟩
    · filter_upwards [hr.eqn] with i hi
      filter_upwards [hi] with p hp
      exact mul_eq_zero_of_left hp _
    refine ((hg.comp h.limit).mul hj).congr' ?_
    filter_upwards [hr.eqn,hr.field,h.limit.eventually hg'.analytic] with i hz hf hg
    have he : F (A.plan t (z i)) = 0 := hz.eq_of_nhds
    change g (A.plan t (z i)) * fderiv ℝ F (A.plan t (z i)) (0,A.dir) = fderiv ℝ (F*g) (A.plan t (z i)) (0,A.dir)
    change AnalyticAt ℝ g (A.plan t (z i)) at hg
    rw [fderiv_mul hf.differentiableAt hg.differentiableAt,he,zero_smul,zero_add]; rfl
  exact ⟨a,ha,hv',he'.congr (h.limit.eventually (eventually_bind.mp (e.quotient a).symm))⟩

end View

end Hilbert16.Insertion
