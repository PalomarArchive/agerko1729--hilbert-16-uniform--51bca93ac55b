module

public import Hilbert16.Insertion.Ordered

@[expose] public section

/-! Normalize a raw numerator by a pure monomial. The signed
denominator divided by this monomial has bounded mixed jets. -/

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

theorem factor_eq (v : View B S X L U) (a : Exponent X.chart.n) :
    v.W.factor a ∘ v.p =ᶠ[X.box.nearby] X.graph.W.monomial a := by
  rw [X.graph.mono]
  exact v.agree.fun_comp _

include hb hs he d w' in
theorem Equation.normalizer :
    ∃ a : Exponent X.chart.n, 0 ≤ a ∧ (∃ c : ℝ, c ≠ 0 ∧
      Tendsto (X.graph.W.normalize a (e.den ∘ v.p)) X.box.ranges (𝓝 c)) ∧
      Core X.box.ranges (X.graph.W.normalize a (e.den ∘ v.p)) ∧
      Divisor X.chart L (v.W.factor a ∘ v.p) := by
  obtain ⟨a,c,hc,ht⟩ := e.vis.joint
  let g := X.graph.W.normalize a (e.den ∘ v.p)
  have hg := d.core w' ((GraphRules.Signed.intro X.graph X.good he).normalize a) (bounded_of_limit ht)
  have ha : 0 ≤ a := by
    by_contra! hn
    have ht' := tendsto_inv_atTop_zero.comp (X.graph.W.large hn X.box.b)
    obtain ⟨b,hh⟩ := (RawTerm.core e.dh (v.W.core hb hs v.c)).value
    have hd : Tendsto g X.box.ranges (𝓝 0) := by
      change Tendsto ((e.den ∘ v.p) / X.graph.W.monomial a) _ _
      rw [div_eq_inv_mul]
      exact ht'.zero_mul_isBoundedUnder_le ⟨b,v.goes.eventually hh⟩
    exact hc (tendsto_nhds_unique (ht.comp X.box.hits) (hd.comp X.box.hits))
  have hv : L.Visible (X.chart.values (X.graph.W.monomial a)) := by
    have hi : Tendsto (g ∘ X.box.atHit) atTop (𝓝 c) := ht.comp X.box.hits
    have hl := (Floor.visible_of_limit (D := L) (hi.inv₀ hc) (inv_ne_zero hc)).mul e.vis.visible
    refine hl.congr ?_
    filter_upwards [e.vis.visible.nonzero] with i hi
    change (_ / _)⁻¹ * e.den (v.p (X.box.atHit i)) = _
    rw [inv_div]
    exact div_mul_cancel₀ _ hi
  exact ⟨a,ha,⟨c,hc,ht⟩,hg,(Divisor.weight a hv).congr (v.factor_eq a).symm⟩

theorem Equation.quotient (a : Exponent X.chart.n) :
    (e.num / v.W.factor a) ∘ v.p =ᶠ[X.box.nearby] F * (X.graph.W.normalize a (e.den ∘ v.p)) := by
  filter_upwards [e.eq,v.factor_eq a] with z hz he
  change (e.num ∘ v.p) z / (v.W.factor a ∘ v.p) z = _
  rw [hz,he,Pi.mul_apply,mul_div_assoc]
  rfl

end View

end Hilbert16.Insertion
