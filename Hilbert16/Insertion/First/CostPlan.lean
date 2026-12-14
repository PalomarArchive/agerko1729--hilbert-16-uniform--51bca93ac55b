module

public import Hilbert16.Insertion.First.Execution

@[expose] public section

/-! Fix both the normalization cost and the required input
accuracy independently of the later activation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)

variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    {e : Exponent (B.system.n+1)}
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ))

include hτ hv in
theorem arrives : v.Arrives N (B.box.atHit ∘ τ) :=
  ⟨B.box.hits.comp hτ,fun _ _ he => (he.visible.pull hτ).transfer hv⟩

include hτ in
theorem interval (hp : 0 ≤ e) (he : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    ∃ q, IntervalPower N q (v.W.factor e ∘ input v ∘ τ) := by
  have hh : v.W.factor e ∘ v.p =ᶠ[B.box.nearby] B.chart.W.monomial e := by
    rw [B.graph.mono]
    exact v.agree.fun_comp _
  exact Workspace.factor_cost ((input_goes v).comp hτ) hp
    (he.congr ((hh.symm.filter_mono B.box.ranges_le_nearby).comp_tendsto (B.box.hits.comp hτ)))

include d w a hτ hv in
theorem costs (hs : s.Ordered) (hp : 0 ≤ e) (he : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    ∃ (q : ℕ) (b c : ℝ), IntervalPower N q (v.W.factor e ∘ input v ∘ τ) ∧
      (↑(q*m) : ℝ) < b ∧ b ≤ c ∧ v.W.Executable s.F N v.states (B.native ∘ B.box.atHit ∘ τ) b c := by
  obtain ⟨q,hq⟩ := interval (v := v) hτ hp he
  let b := (↑(q*m) : ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  have hx := arrives (v := v) hτ hv
  have ht := (v.states_eq.symm.filter_mono B.box.ranges_le_nearby).comp_tendsto hx.limit
  obtain ⟨c,hc,hg⟩ := (hs hx).run w d a ((v.goes.comp hx.limit).congr' ht) hb
  exact ⟨q,b,c,hq,lt_add_one _,hc,hg⟩

end Hilbert16.Insertion.Vertex.Centre.Placement

