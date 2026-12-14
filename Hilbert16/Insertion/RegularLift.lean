module

public import Hilbert16.Insertion.GraphSolution
public import Hilbert16.Insertion.Simple

@[expose] public section

/-!
# The regular branch with all calling monomials preserved

The analytic operations on the new graph and the estimates
required of its record are separate conditions.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (clock L)} {A : B.Axis} {F : B.Scalar}

theorem StateGraph.select (G : StateGraph D B) (v : ℕ → ℝ) (L : HitFloor)
    (h : L.r =ᶠ[atTop] fun i => |v i|) :
    ∃ (P : GraphLift G (clock L)) (ε : ℝ), ε ≠ 0 ∧ ∀ᶠ i in atTop, v (P.σ i) = ε * L.r (P.σ i) := by
  obtain ⟨τ,ε,hm,hn,he⟩ := External.signed v
  obtain ⟨R⟩ := D.reanchor G.total ((G.goes.comp B.hits).comp hm.tendsto_atTop)
  let U : Reanchor D (G.push ∘ B.atHit) :=
    ⟨R.total,τ ∘ R.σ,hm.comp R.inc,R.x,R.hit,R.motion,R.decided⟩
  obtain ⟨T⟩ := extension U.shifted (clock L ∘ U.σ)
  let P : GraphLift G (clock L) := ⟨U,T⟩
  refine ⟨P,ε,hn,?_⟩
  filter_upwards [(R.inc.comp T.inc).tendsto_atTop.eventually he,P.inc.tendsto_atTop.eventually h] with i h₁ h₂
  exact h₁.trans (congrArg (ε * ·) h₂.symm)

theorem StateGraph.simple {g : B.Y → ℝ} (hg : G.Tame) (hl : B.Limits F g) (ho : A.Order g 1)
    (hn : ∀ᶠ i in atTop, F (B.atHit i) ≠ 0) (ht : Tendsto (F ∘ B.atHit) atTop (𝓝 0)) :
    ∃ (L : HitFloor) (P : GraphLift G (clock L)), Nonempty (GraphSolution P A F) := by
  let L : HitFloor := ⟨fun i => |F (B.atHit i)|,hn.mono fun _ h => abs_pos.mpr h,
    by simpa only [comp_apply,abs_zero] using ht.abs⟩
  obtain ⟨P,ε,hε,he⟩ := G.select (F ∘ B.atHit) L .rfl
  exact ⟨L,P,P.solution A F hg hl ho hε he⟩

namespace GraphSolution
variable (V : GraphSolution P A F)

def input := fun z => (P.lower A z,V.height z)

theorem large : Tendsto V.input (P.axis A).rest.ranges (A.rest.ranges ×ˢ 𝓝 0) := by
  have h := ((P.width_small (Reexpansion.time L)).comp (ZeroGraph.goes V.C)).const_mul V.ε
  rw [mul_zero] at h
  exact (P.lower_goes A).prodMk h

theorem restores (C : A.Simple F) : ∀ᶠ z in (P.axis A).rest.ranges,
    V.project z = A.put (C.restore (V.input z)) := by
  have ht : Tendsto (fun z => V.C.box.root (z,0)) (P.axis A).rest.ranges (𝓝 A.t) :=
    V.C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  filter_upwards [V.large.eventually C.large,ht.eventually (Metric.closedBall_mem_nhds _ C.pos),V.same] with z hz hb he
  have hh : A.field F (P.lower A z,V.C.box.root (z,0)) = V.height z := he.self_of_nhds
  exact congrArg A.put (C.recover hz hb hh).symm

def simpleLift (C : A.Simple F) (K : Language)
    (h : ∀ U : HitFloor, U.Visible (G.chart.values F) → K.records.holds G.chart V.H.chart V.change U) :
    K.SimpleLift (Q := G.chart) C :=
  ⟨V.H.chart,V.change,⟨V.compatible,h⟩,V.input,V.large.comp ((P.axis A).rest.slice_limit _),
    ((P.axis A).rest.slice_limit _).eventually (V.restores C),V.monomial⟩

theorem returns : V.H.chart.Monomial (F ∘ V.change.map) :=
  V.monomial.congr ((((P.axis A).rest.slice_limit _).eventually V.same).mono fun _ h => h.self_of_nhds.symm)

end GraphSolution
end Hilbert16.Insertion
