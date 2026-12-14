module

public import Hilbert16.Insertion.CentreRatio

@[expose] public section

/-! Mass comparison at an immediate identity or small-monomial exit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  {S : Site G.chart F A m} (V : GraphSolution P A (pivot S.C))

theorem identical (h : A.rest.Identical S.C.H) : V.Dominates := by
  let J := (P.axis A).rest
  let x := fun t : ℕ × J.Y => (P.σ t.1,(P.lower A (J.slice t)).2)
  have hx : Tendsto x J.slices A.rest.slices :=
    (P.inc.tendsto_atTop.comp tendsto_fst).prodMk (tendsto_snd.comp ((P.lower_goes A).comp (J.slice_limit _)))
  have he (t) : P.lower A (J.slice t) = A.rest.slice (x t) := Prod.ext (P.fixed _) rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.eventually (External.spreads (External.analytic_mass S.C)),
    (tendsto_fst.comp hx).eventually h] with t ht heq
  rw [he,ht heq,zero_div]

variable {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot S.C))
  (ha : 0 < a) {c : ℝ}
include hg hf ha

theorem principal
    (ht : Tendsto (fun z => S.C.H z / G.W.monomial a (StateGraph.embed S.C z)) A.rest.ranges (𝓝 c))
    (hu : Tendsto (fun i => G.W.monomial a (StateGraph.embed S.C (A.rest.atHit i)) / A.w F m i^(2*m.factorial))
      atTop (𝓝 0)) : V.Dominates := by
  let J := (P.axis A).rest
  have hh := ht.comp ((P.lower_goes A).comp (J.slice_limit J.b))
  have hc := slice_ratio S.C V hg hf ha (by positivity : 0 < 2*m.factorial) (hu.comp P.inc.tendsto_atTop)
  have he := hh.mul hc
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (G.W.pos _ _).ne']

end Hilbert16.Insertion.GraphSolution
