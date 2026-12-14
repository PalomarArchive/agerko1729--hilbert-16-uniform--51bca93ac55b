module

public import Hilbert16.Insertion.RootSlope
public import Hilbert16.Insertion.SimpleJacobian

@[expose] public section

/-! Uniform bounds on the forward derivative and on the new state. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace BoundedSlope
variable {l : Filter V} {f g : V → E}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem sub (h : BoundedSlope l f) (k : BoundedSlope l g) : BoundedSlope l (f-g) :=
  (h.pair k).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem germ (h : BoundedSlope l f) (he : ∀ᶠ p in l, g =ᶠ[𝓝 p] f) : BoundedSlope l g := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨(he.and h.diff).mono (fun _ hx => hx.2.congr_of_eventuallyEq hx.1),C,hC,?_⟩
  filter_upwards [he,hb] with z he hb
  rwa [he.fderiv_eq]

theorem coordinate {u : V × E → E} {x : E} (C : Coordinate l u x)
    (h : BoundedSlope (l ×ˢ 𝓝 x) u) : BoundedSlope (l ×ˢ 𝓝 0) C.restore := by
  let s := ContinuousLinearMap.fst ℝ (V × E) E
  let t := ContinuousLinearMap.snd ℝ (V × E) E
  let w := (ContinuousLinearMap.snd ℝ V E).comp s
  let a := ((ContinuousLinearMap.fst ℝ V E).comp s).prod t
  have ha : Tendsto a ((l ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have ht : BoundedSlope ((l ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x) (target u) := (h.comp (linear a) ha).sub (linear w)
  exact (linear (ContinuousLinearMap.fst ℝ V E)).pair (bounded_root C.box C.large C.limit ht)

theorem centre {u : V × E → E} {x : E} (C : Coordinate l u x)
    (h : BoundedSlope (l ×ˢ 𝓝 x) u) : BoundedSlope l C.centre :=
  (coordinate C h).comp (linear (ContinuousLinearMap.inl ℝ V E)) (tendsto_id.prodMk tendsto_const_nhds)

theorem axis {B : Box} (A : B.Axis) : BoundedSlope (A.rest.ranges ×ˢ 𝓝 A.t) A.put :=
  ⟨Eventually.of_forall fun z => (A.has_put z).differentiableAt,‖A.turn‖,norm_nonneg _,
    Eventually.of_forall fun z => by rw [(A.has_put z).fderiv]⟩

end BoundedSlope

variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} {P : GraphLift G (Reexpansion.clock L)} {A : B.Axis} {F : B.Scalar}

theorem ZeroGraph.slope (C : A.Simple F) (h : BoundedSlope B.ranges F) :
    BoundedSlope A.rest.ranges (ZeroGraph.embed C) :=
  (BoundedSlope.axis A).comp (BoundedSlope.centre C (h.comp (BoundedSlope.axis A) A.put_limit))
    (tendsto_id.prodMk (C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))

theorem GraphLift.target_slope (P : GraphLift G (Reexpansion.clock L)) (hg : G.Tame) (hf : BoundedSlope B.ranges F)
    (ε : ℝ) : BoundedSlope P.box.ranges (P.variableTarget F ε) := by
  have ht := (P.slope hg (Reexpansion.time L)).norm
  rw [norm_zero] at ht
  have hw : BoundedSlope P.box.ranges P.liftWidth :=
    ⟨P.smooth_width.mono (fun _ h => h.differentiableAt),1,zero_le_one,ht.eventually (eventually_le_nhds zero_lt_one)⟩
  exact (hf.comp (BoundedSlope.linear P.old) P.goes).sub (hw.map (ContinuousLinearMap.mul ℝ ℝ ε))

namespace GraphSolution
variable (W : GraphSolution P A F) (hg : G.Tame) (hf : BoundedSlope B.ranges F)
include hg hf

theorem forward : BoundedSlope (P.axis A).rest.ranges W.project :=
  (ZeroGraph.slope W.C (P.target_slope hg hf _)).map P.old

theorem tame : W.H.Tame := by
  have he := ZeroGraph.slope W.C (P.target_slope hg hf _)
  have hu := ((P.tame hg).push.comp he (ZeroGraph.goes W.C)).germ W.nearby
  exact hu.map (ContinuousLinearMap.snd ℝ _ _)

end GraphSolution
end Hilbert16.Insertion
