module

public import Hilbert16.Insertion.CentreRatio

@[expose] public section

/-! Ratios with finite limits at hits have the same limit on all trials. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f : B.Scalar} {u : ℝ}

theorem Monomial.slice_limit (h : B.Monomial f) (hu : Tendsto (B.values f) atTop (𝓝 u)) :
    Tendsto (f ∘ B.box.slice) B.box.slices (𝓝 u) := by
  obtain ⟨a,c,hc,ht⟩ := h
  have hv : Tendsto (B.values (B.W.normalize a f)) atTop (𝓝 c) :=
    ht.comp (tendsto_id.prodMk B.box.hy)
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · have he := hu.mul (tendsto_inv_atTop_zero.comp ((B.W.large hn B.box.b).comp B.box.hits))
    rw [mul_zero] at he
    have he' : Tendsto (B.values (B.W.normalize a f)) atTop (𝓝 0) := by
      simpa only [Chart.values,Scales.normalize,comp_def,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using he
    exact (hc (tendsto_nhds_unique hv he')).elim
  · rw [Scales.normalize_zero] at hv ht
    rwa [tendsto_nhds_unique hv hu] at ht
  have he := ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)).mul ht
  rw [zero_mul] at he
  have hz : Tendsto (f ∘ B.box.slice) B.box.slices (𝓝 0) :=
    he.congr' (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne')
  rwa [tendsto_nhds_unique hu (hz.comp (tendsto_id.prodMk B.box.hy))]

end Hilbert16.Elimination.Chart

namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)} (V : GraphSolution P A (pivot C))
  {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a) {u : ℝ}
include hg hf ha

theorem change_ratio {ι : Type*} {l : Filter ι} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}
    (hp : Tendsto p l (P.axis A).rest.ranges) :
    Tendsto (fun i => G.W.monomial a (V.project (p i)) / V.height (p i)) l (𝓝 u) ↔
    Tendsto (fun i => G.W.monomial a (StateGraph.embed C (P.lower A (p i))) / V.height (p i)) l (𝓝 u) := by
  apply ratio_transfer
  refine ((offset C hf hg ha).comp (V.large.comp hp)).congr' ?_
  filter_upwards [hp.eventually (point C V)] with i hi
  exact congrArg (fun z => (G.W.monomial a z -
    G.W.monomial a (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) hi.self_of_nhds

theorem finite_ratio (ht : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)) atTop (𝓝 u)) :
    Tendsto (fun q => G.W.monomial a (StateGraph.embed C (P.lower A ((P.axis A).rest.slice q))) /
      V.height ((P.axis A).rest.slice q)) (P.axis A).rest.slices (𝓝 u) := by
  let J := (P.axis A).rest
  apply (change_ratio C V hg hf ha (J.slice_limit J.b)).mp
  apply ((V.compatible a).div V.monomial).slice_limit
  apply (change_ratio C V hg hf ha J.hits).mpr
  refine ht.congr' ?_
  filter_upwards [input_hit C V] with i hi
  exact congrArg (fun z => G.W.monomial a (StateGraph.embed C z.1) / z.2) hi.symm

end Hilbert16.Insertion.GraphSolution
