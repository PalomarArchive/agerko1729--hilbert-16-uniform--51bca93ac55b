module

public import Hilbert16.Insertion.ShiftRoot
public import Hilbert16.Insertion.Ratios

@[expose] public section

/-!
# Transfer from a centre to the calling monomials

Take the positive k-th root before using the secant
estimate. This avoids any relative-change hypothesis on
a rapidly varying coefficient.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)} (V : GraphSolution P A (pivot C))
  {a : Exponent (D.n+1)} (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
  {k : ℕ} (hk : 0 < k)
include hg hf ha hk

theorem centre_ratio {ι : Type*} {l : Filter ι} {p : ι → (P.axis A).rest.X × (P.axis A).rest.Y}
    (hp : Tendsto p l (P.axis A).rest.ranges) :
    Tendsto (fun i => G.W.monomial a (V.project (p i)) / V.height (p i)^k) l (𝓝 0) ↔
    Tendsto (fun i => G.W.monomial a (StateGraph.embed C (P.lower A (p i))) / V.height (p i)^k) l (𝓝 0) := by
  let b := Scales.fraction a k
  have ht := (offset C hf hg (Scales.fraction_pos ha hk)).comp (V.large.comp hp)
  have he : Tendsto (fun i => (G.W.monomial b (V.project (p i)) -
        G.W.monomial b (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) l (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [hp.eventually (point C V)] with i hi
    exact congrArg (fun u => (G.W.monomial b u -
      G.W.monomial b (StateGraph.embed C (P.lower A (p i)))) / V.height (p i)) hi.self_of_nhds
  simpa only [b,fraction_power _ _ hk] using ratio_power_change hk he

theorem slice_ratio (ht : Tendsto (fun i => G.W.monomial a (StateGraph.embed C (A.rest.atHit (P.σ i))) /
      A.w F m (P.σ i)^k) atTop (𝓝 0)) :
    Tendsto (fun q => G.W.monomial a (StateGraph.embed C (P.lower A ((P.axis A).rest.slice q))) /
      V.height ((P.axis A).rest.slice q)^k) (P.axis A).rest.slices (𝓝 0) := by
  let J := (P.axis A).rest
  apply (centre_ratio C V hg hf ha hk (J.slice_limit J.b)).mp
  have h := (V.compatible a).small_ratio V.monomial k
  apply h
  apply (centre_ratio C V hg hf ha hk J.hits).mpr
  refine ht.congr' ?_
  filter_upwards [input_hit C V] with i hi
  exact congrArg (fun z => G.W.monomial a (StateGraph.embed C z.1) / z.2^k) hi.symm

end Hilbert16.Insertion.GraphSolution
