module

public import Hilbert16.Insertion.VectorRecords

@[expose] public section

/-! Bound all inverse coefficients by a power of the chosen
floor using their bounded numerators. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type*} {l : Filter ι} {L : Floor l} {E H : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup H]

theorem moderate_sum {I : Type} {s : Finset I} {u : I → ι → E} (h : ∀ j ∈ s, L.Moderate (u j)) :
    L.Moderate (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (moderate_const (D := L) (0:E))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ H]

theorem moderate_coords {f : ι → E} (h : ∀ a : E →L[ℝ] ℝ, L.Moderate (a ∘ f)) : L.Moderate f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, b.repr (f z) i • b i := funext fun _ => (b.sum_repr _).symm
  rw [he]
  exact moderate_sum (fun i _ => (h (b.coord i).toContinuousLinearMap).scalar (moderate_const (b i)))

theorem moderate_operator {f : ι → E →L[ℝ] H} (h : ∀ v, L.Moderate (fun i => f i v)) : L.Moderate f := by
  let b := Module.finBasis ℝ E
  let a := fun i => ContinuousLinearMap.smulRightL ℝ E H (b.coord i).toContinuousLinearMap
  have he : f = fun z => ∑ i, a i (f z (b i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    change f z x = ∑ i, b.repr x i • f z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  exact moderate_sum (fun i _ => (moderate_const (a i)).apply (h (b i)))

end Hilbert16.Elimination.Floor

namespace Hilbert16.Insertion.View
open Elimination Box
variable {K : GraphRules} {B X : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
  (v : View B S X L U) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include hb hs

theorem moderate {f} (h : Cleared (D := X.chart) (v.W.ring S) L v.p f) : L.Moderate (X.chart.values f) := by
  obtain ⟨a,ha,b,_,hd,he⟩ := h
  obtain ⟨C,hc⟩ := (RawTerm.core ha (v.W.core hb hs v.c)).value
  have hu : L.Moderate (a ∘ v.p ∘ X.box.atHit) := Floor.moderate_of_bounded ((v.goes.comp X.box.hits).eventually hc)
  refine (hu.mul hd.visible.inverse).congr ?_
  filter_upwards [X.box.hits.eventually (he.filter_mono X.box.ranges_le_nearby)] with i hi
  exact (div_eq_mul_inv _ _).symm.trans hi.symm

theorem moderateD : L.Moderate (fderiv ℝ v.p ∘ X.box.atHit) :=
  Floor.moderate_operator (fun d => Floor.moderate_coords (fun a => v.moderate hb hs (v.trace.coordinates a d)))

end Hilbert16.Insertion.View
