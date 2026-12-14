module

public import Hilbert16.Insertion.AdjustedTerm

@[expose] public section

/-! Comparison of a vector of numerator rows after a Taylor
replacement and an optional small correction. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}

namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : W.Inputs → E} (hf : Core (W.ranges c) f)
    (r : C.Replica h T f) {n : ℕ} (hn : b ≤ n)
include j d w hb hξ hpos hf hn

theorem vector (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (r.value n ∘ y) := by
  let v := Module.finBasis ℝ E
  let u := fun i q => v.coord i (f (M.project q)) • v i
  let g := fun i q => rebuild T (r.term i) n (y q) • v i
  have he (i) : Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u i) (g i) :=
    (j.term d w hb hξ hpos (hf.map (v.coord i).toContinuousLinearMap) ((r.unit i).core (C.inputs_core h d w hb))
      (r.eq i) hn k).linear (time N) ((ContinuousLinearMap.id ℝ ℝ).smulRight (v i))
  have ht (s : Finset (Fin (Module.finrank ℝ E))) :
      Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (fun q => ∑ i ∈ s, u i q) (fun q => ∑ i ∈ s, g i q) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact Implicit.Jets.const (time N) _
    | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (he _).add ih (time N)
  exact (ht Finset.univ).congr (.of_forall fun _ => .of_forall fun _ => v.sum_repr _) (.of_forall fun _ => .rfl)

theorem row {G : Y.points → E} (u : E →L[ℝ] ℝ) (k : ℕ)
    (hs : JetRate atTop (clock N) Y.box.atHit 0 k b (u ∘ r.value n ∘ y - u ∘ G)) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u ∘ f ∘ M.project) (u ∘ G) := by
  have he := (j.vector d w hb hξ hpos hf r hn k).linear (time N) u
  exact jets_trans he (jets_of_error (time N) hpos.le hs (JetRate.of_jets (jets_symm he))) (time N)

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
