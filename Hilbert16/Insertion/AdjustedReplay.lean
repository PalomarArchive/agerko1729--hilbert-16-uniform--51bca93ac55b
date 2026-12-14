module

public import Hilbert16.Insertion.AdjustedRows
public import Hilbert16.Insertion.AdjustedWeights

@[expose] public section

/-! Combined hypotheses for replaying all exact and
controlled numerator equations at a fixed depth. -/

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
    {f : W.Inputs → E} (hf : Core (W.ranges c) f) (r : C.Replica h T f)
    {n : ℕ} (hn : b ≤ n) {U : Y.fields} {G : Y.points → E}
    (hu : Y.available U) (hr : ∀ u : E →L[ℝ] ℝ, u ∘ G ∈ U)
    (ha : ∀ g, C.UpTerm h g → g ∘ y ∈ U)
    (he : ∀ (u : E →L[ℝ] ℝ) k, JetRate atTop (clock N) Y.box.atHit 0 k b (u ∘ r.value n ∘ y - u ∘ G))
    (hz : ∀ᶠ i in atTop, G (Y.box.atHit i) = 0)
    (hh : Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i))
include j d w hb hξ hpos hf r hn hu hr ha he hz hh

theorem «matches» : M.Matches N ξ f G U b := by
  refine ⟨hu,hh,hz,hr,fun u k => j.row d w hb hξ hpos hf r hn u k (he u k),?_⟩
  intro a hp hv
  rw [hξ] at hv
  obtain ⟨v,hv'⟩ := j.built_divisor d w hb hpos hp hv hn hu ha
  obtain ⟨hs,ht⟩ := j.weight_jets d w hb hξ hpos hp hn
  exact ⟨hs,j.built a n,v,hv',ht⟩

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
