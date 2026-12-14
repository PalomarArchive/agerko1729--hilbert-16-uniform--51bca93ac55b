module

public import Hilbert16.Flags.Intrinsic.Inputs
public import Hilbert16.Interior.LinkDirections
public import Hilbert16.Insertion.ReadOps

@[expose] public section

/-! # Independent argument derivatives in the algebra stable under scale enlargement -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Bridge
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ}

open Complexify Transfer in
theorem Displaced.source (h : Displaced C q f) : f ∘ q ∘ C.back ∈ Bridge.sourceRings.ring C := by
  obtain ⟨F,g,h,he⟩ := h
  have hk : C.layout.UniformAction (incline C.box.Y C.box.b)
      (fun x => F (Flags.Layout.append (x,0))) (fun y => g (y,0)) := h.freeze
  refine (StateGraph.Source.input (G := graph C) hk).congr (he.mono fun w hw => ?_)
  change F (Flags.Layout.append (place C w,0)) = (f (q (C.back w)):ℂ)
  simpa [eval] using hw.self_of_nhds.2

theorem Displaced.mobile (h : Displaced C q f) : f ∘ q ∘ C.back ∈ Bridge.mobileRing C :=
  Bridge.source_le_mobile C h.source

theorem Displaced.jet (h : Displaced C q f) (l : List X) : Displaced C q (directions f l) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact ih.diff v

theorem Displaced.read (h : Displaced C q f) (l : List X) : Reads C (directions f l ∘ q ∘ C.back) Bridge.sourceRings := by
  intro p
  refine ((reads.member (R := Bridge.sourceRings) (h.jet l).source).mul (reads.of_regular (C.weights.regular_const (p 1)))).congr
    (Eventually.of_forall fun w => ?_)
  change _ * p 1 = p (directions f l (q (C.back w)))
  rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rfl

end Hilbert16.Interior.Links
