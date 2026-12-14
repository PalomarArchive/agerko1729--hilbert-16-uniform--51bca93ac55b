module

public import Hilbert16.Insertion.JetsAlong
public import Hilbert16.Insertion.AlongSolve

@[expose] public section

/-! A pair of regular scalar roots. A comparison of the normalised
equations at their respective zeros propagates through each solve. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {B : Box} (A : B.Axis) {F G : B.Scalar} {s t : A.rest.Scalar}
  {x y : ι → A.rest.X × A.rest.Y}

variable {A} (hu : Tendsto U l atTop) (hf : SolvesAt A l x F s) (hg : SolvesAt A l y G t)
  (hv : Implicit.Compared l U a (s ∘ x) (t ∘ y))
  (he : ∀ k, Implicit.Jets l U a (A.plan s ∘ x) (A.plan t ∘ y) k F G)
include hu hf hg hv he

theorem solve_jets : Implicit.Jets l U a x y k s t := by
  cases k with
  | zero => exact hv
  | succ k =>
    have ht : Implicit.Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) (k+1) (A.field F) (A.field G) :=
      jets_affine hu (x := Implicit.graph s ∘ x) (y := Implicit.graph t ∘ y) (f := A.put) (he (k+1)) A.turn A.has_put
    exact Implicit.Jets.implicit hu (hf.regular hu) (hg.regular hu) hv ht.2.2.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : B.X × B.Y → E}

theorem solve_pull (h : Implicit.Jets l U a (A.plan s ∘ x) (A.plan t ∘ y) k f g) :
    Implicit.Jets l U a x y k (f ∘ A.plan s) (g ∘ A.plan t) := by
  have ht := jets_affine hu (x := Implicit.graph s ∘ x) (y := Implicit.graph t ∘ y) (f := A.put) h A.turn A.has_put
  exact Implicit.Jets.graph ht (solve_jets hu hf hg hv he) hu

end Hilbert16.Insertion
