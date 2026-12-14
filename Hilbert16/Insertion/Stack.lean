module

public import Hilbert16.Insertion.StackRow

@[expose] public section

/-! The order of the numerator rows in a simultaneous system.
A row on the current partial graph is regular after division
by the indicated monomial. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)

namespace Workspace
def factor (a : Exponent (D.n+1)) := D.W.monomial a ∘ W.physical

def trace (p : X D.f × V → W.Ord) (z : X D.f × V) : W.Inputs := (z.1,p z)

def row (F : W.Inputs → E) (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) := (u ∘ F) / W.factor a

inductive Stack (W : Workspace B D) (F : W.Inputs → E) (L : HitFloor) :
    {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → [FiniteDimensional ℝ V] →
    (X D.f × V → W.Ord) → (ℕ → X D.f × V) → Prop
  | start {V : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃L[ℝ] W.Ord)
      (x : ℕ → X D.f × V) : Stack W F L (e ∘ Prod.snd) x
  | solve {V T : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (A : Split V T) (t : X D.f × T → ℝ) (p : X D.f × V → W.Ord) (x : ℕ → X D.f × T)
      (head : Stack W F L p (A.plan t ∘ x))
      (u : E →L[ℝ] ℝ) (a : Exponent (D.n+1)) (ha : 0 ≤ a)
      (hv : L.Visible (W.factor a ∘ W.trace p ∘ A.plan t ∘ x))
      (hr : A.Regular x (W.row F u a ∘ W.trace p) t) :
      Stack W F L (p ∘ A.plan t) x
  | germ {V : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {p q : X D.f × V → W.Ord} {x y : ℕ → X D.f × V}
      (head : Stack W F L p x) (he : Implicit.NearEq atTop x p q) (hy : x =ᶠ[atTop] y) : Stack W F L q y

namespace Stack
variable {W} {F : W.Inputs → E} {L : HitFloor} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}

theorem analytic (h : W.Stack F L p x) : ∀ᶠ i in atTop, AnalyticAt ℝ p (x i) := by
  induction h with
  | start e _ => exact Eventually.of_forall fun _ => (e.analyticAt _).comp analyticAt_snd
  | solve A t p x _ u a ha hv hr ih =>
    filter_upwards [ih,hr.root] with i hi ht
    exact hi.comp_of_eq (A.analytic ht) rfl
  | germ _ he hy ih =>
    filter_upwards [ih,he,hy] with i hi he hy
    rw [← hy]; exact hi.congr he

theorem extend {H : Type}
      [NormedAddCommGroup H] [NormedSpace ℝ H] {G : W.Inputs → H} (r : H →L[ℝ] E) (he : F = r ∘ G)
    (h : W.Stack F L p x) : W.Stack G L p x := by
  subst F
  induction h with
  | start => exact .start _ _
  | solve A t p x _ u a ha hv hr ih => exact .solve A t p x ih (u.comp r) a ha hv hr
  | germ _ he hy ih => exact ih.germ he hy

end Stack
end Workspace

end Hilbert16.Insertion
