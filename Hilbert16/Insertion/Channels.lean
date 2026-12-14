module

public import Hilbert16.Interior.BridgeAtom
public import Hilbert16.Flags.PhysicalInitial

@[expose] public section

/-! Test individual transfer functions and their independent derivatives
in a single algebra at the selected hits. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def directions (f : X → Y) : List X → X → Y
  | [] => f
  | v :: l => fun x => fderiv ℝ (directions f l) x v

variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

abbrev baseGraph := StateGraph.initial (System.start C) (System.total_start C)

abbrev initialRing : Subring C.box.Scalar :=
  (baseGraph C).physical (Complexify.incline C.box.Y) (System.start C).complexBG Prod.snd

def atHits := atTop.bind (fun i => 𝓝 (C.box.atHit i))

theorem base_weight : (baseGraph C).W = C.weights := by
  have he : (baseGraph C).W.Z = C.weights.Z := funext fun i => System.start_node C i.rev
  exact Scales.equal he rfl

theorem regular_ring {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ initialRing C := by
  have hc := (System.start C).physical_initial (System.total_start C)
  rw [← base_weight] at h
  exact hc.ordinary.regular hc.probe h

/-- A family of algebras containing the convergent flag expressions.
Extra estimates required of nonconvergent germs can be built into membership. -/
structure Rings where
  ring : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), Subring C.box.Scalar
  regular : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) {f}, C.weights.Regular f → f ∈ ring C

abbrev physicalRings : Rings := ⟨@initialRing,@regular_ring⟩

def reads (f : C.box.Scalar) (R : Rings := physicalRings) := ∃ g ∈ R.ring C, g =ᶠ[atHits C] f

def Reads (f : C.box.X × C.box.Y → Y) (R : Rings := physicalRings) := ∀ p : Y →L[ℝ] ℝ, reads C (p ∘ f) R

def Atom.Channels (a : Atom) (R : Rings := physicalRings) : Prop :=
  ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
    (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → ∀ l : List a.A.X, Reads C (directions a.f l ∘ q ∘ C.back) R

theorem inside {a : Atom} (q : (Fin n → ℝ) →L[ℝ] a.A.X) (h : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) :
    ∀ᶠ w in atHits C, q (C.back w) ∈ a.box := by
  refine eventually_bind.mpr ?_
  filter_upwards [C.domain,h] with i hi hh
  have he : q (C.back (C.box.atHit i)) ∈ a.box := by rwa [C.hit,C.back_coords hi]
  exact (q.continuous.continuousAt.comp (C.analytic_back _).continuousAt).eventually (a.openBox.eventually_mem he)

end Hilbert16.Interior.Bridge
