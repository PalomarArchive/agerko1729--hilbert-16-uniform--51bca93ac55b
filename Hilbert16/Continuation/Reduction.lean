module

public import Hilbert16.Continuation.Extensions
public import Hilbert16.Continuation.Path
public import Hilbert16.Maximum.Flat

@[expose] public section

/-!
# Analytic inputs to the hereditary finiteness argument (§14.32)

The representation may change on passing to a subsequence. In
particular the number of fractions of a passage need not be bounded
over the domain of the system. The entire system of enlarged equations
is fixed on the chosen subsequence. All isolated points here are in the
total space, with parameters free.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation

variable {X E : Type} [TopologicalSpace X] [Zero E]
  {f : X → E} {x : X} {z : ℕ → X}

/-- Sufficient analytic data at one hit. The domain may start arbitrarily
late on this one path. It need not contain the hit. -/
structure FlatRoot (H : Hit f x) where
  S : Maximum.Setting
  holomorphic : DifferentiableOn ℂ S.G S.Ω
  noDefects : S.q = 0
  connected : IsPreconnected S.Ω
  ray : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u
  scale : ℝ → ℝ
  flat : Maximum.FlatRay S.G scale
  comparison : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ scale u + 1
  edge : ℝ
  edge_nonneg : 0 ≤ edge
  boundary : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ edge
  inner : ∃ w ∈ S.Ω, edge < (S.L w).re

theorem FlatRoot.zero {H : Hit f x} (K : FlatRoot H) : ∀ᶠ u in atTop, H.sumSq u = 0 := by
  have hz := K.S.root_zero K.holomorphic K.noDefects K.connected K.flat K.comparison
    K.edge_nonneg K.boundary K.inner
  filter_upwards [K.ray] with u hu
  exact Complex.ofReal_eq_zero.mp (hu.2.symm.trans (hz hu.1))

/-- An enlargement by locally determined auxiliary coordinates.
Only the physical hit and the solution germ near it are constrained. -/
structure Enlargement (f : X → E) (z : ℕ → X)
    (V W A B C : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] where
  subseq : ℕ → ℕ
  increasing : StrictMono subseq
  points : ℕ → V
  proj : V → X
  continuous : ∀ i, ContinuousAt proj (points i)
  projects : ∀ i, proj (points i) = z (subseq i)
  domain : Set V
  isOpen : IsOpen domain
  eqn : V → W
  member : ∀ i, points i ∈ domain
  solves : ∀ i, eqn (points i) = 0
  germ : ∀ i, ∀ᶠ v in 𝓝 (points i), eqn v = 0 →
    f (proj v) = 0 ∧ (proj v = proj (points i) → v = points i)
  args : V →L[ℝ] A
  box : Set A
  openBox : IsOpen box
  inBox : MapsTo args domain box
  leaves : A → B
  initial : V → C
  jets : RationalJet leaves args domain initial
  formula : Structural domain initial eqn
  extensions : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a,
    Tendsto (args ∘ points ∘ φ) atTop (𝓝 a) → ExtendsAt leaves box a

namespace Enlargement

variable {V W A B C : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable (L : Enlargement f z V W A B C)

theorem injective (hi : Injective z) : Injective L.points := by
  intro i j he
  apply L.increasing.injective
  apply hi
  rw [← L.projects, ← L.projects, he]

theorem isolated (hz : ∀ i, z i ∈ isolatedZeros f) (i : ℕ) : L.points i ∈ isolatedZeros L.eqn :=
  lift_isolated (L.continuous i) (L.solves i) (L.germ i) (by rw [L.projects]; exact hz _)

/-- Step 2 of §14.32. Even the whole enlarged sequence must escape.
The norm is only that of the arguments of nonstructural leaves. -/
theorem escape (hi : Injective z) (hz : ∀ i, z i ∈ isolatedZeros f) :
    Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop :=
  L.formula.escape L.isOpen L.jets L.openBox L.inBox L.points
    (fun i => ⟨L.member i,L.isolated hz i⟩) (L.injective hi) L.extensions

/-- A single successful test already suffices for the contradiction. -/
def TestOnEscape : Prop :=
  Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop →
    ∃ (i : ℕ) (H : Hit L.eqn (L.points i)), Nonempty (FlatRoot H)

theorem impossible (h : L.TestOnEscape) (hi : Injective z) (hz : ∀ i, z i ∈ isolatedZeros f) :
    False := by
  obtain ⟨i,H,⟨K⟩⟩ := h (L.escape hi hz)
  exact H.not_isolated K.zero (L.isolated hz i)

end Enlargement

/-- The analytic obligation for one sequence. In particular, no
uniform asymptotic constants over all such sequences are required. -/
def HasTest (f : X → E) (z : ℕ → X) : Prop :=
  ∃ (V W A B C : Type)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : FiniteDimensional ℝ C)
    (L : Enlargement f z V W A B C), L.TestOnEscape

theorem finite {U : Set X}
    (h : ∀ z : ℕ → X, Injective z → (∀ i, z i ∈ U ∩ isolatedZeros f) → HasTest f z) :
    (U ∩ isolatedZeros f).Finite := by
  by_contra hn
  let e := Set.Infinite.natEmbedding (U ∩ isolatedZeros f) hn
  let s := fun i => (e i).val
  have hi : Injective s := Subtype.val_injective.comp e.injective
  obtain ⟨V,W,A,B,C,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,hL⟩ := h s hi (fun i => (e i).property)
  exact L.impossible hL hi (fun i => (e i).property.2)

variable {P Q R : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

def SequenceTests (D : Datum P Q R) : Prop :=
  ∀ {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (G : Datum A B C), D.Derived G → ∀ z : ℕ → A × B,
      Injective z → (∀ i, z i ∈ G.isolated) → HasTest G.f z

theorem hereditary {D : Datum P Q R} (h : SequenceTests D) : D.HF := by
  intro A B C _ _ _ _ _ _ _ _ _ G hd
  rw [G.isolated_eq]
  exact finite fun z hi hz => h G hd z hi (fun i => G.isolated_eq.symm ▸ hz i)

end Hilbert16.Continuation
