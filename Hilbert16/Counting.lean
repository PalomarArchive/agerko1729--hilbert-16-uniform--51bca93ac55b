module

public import Hilbert16.Derived

@[expose] public section

/-!
# The counting principle (Theorem 3.6)

Uniform boundedness is tested on an arbitrary countable sequence of
parameters. If it fails, we can choose one witness for each integer.
This lets us use the common-tilt argument of Step 6 also in Steps 3–5.
In particular the square case needs neither Fubini nor persistence on
an exceptional set. The cardinalities are extended natural numbers.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

def PointBound (D : Datum P X Y) : Prop :=
  ∃ N : ℕ, ∀ p, (D.fibre p).encard ≤ N

def ComponentBound (D : Datum P X Y) : Prop :=
  ∃ N : ℕ, ∀ p, ENat.card (ConnectedComponents (D.fibre p)) ≤ N

theorem uniform_of_countable {A : Type*} (c : A → ℕ∞)
    (h : ∀ p : ℕ → A, ∃ N : ℕ, ∀ i, c (p i) ≤ N) : ∃ N : ℕ, ∀ a, c a ≤ N := by
  by_contra! hf
  choose p hp using hf
  obtain ⟨N, hN⟩ := h p
  exact (hp N).not_ge (hN N)

variable (D : Datum P X Y)

theorem isolated_of_no_parameters [Subsingleton P] (hr : D.RegularSquare) :
    D.solutions ⊆ D.isolated := by
  have H : IsLocalHomeomorph (fun z : D.solutions => z.val.1) := by
    apply regular_isLocalHomeomorph_fst D.dom.isOpen (fun z hz => (D.analytic z hz).contDiffAt)
    rintro ⟨p,x⟩ hx
    rw [← jac_eq (D.analytic (p,x) hx.1)]
    exact hr p x hx
  intro z hz
  obtain ⟨W, ho, hw, hi⟩ := H.isLocallyInjective ⟨z,hz⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp ho
  refine ⟨hz, ?_⟩
  filter_upwards [hV.mem_nhds hw] with w hw' hsol
  exact congrArg Subtype.val (hi (x₁ := ⟨w,hsol⟩) (x₂ := ⟨z,hz⟩)
    hw' hw (Subsingleton.elim _ _))

/-- The weaker condition at the end of the proof of Theorem 3.6 (p. 32). -/
def FiniteRegularSystems : Prop :=
  ∀ {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [Subsingleton A] (E : Datum A B C), D.Derived E → E.RegularSquare → E.solutions.Finite

theorem HF.finiteRegularSystems {D : Datum P X Y} (h : D.HF) : D.FiniteRegularSystems :=
  fun E he hr => (h E he).subset (E.isolated_of_no_parameters hr)

theorem FiniteRegularSystems.derived {D : Datum P X Y} (h : D.FiniteRegularSystems)
    {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    {E : Datum A B C} (he : D.Derived E) : E.FiniteRegularSystems :=
  fun G hg => h G (he.trans hg)

theorem bound_no_parameters [Subsingleton P] (h : D.FiniteRegularSystems) (hr : D.RegularSquare) :
    D.PointBound := by
  have hf := h D .self hr
  refine ⟨D.solutions.encard.toNat, fun p => ?_⟩
  rw [← hf.encard_eq_coe]
  let j : D.fibre p → D.solutions := fun z => ⟨(p,z.val), z.property⟩
  have hj : Injective j := fun _ _ hxy => Subtype.ext (congrArg (fun z : D.solutions => z.val.2) hxy)
  exact ENat.card_le_card_of_injective hj

variable (e : (B × ℝ) ≃L[ℝ] P)

def regroup : B × (ℝ × X) →L[ℝ] P × X :=
  (e.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ B _).prod
    ((ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ B _)))).prod
    ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ B _))

/-- Free the last parameter of a square system. -/
def free : Datum B (ℝ × X) Y := D.project (regroup e)

theorem derived_free : D.Derived (D.free e) := by
  apply Derived.self.project
  rintro ⟨p,x⟩
  obtain ⟨⟨b,t⟩, rfl⟩ := e.surjective p
  exact ⟨(b,t,x), rfl⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
theorem bijective_slice_free (hr : D.RegularSquare) (b : B) (z : ℝ × X)
    (hz : z ∈ (D.free e).fibre b) :
    Bijective (fderiv ℝ (fun x => (D.free e).eqn b (z.1,x)) z.2) := by
  change Bijective (fderiv ℝ (fun x => D.f (e (b,z.1),x)) z.2)
  rw [← jac_eq (D.analytic (e (b,z.1),z.2) hz.1)]
  exact hr (e (b,z.1)) z.2 hz

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
theorem free_fullRank (hr : D.RegularSquare) : (D.free e).FullRank := by
  intro b z hz
  rw [jac_eq ((D.free e).analytic _ hz.1)]
  have hi := (D.bijective_slice_free e hr b z hz).2
  rw [← jac_eq ((D.free e).analytic_eqn b _ hz.1)] at hi
  intro y
  obtain ⟨x, hx⟩ := hi y
  exact ⟨(0,x), hx⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] in
/-- Equation (3.4). Each component contributes at most one point at a fixed time. -/
theorem fibre_le_free_components (hr : D.RegularSquare) (b : B) (t : ℝ) :
    (D.fibre (e (b,t))).encard ≤ ENat.card (ConnectedComponents ((D.free e).fibre b)) := by
  let j : D.fibre (e (b,t)) → (D.free e).fibre b := fun z => ⟨(t,z.val), z.property⟩
  have hi : Injective (fun z => ConnectedComponents.mk (j z)) := by
    intro z w h
    have he := regular_curve_injective ((D.free e).slice b).isOpen
      (fun x hx => ((D.free e).analytic_eqn b x hx).contDiffAt)
      (D.bijective_slice_free e hr b) (j z) (j w) h rfl
    exact Subtype.ext (congrArg (fun x : (D.free e).fibre b => x.val.2) he)
  exact ENat.card_le_card_of_injective hi

omit [FiniteDimensional ℝ P] in
theorem componentBound_of_critical (hr : D.FullRank)
    (h : ∀ t, (D.critical t).PointBound) : D.ComponentBound := by
  apply uniform_of_countable
  intro p
  obtain ⟨t, ht⟩ := D.count_components_by_critical hr p
  obtain ⟨N, hN⟩ := h t
  exact ⟨N, fun i => (ht i).trans (hN _)⟩

/-- Theorem 3.6, Steps 1–5, by induction on the number of parameters. -/
theorem square_counting (hr : D.RegularSquare) (hf : D.FiniteRegularSystems) : D.PointBound := by
  generalize hn : Module.finrank ℝ P = n
  induction n generalizing P X Y with
  | zero =>
    have : Subsingleton P := Module.finrank_zero_iff.mp hn
    exact D.bound_no_parameters hf hr
  | succ n ih =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, hn]
      simp)
    let G := D.free e
    have hg : G.FiniteRegularSystems := hf.derived (D.derived_free e)
    have hb : G.ComponentBound := by
      apply G.componentBound_of_critical (D.free_fullRank e hr)
      intro t
      exact ih (G.critical t) (G.critical_regularSquare t)
        (hg.derived (G.derived_critical t)) (by simp)
    obtain ⟨N, hN⟩ := hb
    refine ⟨N, fun p => ?_⟩
    obtain ⟨⟨b,t⟩, rfl⟩ := e.surjective p
    exact (D.fibre_le_free_components e hr b t).trans (hN b)

/-- Theorem 3.6, including rectangular systems and zero equations. -/
theorem counting_principle (hr : D.FullRank) (hf : D.FiniteRegularSystems) : D.ComponentBound :=
  D.componentBound_of_critical hr fun t =>
    (D.critical t).square_counting (D.critical_regularSquare t) (hf.derived (D.derived_critical t))

theorem counting_of_HF (hr : D.FullRank) (hf : D.HF) : D.ComponentBound :=
  D.counting_principle hr hf.finiteRegularSystems

end Hilbert16.Datum
