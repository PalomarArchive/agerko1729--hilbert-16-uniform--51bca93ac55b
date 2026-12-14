module

public import Hilbert16.Expressions
public import Hilbert16.Critical

@[expose] public section

/-!
# Derived systems and hereditary finiteness

Surjective linear projections allow new free coordinates and changes
of coordinates. Original equations are retained, also when adjoining
multiplier equations. Each domain restriction appends a positive margin.
The constructions preserve admissibility by `Domain.pull` and
`Domain.restrict`. No finiteness is built into `Datum`.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

def restrictBy (D : Datum P X Y) {h : P × X → ℝ} (hh : Expr D (ContinuousLinearMap.id ℝ _) h) : Datum P X Y where
  dom := D.dom.restrict h hh.analytic
  f := D.f
  analytic z hz := D.analytic z hz.1

def project (D : Datum P X Y) (u : A × B →L[ℝ] P × X) : Datum A B Y where
  dom := D.dom.pull u u.analyticAt
  f := D.f ∘ u
  analytic z hz := (D.analytic _ hz).comp (u.analyticAt z)

def append (D : Datum P X Y) (u : A × B →L[ℝ] P × X)
    {g : A × B → C} (hg : Expr D u g) : Datum A B (Y × C) where
  dom := D.dom.pull u u.analyticAt
  f z := (D.f (u z), g z)
  analytic z hz := ((D.analytic _ hz).comp (u.analyticAt z)).prod (hg.analytic z hz)

end

/-- The finite constructions of Definition 3.2, in vector coordinates. -/
inductive Derived (D : Datum P X Y) :
    {A B C : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    [NormedAddCommGroup C] → [NormedSpace ℝ C] → [FiniteDimensional ℝ C] →
    Datum A B C → Prop where
  | self : Derived D D
  | restrict {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {E : Datum A B C} (hE : Derived D E) {h : A × B → ℝ} (hh : Expr E (ContinuousLinearMap.id ℝ _) h) :
      Derived D (E.restrictBy hh)
  | project {A B C M N : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      {E : Datum A B C} (hE : Derived D E) (u : M × N →L[ℝ] A × B) (hu : Surjective u) :
      Derived D (E.project u)
  | append {A B C M N T : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {E : Datum A B C} (hE : Derived D E) (u : M × N →L[ℝ] A × B) (hu : Surjective u)
      {g : M × N → T} (hg : Expr E u g) : Derived D (E.append u hg)

variable {A B C M N T : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- Lemma 3.3(i). -/
theorem Derived.trans {D : Datum P X Y} {E : Datum A B C} {G : Datum M N T}
    (hE : D.Derived E) (hG : E.Derived G) : D.Derived G := by
  induction hG with
  | self => exact hE
  | restrict _ hh ih => exact ih.restrict hh
  | project _ u hu ih => exact ih.project u hu
  | append _ u hu hg ih => exact ih.append u hu hg

def solutions (D : Datum P X Y) : Set (P × X) :=
  {z | z ∈ D.dom.U ∧ D.f z = 0}

/-- Isolation with all parameters, graph coordinates and multipliers free. -/
def isolated (D : Datum P X Y) : Set (P × X) :=
  {z | z ∈ D.solutions ∧ ∀ᶠ w in 𝓝 z, w ∈ D.solutions → w = z}

/-- Equation (3.1). Each derived system is tested separately. -/
def HF (D : Datum P X Y) : Prop :=
  ∀ {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (E : Datum A B C), D.Derived E → E.isolated.Finite

theorem HF.derived {D : Datum P X Y} (h : D.HF) {E : Datum A B C} (he : D.Derived E) : E.HF :=
  fun G hg => h G (he.trans hg)

variable (D : Datum P X Y)

theorem derived_chart (j : Y →L[ℝ] X) : D.Derived (D.chart j) := by
  have hi : Expr D (ContinuousLinearMap.id ℝ _) (fun z => D.minor j z ^ 2) :=
    (Expr.bilin (ContinuousLinearMap.compL ℝ Y X Y) Expr.eqn.jacobian (Expr.const j)).det.square
  exact Derived.self.restrict hi

def dropMultiplier : P × (X × StrongDual ℝ Y) →L[ℝ] P × X :=
  (ContinuousLinearMap.fst ℝ P _).prod
    ((ContinuousLinearMap.fst ℝ X _).comp (ContinuousLinearMap.snd ℝ P _))

theorem derived_lagrange (t : StrongDual ℝ X) : D.Derived (D.lagrange t) := by
  let π : P × (X × StrongDual ℝ Y) →L[ℝ] P × X := dropMultiplier
  have hπ : Surjective π := fun z => ⟨(z.1, z.2, 0), rfl⟩
  have hl : Expr D π (fun z : P × (X × StrongDual ℝ Y) => z.2.2) :=
    Expr.linear (ContinuousLinearMap.snd ℝ X (StrongDual ℝ Y))
      (Expr.linear (ContinuousLinearMap.snd ℝ P (X × StrongDual ℝ Y)) Expr.var)
  have hj : Expr D π (fun z => jac D.f (π z)) := Expr.lift π hπ Expr.eqn.jacobian
  have hb : Expr D π (fun z => jac D.rho (π z)) := Expr.lift π hπ Expr.barrier.jacobian
  have ht : Expr D π (fun z => D.tiltMap z - t) :=
    ((Expr.bilin (ContinuousLinearMap.compL ℝ X Y ℝ) hl hj).sub hb).sub (Expr.const t)
  exact Derived.self.append π hπ ht

theorem derived_critical (t : StrongDual ℝ X) : D.Derived (D.critical t) :=
  (D.derived_lagrange t).trans ((D.lagrange t).derived_chart _)

end Hilbert16.Datum
