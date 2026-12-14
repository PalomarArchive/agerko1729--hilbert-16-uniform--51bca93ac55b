module

public import Hilbert16.Counting
public import Hilbert16.Minor
public import Hilbert16.Reduction
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# The reduction to matching systems (§3.5)

A word chooses its parameter from the field alone. The target relation
need not be single-valued. Targets in one minor chart for the same
field must separate different geometric orbits by component.
-/

noncomputable section

namespace Hilbert16
open Dulac Set Function

/-- An open analytic matching system for one word. -/
structure Word where
  P : Type
  X : Type
  Y : Type
  [pGroup : NormedAddCommGroup P]
  [pSpace : NormedSpace ℝ P]
  [pFinite : FiniteDimensional ℝ P]
  [xGroup : NormedAddCommGroup X]
  [xSpace : NormedSpace ℝ X]
  [xFinite : FiniteDimensional ℝ X]
  [yGroup : NormedAddCommGroup Y]
  [ySpace : NormedSpace ℝ Y]
  [yFinite : FiniteDimensional ℝ Y]
  system : Datum P X Y
  param : Poly → Poly → P
  target : Poly → Poly → Set Plane → X → Prop

attribute [instance] Word.pGroup Word.pSpace Word.pFinite
  Word.xGroup Word.xSpace Word.xFinite Word.yGroup Word.ySpace Word.yFinite

namespace Word

variable (w : Word)

abbrev Index := MinorIndex w.X w.Y

def chart (i : w.Index) : Datum w.P w.X w.Y :=
  w.system.chart (columns i)

def represented (P Q : Poly) : Set (Set Plane) :=
  {C | C ∈ inSquare P Q ∧ ∃ x ∈ w.system.fibre (w.param P Q), w.target P Q C x}

def inChart (P Q : Poly) (i : w.Index) : Set (Set Plane) :=
  {C | C ∈ inSquare P Q ∧ ∃ x : (w.chart i).fibre (w.param P Q), w.target P Q C x.val}

def Rank (P Q : Poly) : Prop :=
  ∀ C ∈ inSquare P Q, ∀ x ∈ w.system.fibre (w.param P Q), w.target P Q C x →
    Surjective (jac w.system.f (w.param P Q,x))

def Separation (P Q : Poly) : Prop :=
  ∀ (i : w.Index) (u v : (w.chart i).fibre (w.param P Q)) (C C' : Set Plane),
    C ∈ inSquare P Q → C' ∈ inSquare P Q → w.target P Q C u.val → w.target P Q C' v.val →
    ConnectedComponents.mk u = ConnectedComponents.mk v → C = C'

theorem covered_by_charts {P Q : Poly} (hr : w.Rank P Q) :
    w.represented P Q ⊆ ⋃ i, w.inChart P Q i := by
  rintro C ⟨hC, x, hx, ht⟩
  obtain ⟨i, hi⟩ := exists_columns_bijective (hr C hC x hx ht)
  exact mem_iUnion_of_mem i ⟨hC, ⟨x, (w.system.mem_chart _ _ _).mpr ⟨hx, hi⟩⟩, ht⟩

theorem inChart_encard {P Q : Poly} (hs : w.Separation P Q) (i : w.Index) :
    (w.inChart P Q i).encard ≤ ENat.card (ConnectedComponents ((w.chart i).fibre (w.param P Q))) := by
  choose x hx using (show ∀ C : w.inChart P Q i,
    ∃ x : (w.chart i).fibre (w.param P Q), w.target P Q C.val x.val from fun C => C.property.2)
  apply ENat.card_le_card_of_injective (f := fun C => ConnectedComponents.mk (x C))
  intro C C' he
  exact Subtype.ext (hs i (x C) (x C') C C' C.property.1 C'.property.1 (hx C) (hx C') he)

theorem componentBound (hf : w.system.FiniteRegularSystems) (i : w.Index) :
    (w.chart i).ComponentBound :=
  (w.chart i).counting_principle (w.system.chart_fullRank _) (hf.derived (w.system.derived_chart _))

/-- The least uniform bound for this chart, used only after existence is proved. -/
def N (i : w.Index) : ℕ :=
  sInf {n : ℕ | ∀ p, ENat.card (ConnectedComponents ((w.chart i).fibre p)) ≤ n}

theorem N_spec (hf : w.system.FiniteRegularSystems) (i : w.Index) (p : w.P) :
    ENat.card (ConnectedComponents ((w.chart i).fibre p)) ≤ w.N i :=
  Nat.sInf_mem (w.componentBound hf i) p

def bound : ℕ := ∑ i : w.Index, w.N i

theorem represented_le {P Q : Poly} (hf : w.system.FiniteRegularSystems)
    (hr : w.Rank P Q) (hs : w.Separation P Q) :
    (w.represented P Q).encard ≤ w.bound := by
  unfold bound
  rw [Nat.cast_sum]
  refine (encard_mono (w.covered_by_charts hr)).trans
    ((encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum ?_))
  exact fun i _ => (w.inChart_encard hs i).trans (w.N_spec hf i _)

end Word

structure Family where
  size : ℕ
  word : Fin size → Word
  exceptions : ℕ

namespace Family
variable (F : Family)

def represented (P Q : Poly) : Set (Set Plane) := ⋃ w, (F.word w).represented P Q

/-- M1 from Hypothesis 3.14. -/
def Covers (d : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    (inSquare P Q \ F.represented P Q).encard ≤ F.exceptions

/-- M2 from Hypothesis 3.14. -/
def Separates (d : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    ∀ w, (F.word w).Rank P Q ∧ (F.word w).Separation P Q

/-- M3. Positive-margin completeness is already part of the word's domain. -/
def Hereditary : Prop := ∀ w, (F.word w).system.HF

/-- Equation (3.8), using ordered column selections. -/
def Bstar : ℕ := F.exceptions + ∑ w, (F.word w).bound

/-- Equation (3.9). -/
theorem square_bound {d : ℕ} (h₁ : F.Covers d) (h₂ : F.Separates d)
    (h₃ : ∀ w, (F.word w).system.FiniteRegularSystems)
    (P Q : Poly) (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    (inSquare P Q).encard ≤ F.Bstar := by
  have hs : inSquare P Q ⊆ (inSquare P Q \ F.represented P Q) ∪ F.represented P Q := by
    intro C hC
    by_cases h : C ∈ F.represented P Q
    · exact Or.inr h
    · exact Or.inl ⟨hC, h⟩
  unfold Bstar
  rw [Nat.cast_add, Nat.cast_sum]
  refine (encard_mono hs).trans ((encard_union_le _ _).trans (add_le_add (h₁ P Q hp hq) ?_))
  refine (encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum ?_)
  intro w _
  obtain ⟨hr, hs⟩ := h₂ P Q hp hq w
  exact (F.word w).represented_le (h₃ w) hr hs

/-- Theorem 3.16. No rank assumption is imposed at nontargets outside the charts. -/
theorem degreeBound {d : ℕ} (h₁ : F.Covers d) (h₂ : F.Separates d) (h₃ : F.Hereditary) :
    DegreeBound d F.Bstar :=
  degreeBound_of_square (F.square_bound h₁ h₂ fun w => Datum.HF.finiteRegularSystems (h₃ w))

end Family

/-- The open mathematical obligation from §14.7. -/
def MatchingHypothesis (d : ℕ) : Prop :=
  ∃ F : Family, F.Covers d ∧ F.Separates d ∧ F.Hereditary

theorem H_lt_top_of_matching {d : ℕ} (hm : MatchingHypothesis d) : H d < ⊤ := by
  obtain ⟨F, h₁, h₂, h₃⟩ := hm
  exact (finite_iff_degreeBound d).mpr ⟨F.Bstar, F.degreeBound h₁ h₂ h₃⟩

/-- Theorem A conditional on the construction and hereditary finiteness
of the families of matching systems. -/
theorem theoremA_of_matching (h : ∀ d : ℕ, 1 ≤ d → MatchingHypothesis d) : TheoremA :=
  theoremA_iff.mpr fun d hd => H_lt_top_of_matching (h d hd)

end Hilbert16
