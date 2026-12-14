module

public import Hilbert16.Derived
public import Hilbert16.RationalJet

@[expose] public section

/-!
# Reduction to fixed polynomials in jets (Lemma 3.18)

A finite vector of analytic functions may include exponentials and
logarithms at independent arguments. Projection of a derived point
keeps all original arguments. The scalar denominator for each whole
vector equation stays nonzero throughout the derived domain.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y E Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}

/-- Equations and *all* margins are rational expressions in the
independent coordinates and finitely many jets of h at π. -/
structure Presentation (D : Datum P X Y) (h : E → Z) (π : P × X →L[ℝ] E) (U : Set E) :
    Prop where
  analytic : AnalyticOnNhd ℝ h U
  maps : MapsTo π D.dom.U U
  eqn : RationalJet h π D.dom.U D.f
  margins : ∀ i, RationalJet h π D.dom.U (D.dom.g i)

theorem Presentation.expr (r : D.Presentation h π U) {q : A →L[ℝ] P × X} {g : A → B}
    (hg : Expr D q g) : RationalJet h (π.comp q) (q ⁻¹' D.dom.U) g := by
  induction hg with
  | eqn => exact r.eqn
  | margin i => exact r.margins i
  | invMargin i => exact (r.margins i).inv (fun z hz => (D.dom.positive i z hz).ne')
  | const c => exact (JetPoly.const c).rational
  | var => exact JetPoly.var.rational
  | linear u _ ih => exact ih.linear u
  | bilin u _ _ ih jh => exact ih.bilin u jh
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh
  | @diff A B _ _ _ _ _ _ q f hf ih =>
    exact ih.diff r.analytic (D.dom.isOpen.preimage q.continuous)
      (fun _ hz => r.maps hz) (fun z hz => (hf.analytic z hz).differentiableAt)
  | lift u _ _ ih => exact ih.pull u

theorem Presentation.restrict (r : D.Presentation h π U) {g : P × X → ℝ}
    (hg : Expr D (ContinuousLinearMap.id ℝ _) g) : (D.restrictBy hg).Presentation h π U := by
  have hi : (D.restrictBy hg).dom.U ⊆ D.dom.U := inter_subset_left
  refine ⟨r.analytic, fun _ hx => r.maps (hi hx), r.eqn.mono hi, ?_⟩
  intro i
  exact Fin.cases ((r.expr hg).mono hi) (fun j => (r.margins j).mono hi) i

theorem Presentation.project (r : D.Presentation h π U) (q : A × B →L[ℝ] P × X) :
    (D.project q).Presentation h (π.comp q) U :=
  ⟨r.analytic, fun _ hz => r.maps hz, r.eqn.pull q, fun i => (r.margins i).pull q⟩

theorem Presentation.append (r : D.Presentation h π U) (q : A × B →L[ℝ] P × X)
    {g : A × B → C} (hg : Expr D q g) : (D.append q hg).Presentation h (π.comp q) U :=
  ⟨r.analytic, fun _ hz => r.maps hz, (r.eqn.pull q).pair (r.expr hg),
    fun i => (r.margins i).pull q⟩

/-- The original projection is surjective. It maps each derived solution
to an original solution, even when it forgets unbounded coordinates. -/
theorem Presentation.derived (r : D.Presentation h π U) {G : Datum A B C} (hG : D.Derived G) :
    ∃ q : A × B →L[ℝ] P × X, Surjective q ∧ MapsTo q G.solutions D.solutions ∧
      G.Presentation h (π.comp q) U := by
  induction hG with
  | self => exact ⟨ContinuousLinearMap.id ℝ _, surjective_id, fun _ hz => hz, r⟩
  | restrict _ hg ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q,hq,fun _ hz => hs ⟨hz.1.1, hz.2⟩,hp.restrict hg⟩
  | project _ u hu ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q.comp u, hq.comp hu, fun _ hz => hs hz, hp.project u⟩
  | append _ u hu hg ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q.comp u, hq.comp hu, fun _ hz => hs ⟨hz.1, congrArg Prod.fst hz.2⟩, hp.append u hg⟩

end Hilbert16.Datum

namespace Hilbert16

/-- Isolation in the ambient space. Strict domain restrictions may
be discarded in a neighbourhood of an interior solution. -/
def isolatedZeros {A B : Type*} [TopologicalSpace A] [Zero B] (f : A → B) : Set A :=
  {z | f z = 0 ∧ ∀ᶠ w in 𝓝 z, f w = 0 → w = z}

theorem isolatedZeros_of_germ {A B C : Type*} [TopologicalSpace A] [Zero B] [Zero C]
    {f : A → B} {g : A → C} {z : A} (he : ∀ᶠ w in 𝓝 z, f w = 0 ↔ g w = 0) :
    z ∈ isolatedZeros f ↔ z ∈ isolatedZeros g := by
  constructor
  · rintro ⟨hf, hi⟩
    exact ⟨he.self_of_nhds.mp hf, (he.and hi).mono fun _ hw h => hw.2 (hw.1.mpr h)⟩
  · rintro ⟨hg, hi⟩
    exact ⟨he.self_of_nhds.mpr hg, (he.and hi).mono fun _ hw h => hw.2 (hw.1.mp h)⟩

namespace Datum

variable {P X Y E Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem isolated_eq (D : Datum P X Y) : D.isolated = D.dom.U ∩ isolatedZeros D.f := by
  ext z
  constructor
  · rintro ⟨⟨hu,hf⟩,hi⟩
    exact ⟨hu,hf,(hi.and (D.dom.isOpen.eventually_mem hu)).mono fun _ hw h => hw.1 ⟨hw.2,h⟩⟩
  · rintro ⟨hu,hf,hi⟩
    exact ⟨⟨hu,hf⟩,hi.mono fun _ hw h => hw h.2⟩

/-- Denominators can be cleared without changing a single isolated
solution anywhere in the declared open domain. -/
theorem Presentation.clear (r : D.Presentation h π U) :
    ∃ a : P × X → Y, JetPoly h π a ∧ D.isolated = D.dom.U ∩ isolatedZeros a := by
  obtain ⟨a,ha,he⟩ := r.eqn.clear
  refine ⟨a,ha,?_⟩
  rw [D.isolated_eq]
  ext z
  by_cases hz : z ∈ D.dom.U
  · have hg := isolatedZeros_of_germ ((D.dom.isOpen.eventually_mem hz).mono he)
    simpa only [mem_inter_iff, hz, true_and] using hg
  · simp only [mem_inter_iff, hz, false_and]

/-- The universal presentation using the original data themselves. -/
def basic (D : Datum P X Y) (z : P × X) : Y × (Fin D.dom.size → ℝ) :=
  (D.f z, fun i => D.dom.g i z)

theorem presentation_basic (D : Datum P X Y) :
    D.Presentation D.basic (ContinuousLinearMap.id ℝ _) D.dom.U := by
  have he : JetPoly D.basic (ContinuousLinearMap.id ℝ _) D.basic := .leaf .base
  refine ⟨fun z hz => (D.analytic z hz).prod (analyticAt_pi_iff.mpr fun i => D.dom.analytic i z hz),
    fun _ hz => hz, (JetPoly.linear (ContinuousLinearMap.fst ℝ _ _) he).rational, ?_⟩
  intro i
  exact (JetPoly.linear (ContinuousLinearMap.proj i)
    (JetPoly.linear (ContinuousLinearMap.snd ℝ _ _) he)).rational

theorem derived_clear (D : Datum P X Y) {G : Datum A B C} (hG : D.Derived G) :
    ∃ (q : A × B →L[ℝ] P × X) (a : A × B → C), Surjective q ∧
      MapsTo q G.solutions D.solutions ∧ JetPoly D.basic q a ∧
      G.isolated = G.dom.U ∩ isolatedZeros a := by
  obtain ⟨q,hq,hs,hp⟩ := D.presentation_basic.derived hG
  obtain ⟨a,ha,he⟩ := hp.clear
  exact ⟨q,a,hq,hs,ha,he⟩

end Datum
end Hilbert16
